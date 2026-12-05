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

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2105_01170.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Block-Structured Factorizations and Definiteness Preservation

Formalizes Section 5 (`\label{sec:blockstructured}`, including Subsections 5.1 `\label{ssec:spsd}`
and 5.2 `\label{ssec:spd}`, lines 669–800) of Kilmer and Saibaba, *Structured Matrix Approximations
via Tensor Decompositions* (`arXiv:2105.01170v1`), inside `namespace Papers.arxiv_2105_01170`.

## Main declarations

* Block-structured CP and Tucker factorizations:
  `tensorToMat_cp3Eval_eq_of_eq_mul`, `exists_block_cp_factorization`,
  `tensorToMat_tucker3Eval_block`, `tensorToMat_tucker3Eval_block_and_isOrthonormalCols`.
* Mode-1/mode-3 unfolding symmetry and pattern transpose closure:
  `range_mulVecLin_mode1Unfold3_eq_mode3Unfold3`, `lateralSlice3_matToTensor_transpose`,
  `range_mulVecLin_mode1Unfold3_matToTensor_eq_mode3Unfold3`, `isSymm_blockDiagPattern`,
  `toeplitzTransposeEquiv`, `transpose_symmToeplitzPattern`, `transpose_blockDiagPattern`,
  `transpose_toeplitzPattern`, `range_mulVecLin_mode1Unfold3_matToTensor_symmToeplitzPattern`,
  `range_mulVecLin_mode1Unfold3_matToTensor_blockDiagPattern`,
  `range_mulVecLin_mode1Unfold3_matToTensor_toeplitzPattern`.
* Two-sided and three-mode symmetric compression (SPSD preservation):
  `lateralSlice3_tucker3Core`, `lateralSlice3_tucker3Core_one`, `symmTwoSidedApprox`,
  `symmTwoSidedApprox_eq_block_factor`, `symmTwoSidedApprox_eq_proj`,
  `proj_and_one_kronecker_proj`, `one_sub_proj_and_one_kronecker`, `isSymm_symmTwoSidedApprox`,
  `posSemidef_symmTwoSidedApprox`, `symmThreeModeApprox`, `isSymm_symmThreeModeApprox`.
* Positive-definiteness preservation and weighted orthogonal projectors:
  `posDef_diagBlock_of_posDef`, `exists_posDef_diagBlock_of_posDef`, `spdPrecondBlocks`,
  `spdApprox`, `one_kronecker_add_patternKronSum_eq_congruence`,
  `posDef_one_add_patternKronSum_spdPrecondBlocks_iff`,
  `one_add_symmTwoSidedApprox_eq_proj_split`, `dotProduct_mulVec_one_add_symmTwoSidedApprox`,
  `posDef_one_add_symmTwoSidedApprox`, `posDef_spdApprox`, `posDef_spdApprox_cholesky`,
  `spdApprox_eq_weightedProj`, `mul_self_weightedProj`, `qInner_inv_weightedProj`,
  `qInner_inv_weightedProj_compl`.
* Concrete `Fin 2` positive witnesses and sharpness counterexamples:
  `block_tucker_sum_limit_erratum_witness`, `symmThreeModeApprox_not_posSemidef_erratum_witness`,
  `spdApprox_unrepaired_right_factor_erratum_witness`, `spdApprox_posDef_fin_two_witness`,
  `symmTwoSidedApprox_fin_two_witness`.

## Source correspondence

* Section 5, CP decomposition (`\eqref{eq:blockCP}`, lines 729–738):
  `tensorToMat_cp3Eval_eq_of_eq_mul`, `exists_block_cp_factorization` (reusing
  `Matrix.IsOrthonormalCols.one_kronecker` from
  `PaperLib.LinearAlgebra.TensorProduct.TensorTrain` and `Matrix.exists_real_thin_qr` from
  `PaperLib.LinearAlgebra.TensorProduct.Rank`).
* Section 5, Tucker format (`\eqref{eq:blockTuck}`, lines 744–748):
  `tensorToMat_tucker3Eval_block`, `tensorToMat_tucker3Eval_block_and_isOrthonormalCols`.
* Section 5.1 (`\label{ssec:spsd}`, lines 753–764):
  `range_mulVecLin_mode1Unfold3_eq_mode3Unfold3`, `lateralSlice3_matToTensor_transpose`,
  `range_mulVecLin_mode1Unfold3_matToTensor_eq_mode3Unfold3`, `symmTwoSidedApprox`,
  `symmTwoSidedApprox_eq_block_factor` (line 758), `symmTwoSidedApprox_eq_proj` (line 760),
  `posSemidef_symmTwoSidedApprox` (line 761), `symmThreeModeApprox`,
  `isSymm_symmThreeModeApprox` (lines 761–763).
* Section 5.2 (`\label{ssec:spd}`, lines 767–799):
  `posDef_diagBlock_of_posDef` and `exists_posDef_diagBlock_of_posDef` (`bHank2.tex:769`),
  `spdPrecondBlocks`, `spdApprox`, `one_kronecker_add_patternKronSum_eq_congruence`
  (lines 769–771), `posDef_one_add_patternKronSum_spdPrecondBlocks_iff` (line 771),
  `one_add_symmTwoSidedApprox_eq_proj_split` (line 787),
  `dotProduct_mulVec_one_add_symmTwoSidedApprox` (line 789), `posDef_one_add_symmTwoSidedApprox`
  (lines 786–791), `posDef_spdApprox` and `posDef_spdApprox_cholesky` (lines 782–791),
  `spdApprox_eq_weightedProj`, `mul_self_weightedProj`, `qInner_inv_weightedProj`,
  `qInner_inv_weightedProj_compl` (lines 796–799).

## Formalization notes

1. **Equation `\eqref{eq:blockTuck}` (`bHank2.tex` line 746)**: Writes upper summation limit
   $\ell$ (outer block dimension) instead of $r_2$ (mode-2 Tucker rank, matching
   `\eqref{eq:klatslice}` and `\eqref{eq:structTucker}`); the mode-2 sum up to `j : Fin r₂` is
   formalized in `tensorToMat_tucker3Eval_block` (sharpness witness:
   `block_tucker_sum_limit_erratum_witness`).
2. **Section 5.1 (`bHank2.tex` line 763)**: Writes "does preserve definiteness" (missing "not")
   for 3-mode symmetric Tucker compression `T = G ×₁ U ×₂ V ×₃ U`; the counterexample on a
   strictly positive-definite `Fin 2 × Fin 2` block-diagonal matrix is formalized in
   `symmThreeModeApprox_not_posSemidef_erratum_witness`.
3. **Section 5.2 (`bHank2.tex` line 797)**: Writes right factor `(I ⊗ Lᵀ P L⁻ᵀ)` instead of
   `(I ⊗ (L P L⁻¹)ᵀ) = (I ⊗ L⁻ᵀ P Lᵀ)` in the rearranged SPD approximation formula; the exact
   rearrangement is formalized in `spdApprox_eq_weightedProj` (sharpness witness:
   `spdApprox_unrepaired_right_factor_erratum_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2105_01170

open Matrix
open scoped Kronecker

/-! ### 1. Block-structured CP and Tucker factorizations -/

section BlockCPAndTucker

/-- Block-structured CP factorization given explicit factorizations `X = Q_X * R_X` and
`Z = Q_Z * R_Z`: `tensorToMat E (cp3Eval X Y Z)` factors with outer block-diagonal matrices
`1 ⊗ₖ Q_X` and `1 ⊗ₖ Q_Zᵀ` surrounding the structured core `R_X * diagonal (Y k) * R_Zᵀ`. -/
theorem tensorToMat_cp3Eval_eq_of_eq_mul {p ℓ q m n r s₁ s₂ : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    {X : Matrix (Fin m) (Fin r) ℝ} (Y : Matrix (Fin p) (Fin r) ℝ)
    {Z : Matrix (Fin n) (Fin r) ℝ}
    {Q_X : Matrix (Fin m) (Fin s₁) ℝ} {R_X : Matrix (Fin s₁) (Fin r) ℝ}
    {Q_Z : Matrix (Fin n) (Fin s₂) ℝ} {R_Z : Matrix (Fin s₂) (Fin r) ℝ}
    (hX : X = Q_X * R_X) (hZ : Z = Q_Z * R_Z) :
    tensorToMat E (cp3Eval X Y Z) =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Q_X) *
        patternKronSum E (fun k ↦ R_X * diagonal (Y k) * R_Zᵀ) *
        ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Q_Zᵀ) := by
  rw [tensorToMat_def, one_kronecker_mul_patternKronSum_mul_one_kronecker]
  congr 1; funext k
  rw [lateralSlice3_cp3Eval, hX, hZ, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Existence of a block-structured CP factorization via thin QR decompositions of `X` and `Z`:
when `r ≤ m` and `r ≤ n`, there exist orthonormal-column factors `Q_X, Q_Z` and upper-triangular
factors `R_X, R_Z` such that `X = Q_X * R_X`, `Z = Q_Z * R_Z`, the outer Kronecker factors
`1 ⊗ₖ Q_X` and `1 ⊗ₖ Q_Z` have orthonormal columns, and `tensorToMat E (cp3Eval X Y Z)` factors
with middle structured blocks `R_X * diagonal (Y k) * R_Zᵀ`. -/
theorem exists_block_cp_factorization {p ℓ q m n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) (hrm : r ≤ m) (hrn : r ≤ n) :
    ∃ (Q_X : Matrix (Fin m) (Fin r) ℝ) (R_X : Matrix (Fin r) (Fin r) ℝ)
      (Q_Z : Matrix (Fin n) (Fin r) ℝ) (R_Z : Matrix (Fin r) (Fin r) ℝ),
      Q_X.IsOrthonormalCols ∧ R_X.IsUpperTriangular ∧ X = Q_X * R_X ∧
      Q_Z.IsOrthonormalCols ∧ R_Z.IsUpperTriangular ∧ Z = Q_Z * R_Z ∧
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Q_X).IsOrthonormalCols ∧
      ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Q_Z).IsOrthonormalCols ∧
      tensorToMat E (cp3Eval X Y Z) =
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Q_X) *
          patternKronSum E (fun k ↦ R_X * diagonal (Y k) * R_Zᵀ) *
          ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Q_Zᵀ) := by
  obtain ⟨Q_X, R_X, hQX, hRX, hX⟩ := exists_real_thin_qr hrm X
  obtain ⟨Q_Z, R_Z, hQZ, hRZ, hZ⟩ := exists_real_thin_qr hrn Z
  exact ⟨Q_X, R_X, Q_Z, R_Z, hQX, hRX, hX, hQZ, hRZ, hZ, hQX.one_kronecker, hQZ.one_kronecker,
    tensorToMat_cp3Eval_eq_of_eq_mul E Y hX hZ⟩

/-- Block-structured Tucker factorization: `tensorToMat E (tucker3Eval G U V W)` factors with outer
block-diagonal matrices `1 ⊗ₖ U` and `1 ⊗ₖ Wᵀ` surrounding the structured core combinations
`∑ j : Fin r₂, V k j • lateralSlice3 G j`. -/
theorem tensorToMat_tucker3Eval_block {p ℓ q m n r₁ r₂ r₃ : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ)
    (U : Matrix (Fin m) (Fin r₁) ℝ) (V : Matrix (Fin p) (Fin r₂) ℝ)
    (W : Matrix (Fin n) (Fin r₃) ℝ) :
    tensorToMat E (tucker3Eval G U V W) =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ U) *
        patternKronSum E (fun k ↦ ∑ j : Fin r₂, V k j • lateralSlice3 G j) *
        ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Wᵀ) := by
  rw [tensorToMat_def, one_kronecker_mul_patternKronSum_mul_one_kronecker]
  congr 1; funext k
  exact lateralSlice3_tucker3Eval G U V W k

/-- Block-structured Tucker factorization with orthonormal-column mode-1 and mode-3 factors: the
outer Kronecker factors `1 ⊗ₖ U` and `1 ⊗ₖ W` have orthonormal columns alongside the block
factorization identity. -/
theorem tensorToMat_tucker3Eval_block_and_isOrthonormalCols {p ℓ q m n r₁ r₂ r₃ : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ)
    {U : Matrix (Fin m) (Fin r₁) ℝ} (V : Matrix (Fin p) (Fin r₂) ℝ)
    {W : Matrix (Fin n) (Fin r₃) ℝ}
    (hU : U.IsOrthonormalCols) (hW : W.IsOrthonormalCols) :
    ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ U).IsOrthonormalCols ∧
      ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ W).IsOrthonormalCols ∧
      tensorToMat E (tucker3Eval G U V W) =
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ U) *
          patternKronSum E (fun k ↦ ∑ j : Fin r₂, V k j • lateralSlice3 G j) *
          ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Wᵀ) :=
  ⟨hU.one_kronecker, hW.one_kronecker, tensorToMat_tucker3Eval_block E G U V W⟩

end BlockCPAndTucker

/-! ### 2. Preserving symmetry and positive semidefiniteness -/

section PreservingSPSD

private lemma range_mulVecLin_le_of_col_subset {m n₁ n₂ R : Type*} [CommSemiring R]
    [Fintype n₁] [Fintype n₂] {M : Matrix m n₁ R} {N : Matrix m n₂ R}
    (hcol : ∀ j : n₁, ∃ j' : n₂, ∀ i : m, M i j = N i j') :
    LinearMap.range M.mulVecLin ≤ LinearMap.range N.mulVecLin := by
  classical
  rintro _ ⟨v, rfl⟩
  have hsum : M.mulVecLin v = ∑ j : n₁, v j • (fun i ↦ M i j) := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
  obtain ⟨j', hj'⟩ := hcol j
  exact ⟨Pi.single j' 1, funext fun i ↦ by simp [mulVec, dotProduct, Pi.single_apply, hj']⟩

/-- If every lateral slice of an `n × p × n` tensor has its transpose among the lateral slices,
then its mode-1 and mode-3 unfoldings have the exact same column space. -/
theorem range_mulVecLin_mode1Unfold3_eq_mode3Unfold3 {n p : ℕ} {R : Type*} [CommSemiring R]
    {X : ((d : Fin 3) → Fin (![n, p, n] d)) → R}
    (hX : ∀ k : Fin p, ∃ k' : Fin p, (lateralSlice3 X k)ᵀ = lateralSlice3 X k') :
    LinearMap.range (mode1Unfold3 X).mulVecLin = LinearMap.range (mode3Unfold3 X).mulVecLin := by
  have h1 : ∀ a b k, mode1Unfold3 X a (b, k) = lateralSlice3 X k a b := fun a b k ↦ by
    rw [mode1Unfold3_apply, lateralSlice3_apply]
    exact congr_arg X (funext fun d ↦ by fin_cases d <;> rfl)
  have h3 : ∀ a k b, mode3Unfold3 X a (k, b) = (lateralSlice3 X k)ᵀ a b := fun a k b ↦ by
    rw [mode3Unfold3_apply, transpose_apply, lateralSlice3_apply]
    exact congr_arg X (funext fun d ↦ by fin_cases d <;> rfl)
  apply le_antisymm
  · refine range_mulVecLin_le_of_col_subset fun ⟨b, k⟩ ↦ ?_
    obtain ⟨k', hk'⟩ := hX k
    refine ⟨(k', b), fun a ↦ ?_⟩
    rw [h1, h3, ← hk', transpose_transpose]
  · refine range_mulVecLin_le_of_col_subset fun ⟨k, b⟩ ↦ ?_
    obtain ⟨k', hk'⟩ := hX k
    refine ⟨(b, k'), fun a ↦ ?_⟩
    rw [h3, h1, hk']

/-- For a symmetric block matrix `A` and a pattern family `E` satisfying `(E k)ᵀ = E (σ k)`,
transposing the `k`-th lateral slice of `matToTensor E A` yields the `σ k`-th lateral slice. -/
theorem lateralSlice3_matToTensor_transpose {p ℓ n : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} {σ : Fin p → Fin p}
    (hE : ∀ k : Fin p, (E k)ᵀ = E (σ k))
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hA : A.IsSymm) (k : Fin p) :
    (lateralSlice3 (matToTensor E A) k)ᵀ = lateralSlice3 (matToTensor E A) (σ k) := by
  rw [lateralSlice3_matToTensor, lateralSlice3_matToTensor, transpose_kroneckerRightContract,
    hE k, hA.eq]

/-- For a symmetric block matrix `A` and any transpose-closed pattern family `E`, the mode-1 and
mode-3 unfoldings of `matToTensor E A` have the same column space. -/
theorem range_mulVecLin_mode1Unfold3_matToTensor_eq_mode3Unfold3 {p ℓ n : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : ∀ k : Fin p, ∃ k' : Fin p, (E k)ᵀ = E k')
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hA : A.IsSymm) :
    LinearMap.range (mode1Unfold3 (matToTensor E A)).mulVecLin =
      LinearMap.range (mode3Unfold3 (matToTensor E A)).mulVecLin := by
  refine range_mulVecLin_mode1Unfold3_eq_mode3Unfold3 fun k ↦ ?_
  obtain ⟨k', hk'⟩ := hE k
  exact ⟨k', by rw [lateralSlice3_matToTensor, lateralSlice3_matToTensor,
    transpose_kroneckerRightContract, hk', hA.eq]⟩

section PatternTransposeClosure

/-- Every matrix in `blockDiagPattern ℓ` is symmetric. -/
theorem isSymm_blockDiagPattern (ℓ : ℕ) (k : Fin ℓ) : (blockDiagPattern ℓ k).IsSymm := by
  ext i j; simp [blockDiagPattern_apply, and_comm]

/-- `symmToeplitzPattern ℓ` is closed under transpose via the identity equivalence. -/
theorem transpose_symmToeplitzPattern (ℓ : ℕ) (k : Fin ℓ) :
    (symmToeplitzPattern ℓ k)ᵀ = symmToeplitzPattern ℓ (Equiv.refl (Fin ℓ) k) :=
  (isSymm_symmToeplitzPattern ℓ k).eq

/-- `blockDiagPattern ℓ` is closed under transpose via the identity equivalence. -/
theorem transpose_blockDiagPattern (ℓ : ℕ) (k : Fin ℓ) :
    (blockDiagPattern ℓ k)ᵀ = blockDiagPattern ℓ (Equiv.refl (Fin ℓ) k) :=
  (isSymm_blockDiagPattern ℓ k).eq

/-- Involutive index permutation pairing each `toeplitzPattern ℓ` shift matrix with its
transpose: fixes `0` and swaps lower-shift index `k` (`1 ≤ k < ℓ`) with upper-shift index
`k + (ℓ - 1)`. -/
def toeplitzTransposeEquiv (ℓ : ℕ) : Fin (2 * ℓ - 1) ≃ Fin (2 * ℓ - 1) where
  toFun k :=
    if h1 : k.1 = 0 then k
    else if h2 : k.1 < ℓ then ⟨k.1 + (ℓ - 1), by have := k.2; omega⟩
    else ⟨k.1 - (ℓ - 1), by have := k.2; omega⟩
  invFun k :=
    if h1 : k.1 = 0 then k
    else if h2 : k.1 < ℓ then ⟨k.1 + (ℓ - 1), by have := k.2; omega⟩
    else ⟨k.1 - (ℓ - 1), by have := k.2; omega⟩
  left_inv k := by
    have hk := k.2
    dsimp only
    by_cases h1 : k.1 = 0
    · simp [h1]
    · by_cases h2 : k.1 < ℓ
      · have ha : k.1 + (ℓ - 1) ≠ 0 := by omega
        have hb : ¬ k.1 + (ℓ - 1) < ℓ := by omega
        simp only [h1, h2, ↓reduceDIte, ha, hb]
        ext; dsimp only; omega
      · have ha : k.1 - (ℓ - 1) ≠ 0 := by omega
        have hb : k.1 - (ℓ - 1) < ℓ := by omega
        simp only [h1, h2, ↓reduceDIte, ha, hb]
        ext; dsimp only; omega
  right_inv k := by
    have hk := k.2
    dsimp only
    by_cases h1 : k.1 = 0
    · simp [h1]
    · by_cases h2 : k.1 < ℓ
      · have ha : k.1 + (ℓ - 1) ≠ 0 := by omega
        have hb : ¬ k.1 + (ℓ - 1) < ℓ := by omega
        simp only [h1, h2, ↓reduceDIte, ha, hb]
        ext; dsimp only; omega
      · have ha : k.1 - (ℓ - 1) ≠ 0 := by omega
        have hb : k.1 - (ℓ - 1) < ℓ := by omega
        simp only [h1, h2, ↓reduceDIte, ha, hb]
        ext; dsimp only; omega

/-- Definitional expansion of `toeplitzTransposeEquiv`. -/
theorem toeplitzTransposeEquiv_def (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) :
    toeplitzTransposeEquiv ℓ k =
      if h1 : k.1 = 0 then k
      else if h2 : k.1 < ℓ then ⟨k.1 + (ℓ - 1), by have := k.2; omega⟩
      else ⟨k.1 - (ℓ - 1), by have := k.2; omega⟩ := rfl

@[simp, grind =] theorem toeplitzTransposeEquiv_apply (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) :
    (toeplitzTransposeEquiv ℓ k : ℕ) =
      if k.1 = 0 then k.1 else if k.1 < ℓ then k.1 + (ℓ - 1) else k.1 - (ℓ - 1) := by
  rw [toeplitzTransposeEquiv_def]
  split_ifs <;> rfl

@[simp, grind =] theorem toeplitzTransposeEquiv_symm (ℓ : ℕ) :
    (toeplitzTransposeEquiv ℓ).symm = toeplitzTransposeEquiv ℓ := rfl

@[simp, grind =] theorem toeplitzTransposeEquiv_self_apply (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) :
    toeplitzTransposeEquiv ℓ (toeplitzTransposeEquiv ℓ k) = k :=
  (toeplitzTransposeEquiv ℓ).left_inv k

/-- `toeplitzPattern ℓ` is closed under transpose via `toeplitzTransposeEquiv ℓ`. -/
theorem transpose_toeplitzPattern (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) :
    (toeplitzPattern ℓ k)ᵀ = toeplitzPattern ℓ (toeplitzTransposeEquiv ℓ k) := by
  ext i j
  rw [transpose_apply, toeplitzPattern_apply, toeplitzPattern_apply, toeplitzTransposeEquiv_apply]
  have hk := k.2
  by_cases h0 : k.1 = 0
  · simp [h0, eq_comm]
  · by_cases hlt : k.1 < ℓ
    · have hnotlt : ¬ k.1 + (ℓ - 1) < ℓ := by omega
      have hsub : k.1 + (ℓ - 1) - (ℓ - 1) = k.1 := by omega
      simp [h0, hlt, hnotlt, hsub]
    · have hne0 : k.1 - (ℓ - 1) ≠ 0 := by omega
      have hlt' : k.1 - (ℓ - 1) < ℓ := by omega
      simp [h0, hlt, hne0, hlt']

/-- Mode-1 and mode-3 unfoldings of `matToTensor (symmToeplitzPattern ℓ) A` share the same column
space for every symmetric block matrix `A`. -/
theorem range_mulVecLin_mode1Unfold3_matToTensor_symmToeplitzPattern {ℓ n : ℕ}
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hA : A.IsSymm) :
    LinearMap.range (mode1Unfold3 (matToTensor (symmToeplitzPattern ℓ) A)).mulVecLin =
      LinearMap.range (mode3Unfold3 (matToTensor (symmToeplitzPattern ℓ) A)).mulVecLin :=
  range_mulVecLin_mode1Unfold3_matToTensor_eq_mode3Unfold3
    (fun k ↦ ⟨k, transpose_symmToeplitzPattern ℓ k⟩) hA

/-- Mode-1 and mode-3 unfoldings of `matToTensor (blockDiagPattern ℓ) A` share the same column
space for every symmetric block matrix `A`. -/
theorem range_mulVecLin_mode1Unfold3_matToTensor_blockDiagPattern {ℓ n : ℕ}
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hA : A.IsSymm) :
    LinearMap.range (mode1Unfold3 (matToTensor (blockDiagPattern ℓ) A)).mulVecLin =
      LinearMap.range (mode3Unfold3 (matToTensor (blockDiagPattern ℓ) A)).mulVecLin :=
  range_mulVecLin_mode1Unfold3_matToTensor_eq_mode3Unfold3
    (fun k ↦ ⟨k, transpose_blockDiagPattern ℓ k⟩) hA

/-- Mode-1 and mode-3 unfoldings of `matToTensor (toeplitzPattern ℓ) A` share the same column
space for every symmetric block matrix `A`. -/
theorem range_mulVecLin_mode1Unfold3_matToTensor_toeplitzPattern {ℓ n : ℕ}
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hA : A.IsSymm) :
    LinearMap.range (mode1Unfold3 (matToTensor (toeplitzPattern ℓ) A)).mulVecLin =
      LinearMap.range (mode3Unfold3 (matToTensor (toeplitzPattern ℓ) A)).mulVecLin :=
  range_mulVecLin_mode1Unfold3_matToTensor_eq_mode3Unfold3
    (fun k ↦ ⟨toeplitzTransposeEquiv ℓ k, transpose_toeplitzPattern ℓ k⟩) hA

end PatternTransposeClosure

section SymmetricCompression

/-- Lateral slice formula for `tucker3Core`: the `j`-th lateral slice of
`tucker3Core X U V W` equals `Uᵀ * (∑ k, V k j • lateralSlice3 X k) * W`. -/
theorem lateralSlice3_tucker3Core {m p n r₁ r₂ r₃ : ℕ} {R : Type*} [CommSemiring R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)
    (U : Matrix (Fin m) (Fin r₁) R) (V : Matrix (Fin p) (Fin r₂) R)
    (W : Matrix (Fin n) (Fin r₃) R) (j : Fin r₂) :
    lateralSlice3 (tucker3Core X U V W) j =
      Uᵀ * (∑ k : Fin p, V k j • lateralSlice3 X k) * W := by
  rw [tucker3Core_def, lateralSlice3_tucker3Eval, transpose_transpose]
  rfl

/-- Lateral slice formula for mode-1 and mode-3 core contraction (`V = 1`): the `k`-th lateral
slice of `tucker3Core X U 1 W` equals `Uᵀ * lateralSlice3 X k * W`. -/
theorem lateralSlice3_tucker3Core_one {m p n r₁ r₃ : ℕ} {R : Type*} [CommSemiring R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)
    (U : Matrix (Fin m) (Fin r₁) R) (W : Matrix (Fin n) (Fin r₃) R) (k : Fin p) :
    lateralSlice3 (tucker3Core X U (1 : Matrix (Fin p) (Fin p) R) W) k =
      Uᵀ * lateralSlice3 X k * W := by
  rw [lateralSlice3_tucker3Core]
  have hsum : (∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) R) j k • lateralSlice3 X j) =
      lateralSlice3 X k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Matrix.one_apply_ne hjk]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  rw [hsum]

/-- Two-sided symmetric Tucker compression of a block matrix `A` along modes 1 and 3 with factor
`U`: `tensorToMat E (tucker3Eval (tucker3Core (matToTensor E A) U 1 U) U 1 U)`. -/
noncomputable def symmTwoSidedApprox {p ℓ n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ :=
  tensorToMat E
    (tucker3Eval (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) U)
      U (1 : Matrix (Fin p) (Fin p) ℝ) U)

/-- Definitional expansion of `symmTwoSidedApprox`. -/
theorem symmTwoSidedApprox_def {p ℓ n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    symmTwoSidedApprox E A U =
      tensorToMat E
        (tucker3Eval (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) U)
          U (1 : Matrix (Fin p) (Fin p) ℝ) U) := rfl

/-- Block-structured factorization of `symmTwoSidedApprox` on the pattern subspace:
when `E` is Frobenius-orthonormal and `A = patternKronSum E B`,
`symmTwoSidedApprox E A U = (1 ⊗ₖ U) * patternKronSum E (fun k ↦ Uᵀ * B k * U) * (1 ⊗ₖ Uᵀ)`. -/
theorem symmTwoSidedApprox_eq_block_factor {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hA : A = patternKronSum E B) (U : Matrix (Fin n) (Fin r) ℝ) :
    symmTwoSidedApprox E A U =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ U) *
        patternKronSum E (fun k ↦ Uᵀ * B k * U) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Uᵀ) := by
  rw [symmTwoSidedApprox_def, tensorToMat_tucker3Eval_block]
  refine congr_arg
    (fun M ↦ ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ U) * patternKronSum E M *
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Uᵀ)) (funext fun k ↦ ?_)
  have hsum : (∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) ℝ) k j •
      lateralSlice3 (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) U) j) =
        lateralSlice3 (tucker3Core (matToTensor E A) U (1 : Matrix (Fin p) (Fin p) ℝ) U) k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Matrix.one_apply_ne (Ne.symm hjk)]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  rw [hsum, lateralSlice3_tucker3Core_one, lateralSlice3_matToTensor, hA,
    hE.kroneckerRightContract_patternKronSum B k]

/-- Projector rearrangement of `symmTwoSidedApprox`: when `E` is Frobenius-orthonormal and
`A` lies in the `patternKronSum E` subspace,
`symmTwoSidedApprox E A U = (1 ⊗ₖ (U * Uᵀ)) * A * (1 ⊗ₖ (U * Uᵀ))`. -/
theorem symmTwoSidedApprox_eq_proj {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, A = patternKronSum E B)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    symmTwoSidedApprox E A U =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) * A *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) := by
  obtain ⟨B, hAB⟩ := hA
  calc symmTwoSidedApprox E A U
      = ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ U) *
          patternKronSum E (fun k ↦ Uᵀ * B k * U) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Uᵀ) :=
        symmTwoSidedApprox_eq_block_factor hE hAB U
    _ = patternKronSum E (fun k ↦ U * (Uᵀ * B k * U) * Uᵀ) :=
        one_kronecker_mul_patternKronSum_mul_one_kronecker U E _ Uᵀ
    _ = patternKronSum E (fun k ↦ (U * Uᵀ) * B k * (U * Uᵀ)) := by
        congr 1; funext k; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) * patternKronSum E B *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) :=
        (one_kronecker_mul_patternKronSum_mul_one_kronecker (U * Uᵀ) E B (U * Uᵀ)).symm
    _ = ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) * A *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) := by rw [← hAB]

/-- Orthogonal projector properties of `P = U * Uᵀ` and `1 ⊗ₖ P` when `U` has orthonormal
columns: both are symmetric and idempotent. -/
theorem proj_and_one_kronecker_proj {ℓ n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (U * Uᵀ).IsSymm ∧ (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ ∧
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)).IsSymm ∧
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) =
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ) := by
  have hPsymm : (U * Uᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  have hPidem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin r) (Fin r) ℝ) * Uᵀ := by rw [isOrthonormalCols_iff.mp hU]
      _ = U * Uᵀ := by rw [Matrix.mul_one]
  refine ⟨hPsymm, hPidem, isSymm_one.kronecker hPsymm, ?_⟩
  rw [← mul_kronecker_mul, Matrix.one_mul, hPidem]

/-- Complementary orthogonal projector properties of `P_perp = 1 - U * Uᵀ` and `1 ⊗ₖ P_perp`
when `U` has orthonormal columns: both are symmetric and idempotent, and
`(1 ⊗ₖ P_perp) + (1 ⊗ₖ (U * Uᵀ)) = 1`. -/
theorem one_sub_proj_and_one_kronecker {ℓ n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (1 - U * Uᵀ).IsSymm ∧ (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ ∧
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)).IsSymm ∧
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)) =
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ) ∧
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)) +
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) = 1 := by
  obtain ⟨hPsymm, hPidem, -, -⟩ := proj_and_one_kronecker_proj hU (ℓ := ℓ)
  have hQsymm : (1 - U * Uᵀ).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_one, hPsymm.eq]
  have hQidem : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPidem]; abel
  refine ⟨hQsymm, hQidem, isSymm_one.kronecker hQsymm, ?_, ?_⟩
  · rw [← mul_kronecker_mul, Matrix.one_mul, hQidem]
  · rw [← kronecker_add, sub_add_cancel, one_kronecker_one]

/-- Two-sided symmetric compression preserves symmetry on the pattern subspace of a
Frobenius-orthonormal family `E`. -/
theorem isSymm_symmTwoSidedApprox {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    (hA_pat : ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, A = patternKronSum E B)
    (hA_symm : A.IsSymm) (U : Matrix (Fin n) (Fin r) ℝ) :
    (symmTwoSidedApprox E A U).IsSymm := by
  rw [symmTwoSidedApprox_eq_proj hE hA_pat U]
  have hPblk : ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)).IsSymm :=
    isSymm_one.kronecker (by rw [IsSymm, transpose_mul, transpose_transpose])
  rw [IsSymm, transpose_mul, transpose_mul, hPblk.eq, hA_symm.eq, Matrix.mul_assoc]

/-- Two-sided symmetric compression preserves positive semidefiniteness on the pattern subspace of a
Frobenius-orthonormal family `E`. -/
theorem posSemidef_symmTwoSidedApprox {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    (hA_pat : ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, A = patternKronSum E B)
    (hA_psd : A.PosSemidef) (U : Matrix (Fin n) (Fin r) ℝ) :
    (symmTwoSidedApprox E A U).PosSemidef := by
  rw [symmTwoSidedApprox_eq_proj hE hA_pat U]
  have hPblk : ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)).IsSymm :=
    isSymm_one.kronecker (by rw [IsSymm, transpose_mul, transpose_transpose])
  have hcongr := hA_psd.mul_mul_conjTranspose_same ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ))
  simpa only [conjTranspose_eq_transpose_of_trivial, hPblk.eq] using hcongr

/-- Three-mode symmetric Tucker compression of a block matrix `A` using the same factor `U` in
modes 1 and 3 and an additional factor `V` in mode 2. -/
noncomputable def symmThreeModeApprox {p ℓ n r₁ r₂ : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r₁) ℝ) (V : Matrix (Fin p) (Fin r₂) ℝ) :
    Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ :=
  tensorToMat E (tucker3Eval (tucker3Core (matToTensor E A) U V U) U V U)

/-- Definitional expansion of `symmThreeModeApprox`. -/
theorem symmThreeModeApprox_def {p ℓ n r₁ r₂ : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r₁) ℝ) (V : Matrix (Fin p) (Fin r₂) ℝ) :
    symmThreeModeApprox E A U V =
      tensorToMat E (tucker3Eval (tucker3Core (matToTensor E A) U V U) U V U) := rfl

/-- Three-mode symmetric Tucker compression preserves matrix symmetry whenever every pattern matrix
`E k` is symmetric and `A` is symmetric (for arbitrary mode factors `U` and `V`). -/
theorem isSymm_symmThreeModeApprox {p ℓ n r₁ r₂ : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE_symm : ∀ k : Fin p, (E k).IsSymm)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hA : A.IsSymm)
    (U : Matrix (Fin n) (Fin r₁) ℝ) (V : Matrix (Fin p) (Fin r₂) ℝ) :
    (symmThreeModeApprox E A U V).IsSymm := by
  have hX : ∀ k : Fin p, (lateralSlice3 (matToTensor E A) k).IsSymm := fun k ↦ by
    rw [IsSymm, lateralSlice3_matToTensor, transpose_kroneckerRightContract, (hE_symm k).eq, hA.eq]
  have hG : ∀ j : Fin r₂, (lateralSlice3 (tucker3Core (matToTensor E A) U V U) j).IsSymm := by
    intro j
    rw [IsSymm, lateralSlice3_tucker3Core, transpose_mul, transpose_mul, transpose_transpose,
      transpose_sum, Matrix.mul_assoc]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by rw [transpose_smul, (hX k).eq]
  have hT : ∀ k : Fin p,
      (lateralSlice3 (tucker3Eval (tucker3Core (matToTensor E A) U V U) U V U) k).IsSymm := by
    intro k
    rw [IsSymm, lateralSlice3_tucker3Eval, transpose_mul, transpose_mul, transpose_transpose,
      transpose_sum, Matrix.mul_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_smul, (hG j).eq]
  rw [symmThreeModeApprox_def, tensorToMat_def, IsSymm, patternKronSum_transpose]
  congr 1
  · exact funext fun k ↦ (hE_symm k).eq
  · exact funext fun k ↦ (hT k).eq

end SymmetricCompression

end PreservingSPSD

/-! ### 3. Preserving positive definiteness -/

section PreservingSPD

private lemma isUnit_one_kronecker {ℓ n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    IsUnit ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  refine ⟨⟨(1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L, (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L⁻¹, ?_, ?_⟩,
    rfl⟩
  · rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv L hdet, one_kronecker_one]
  · rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul L hdet, one_kronecker_one]

private lemma inv_transpose_mul_transpose {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    (L⁻¹)ᵀ * Lᵀ = 1 := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [← transpose_mul, Matrix.mul_nonsing_inv L hdet, transpose_one]

private lemma transpose_mul_inv_transpose {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    Lᵀ * (L⁻¹)ᵀ = 1 := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [← transpose_mul, Matrix.nonsing_inv_mul L hdet, transpose_one]

private lemma inv_mul_transpose_eq {n : ℕ} {L T₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnit L) (hT₀ : L * Lᵀ = T₀) :
    T₀⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hdetT : IsUnit T₀.det := by
    rw [← hT₀, det_mul, det_transpose]; exact hdetL.mul hdetL
  have hleft : ((L⁻¹)ᵀ * L⁻¹) * T₀ = 1 := by
    rw [← hT₀, Matrix.mul_assoc, ← Matrix.mul_assoc L⁻¹, Matrix.nonsing_inv_mul L hdetL,
      Matrix.one_mul, inv_transpose_mul_transpose hL]
  calc T₀⁻¹ = 1 * T₀⁻¹ := (Matrix.one_mul T₀⁻¹).symm
    _ = (((L⁻¹)ᵀ * L⁻¹) * T₀) * T₀⁻¹ := by rw [hleft]
    _ = ((L⁻¹)ᵀ * L⁻¹) * (T₀ * T₀⁻¹) := by rw [Matrix.mul_assoc]
    _ = (L⁻¹)ᵀ * L⁻¹ := by rw [Matrix.mul_nonsing_inv T₀ hdetT, Matrix.mul_one]

/-- Every diagonal block of a symmetric positive-definite `ℓ × n` block matrix `T` is symmetric
positive definite. -/
theorem posDef_diagBlock_of_posDef {ℓ n : ℕ}
    {T : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hT : T.PosDef) (i : Fin ℓ) :
    (Matrix.of fun u v ↦ T (i, u) (i, v)).PosDef :=
  hT.submatrix (e := fun u : Fin n ↦ (i, u)) fun _ _ h ↦ (Prod.ext_iff.mp h).2

/-- Any symmetric positive-definite `ℓ × n` block matrix `T` with `0 < ℓ` has at least one
symmetric positive-definite diagonal block. -/
theorem exists_posDef_diagBlock_of_posDef {ℓ n : ℕ} (hℓ : 0 < ℓ)
    {T : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ} (hT : T.PosDef) :
    ∃ i : Fin ℓ, (Matrix.of fun u v ↦ T (i, u) (i, v)).PosDef :=
  ⟨⟨0, hℓ⟩, posDef_diagBlock_of_posDef hT ⟨0, hℓ⟩⟩

/-- Preconditioned off-diagonal blocks `A_k = L⁻¹ * T_blk k * (L⁻¹)ᵀ` formed by factoring out the
diagonal-block factor `L` from each block `T_blk k`. -/
noncomputable def spdPrecondBlocks {p n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Fin p → Matrix (Fin n) (Fin n) ℝ :=
  fun k ↦ L⁻¹ * T_blk k * (L⁻¹)ᵀ

/-- Definitional expansion of `spdPrecondBlocks`. -/
theorem spdPrecondBlocks_def {p n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    spdPrecondBlocks L T_blk = fun k ↦ L⁻¹ * T_blk k * (L⁻¹)ᵀ := rfl

@[simp, grind =] theorem spdPrecondBlocks_apply {p n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ) (k : Fin p) :
    spdPrecondBlocks L T_blk k = L⁻¹ * T_blk k * (L⁻¹)ᵀ := rfl

/-- Positive-definiteness-preserving block-structured approximation
`(1 ⊗ₖ L) * (1 + symmTwoSidedApprox E (patternKronSum E (spdPrecondBlocks L T_blk)) U) *
(1 ⊗ₖ Lᵀ)`. -/
noncomputable def spdApprox {p ℓ n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ :=
  ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) *
    (1 + symmTwoSidedApprox E (patternKronSum E (spdPrecondBlocks L T_blk)) U) *
    ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Lᵀ)

/-- Definitional expansion of `spdApprox`. -/
theorem spdApprox_def {p ℓ n r : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    spdApprox E L T_blk U =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) *
        (1 + symmTwoSidedApprox E (patternKronSum E (spdPrecondBlocks L T_blk)) U) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Lᵀ) := rfl

/-- Factoring out `T₀ = L * Lᵀ` with invertible `L` writes `(1 ⊗ₖ T₀) + patternKronSum E T_blk`
as the congruence `(1 ⊗ₖ L) * (1 + patternKronSum E (spdPrecondBlocks L T_blk)) * (1 ⊗ₖ Lᵀ)`. -/
theorem one_kronecker_add_patternKronSum_eq_congruence {p ℓ n : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    {L T₀ : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (hT₀ : L * Lᵀ = T₀)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ T₀) + patternKronSum E T_blk =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) *
        (1 + patternKronSum E (spdPrecondBlocks L T_blk)) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Lᵀ) := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [mul_add, add_mul, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul, hT₀,
    one_kronecker_mul_patternKronSum_mul_one_kronecker]
  congr 2; funext k
  symm
  calc L * spdPrecondBlocks L T_blk k * Lᵀ
      = (L * L⁻¹) * T_blk k * ((L⁻¹)ᵀ * Lᵀ) := by
        rw [spdPrecondBlocks_apply]; simp only [Matrix.mul_assoc]
    _ = T_blk k := by
        rw [Matrix.mul_nonsing_inv L hdet, inv_transpose_mul_transpose hL,
          Matrix.one_mul, Matrix.mul_one]

/-- Positive definiteness of `(1 ⊗ₖ T₀) + patternKronSum E T_blk` is equivalent to positive
definiteness of the preconditioned matrix `1 + patternKronSum E (spdPrecondBlocks L T_blk)` when
`L` is invertible and `L * Lᵀ = T₀`. -/
theorem posDef_one_add_patternKronSum_spdPrecondBlocks_iff {p ℓ n : ℕ}
    (E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    {L T₀ : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (hT₀ : L * Lᵀ = T₀)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    (1 + patternKronSum E (spdPrecondBlocks L T_blk)).PosDef ↔
      (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ T₀) + patternKronSum E T_blk).PosDef := by
  rw [one_kronecker_add_patternKronSum_eq_congruence E hL hT₀ T_blk]
  have hstar : star ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) =
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Lᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_kronecker,
      transpose_one]
  rw [← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_one_kronecker (ℓ := ℓ) hL)).symm

/-- Orthogonal-projector splitting of `1 + symmTwoSidedApprox E A U`: when `E` is
Frobenius-orthonormal, `A` lies in the `patternKronSum E` subspace, and `U` has orthonormal
columns, `1 + symmTwoSidedApprox E A U = (1 ⊗ₖ (1 - U * Uᵀ)) + (1 ⊗ₖ (U * Uᵀ)) * (1 + A) *
(1 ⊗ₖ (U * Uᵀ))`. -/
theorem one_add_symmTwoSidedApprox_eq_proj_split {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, A = patternKronSum E B)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    1 + symmTwoSidedApprox E A U =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)) +
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) * (1 + A) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) := by
  obtain ⟨-, -, -, hPblk_idem⟩ := proj_and_one_kronecker_proj hU (ℓ := ℓ)
  obtain ⟨-, -, -, -, hsum⟩ := one_sub_proj_and_one_kronecker hU (ℓ := ℓ)
  rw [symmTwoSidedApprox_eq_proj hE hA U, mul_add, add_mul, Matrix.mul_one, hPblk_idem,
    ← add_assoc, hsum]

/-- Quadratic-form decomposition of `1 + symmTwoSidedApprox E A U` along the complementary
orthogonal projectors `1 ⊗ₖ (U * Uᵀ)` and `1 ⊗ₖ (1 - U * Uᵀ)`. -/
theorem dotProduct_mulVec_one_add_symmTwoSidedApprox {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, A = patternKronSum E B)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (x : Fin ℓ × Fin n → ℝ) :
    x ⬝ᵥ ((1 + symmTwoSidedApprox E A U) *ᵥ x) =
      (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)) *ᵥ x) ⬝ᵥ
          (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)) *ᵥ x) +
        (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) *ᵥ x) ⬝ᵥ
          ((1 + A) *ᵥ (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) *ᵥ x)) := by
  obtain ⟨-, -, hPblk_symm, -⟩ := proj_and_one_kronecker_proj hU (ℓ := ℓ)
  obtain ⟨-, -, hPperp_symm, hPperp_idem, -⟩ := one_sub_proj_and_one_kronecker hU (ℓ := ℓ)
  set Pblk : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ :=
    (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)
  set Pperp : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ :=
    (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)
  rw [one_add_symmTwoSidedApprox_eq_proj_split hE hA hU, add_mulVec, dotProduct_add]
  congr 1
  · calc x ⬝ᵥ (Pperp *ᵥ x) = x ⬝ᵥ ((Pperp * Pperp) *ᵥ x) := by rw [hPperp_idem]
      _ = x ⬝ᵥ (Pperp *ᵥ (Pperp *ᵥ x)) := by rw [mulVec_mulVec]
      _ = (x ᵥ* Pperp) ⬝ᵥ (Pperp *ᵥ x) := by rw [dotProduct_mulVec]
      _ = (Pperpᵀ *ᵥ x) ⬝ᵥ (Pperp *ᵥ x) := by rw [mulVec_transpose]
      _ = (Pperp *ᵥ x) ⬝ᵥ (Pperp *ᵥ x) := by rw [hPperp_symm.eq]
  · calc x ⬝ᵥ ((Pblk * (1 + A) * Pblk) *ᵥ x)
        = x ⬝ᵥ (Pblk *ᵥ ((1 + A) *ᵥ (Pblk *ᵥ x))) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = (x ᵥ* Pblk) ⬝ᵥ ((1 + A) *ᵥ (Pblk *ᵥ x)) := by rw [dotProduct_mulVec]
      _ = (Pblkᵀ *ᵥ x) ⬝ᵥ ((1 + A) *ᵥ (Pblk *ᵥ x)) := by rw [mulVec_transpose]
      _ = (Pblk *ᵥ x) ⬝ᵥ ((1 + A) *ᵥ (Pblk *ᵥ x)) := by rw [hPblk_symm.eq]

/-- If `1 + A` is positive definite, `E` is Frobenius-orthonormal, `A` lies in the
`patternKronSum E` subspace, and `U` has orthonormal columns, then
`1 + symmTwoSidedApprox E A U` is positive definite. -/
theorem posDef_one_add_symmTwoSidedApprox {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {A : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ}
    (hA : ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, A = patternKronSum E B)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (hpos : (1 + A).PosDef) :
    (1 + symmTwoSidedApprox E A U).PosDef := by
  obtain ⟨-, -, hPblk_symm, -⟩ := proj_and_one_kronecker_proj hU (ℓ := ℓ)
  obtain ⟨-, -, hPperp_symm, -, hsum⟩ := one_sub_proj_and_one_kronecker hU (ℓ := ℓ)
  set Pblk : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ :=
    (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)
  set Pperp : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ :=
    (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (1 - U * Uᵀ)
  have h1A_symm : (1 + A).IsSymm := isHermitian_iff_isSymm.mp hpos.isHermitian
  have hherm : (1 + symmTwoSidedApprox E A U).IsHermitian := by
    rw [one_add_symmTwoSidedApprox_eq_proj_split hE hA hU, isHermitian_iff_isSymm, IsSymm,
      transpose_add, transpose_mul, transpose_mul, hPperp_symm.eq, hPblk_symm.eq, h1A_symm.eq,
      Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_mulVec_one_add_symmTwoSidedApprox hE hA hU x]
  have hnonneg₁ : 0 ≤ (Pperp *ᵥ x) ⬝ᵥ (Pperp *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hnonneg₂ : 0 ≤ (Pblk *ᵥ x) ⬝ᵥ ((1 + A) *ᵥ (Pblk *ᵥ x)) := by
    simpa only [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg (Pblk *ᵥ x)
  by_cases hx2 : Pperp *ᵥ x = 0
  · have hx1 : Pblk *ᵥ x ≠ 0 := by
      intro hx1
      apply hx
      calc x = (1 : Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℝ) *ᵥ x := (one_mulVec x).symm
        _ = (Pperp + Pblk) *ᵥ x := by rw [hsum]
        _ = Pperp *ᵥ x + Pblk *ᵥ x := add_mulVec Pperp Pblk x
        _ = 0 := by rw [hx2, hx1, add_zero]
    have hpos₂ : 0 < (Pblk *ᵥ x) ⬝ᵥ ((1 + A) *ᵥ (Pblk *ᵥ x)) := by
      simpa only [star_trivial] using hpos.dotProduct_mulVec_pos hx1
    linarith
  · have hpos₁ : 0 < (Pperp *ᵥ x) ⬝ᵥ (Pperp *ᵥ x) := by
      simpa only [star_trivial, one_mulVec] using
        (PosDef.one (n := Fin ℓ × Fin n) (R := ℝ)).dotProduct_mulVec_pos hx2
    linarith

/-- Positive-definiteness preservation for `spdApprox`: if `E` is Frobenius-orthonormal,
`L` is invertible with `L * Lᵀ = T₀`, `(1 ⊗ₖ T₀) + patternKronSum E T_blk` is positive definite,
and `U` has orthonormal columns, then `spdApprox E L T_blk U` is positive definite. -/
theorem posDef_spdApprox {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {L T₀ : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (hT₀ : L * Lᵀ = T₀)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (hT : (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ T₀) + patternKronSum E T_blk).PosDef)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (spdApprox E L T_blk U).PosDef := by
  have h1A : (1 + patternKronSum E (spdPrecondBlocks L T_blk)).PosDef :=
    (posDef_one_add_patternKronSum_spdPrecondBlocks_iff E hL hT₀ T_blk).mpr hT
  have hmid : (1 + symmTwoSidedApprox E (patternKronSum E (spdPrecondBlocks L T_blk)) U).PosDef :=
    posDef_one_add_symmTwoSidedApprox hE ⟨_, rfl⟩ hU h1A
  have hstar : star ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) =
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Lᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_kronecker,
      transpose_one]
  rw [spdApprox_def, ← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_one_kronecker (ℓ := ℓ) hL)).mpr hmid

/-- Cholesky-bundled positive-definiteness preservation: when `T₀` and
`(1 ⊗ₖ T₀) + patternKronSum E T_blk` are positive definite, `E` is Frobenius-orthonormal, and `U`
has orthonormal columns, `spdApprox` built from the Cholesky factor `TauCeti.cholesky` of `T₀`
is positive definite. -/
theorem posDef_spdApprox_cholesky {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {T₀ : Matrix (Fin n) (Fin n) ℝ} (hT₀ : T₀.PosDef)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (hT : (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ T₀) + patternKronSum E T_blk).PosDef)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (spdApprox E
      (TauCeti.cholesky ⟨⟨T₀, Matrix.isHermitian_iff_isSelfAdjoint.mp hT₀.isHermitian⟩, hT₀⟩).1
      T_blk U).PosDef := by
  let A₀ : TauCeti.PosDefMatrix n :=
    ⟨⟨T₀, Matrix.isHermitian_iff_isSelfAdjoint.mp hT₀.isHermitian⟩, hT₀⟩
  have hL : IsUnit (TauCeti.cholesky A₀).1 :=
    Matrix.vecMul_injective_iff_isUnit.mp (TauCeti.cholesky A₀).vecMul_injective
  have hmul : (TauCeti.cholesky A₀).1 * ((TauCeti.cholesky A₀).1)ᵀ = T₀ :=
    TauCeti.cholesky_mul_transpose A₀
  exact posDef_spdApprox hE hL hmul T_blk hT hU

/-- Weighted-projector rearrangement of `spdApprox`: setting `Q_proj = L * (U * Uᵀ) * L⁻¹`,
its transpose is `(L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ` and
`spdApprox E L T_blk U = (1 ⊗ₖ T₀) + (1 ⊗ₖ Q_proj) * patternKronSum E T_blk * (1 ⊗ₖ Q_projᵀ)`. -/
theorem spdApprox_eq_weightedProj {p ℓ n r : ℕ}
    {E : Fin p → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsFrobOrthonormal E)
    {L T₀ : Matrix (Fin n) (Fin n) ℝ} (hT₀ : L * Lᵀ = T₀)
    (T_blk : Fin p → Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    (L * (U * Uᵀ) * L⁻¹)ᵀ = (L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ ∧
      spdApprox E L T_blk U =
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ T₀) +
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (L * (U * Uᵀ) * L⁻¹)) *
            patternKronSum E T_blk *
            ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (L * (U * Uᵀ) * L⁻¹)ᵀ) := by
  have hQt : (L * (U * Uᵀ) * L⁻¹)ᵀ = (L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ := by
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  refine ⟨hQt, ?_⟩
  rw [hQt, spdApprox_def, symmTwoSidedApprox_eq_proj hE ⟨_, rfl⟩ U, mul_add, add_mul,
    Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul, hT₀]
  congr 1
  calc ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) *
          (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) *
            patternKronSum E (spdPrecondBlocks L T_blk) *
            ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ))) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Lᵀ)
      = (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ L) * ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ))) *
          patternKronSum E (spdPrecondBlocks L T_blk) *
          (((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (U * Uᵀ)) *
            ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ Lᵀ)) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (L * (U * Uᵀ))) *
          patternKronSum E (spdPrecondBlocks L T_blk) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ ((U * Uᵀ) * Lᵀ)) := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
    _ = patternKronSum E (fun k ↦ (L * (U * Uᵀ)) * (spdPrecondBlocks L T_blk k) *
          ((U * Uᵀ) * Lᵀ)) :=
        one_kronecker_mul_patternKronSum_mul_one_kronecker _ E _ _
    _ = patternKronSum E (fun k ↦ (L * (U * Uᵀ) * L⁻¹) * T_blk k * ((L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ)) := by
        congr 1; funext k; rw [spdPrecondBlocks_apply]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ (L * (U * Uᵀ) * L⁻¹)) *
          patternKronSum E T_blk *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ ((L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ)) :=
        (one_kronecker_mul_patternKronSum_mul_one_kronecker _ E T_blk _).symm

/-- The oblique projector `Q_proj = L * (U * Uᵀ) * L⁻¹` is idempotent whenever `L` is invertible
and `U` has orthonormal columns. -/
theorem mul_self_weightedProj {n r : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    (L * (U * Uᵀ) * L⁻¹) * (L * (U * Uᵀ) * L⁻¹) = L * (U * Uᵀ) * L⁻¹ := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  obtain ⟨-, hPidem, -, -⟩ := proj_and_one_kronecker_proj hU (ℓ := 1)
  calc (L * (U * Uᵀ) * L⁻¹) * (L * (U * Uᵀ) * L⁻¹)
      = L * (U * Uᵀ) * (L⁻¹ * L) * (U * Uᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L * ((U * Uᵀ) * (U * Uᵀ)) * L⁻¹ := by
        rw [Matrix.nonsing_inv_mul L hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = L * (U * Uᵀ) * L⁻¹ := by rw [hPidem]

/-- `Q_proj = L * (U * Uᵀ) * L⁻¹` is self-adjoint with respect to the weighted inner product
`Matrix.qInner T₀⁻¹` when `L` is invertible and `L * Lᵀ = T₀`. -/
theorem qInner_inv_weightedProj {n r : ℕ}
    {L T₀ : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (hT₀ : L * Lᵀ = T₀)
    (U : Matrix (Fin n) (Fin r) ℝ) (x y : Fin n → ℝ) :
    qInner T₀⁻¹ ((L * (U * Uᵀ) * L⁻¹) *ᵥ x) y =
      qInner T₀⁻¹ x ((L * (U * Uᵀ) * L⁻¹) *ᵥ y) := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hinv : T₀⁻¹ = (L⁻¹)ᵀ * L⁻¹ := inv_mul_transpose_eq hL hT₀
  set Q : Matrix (Fin n) (Fin n) ℝ := L * (U * Uᵀ) * L⁻¹
  have hsymm : Qᵀ * T₀⁻¹ = T₀⁻¹ * Q := by
    have hQt : Qᵀ = (L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ := by
      dsimp only [Q]
      rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [hQt, hinv]
    calc (L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ * ((L⁻¹)ᵀ * L⁻¹)
        = (L⁻¹)ᵀ * (U * Uᵀ) * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (L⁻¹)ᵀ * (U * Uᵀ) * L⁻¹ := by rw [transpose_mul_inv_transpose hL, Matrix.mul_one]
      _ = (L⁻¹)ᵀ * (L⁻¹ * L) * (U * Uᵀ) * L⁻¹ := by
          rw [Matrix.nonsing_inv_mul L hdet, Matrix.mul_one]
      _ = (L⁻¹)ᵀ * L⁻¹ * Q := by dsimp only [Q]; simp only [Matrix.mul_assoc]
  calc qInner T₀⁻¹ (Q *ᵥ x) y
      = (Q *ᵥ x) ⬝ᵥ (T₀⁻¹ *ᵥ y) := qInner_def _ _ _
    _ = (x ᵥ* Qᵀ) ⬝ᵥ (T₀⁻¹ *ᵥ y) := by rw [← vecMul_transpose]
    _ = x ⬝ᵥ (Qᵀ *ᵥ (T₀⁻¹ *ᵥ y)) := by rw [← dotProduct_mulVec]
    _ = x ⬝ᵥ ((Qᵀ * T₀⁻¹) *ᵥ y) := by rw [mulVec_mulVec]
    _ = x ⬝ᵥ ((T₀⁻¹ * Q) *ᵥ y) := by rw [hsymm]
    _ = qInner T₀⁻¹ x (Q *ᵥ y) := by rw [← mulVec_mulVec, ← qInner_def]

/-- Range–kernel orthogonality of `Q_proj = L * (U * Uᵀ) * L⁻¹` with respect to `Matrix.qInner T₀⁻¹`
when `L` is invertible, `L * Lᵀ = T₀`, and `U` has orthonormal columns. -/
theorem qInner_inv_weightedProj_compl {n r : ℕ}
    {L T₀ : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (hT₀ : L * Lᵀ = T₀)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) (x y : Fin n → ℝ) :
    qInner T₀⁻¹ ((L * (U * Uᵀ) * L⁻¹) *ᵥ x) ((1 - L * (U * Uᵀ) * L⁻¹) *ᵥ y) = 0 := by
  rw [qInner_inv_weightedProj hL hT₀ U, mulVec_mulVec, mul_sub, Matrix.mul_one,
    mul_self_weightedProj hL hU, sub_self, zero_mulVec, qInner_zero_right]

end PreservingSPD

/-! ### 4. Concrete `Fin 2` positive witnesses and sharpness counterexamples -/

section Witnesses

/-- Counterexample showing that truncating the mode-2 summation in the block-structured Tucker
factorization to the outer block dimension `ℓ = 2` instead of the mode-2 Tucker rank `r₂ = 3`
drops nonzero terms and fails to match `tensorToMat`. -/
theorem block_tucker_sum_limit_erratum_witness :
    ∃ (G : ((d : Fin 3) → Fin (![2, 3, 2] d)) → ℝ)
      (U : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ),
      tensorToMat (toeplitzPattern 2) (tucker3Eval G U V W) ≠
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ U) *
          patternKronSum (toeplitzPattern 2)
            (fun k ↦ ∑ j : Fin 2, V k (Fin.castLE (by decide) j) •
              lateralSlice3 G (Fin.castLE (by decide) j)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Wᵀ) := by
  let G : ((d : Fin 3) → Fin (![2, 3, 2] d)) → ℝ :=
    sliceTensor3 (fun j : Fin 3 ↦ if j.1 = 2 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0)
  refine ⟨G, 1, 1, 1, fun heq ↦ ?_⟩
  have hentry := congr_fun (congr_fun heq (0, 0)) (1, 0)
  have htrunc :
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        patternKronSum (toeplitzPattern 2)
          (fun k ↦ ∑ j : Fin 2, (1 : Matrix (Fin 3) (Fin 3) ℝ) k (Fin.castLE (by decide) j) •
            lateralSlice3 G (Fin.castLE (by decide) j)) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) = 0 := by
    have hzero : (fun k : Fin 3 ↦ ∑ j : Fin 2,
        (1 : Matrix (Fin 3) (Fin 3) ℝ) k (Fin.castLE (by decide) j) •
          lateralSlice3 G (Fin.castLE (by decide) j)) = 0 := by
      funext k; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.1 ≠ 2 := by have := j.2; omega
      simp [G, lateralSlice3_sliceTensor3, hj]
    rw [hzero, patternKronSum_zero, Matrix.mul_zero, Matrix.zero_mul]
  rw [htrunc, Matrix.zero_apply] at hentry
  rw [tensorToMat_tucker3Eval_block, transpose_one, one_kronecker_one, Matrix.one_mul,
    Matrix.mul_one, patternKronSum_apply, Fin.sum_univ_three] at hentry
  simp [G, lateralSlice3_sliceTensor3, toeplitzPattern_apply, Fin.sum_univ_three] at hentry

/-- Counterexample showing that three-mode symmetric Tucker compression with orthonormal-column
factors `U` and `V` preserves symmetry on a strictly positive-definite `Fin 2 × Fin 2`
block-diagonal matrix yet can destroy positive semidefiniteness. -/
theorem symmThreeModeApprox_not_posSemidef_erratum_witness :
    ∃ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (U : Matrix (Fin 2) (Fin 1) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧
        (symmThreeModeApprox (blockDiagPattern 2) A U V).IsSymm ∧
        ¬ (symmThreeModeApprox (blockDiagPattern 2) A U V).PosSemidef := by
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 1
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := patternKronSum (blockDiagPattern 2) B
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else -(4 / 5)
  have hAsymm : A.IsSymm := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [transpose_apply, A, patternKronSum_blockDiagPattern_apply, B]
    split_ifs <;> simp_all [Matrix.one_apply, eq_comm]
  have hApos : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hAsymm) fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (A *ᵥ x) =
        4 * (x (0, 0) * x (0, 0) + x (0, 1) * x (0, 1)) +
          (x (1, 0) * x (1, 0) + x (1, 1) * x (1, 1)) := by
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, A,
        patternKronSum_blockDiagPattern_apply, B]
      norm_num; ring
    rw [hquad]
    have hne : x (0, 0) ≠ 0 ∨ x (0, 1) ≠ 0 ∨ x (1, 0) ≠ 0 ∨ x (1, 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx; ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [hall]
    rcases hne with h | h | h | h <;> nlinarith [mul_self_pos.mpr h, mul_self_nonneg (x (0, 0)),
      mul_self_nonneg (x (0, 1)), mul_self_nonneg (x (1, 0)), mul_self_nonneg (x (1, 1))]
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hV : V.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨A, U, V, hApos, hU, hV,
    isSymm_symmThreeModeApprox (isSymm_blockDiagPattern 2) hAsymm U V, fun hpsd ↦ ?_⟩
  have hdiag : (symmThreeModeApprox (blockDiagPattern 2) A U V) (1, 0) (1, 0) = -(32 / 25) := by
    rw [symmThreeModeApprox_def, tensorToMat_def, patternKronSum_blockDiagPattern_apply]
    simp only [↓reduceIte, lateralSlice3_tucker3Eval, lateralSlice3_tucker3Core,
      lateralSlice3_matToTensor]
    have hB0 : kroneckerRightContract (blockDiagPattern 2 0) A = B 0 :=
      (isFrobOrthonormal_blockDiagPattern 2).kroneckerRightContract_patternKronSum B 0
    have hB1 : kroneckerRightContract (blockDiagPattern 2 1) A = B 1 :=
      (isFrobOrthonormal_blockDiagPattern 2).kroneckerRightContract_patternKronSum B 1
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, transpose_apply, hB0, hB1, U, V, B, of_apply]
    norm_num
  have hnonneg := hpsd.dotProduct_mulVec_nonneg (Pi.single (1, 0) (1 : ℝ))
  have heval : star (Pi.single (1, 0) (1 : ℝ)) ⬝ᵥ
      ((symmThreeModeApprox (blockDiagPattern 2) A U V) *ᵥ Pi.single (1, 0) (1 : ℝ)) =
        (symmThreeModeApprox (blockDiagPattern 2) A U V) (1, 0) (1, 0) := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [heval, hdiag] at hnonneg
  norm_num at hnonneg

private def witnessL : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0

private def witnessLInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0

private lemma witnessL_mul_inv : witnessL * witnessLInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessL, witnessLInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessL_inv_mul : witnessLInv * witnessL = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessL, witnessLInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma isUnit_witnessL : IsUnit witnessL :=
  ⟨⟨witnessL, witnessLInv, witnessL_mul_inv, witnessL_inv_mul⟩, rfl⟩

private lemma witnessL_inv_eq : witnessL⁻¹ = witnessLInv := by
  have hdet : IsUnit witnessL.det := (Matrix.isUnit_iff_isUnit_det witnessL).mp isUnit_witnessL
  calc witnessL⁻¹ = 1 * witnessL⁻¹ := (Matrix.one_mul _).symm
    _ = (witnessLInv * witnessL) * witnessL⁻¹ := by rw [witnessL_inv_mul]
    _ = witnessLInv * (witnessL * witnessL⁻¹) := by rw [Matrix.mul_assoc]
    _ = witnessLInv := by rw [Matrix.mul_nonsing_inv witnessL hdet, Matrix.mul_one]

/-- Counterexample showing that using `(1 ⊗ₖ (Lᵀ * P * (L⁻¹)ᵀ))` instead of
`(1 ⊗ₖ (L * P * L⁻¹)ᵀ) = (1 ⊗ₖ ((L⁻¹)ᵀ * P * Lᵀ))` in the rearranged SPD approximation yields a
non-symmetric matrix that disagrees with `spdApprox`, even when `L` is lower-triangular with
positive diagonal, `T` is positive definite, and `U` has orthonormal columns. -/
theorem spdApprox_unrepaired_right_factor_erratum_witness :
    ∃ (L T₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (T_blk : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ),
      IsUnit L ∧ L * Lᵀ = T₀ ∧ U.IsOrthonormalCols ∧
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) + patternKronSum (blockDiagPattern 2) T_blk).PosDef ∧
      (spdApprox (blockDiagPattern 2) L T_blk U).PosDef ∧
      Lᵀ * (U * Uᵀ) * (L⁻¹)ᵀ ≠ (L * (U * Uᵀ) * L⁻¹)ᵀ ∧
      ¬ (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (L * (U * Uᵀ) * L⁻¹)) *
            patternKronSum (blockDiagPattern 2) T_blk *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Lᵀ * (U * Uᵀ) * (L⁻¹)ᵀ))).IsSymm ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (L * (U * Uᵀ) * L⁻¹)) *
            patternKronSum (blockDiagPattern 2) T_blk *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Lᵀ * (U * Uᵀ) * (L⁻¹)ᵀ)) ≠
        spdApprox (blockDiagPattern 2) L T_blk U := by
  let T₀ : Matrix (Fin 2) (Fin 2) ℝ := witnessL * witnessLᵀ
  let T_blk : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then 1 else 0
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hT₀_pos : T₀.PosDef := by
    have hstar : star witnessL = witnessLᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    simpa only [T₀, ← hstar, Matrix.mul_one] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff isUnit_witnessL (x := 1)).mpr PosDef.one
  have hT_pos : (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
      patternKronSum (blockDiagPattern 2) T_blk).PosDef := by
    have hdiag : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀).PosDef := hT₀_pos.one_kronecker
    have hblk_psd : (patternKronSum (blockDiagPattern 2) T_blk).PosSemidef := by
      have hsymm : (patternKronSum (blockDiagPattern 2) T_blk).IsSymm := by
        ext ⟨i, u⟩ ⟨j, v⟩
        simp only [transpose_apply, patternKronSum_blockDiagPattern_apply, T_blk]
        split_ifs <;> simp_all [Matrix.one_apply, eq_comm]
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
      have hq : star x ⬝ᵥ (patternKronSum (blockDiagPattern 2) T_blk *ᵥ x) =
          x (0, 0) * x (0, 0) + x (0, 1) * x (0, 1) := by
        simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
          patternKronSum_blockDiagPattern_apply, T_blk]
        norm_num
      rw [hq]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact hdiag.add_posSemidef hblk_psd
  have hspd : (spdApprox (blockDiagPattern 2) witnessL T_blk U).PosDef :=
    posDef_spdApprox (isFrobOrthonormal_blockDiagPattern 2) isUnit_witnessL rfl T_blk hT_pos hU
  have hneq_fac : witnessLᵀ * (U * Uᵀ) * (witnessL⁻¹)ᵀ ≠ (witnessL * (U * Uᵀ) * witnessL⁻¹)ᵀ := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    rw [witnessL_inv_eq] at h01
    simp only [transpose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, witnessL, witnessLInv, U, of_apply] at h01
    norm_num at h01
  set unrepaired : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (witnessL * (U * Uᵀ) * witnessL⁻¹)) *
        patternKronSum (blockDiagPattern 2) T_blk *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (witnessLᵀ * (U * Uᵀ) * (witnessL⁻¹)ᵀ))
  have hnot_symm : ¬ unrepaired.IsSymm := by
    intro hsymm
    have h01 := congr_fun (congr_fun hsymm.eq (0, 0)) (0, 1)
    dsimp only [unrepaired] at h01
    rw [one_kronecker_mul_patternKronSum_mul_one_kronecker, witnessL_inv_eq] at h01
    simp only [transpose_apply, Matrix.add_apply, kronecker_apply,
      patternKronSum_blockDiagPattern_apply, T₀, T_blk,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, witnessL, witnessLInv, U,
      of_apply] at h01
    norm_num at h01
  have hneq : unrepaired ≠ spdApprox (blockDiagPattern 2) witnessL T_blk U := fun h ↦
    hnot_symm (h ▸ isHermitian_iff_isSymm.mp hspd.1)
  exact ⟨witnessL, T₀, T_blk, U, isUnit_witnessL, rfl, hU, hT_pos, hspd, hneq_fac, hnot_symm, hneq⟩

/-- Concrete `Fin 2` positive witness for SPD preservation with nontrivial non-diagonal `T₀`,
nontrivial off-diagonal `T_blk ≠ 0` under `symmToeplitzPattern 2`, and non-coordinate rank-1
orthonormal factor `U`, verifying `T.PosDef`, `posDef_diagBlock_of_posDef`,
`(spdApprox ...).PosDef`, and nontrivial `T₀⁻¹`-orthogonal projector properties. -/
theorem spdApprox_posDef_fin_two_witness :
    ∃ (L T₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (T_blk : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ),
      IsUnit L ∧ L * Lᵀ = T₀ ∧ T₀ 0 1 ≠ 0 ∧ U.IsOrthonormalCols ∧
      patternKronSum (symmToeplitzPattern 2) T_blk (0, 0) (1, 0) ≠ 0 ∧
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
        patternKronSum (symmToeplitzPattern 2) T_blk).PosDef ∧
      (Matrix.of fun u v ↦
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
          patternKronSum (symmToeplitzPattern 2) T_blk) (0, u) (0, v)).PosDef ∧
      (spdApprox (symmToeplitzPattern 2) L T_blk U).PosDef ∧
      (L * (U * Uᵀ) * L⁻¹) * (L * (U * Uᵀ) * L⁻¹) = L * (U * Uᵀ) * L⁻¹ ∧
      (∀ x y, qInner T₀⁻¹ ((L * (U * Uᵀ) * L⁻¹) *ᵥ x) y =
        qInner T₀⁻¹ x ((L * (U * Uᵀ) * L⁻¹) *ᵥ y)) := by
  let T₀ : Matrix (Fin 2) (Fin 2) ℝ := witnessL * witnessLᵀ
  let T_blk : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then 0 else (1 / 2 : ℝ) • T₀
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
  have hT₀01 : T₀ 0 1 ≠ 0 := by
    simp [T₀, witnessL, Matrix.mul_apply, Fin.sum_univ_two]
  have hT₀00 : T₀ 0 0 = 1 := by
    simp [T₀, witnessL, Matrix.mul_apply]
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hoff : patternKronSum (symmToeplitzPattern 2) T_blk (0, 0) (1, 0) ≠ 0 := by
    simp only [patternKronSum_apply, Fin.sum_univ_two, symmToeplitzPattern_apply, T_blk]
    norm_num [hT₀00]
  have h1A_pos : (1 + patternKronSum (symmToeplitzPattern 2)
      (spdPrecondBlocks witnessL T_blk)).PosDef := by
    have hpre : spdPrecondBlocks witnessL T_blk =
        fun k : Fin 2 ↦ if k = 0 then 0 else (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      funext k
      rw [spdPrecondBlocks_apply]
      by_cases hk : k = 0
      · simp [T_blk, hk]
      · have hdet : IsUnit witnessL.det :=
          (Matrix.isUnit_iff_isUnit_det witnessL).mp isUnit_witnessL
        simp only [T_blk, hk, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, T₀]
        congr 1
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul witnessL hdet, Matrix.one_mul,
          transpose_mul_inv_transpose isUnit_witnessL]
    have hsymm : (1 + patternKronSum (symmToeplitzPattern 2)
        (spdPrecondBlocks witnessL T_blk)).IsSymm := by
      rw [hpre, IsSymm, transpose_add, transpose_one, patternKronSum_transpose]
      congr 1; congr 1
      · exact funext fun k ↦ (isSymm_symmToeplitzPattern 2 k).eq
      · funext k; split_ifs <;> simp
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
    rw [hpre]
    set s : ℝ := (Real.sqrt 2)⁻¹
    have hs_sq : s ^ 2 = 1 / 2 := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hquad : star x ⬝ᵥ ((1 + patternKronSum (symmToeplitzPattern 2)
        (fun k : Fin 2 ↦ if k = 0 then 0 else (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ x) =
        (x (0, 0) ^ 2 + s * x (0, 0) * x (1, 0) + x (1, 0) ^ 2) +
          (x (0, 1) ^ 2 + s * x (0, 1) * x (1, 1) + x (1, 1) ^ 2) := by
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.one_apply, patternKronSum_apply, symmToeplitzPattern_apply]
      norm_num [s]; ring
    rw [hquad]
    have hne : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 ∨ x (0, 1) ≠ 0 ∨ x (1, 1) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hx; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [hall]
    have hform : ∀ a b : ℝ, a ^ 2 + s * a * b + b ^ 2 =
        (a + s / 2 * b) ^ 2 + (7 / 8 : ℝ) * b ^ 2 := fun a b ↦ by
      have : (a + s / 2 * b) ^ 2 + (7 / 8 : ℝ) * b ^ 2 =
          a ^ 2 + s * a * b + (s ^ 2 / 4 + 7 / 8) * b ^ 2 := by ring
      rw [this, hs_sq]; ring
    rw [hform, hform]
    rcases hne with h | h | h | h
    · by_cases hb : x (1, 0) = 0
      · rw [hb]; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x (0, 1) + s / 2 * x (1, 1)),
          sq_nonneg (x (1, 1))]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (x (0, 0) + s / 2 * x (1, 0)),
          sq_nonneg (x (0, 1) + s / 2 * x (1, 1)), sq_nonneg (x (1, 1))]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x (0, 0) + s / 2 * x (1, 0)),
        sq_nonneg (x (0, 1) + s / 2 * x (1, 1)), sq_nonneg (x (1, 1))]
    · by_cases hb : x (1, 1) = 0
      · rw [hb]; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x (0, 0) + s / 2 * x (1, 0)),
          sq_nonneg (x (1, 0))]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (x (0, 0) + s / 2 * x (1, 0)),
          sq_nonneg (x (1, 0)), sq_nonneg (x (0, 1) + s / 2 * x (1, 1))]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x (0, 0) + s / 2 * x (1, 0)),
        sq_nonneg (x (1, 0)), sq_nonneg (x (0, 1) + s / 2 * x (1, 1))]
  have hT_pos : (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
      patternKronSum (symmToeplitzPattern 2) T_blk).PosDef :=
    (posDef_one_add_patternKronSum_spdPrecondBlocks_iff (symmToeplitzPattern 2)
      isUnit_witnessL rfl T_blk).mp h1A_pos
  have hdiag0 : (Matrix.of fun u v ↦
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ T₀) +
        patternKronSum (symmToeplitzPattern 2) T_blk) (0, u) (0, v)).PosDef :=
    posDef_diagBlock_of_posDef hT_pos 0
  have hspd : (spdApprox (symmToeplitzPattern 2) witnessL T_blk U).PosDef :=
    posDef_spdApprox (isFrobOrthonormal_symmToeplitzPattern 2) isUnit_witnessL rfl T_blk hT_pos hU
  exact ⟨witnessL, T₀, T_blk, U, isUnit_witnessL, rfl, hT₀01, hU, hoff, hT_pos, hdiag0, hspd,
    mul_self_weightedProj isUnit_witnessL hU, qInner_inv_weightedProj isUnit_witnessL rfl U⟩

/-- Concrete `Fin 2` non-vacuity witness exercising `symmTwoSidedApprox` (nonzero,
strictly compressed `≠ A`, positive semidefinite). -/
theorem symmTwoSidedApprox_fin_two_witness :
    ∃ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosSemidef ∧ U.IsOrthonormalCols ∧
      (symmTwoSidedApprox (blockDiagPattern 2) A U).PosSemidef ∧
      symmTwoSidedApprox (blockDiagPattern 2) A U ≠ 0 ∧
      symmTwoSidedApprox (blockDiagPattern 2) A U ≠ A := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    patternKronSum (blockDiagPattern 2) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hA_pat : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      A = patternKronSum (blockDiagPattern 2) B := ⟨_, rfl⟩
  have hAeq : A = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    rw [show A (i, u) (j, v) = if i = j then (1 : Matrix (Fin 2) (Fin 2) ℝ) u v else 0 from
      patternKronSum_blockDiagPattern_apply _ (i, u) (j, v)]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hApsd : A.PosSemidef := hAeq ▸ PosSemidef.one
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hpsd : (symmTwoSidedApprox (blockDiagPattern 2) A U).PosSemidef :=
    posSemidef_symmTwoSidedApprox (isFrobOrthonormal_blockDiagPattern 2) hA_pat hApsd U
  have hproj : symmTwoSidedApprox (blockDiagPattern 2) A U =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (U * Uᵀ) := by
    rw [symmTwoSidedApprox_eq_proj (isFrobOrthonormal_blockDiagPattern 2) hA_pat U, hAeq,
      Matrix.mul_one]
    exact (proj_and_one_kronecker_proj hU (ℓ := 2)).2.2.2
  refine ⟨A, U, hApsd, hU, hpsd, fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have h00 := congr_fun (congr_fun h0 (0, 0)) (0, 0)
    rw [hproj] at h00
    simp [U, Matrix.mul_apply] at h00
  · have h11 := congr_fun (congr_fun heq (0, 1)) (0, 1)
    rw [hproj, hAeq] at h11
    simp [U, Matrix.mul_apply] at h11

end Witnesses

end Papers.arxiv_2105_01170

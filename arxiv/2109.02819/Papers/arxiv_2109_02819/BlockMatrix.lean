module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Yuejian Peng, "An Oppenheim type inequality for positive definite block matrices",
arXiv:2109.02819, https://arxiv.org/abs/2109.02819 (Linear and Multilinear Algebra 70 (19)
(2022) 4455-4466, DOI 10.1080/03081087.2021.1882370). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Block Matrices, Leading Submatrices, Multi-Matrix and Block Hadamard Products

Canonical block-matrix, leading principal submatrix, flattening, Schur complement, multi-matrix
Hadamard product, and block Hadamard product infrastructure for `arxiv-2109.02819`
("An Oppenheim type inequality for positive definite block matrices" by Yongtao Li and Yuejian
Peng).

## Main declarations

- **Scalar leading principal submatrices**: `Papers.arxiv_2109_02819.leadingSubmatrix`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_def`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_apply`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_full`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_hadamard`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_isHermitian`,
  `Papers.arxiv_2109_02819.posSemidef_leadingSubmatrix`,
  `Papers.arxiv_2109_02819.posDef_leadingSubmatrix`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_det_pos`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_zero_det`,
  `Papers.arxiv_2109_02819.finSuccEquiv`, `Papers.arxiv_2109_02819.leadingOffDiag`,
  `Papers.arxiv_2109_02819.leadingOffDiag_def`,
  `Papers.arxiv_2109_02819.leadingOffDiag_apply`,
  `Papers.arxiv_2109_02819.leadingOffDiag_hadamard`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_succ_submatrix_finSuccEquiv`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_succ_submatrix_finSuccEquiv_of_isHermitian`,
  `Papers.arxiv_2109_02819.leadingSubmatrix_det_succ`.
- **Block matrices on `Fin n × Fin k`**: `Papers.arxiv_2109_02819.block`,
  `Papers.arxiv_2109_02819.block_def`, `Papers.arxiv_2109_02819.block_apply`,
  `Papers.arxiv_2109_02819.ext_block`, `Papers.arxiv_2109_02819.block_hadamard`,
  `Papers.arxiv_2109_02819.block_add`, `Papers.arxiv_2109_02819.block_sub`,
  `Papers.arxiv_2109_02819.block_smul`, `Papers.arxiv_2109_02819.block_conjTranspose`,
  `Papers.arxiv_2109_02819.block_mul`, `Papers.arxiv_2109_02819.posDef_block_diag`,
  `Papers.arxiv_2109_02819.posSemidef_block_diag`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_def`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_apply`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_full`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_zero_det`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_one_det`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_hadamard`,
  `Papers.arxiv_2109_02819.block_leadingBlockSubmatrix`,
  `Papers.arxiv_2109_02819.posSemidef_leadingBlockSubmatrix`,
  `Papers.arxiv_2109_02819.posDef_leadingBlockSubmatrix`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_det_pos`.
- **Block-to-scalar flattening**: `Papers.arxiv_2109_02819.flattenBlock`,
  `Papers.arxiv_2109_02819.flattenBlock_def`,
  `Papers.arxiv_2109_02819.flattenBlock_apply`,
  `Papers.arxiv_2109_02819.flattenBlock_hadamard`,
  `Papers.arxiv_2109_02819.flattenBlock_mul`,
  `Papers.arxiv_2109_02819.posDef_flattenBlock`,
  `Papers.arxiv_2109_02819.posSemidef_flattenBlock`,
  `Papers.arxiv_2109_02819.det_flattenBlock`,
  `Papers.arxiv_2109_02819.det_leadingSubmatrix_flattenBlock_mul`,
  `Papers.arxiv_2109_02819.prod_diag_flattenBlock_block`.
- **Block splitting, leading block Schur complement, and Fischer ratio bound**:
  `Papers.arxiv_2109_02819.blockSuccEquiv`, `Papers.arxiv_2109_02819.leadingBlockOffDiag`,
  `Papers.arxiv_2109_02819.leadingBlockOffDiag_def`,
  `Papers.arxiv_2109_02819.leadingBlockOffDiag_apply`,
  `Papers.arxiv_2109_02819.leadingBlockOffDiag_hadamard`,
  `Papers.arxiv_2109_02819.leadingBlockSchur`,
  `Papers.arxiv_2109_02819.leadingBlockSchur_def`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_succ_submatrix_blockSuccEquiv`,
  `Papers.arxiv_2109_02819.det_leadingBlockSubmatrix_succ`,
  `Papers.arxiv_2109_02819.posDef_leadingBlockSchur`,
  `Papers.arxiv_2109_02819.leadingBlockSchur_le_block`,
  `Papers.arxiv_2109_02819.det_leadingBlockSchur_eq_div`,
  `Papers.arxiv_2109_02819.one_le_fischer_block_ratio`.
- **Multi-matrix Hadamard product**: `Papers.arxiv_2109_02819.hadamardProd`,
  `Papers.arxiv_2109_02819.hadamardProd_def`,
  `Papers.arxiv_2109_02819.hadamardProd_apply`,
  `Papers.arxiv_2109_02819.hadamardProd_empty`,
  `Papers.arxiv_2109_02819.hadamardProd_singleton`,
  `Papers.arxiv_2109_02819.hadamardProd_insert`,
  `Papers.arxiv_2109_02819.hadamardProd_fin_two`,
  `Papers.arxiv_2109_02819.hadamardProd_fin_succ`,
  `Papers.arxiv_2109_02819.hadamardProd_fin_castSucc`,
  `Papers.arxiv_2109_02819.submatrix_hadamardProd`,
  `Papers.arxiv_2109_02819.block_hadamardProd`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_hadamardProd`,
  `Papers.arxiv_2109_02819.posSemidef_hadamardProd`,
  `Papers.arxiv_2109_02819.posDef_hadamardProd`,
  `Papers.arxiv_2109_02819.det_listProd_ofFn`.
- **Block Hadamard product and Günther–Klotz positivity**:
  `Papers.arxiv_2109_02819.blockHadamard`, `Papers.arxiv_2109_02819.blockHadamard_def`,
  `Papers.arxiv_2109_02819.block_blockHadamard`,
  `Papers.arxiv_2109_02819.leadingBlockSubmatrix_blockHadamard`,
  `Papers.arxiv_2109_02819.blockHadamard_comm_of_commute`,
  `Papers.arxiv_2109_02819.blockHadamard_add_left`,
  `Papers.arxiv_2109_02819.blockHadamard_add_right`,
  `Papers.arxiv_2109_02819.blockHadamard_sub_left`,
  `Papers.arxiv_2109_02819.blockHadamard_sub_right`,
  `Papers.arxiv_2109_02819.blockHadamard_smul_left`,
  `Papers.arxiv_2109_02819.blockHadamard_smul_right`,
  `Papers.arxiv_2109_02819.commute_block_pow`,
  `Papers.arxiv_2109_02819.commute_block_aeval`,
  `Papers.arxiv_2109_02819.commute_block_inv`,
  `Papers.arxiv_2109_02819.commute_block_cfc_sqrt`,
  `Papers.arxiv_2109_02819.commute_block_leadingBlockSubmatrix_inv`,
  `Papers.arxiv_2109_02819.commute_leadingBlockSchur`,
  `Papers.arxiv_2109_02819.posSemidef_blockHadamard_of_commute`,
  `Papers.arxiv_2109_02819.posDef_blockHadamard_of_commute`.

## Source correspondence

Corresponds to the notation and preliminary block-matrix, Schur-complement, Hadamard-product,
and block-Hadamard-product infrastructure in `main.tex`
(Introduction, Section 2, Theorem 1.1 / Lin 2014, Lemma 2.5).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2109_02819

noncomputable section

/-! ### 1. Scalar Leading Principal Submatrices -/

section ScalarLeading

variable {R : Type*} {n : ℕ}

/-- The `p × p` leading principal submatrix $A_p = [a_{ij}]_{i,j=1}^p$ of `A`. -/
def leadingSubmatrix (A : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p ≤ n) :
    Matrix (Fin p) (Fin p) R :=
  A.submatrix (Fin.castLE hp) (Fin.castLE hp)

/-- Definitional expansion of `leadingSubmatrix`. -/
theorem leadingSubmatrix_def (A : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p ≤ n) :
    leadingSubmatrix A p hp = A.submatrix (Fin.castLE hp) (Fin.castLE hp) := by rfl

@[simp, grind =]
theorem leadingSubmatrix_apply (A : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p ≤ n) (i j : Fin p) :
    leadingSubmatrix A p hp i j = A (Fin.castLE hp i) (Fin.castLE hp j) := by rfl

@[simp] theorem leadingSubmatrix_full (A : Matrix (Fin n) (Fin n) R) (h : n ≤ n) :
    leadingSubmatrix A n h = A := by ext i j; rfl

/-- `leadingSubmatrix` distributes over the Hadamard product. -/
theorem leadingSubmatrix_hadamard [Mul R] (A B : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p ≤ n) :
    leadingSubmatrix (A ⊙ B) p hp = leadingSubmatrix A p hp ⊙ leadingSubmatrix B p hp := by
  ext i j; rfl
/-- The `0 × 0` leading principal submatrix has determinant `1`. -/
theorem leadingSubmatrix_zero_det [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (h0 : 0 ≤ n) : (leadingSubmatrix A 0 h0).det = 1 := det_fin_zero

/-- A leading principal submatrix of a Hermitian matrix is Hermitian. -/
theorem leadingSubmatrix_isHermitian [Star R] {A : Matrix (Fin n) (Fin n) R} (hA : A.IsHermitian)
    (p : ℕ) (hp : p ≤ n) : (leadingSubmatrix A p hp).IsHermitian := hA.submatrix (Fin.castLE hp)

/-- A leading principal submatrix of a positive-semidefinite matrix is positive semidefinite. -/
theorem posSemidef_leadingSubmatrix [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.PosSemidef) (p : ℕ) (hp : p ≤ n) :
    (leadingSubmatrix A p hp).PosSemidef := hA.submatrix (Fin.castLE hp)

/-- A leading principal submatrix of a positive-definite matrix is positive definite. -/
theorem posDef_leadingSubmatrix [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.PosDef) (p : ℕ) (hp : p ≤ n) :
    (leadingSubmatrix A p hp).PosDef := hA.submatrix (Fin.castLE_injective hp)

/-- Every leading principal minor of a positive-definite matrix is strictly positive. -/
theorem leadingSubmatrix_det_pos {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (p : ℕ) (hp : p ≤ n) : 0 < (leadingSubmatrix A p hp).det :=
  (posDef_leadingSubmatrix hA p hp).det_pos

/-- Splitting equivalence `Fin p ⊕ Fin 1 ≃ Fin (p + 1)` sending `inl i ↦ i.castSucc` and
`inr _ ↦ Fin.last p`. -/
def finSuccEquiv (p : ℕ) : Fin p ⊕ Fin 1 ≃ Fin (p + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last p)
  invFun i := Fin.lastCases (Sum.inr 0) Sum.inl i
  left_inv x := by
    rcases x with i | j
    · simp
    · fin_cases j; simp
  right_inv i := by induction i using Fin.lastCases with | last => simp | cast i => simp

@[simp] theorem finSuccEquiv_apply_inl (p : ℕ) (i : Fin p) :
    finSuccEquiv p (Sum.inl i) = i.castSucc := by rfl
@[simp] theorem finSuccEquiv_apply_inr (p : ℕ) (j : Fin 1) :
    finSuccEquiv p (Sum.inr j) = Fin.last p := by rfl
@[simp] theorem finSuccEquiv_symm_castSucc (p : ℕ) (i : Fin p) :
    (finSuccEquiv p).symm i.castSucc = Sum.inl i := (finSuccEquiv p).symm_apply_apply (Sum.inl i)
@[simp] theorem finSuccEquiv_symm_last (p : ℕ) :
    (finSuccEquiv p).symm (Fin.last p) = Sum.inr 0 := (finSuccEquiv p).symm_apply_apply (Sum.inr 0)

/-- The `p × 1` off-diagonal column `[a_{0,p}, ..., a_{p-1,p}]ᵀ` of `leadingSubmatrix A (p + 1) hp`.
-/
def leadingOffDiag (A : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p + 1 ≤ n) :
    Matrix (Fin p) (Fin 1) R :=
  Matrix.of fun i _ ↦ A (Fin.castLE (Nat.le_of_succ_le hp) i) ⟨p, hp⟩

/-- Definitional expansion of `leadingOffDiag`. -/
theorem leadingOffDiag_def (A : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p + 1 ≤ n) :
    leadingOffDiag A p hp =
      Matrix.of fun i _ ↦ A (Fin.castLE (Nat.le_of_succ_le hp) i) ⟨p, hp⟩ := by rfl

@[simp, grind =]
theorem leadingOffDiag_apply (A : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p + 1 ≤ n)
    (i : Fin p) (j : Fin 1) :
    leadingOffDiag A p hp i j = A (Fin.castLE (Nat.le_of_succ_le hp) i) ⟨p, hp⟩ := by rfl

/-- `leadingOffDiag` distributes over the Hadamard product. -/
theorem leadingOffDiag_hadamard [Mul R] (A B : Matrix (Fin n) (Fin n) R) (p : ℕ) (hp : p + 1 ≤ n) :
    leadingOffDiag (A ⊙ B) p hp = leadingOffDiag A p hp ⊙ leadingOffDiag B p hp := by
  ext i j; rfl

/-- Block decomposition of `leadingSubmatrix A (p + 1) hp` along `finSuccEquiv p`. -/
theorem leadingSubmatrix_succ_submatrix_finSuccEquiv (A : Matrix (Fin n) (Fin n) R)
    (p : ℕ) (hp : p + 1 ≤ n) :
    (leadingSubmatrix A (p + 1) hp).submatrix (finSuccEquiv p) (finSuccEquiv p) =
      fromBlocks (leadingSubmatrix A p (Nat.le_of_succ_le hp)) (leadingOffDiag A p hp)
        (Matrix.of fun _ j ↦ A ⟨p, hp⟩ (Fin.castLE (Nat.le_of_succ_le hp) j))
        (Matrix.of fun _ _ ↦ A ⟨p, hp⟩ ⟨p, hp⟩) := by
  ext (i | i) (j | j) <;>
    simp [finSuccEquiv_apply_inl, finSuccEquiv_apply_inr, Fin.castLE_castSucc, Fin.last]

/-- Hermitian block decomposition of `leadingSubmatrix A (p + 1) hp` along `finSuccEquiv p`. -/
theorem leadingSubmatrix_succ_submatrix_finSuccEquiv_of_isHermitian [Star R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsHermitian) (p : ℕ) (hp : p + 1 ≤ n) :
    (leadingSubmatrix A (p + 1) hp).submatrix (finSuccEquiv p) (finSuccEquiv p) =
      fromBlocks (leadingSubmatrix A p (Nat.le_of_succ_le hp)) (leadingOffDiag A p hp)
        (leadingOffDiag A p hp)ᴴ (Matrix.of fun _ _ ↦ A ⟨p, hp⟩ ⟨p, hp⟩) := by
  rw [leadingSubmatrix_succ_submatrix_finSuccEquiv]
  congr 1; ext _ j; simp [conjTranspose_apply, hA.apply]

/-- Scalar Schur complement determinant formula for `leadingSubmatrix A (p + 1) hp`:
$\det A_{p+1} = \det A_p \cdot (a_{p,p} - c_p^* A_p^{-1} c_p)$. -/
theorem leadingSubmatrix_det_succ {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (p : ℕ) (hp : p + 1 ≤ n) :
    (leadingSubmatrix A (p + 1) hp).det =
      (leadingSubmatrix A p (Nat.le_of_succ_le hp)).det *
        (A ⟨p, hp⟩ ⟨p, hp⟩ -
          ((leadingOffDiag A p hp)ᴴ * (leadingSubmatrix A p (Nat.le_of_succ_le hp))⁻¹ *
            leadingOffDiag A p hp) 0 0) := by
  have hp0 : p ≤ n := Nat.le_of_succ_le hp
  have hAp : (leadingSubmatrix A p hp0).PosDef := posDef_leadingSubmatrix hA p hp0
  let _ : Invertible (leadingSubmatrix A p hp0) := hAp.isUnit.invertible
  have hdet := det_submatrix_equiv_self (finSuccEquiv p) (leadingSubmatrix A (p + 1) hp)
  rw [leadingSubmatrix_succ_submatrix_finSuccEquiv_of_isHermitian hA.isHermitian p hp,
    det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_fin_one] at hdet
  simpa using hdet.symm

end ScalarLeading

/-! ### 2. Block Matrices on `Fin n × Fin k` -/

section BlockMatrices

variable {R : Type*} {n k : ℕ}

/-- Extract the `(r, s)` block $A_{rs} \in M_{k \times k}(R)$ of a block matrix
`A : Matrix (Fin n × Fin k) (Fin n × Fin k) R`. -/
def block (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r s : Fin n) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun a b ↦ A (r, a) (s, b)

/-- Definitional expansion of `block`. -/
theorem block_def (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r s : Fin n) :
    block A r s = Matrix.of fun a b ↦ A (r, a) (s, b) := by rfl

@[simp, grind =]
theorem block_apply (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r s : Fin n) (a b : Fin k) :
    block A r s a b = A (r, a) (s, b) := by rfl

/-- Two block matrices are equal if all of their corresponding blocks are equal. -/
theorem ext_block {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R}
    (h : ∀ r s, block A r s = block B r s) : A = B := by
  ext ⟨r, a⟩ ⟨s, b⟩; exact congrFun (congrFun (h r s) a) b

/-- `block` distributes over the Hadamard product. -/
theorem block_hadamard [Mul R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r s : Fin n) :
    block (A ⊙ B) r s = block A r s ⊙ block B r s := by ext a b; rfl

/-- `block` distributes over matrix addition. -/
theorem block_add [Add R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r s : Fin n) :
    block (A + B) r s = block A r s + block B r s := by ext a b; rfl

/-- `block` distributes over matrix subtraction. -/
theorem block_sub [Sub R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r s : Fin n) :
    block (A - B) r s = block A r s - block B r s := by ext a b; rfl

/-- `block` commutes with scalar multiplication. -/
theorem block_smul {α : Type*} [SMul α R] (c : α) (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (r s : Fin n) : block (c • A) r s = c • block A r s := by ext a b; rfl

/-- The `(r, s)` block of `Aᴴ` is the conjugate transpose of the `(s, r)` block of `A`. -/
theorem block_conjTranspose [Star R] (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r s : Fin n) :
    block Aᴴ r s = (block A s r)ᴴ := by ext a b; rfl

/-- Block matrix multiplication identity: `(A * B)_{rs} = ∑_t A_{rt} B_{ts}`. -/
theorem block_mul [AddCommMonoid R] [Mul R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (r s : Fin n) : block (A * B) r s = ∑ t : Fin n, block A r t * block B t s := by
  ext a b
  rw [block_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_apply]; rfl

/-- Every diagonal block of a positive-semidefinite block matrix is positive semidefinite. -/
theorem posSemidef_block_diag [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.PosSemidef) (r : Fin n) :
    (block A r r).PosSemidef := by
  have hsub : block A r r = A.submatrix (fun a : Fin k ↦ (r, a)) (fun a : Fin k ↦ (r, a)) := by
    ext a b; rfl
  exact hsub ▸ hA.submatrix (fun a : Fin k ↦ (r, a))

/-- Every diagonal block of a positive-definite block matrix is positive definite. -/
theorem posDef_block_diag [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.PosDef) (r : Fin n) :
    (block A r r).PosDef := by
  have hsub : block A r r = A.submatrix (fun a : Fin k ↦ (r, a)) (fun a : Fin k ↦ (r, a)) := by
    ext a b; rfl
  exact hsub ▸ hA.submatrix fun _ _ h ↦ (Prod.ext_iff.mp h).2

/-- The `μ × μ` leading principal block submatrix $\mathbf{A}_\mu = [A_{ij}]_{i,j=1}^\mu$ of
`A : Matrix (Fin n × Fin k) (Fin n × Fin k) R`. -/
def leadingBlockSubmatrix (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (μ : ℕ) (hμ : μ ≤ n) :
    Matrix (Fin μ × Fin k) (Fin μ × Fin k) R :=
  A.submatrix (fun p ↦ (Fin.castLE hμ p.1, p.2)) (fun p ↦ (Fin.castLE hμ p.1, p.2))

/-- Definitional expansion of `leadingBlockSubmatrix`. -/
theorem leadingBlockSubmatrix_def (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ ≤ n) :
    leadingBlockSubmatrix A μ hμ =
      A.submatrix (fun p ↦ (Fin.castLE hμ p.1, p.2)) (fun p ↦ (Fin.castLE hμ p.1, p.2)) := by rfl

@[simp, grind =]
theorem leadingBlockSubmatrix_apply (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ ≤ n) (p q : Fin μ × Fin k) :
    leadingBlockSubmatrix A μ hμ p q =
      A (Fin.castLE hμ p.1, p.2) (Fin.castLE hμ q.1, q.2) := by rfl

@[simp] theorem leadingBlockSubmatrix_full (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (h : n ≤ n) : leadingBlockSubmatrix A n h = A := by ext p q; rfl

@[simp] theorem leadingBlockSubmatrix_zero_det [CommRing R]
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (h0 : 0 ≤ n) :
    (leadingBlockSubmatrix A 0 h0).det = 1 := det_isEmpty

/-- `leadingBlockSubmatrix` distributes over the Hadamard product. -/
theorem leadingBlockSubmatrix_hadamard [Mul R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ ≤ n) :
    leadingBlockSubmatrix (A ⊙ B) μ hμ =
      leadingBlockSubmatrix A μ hμ ⊙ leadingBlockSubmatrix B μ hμ := by ext p q; rfl

@[simp] theorem block_leadingBlockSubmatrix (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ ≤ n) (r s : Fin μ) :
    block (leadingBlockSubmatrix A μ hμ) r s = block A (Fin.castLE hμ r) (Fin.castLE hμ s) := by
  ext a b; rfl

/-- The `1 × 1` leading principal block submatrix has the same determinant as the `(0, 0)` block
`block A ⟨0, h⟩ ⟨0, h⟩`. -/
theorem leadingBlockSubmatrix_one_det [CommRing R] (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (h : 1 ≤ n) : (leadingBlockSubmatrix A 1 h).det = (block A ⟨0, h⟩ ⟨0, h⟩).det := by
  let e : Fin k ≃ Fin 1 × Fin k :=
    ⟨fun a ↦ (0, a), Prod.snd, fun _ ↦ rfl, fun p ↦ Prod.ext (Fin.eq_zero p.1).symm rfl⟩
  rw [← det_submatrix_equiv_self e (leadingBlockSubmatrix A 1 h)]; congr 1

/-- A leading principal block submatrix of a positive-semidefinite block matrix is positive
semidefinite. -/
theorem posSemidef_leadingBlockSubmatrix [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.PosSemidef) (μ : ℕ) (hμ : μ ≤ n) :
    (leadingBlockSubmatrix A μ hμ).PosSemidef :=
  hA.submatrix (fun p : Fin μ × Fin k ↦ (Fin.castLE hμ p.1, p.2))

/-- A leading principal block submatrix of a positive-definite block matrix is positive definite. -/
theorem posDef_leadingBlockSubmatrix [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.PosDef) (μ : ℕ) (hμ : μ ≤ n) :
    (leadingBlockSubmatrix A μ hμ).PosDef := by
  have hinj : Function.Injective (fun p : Fin μ × Fin k ↦ (Fin.castLE hμ p.1, p.2)) := by
    rintro ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ h
    obtain ⟨hr, ha⟩ := Prod.ext_iff.mp h
    exact Prod.ext (Fin.castLE_injective hμ hr) ha
  exact hA.submatrix hinj

/-- Every leading principal block minor of a positive-definite matrix is strictly positive. -/
theorem leadingBlockSubmatrix_det_pos {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (μ : ℕ) (hμ : μ ≤ n) :
    0 < (leadingBlockSubmatrix A μ hμ).det :=
  (posDef_leadingBlockSubmatrix hA μ hμ).det_pos

end BlockMatrices

/-! ### 3. Block-to-Scalar Flattening -/

section Flattening

variable {R : Type*} {n k : ℕ}

/-- Flatten a block matrix `A : Matrix (Fin n × Fin k) (Fin n × Fin k) R` into a scalar
`(n * k) × (n * k)` matrix via `finProdFinEquiv.symm`. -/
def flattenBlock (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    Matrix (Fin (n * k)) (Fin (n * k)) R :=
  A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional expansion of `flattenBlock`. -/
theorem flattenBlock_def (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    flattenBlock A = A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

@[simp, grind =]
theorem flattenBlock_apply (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (i j : Fin (n * k)) :
    flattenBlock A i j = A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by rfl

/-- `flattenBlock` distributes over the Hadamard product. -/
theorem flattenBlock_hadamard [Mul R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    flattenBlock (A ⊙ B) = flattenBlock A ⊙ flattenBlock B := by ext i j; rfl

/-- `flattenBlock` is multiplicative. -/
theorem flattenBlock_mul [AddCommMonoid R] [Mul R]
    (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    flattenBlock (A * B) = flattenBlock A * flattenBlock B :=
  (submatrix_mul_equiv A B finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm).symm

@[simp] theorem det_flattenBlock [CommRing R] (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    (flattenBlock A).det = A.det := det_submatrix_equiv_self finProdFinEquiv.symm A

/-- Flattening preserves positive semidefiniteness. -/
theorem posSemidef_flattenBlock [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.PosSemidef) :
    (flattenBlock A).PosSemidef := hA.submatrix finProdFinEquiv.symm

/-- Flattening preserves positive definiteness. -/
theorem posDef_flattenBlock [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.PosDef) :
    (flattenBlock A).PosDef := hA.submatrix finProdFinEquiv.symm.injective

private lemma finProdFinEquiv_symm_castLE {μ : ℕ} (hμ : μ ≤ n) (i : Fin (μ * k)) :
    (finProdFinEquiv.symm (Fin.castLE (Nat.mul_le_mul_right k hμ) i) : Fin n × Fin k) =
      (Fin.castLE hμ (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) := by
  obtain ⟨⟨r, a⟩, rfl⟩ := finProdFinEquiv.surjective i
  apply Prod.ext <;> ext <;> simp [finProdFinEquiv]

/-- The `(μ * k) × (μ * k)` leading scalar minor of `flattenBlock A` equals the `μ × μ` leading
block minor of `A`. -/
theorem det_leadingSubmatrix_flattenBlock_mul [CommRing R]
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (μ : ℕ) (hμ : μ ≤ n) :
    (leadingSubmatrix (flattenBlock A) (μ * k) (Nat.mul_le_mul_right k hμ)).det =
      (leadingBlockSubmatrix A μ hμ).det := by
  rw [← det_submatrix_equiv_self (finProdFinEquiv (m := μ) (n := k))
    (leadingSubmatrix (flattenBlock A) (μ * k) (Nat.mul_le_mul_right k hμ))]
  congr 1; ext p q
  simp [leadingSubmatrix_apply, flattenBlock_apply, leadingBlockSubmatrix_apply,
    finProdFinEquiv_symm_castLE hμ]

/-- Product of the `k` scalar diagonal entries of `flattenBlock A` across block row `μ` equals the
product of the diagonal entries of `block A ⟨μ, hμ⟩ ⟨μ, hμ⟩`. -/
theorem prod_diag_flattenBlock_block [CommMonoid R] (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (∏ i : Fin k, flattenBlock A ⟨μ * k + i.1, by nlinarith [i.2]⟩
        ⟨μ * k + i.1, by nlinarith [i.2]⟩) =
      ∏ i : Fin k, block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ i i := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (⟨μ * k + i.1, by nlinarith [i.2]⟩ : Fin (n * k)) =
      finProdFinEquiv (⟨μ, hμ⟩, i) := by
    ext; simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [hi, flattenBlock_apply, finProdFinEquiv.symm_apply_apply, block_apply]

end Flattening

/-! ### 4. Block Splitting, Leading Block Schur Complement, and Fischer Ratio Bound -/

section BlockSchur

variable {R : Type*} {n k : ℕ}

/-- Splitting equivalence `(Fin μ × Fin k) ⊕ Fin k ≃ Fin (μ + 1) × Fin k`. -/
def blockSuccEquiv (μ k : ℕ) : (Fin μ × Fin k) ⊕ Fin k ≃ Fin (μ + 1) × Fin k where
  toFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun a ↦ (Fin.last μ, a))
  invFun p := Fin.lastCases (Sum.inr p.2) (fun r ↦ Sum.inl (r, p.2)) p.1
  left_inv x := by rcases x with ⟨r, a⟩ | a <;> simp
  right_inv p := by
    rcases p with ⟨r, a⟩
    induction r using Fin.lastCases with | last => simp | cast r => simp

@[simp] theorem blockSuccEquiv_apply_inl (μ k : ℕ) (p : Fin μ × Fin k) :
    blockSuccEquiv μ k (Sum.inl p) = (p.1.castSucc, p.2) := by rfl
@[simp] theorem blockSuccEquiv_apply_inr (μ k : ℕ) (a : Fin k) :
    blockSuccEquiv μ k (Sum.inr a) = (Fin.last μ, a) := by rfl
@[simp] theorem blockSuccEquiv_symm_castSucc (μ k : ℕ) (r : Fin μ) (a : Fin k) :
    (blockSuccEquiv μ k).symm (r.castSucc, a) = Sum.inl (r, a) :=
  (blockSuccEquiv μ k).symm_apply_apply (Sum.inl (r, a))
@[simp] theorem blockSuccEquiv_symm_last (μ k : ℕ) (a : Fin k) :
    (blockSuccEquiv μ k).symm (Fin.last μ, a) = Sum.inr a :=
  (blockSuccEquiv μ k).symm_apply_apply (Sum.inr a)

/-- The off-diagonal block column `[A_{0, μ}; ...; A_{μ - 1, μ}]` of size `(Fin μ × Fin k) × Fin k`.
-/
def leadingBlockOffDiag (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    Matrix (Fin μ × Fin k) (Fin k) R :=
  Matrix.of fun p b ↦ A (Fin.castLE (Nat.le_of_succ_le hμ) p.1, p.2) (⟨μ, hμ⟩, b)

/-- Definitional expansion of `leadingBlockOffDiag`. -/
theorem leadingBlockOffDiag_def (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ + 1 ≤ n) :
    leadingBlockOffDiag A μ hμ =
      Matrix.of fun p b ↦ A (Fin.castLE (Nat.le_of_succ_le hμ) p.1, p.2) (⟨μ, hμ⟩, b) := by rfl

@[simp, grind =]
theorem leadingBlockOffDiag_apply (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ + 1 ≤ n) (p : Fin μ × Fin k) (b : Fin k) :
    leadingBlockOffDiag A μ hμ p b =
      A (Fin.castLE (Nat.le_of_succ_le hμ) p.1, p.2) (⟨μ, hμ⟩, b) := by rfl

/-- `leadingBlockOffDiag` distributes over the Hadamard product. -/
theorem leadingBlockOffDiag_hadamard [Mul R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ + 1 ≤ n) :
    leadingBlockOffDiag (A ⊙ B) μ hμ =
      leadingBlockOffDiag A μ hμ ⊙ leadingBlockOffDiag B μ hμ := by ext p b; rfl

/-- The leading block Schur complement $\mathbf{A}_{\mu+1} / \mathbf{A}_\mu \in M_{k \times k}(R)$
for `μ + 1 ≤ n`:
`block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ - Xᴴ * (leadingBlockSubmatrix A μ _)⁻¹ * X`. -/
def leadingBlockSchur [CommRing R] [StarRing R] (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (μ : ℕ) (hμ : μ + 1 ≤ n) : Matrix (Fin k) (Fin k) R :=
  block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ -
    (leadingBlockOffDiag A μ hμ)ᴴ *
      (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ))⁻¹ *
      leadingBlockOffDiag A μ hμ

/-- Definitional expansion of `leadingBlockSchur`. -/
theorem leadingBlockSchur_def [CommRing R] [StarRing R]
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    leadingBlockSchur A μ hμ =
      block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ -
        (leadingBlockOffDiag A μ hμ)ᴴ *
          (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ))⁻¹ *
          leadingBlockOffDiag A μ hμ := by rfl

/-- Block decomposition of `leadingBlockSubmatrix A (μ + 1) hμ` along `blockSuccEquiv μ k` for a
Hermitian matrix `A`. -/
theorem leadingBlockSubmatrix_succ_submatrix_blockSuccEquiv [Star R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.IsHermitian) (μ : ℕ)
    (hμ : μ + 1 ≤ n) :
    (leadingBlockSubmatrix A (μ + 1) hμ).submatrix (blockSuccEquiv μ k) (blockSuccEquiv μ k) =
      fromBlocks (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ))
        (leadingBlockOffDiag A μ hμ) (leadingBlockOffDiag A μ hμ)ᴴ
        (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩) := by
  ext (p | a) (q | b)
  · simp [blockSuccEquiv_apply_inl, Fin.castLE_castSucc]
  · simp [blockSuccEquiv_apply_inl, blockSuccEquiv_apply_inr, Fin.last]
  · simp [blockSuccEquiv_apply_inl, blockSuccEquiv_apply_inr, conjTranspose_apply, Fin.last,
      hA.apply]
  · simp [blockSuccEquiv_apply_inr, Fin.last]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Block Schur complement determinant factorization for positive-definite `A`:
$\det \mathbf{A}_{\mu+1} = \det \mathbf{A}_\mu \cdot \det(\mathbf{A}_{\mu+1} / \mathbf{A}_\mu)$. -/
theorem det_leadingBlockSubmatrix_succ {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (leadingBlockSubmatrix A (μ + 1) hμ).det =
      (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det *
        (leadingBlockSchur A μ hμ).det := by
  have hAμ : (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).PosDef :=
    posDef_leadingBlockSubmatrix hA μ (Nat.le_of_succ_le hμ)
  let _ : Invertible (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)) :=
    hAμ.isUnit.invertible
  have hdet := det_submatrix_equiv_self (blockSuccEquiv μ k)
    (leadingBlockSubmatrix A (μ + 1) hμ)
  rw [leadingBlockSubmatrix_succ_submatrix_blockSuccEquiv hA.isHermitian μ hμ,
    det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hdet
  simpa [leadingBlockSchur_def] using hdet.symm

/-- For positive-definite `A`, the leading block Schur complement `leadingBlockSchur A μ hμ` is
positive definite. -/
theorem posDef_leadingBlockSchur {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) : (leadingBlockSchur A μ hμ).PosDef := by
  have hAμ : (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).PosDef :=
    posDef_leadingBlockSubmatrix hA μ (Nat.le_of_succ_le hμ)
  let _ : Invertible (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)) :=
    hAμ.isUnit.invertible
  have hfb_pd :
      (fromBlocks (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ))
        (leadingBlockOffDiag A μ hμ) (leadingBlockOffDiag A μ hμ)ᴴ
        (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩)).PosDef := by
    rw [← leadingBlockSubmatrix_succ_submatrix_blockSuccEquiv hA.isHermitian μ hμ]
    exact (posDef_leadingBlockSubmatrix hA (μ + 1) hμ).submatrix (blockSuccEquiv μ k).injective
  have hS_psd : (leadingBlockSchur A μ hμ).PosSemidef := by
    rw [leadingBlockSchur_def, ← hAμ.fromBlocks₁₁]; exact hfb_pd.posSemidef
  have hdet_ne : (leadingBlockSchur A μ hμ).det ≠ 0 := by
    intro h0
    have hmul := det_leadingBlockSubmatrix_succ hA μ hμ
    rw [h0, mul_zero] at hmul
    exact (leadingBlockSubmatrix_det_pos hA (μ + 1) hμ).ne' hmul
  exact hS_psd.posDef_iff_det_ne_zero.mpr hdet_ne

/-- Loewner upper bound: `leadingBlockSchur A μ hμ ≤ block A ⟨μ, hμ⟩ ⟨μ, hμ⟩` for positive-definite
`A`. -/
theorem leadingBlockSchur_le_block {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    leadingBlockSchur A μ hμ ≤ block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ := by
  have hAμ : (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).PosDef :=
    posDef_leadingBlockSubmatrix hA μ (Nat.le_of_succ_le hμ)
  rw [Matrix.le_iff, leadingBlockSchur_def, sub_sub_cancel]
  exact hAμ.inv.posSemidef.conjTranspose_mul_mul_same (leadingBlockOffDiag A μ hμ)

/-- Quotient determinant formula for the leading block Schur complement:
$\det(\mathbf{A}_{\mu+1} / \mathbf{A}_\mu) = \det \mathbf{A}_{\mu+1} / \det \mathbf{A}_\mu$. -/
theorem det_leadingBlockSchur_eq_div {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (leadingBlockSchur A μ hμ).det =
      (leadingBlockSubmatrix A (μ + 1) hμ).det /
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det := by
  have hpos : (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det ≠ 0 :=
    (leadingBlockSubmatrix_det_pos hA μ (Nat.le_of_succ_le hμ)).ne'
  rw [det_leadingBlockSubmatrix_succ hA μ hμ, mul_div_cancel_left₀ _ hpos]

/-- **Fischer ratio bound**: for positive-definite `A`,
$1 \le \frac{\det A_{\mu\mu} \det \mathbf{A}_\mu}{\det \mathbf{A}_{\mu+1}}$. -/
theorem one_le_fischer_block_ratio {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    1 ≤ (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩).det *
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det /
        (leadingBlockSubmatrix A (μ + 1) hμ).det := by
  have hdet_succ_pos : 0 < (leadingBlockSubmatrix A (μ + 1) hμ).det :=
    leadingBlockSubmatrix_det_pos hA (μ + 1) hμ
  have hdet_μ_nonneg : 0 ≤ (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det :=
    (leadingBlockSubmatrix_det_pos hA μ (Nat.le_of_succ_le hμ)).le
  have hschur_det : (leadingBlockSchur A μ hμ).det ≤ (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩).det :=
    (posDef_leadingBlockSchur hA μ hμ).posSemidef.det_le_det
      (leadingBlockSchur_le_block hA μ hμ)
  have hle :
      (leadingBlockSubmatrix A (μ + 1) hμ).det ≤
        (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩).det *
          (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det := by
    rw [det_leadingBlockSubmatrix_succ hA μ hμ, mul_comm]
    exact mul_le_mul_of_nonneg_right hschur_det hdet_μ_nonneg
  exact (one_le_div hdet_succ_pos).mpr hle

end BlockSchur

/-! ### 5. Multi-Matrix Hadamard Product -/

section MultiHadamard

variable {R ι κ ι' : Type*}

/-- Multi-matrix Hadamard (entrywise) product $\prod_{i \in s} \circ A^{(i)}$ of an indexed family
of matrices `A : ι' → Matrix ι κ R`. -/
def hadamardProd [CommMonoid R] (s : Finset ι') (A : ι' → Matrix ι κ R) : Matrix ι κ R :=
  Matrix.of fun r c ↦ ∏ i ∈ s, A i r c

/-- Definitional expansion of `hadamardProd`. -/
theorem hadamardProd_def [CommMonoid R] (s : Finset ι') (A : ι' → Matrix ι κ R) :
    hadamardProd s A = Matrix.of fun r c ↦ ∏ i ∈ s, A i r c := by rfl

@[simp, grind =]
theorem hadamardProd_apply [CommMonoid R] (s : Finset ι') (A : ι' → Matrix ι κ R)
    (r : ι) (c : κ) : hadamardProd s A r c = ∏ i ∈ s, A i r c := by rfl

@[simp] theorem hadamardProd_empty [CommMonoid R] (A : ι' → Matrix ι κ R) :
    hadamardProd ∅ A = Matrix.of (1 : ι → κ → R) := by ext r c; simp

@[simp] theorem hadamardProd_singleton [CommMonoid R] (i : ι') (A : ι' → Matrix ι κ R) :
    hadamardProd {i} A = A i := by ext r c; simp

/-- Recursive step inserting `i ∉ s` into `hadamardProd`. -/
theorem hadamardProd_insert [CommMonoid R] [DecidableEq ι'] {i : ι'} {s : Finset ι'} (hi : i ∉ s)
    (A : ι' → Matrix ι κ R) : hadamardProd (insert i s) A = A i ⊙ hadamardProd s A := by
  ext r c; simp [Finset.prod_insert hi]

/-- Two-matrix specialization of `hadamardProd`. -/
theorem hadamardProd_fin_two [CommMonoid R] (A : Fin 2 → Matrix ι κ R) :
    hadamardProd Finset.univ A = A 0 ⊙ A 1 := by ext r c; simp [Fin.prod_univ_two]

/-- Peel off the first matrix in `hadamardProd Finset.univ A` over `Fin (m + 1)`. -/
theorem hadamardProd_fin_succ [CommMonoid R] {m : ℕ} (A : Fin (m + 1) → Matrix ι κ R) :
    hadamardProd Finset.univ A = A 0 ⊙ hadamardProd Finset.univ (fun i : Fin m ↦ A i.succ) := by
  ext r c; simp [Fin.prod_univ_succ]

/-- Peel off the last matrix in `hadamardProd Finset.univ A` over `Fin (m + 1)`. -/
theorem hadamardProd_fin_castSucc [CommMonoid R] {m : ℕ} (A : Fin (m + 1) → Matrix ι κ R) :
    hadamardProd Finset.univ A =
      hadamardProd Finset.univ (fun i : Fin m ↦ A i.castSucc) ⊙ A (Fin.last m) := by
  ext r c; simp [Fin.prod_univ_castSucc]

/-- `submatrix` distributes over `hadamardProd`. -/
theorem submatrix_hadamardProd [CommMonoid R] {ι₂ κ₂ : Type*} (s : Finset ι')
    (A : ι' → Matrix ι κ R) (e₁ : ι₂ → ι) (e₂ : κ₂ → κ) :
    (hadamardProd s A).submatrix e₁ e₂ = hadamardProd s (fun i ↦ (A i).submatrix e₁ e₂) := by
  ext r c; simp

/-- `block` distributes over `hadamardProd`. -/
theorem block_hadamardProd [CommMonoid R] {n k : ℕ} (s : Finset ι')
    (A : ι' → Matrix (Fin n × Fin k) (Fin n × Fin k) R) (r t : Fin n) :
    block (hadamardProd s A) r t = hadamardProd s (fun i ↦ block (A i) r t) := by ext a b; simp

/-- `leadingBlockSubmatrix` distributes over `hadamardProd`. -/
theorem leadingBlockSubmatrix_hadamardProd [CommMonoid R] {n k : ℕ} (s : Finset ι')
    (A : ι' → Matrix (Fin n × Fin k) (Fin n × Fin k) R) (μ : ℕ) (hμ : μ ≤ n) :
    leadingBlockSubmatrix (hadamardProd s A) μ hμ =
      hadamardProd s (fun i ↦ leadingBlockSubmatrix (A i) μ hμ) := by ext p q; simp

private lemma posSemidef_allOnes {𝕜 : Type*} [RCLike 𝕜] :
    (Matrix.of (1 : ι → ι → 𝕜)).PosSemidef := by
  rw [show Matrix.of (1 : ι → ι → 𝕜) =
      (1 : Matrix Unit Unit 𝕜).submatrix (fun _ : ι ↦ ()) (fun _ : ι ↦ ()) by ext; simp]
  exact PosSemidef.one.submatrix _

/-- The multi-matrix Hadamard product of positive-semidefinite matrices is positive semidefinite
(including the empty index set, where the all-ones matrix is positive semidefinite). -/
theorem posSemidef_hadamardProd {𝕜 : Type*} [RCLike 𝕜] (s : Finset ι') {A : ι' → Matrix ι ι 𝕜}
    (hA : ∀ i ∈ s, (A i).PosSemidef) : (hadamardProd s A).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [hadamardProd_empty]; exact posSemidef_allOnes
  | insert i s hi ih =>
    rw [hadamardProd_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).hadamard
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- The multi-matrix Hadamard product of a nonempty finite family of positive-definite matrices is
positive definite. -/
theorem posDef_hadamardProd {𝕜 : Type*} [RCLike 𝕜] {s : Finset ι'} (hs : s.Nonempty)
    {A : ι' → Matrix ι ι 𝕜} (hA : ∀ i ∈ s, (A i).PosDef) : (hadamardProd s A).PosDef := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [hadamardProd_singleton] using hA i (Finset.mem_singleton_self i)
  | cons i s hi _ ih =>
    rw [Finset.cons_eq_insert, hadamardProd_insert hi]
    exact (hA i (Finset.mem_cons_self i s)).hadamard
      (ih fun j hj ↦ hA j (Finset.mem_cons_of_mem hj))

/-- Determinant of the non-commutative product `(List.ofFn A).prod` of square matrices equals the
product of their determinants. -/
theorem det_listProd_ofFn [CommRing R] [Fintype ι] [DecidableEq ι] {m : ℕ}
    (A : Fin m → Matrix ι ι R) : (List.ofFn A).prod.det = ∏ i : Fin m, (A i).det := by
  rw [← coe_detMonoidHom, map_list_prod, List.map_ofFn, coe_detMonoidHom, Fin.prod_ofFn]; rfl

end MultiHadamard

/-! ### 6. Block Hadamard Product and Günther–Klotz Positivity -/

section BlockHadamard

variable {R : Type*} {n k : ℕ}

/-- The **block Hadamard product** $\mathbf{A} \,\Box\, \mathbf{B} = [A_{ij} B_{ij}]_{i,j=1}^n$
of two block matrices `A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) R` (Horn–Mathias–Nakamura
1991). -/
def blockHadamard [Semiring R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    Matrix (Fin n × Fin k) (Fin n × Fin k) R :=
  Matrix.of fun p q ↦ (block A p.1 q.1 * block B p.1 q.1) p.2 q.2

/-- Definitional expansion of `blockHadamard`. -/
theorem blockHadamard_def [Semiring R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    blockHadamard A B =
      Matrix.of fun p q ↦ (block A p.1 q.1 * block B p.1 q.1) p.2 q.2 := by rfl

@[simp, grind =]
theorem block_blockHadamard [Semiring R] (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R)
    (r s : Fin n) : block (blockHadamard A B) r s = block A r s * block B r s := by ext a b; rfl

/-- `leadingBlockSubmatrix` distributes over `blockHadamard`. -/
theorem leadingBlockSubmatrix_blockHadamard [Semiring R]
    (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) (μ : ℕ) (hμ : μ ≤ n) :
    leadingBlockSubmatrix (blockHadamard A B) μ hμ =
      blockHadamard (leadingBlockSubmatrix A μ hμ) (leadingBlockSubmatrix B μ hμ) :=
  ext_block fun r s ↦ by simp [block_blockHadamard]

/-- Commutativity of `blockHadamard` when corresponding blocks commute. -/
theorem blockHadamard_comm_of_commute [Semiring R] {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R}
    (hcomm : ∀ r s, Commute (block A r s) (block B r s)) :
    blockHadamard A B = blockHadamard B A :=
  ext_block fun r s ↦ by rw [block_blockHadamard, block_blockHadamard, (hcomm r s).eq]

/-- Left additivity of `blockHadamard`. -/
theorem blockHadamard_add_left [Semiring R] (A B C : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    blockHadamard (A + B) C = blockHadamard A C + blockHadamard B C :=
  ext_block fun r s ↦ by simp [block_add, Matrix.add_mul]

/-- Right additivity of `blockHadamard`. -/
theorem blockHadamard_add_right [Semiring R] (A B C : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    blockHadamard A (B + C) = blockHadamard A B + blockHadamard A C :=
  ext_block fun r s ↦ by simp [block_add, Matrix.mul_add]

/-- Left compatibility of `blockHadamard` with subtraction. -/
theorem blockHadamard_sub_left [Ring R] (A B C : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    blockHadamard (A - B) C = blockHadamard A C - blockHadamard B C :=
  ext_block fun r s ↦ by simp [block_sub, Matrix.sub_mul]

/-- Right compatibility of `blockHadamard` with subtraction. -/
theorem blockHadamard_sub_right [Ring R] (A B C : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    blockHadamard A (B - C) = blockHadamard A B - blockHadamard A C :=
  ext_block fun r s ↦ by simp [block_sub, Matrix.mul_sub]

/-- Left compatibility of `blockHadamard` with scalar multiplication. -/
theorem blockHadamard_smul_left {α : Type*} [Monoid α] [Semiring R] [DistribMulAction α R]
    [IsScalarTower α R R] (c : α) (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    blockHadamard (c • A) B = c • blockHadamard A B :=
  ext_block fun r s ↦ by simp [block_smul, Matrix.smul_mul]

/-- Right compatibility of `blockHadamard` with scalar multiplication. -/
theorem blockHadamard_smul_right {α : Type*} [Monoid α] [Semiring R] [DistribMulAction α R]
    [SMulCommClass α R R] (c : α) (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) R) :
    blockHadamard A (c • B) = c • blockHadamard A B :=
  ext_block fun r s ↦ by simp [block_smul, Matrix.mul_smul]

/-! #### Commuting-block closure lemmas -/

private lemma block_one_eq_ite [Semiring R] (i j : Fin n) :
    block (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) R) i j = if i = j then 1 else 0 := by
  ext a b; by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply]
  · simp [hij]

/-- If every block of `A` commutes with a fixed matrix `M`, then every block of `A ^ d` commutes
with `M`. -/
theorem commute_block_pow [Semiring R] {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R}
    {M : Matrix (Fin k) (Fin k) R} (hcomm : ∀ i j, Commute (block A i j) M)
    (d : ℕ) (i j : Fin n) : Commute (block (A ^ d) i j) M := by
  induction d generalizing i j with
  | zero =>
    rw [pow_zero, block_one_eq_ite]; split_ifs
    · exact Commute.one_left M
    · exact Commute.zero_left M
  | succ d ih =>
    rw [pow_succ, block_mul]
    exact Commute.sum_left Finset.univ _ _ fun t _ ↦ (ih i t).mul_left (hcomm t j)

/-- If every block of `A` commutes with `M`, then every block of `Polynomial.aeval A p` commutes
with `M`. -/
theorem commute_block_aeval [CommRing R] {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R}
    {M : Matrix (Fin k) (Fin k) R} (hcomm : ∀ i j, Commute (block A i j) M)
    (p : Polynomial R) (i j : Fin n) : Commute (block (Polynomial.aeval A p) i j) M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, block_add]; exact hp.add_left hq
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      block_smul]
    have hpow := commute_block_pow hcomm d i j
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, hpow.eq]

/-- If every block of `A` commutes with `M`, then every block of `A⁻¹` commutes with `M`. -/
theorem commute_block_inv [CommRing R] {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R}
    {M : Matrix (Fin k) (Fin k) R} (hcomm : ∀ i j, Commute (block A i j) M) (i j : Fin n) :
    Commute (block A⁻¹ i j) M := by
  by_cases hA : IsUnit A.det
  · let _ : Invertible A := invertibleOfIsUnitDet A hA
    let χ := A.charpoly
    have hχ0 : Polynomial.aeval A χ = 0 := Matrix.aeval_self_charpoly A
    have hdet_eq : A.det = (-1 : R) ^ Fintype.card (Fin n × Fin k) * χ.coeff 0 := by
      have hmap : A.charmatrix.map (Polynomial.evalRingHom (0 : R)) = -A := by
        ext p q; by_cases hpq : p = q <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hpq]
      have heval0 : χ.eval 0 = (-1 : R) ^ Fintype.card (Fin n × Fin k) * A.det := by
        have hdet_map : (Polynomial.evalRingHom (0 : R)) χ =
            (A.charmatrix.map (Polynomial.evalRingHom (0 : R))).det := by
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
        rw [hmap, Matrix.det_neg, Polynomial.coe_evalRingHom] at hdet_map; exact hdet_map
      rw [Polynomial.coeff_zero_eq_eval_zero, heval0, ← mul_assoc, ← mul_pow, neg_one_mul,
        neg_neg, one_pow, one_mul]
    let c0 := (IsUnit.mul_iff.mp (hdet_eq ▸ hA)).2.unit
    have hdivX :
        A * Polynomial.aeval A χ.divX = -(χ.coeff 0 • (1 : Matrix (Fin n × Fin k) _ R)) := by
      have haeval := congrArg (Polynomial.aeval A) (Polynomial.X_mul_divX_add χ)
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        hχ0] at haeval
      exact eq_neg_of_add_eq_zero_left haeval
    have hinv_eq : A⁻¹ = (-↑c0⁻¹ : R) • Polynomial.aeval A χ.divX := by
      refine Matrix.inv_eq_right_inv ?_
      have hc : (↑c0⁻¹ : R) * χ.coeff 0 = 1 := Units.inv_mul c0
      rw [Matrix.mul_smul, hdivX, smul_neg, neg_smul, neg_neg, smul_smul, hc, one_smul]
    rw [hinv_eq, block_smul]
    have hp := commute_block_aeval hcomm χ.divX i j
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, hp.eq]
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hA]
    exact Commute.zero_left M

/-- If `A` is positive semidefinite and every block of `A` commutes with `M`, then every block of
`CFC.sqrt A` commutes with `M`. -/
theorem commute_block_cfc_sqrt {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosSemidef)
    {M : Matrix (Fin k) (Fin k) 𝕜} (hcomm : ∀ i j, Commute (block A i j) M) (i j : Fin n) :
    Commute (block (CFC.sqrt A) i j) M := by
  classical
  set s : Finset ℝ := A.finite_real_spectrum.toFinset
  set q : Polynomial ℝ := Lagrange.interpolate s id Real.sqrt
  have hq : ∀ t ∈ s, q.eval t = Real.sqrt t := fun t ht ↦
    Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id _) ht
  have hsqrt_cfc : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc]
  have hcfc_poly : cfc Real.sqrt A = Polynomial.aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A hA.isHermitian.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simpa [s] using ht)).symm
  rw [hsqrt_cfc, hcfc_poly]
  exact commute_block_aeval hcomm (q.map (algebraMap ℝ 𝕜)) i j

/-- If every block of `A` commutes with `M`, then every block of `(leadingBlockSubmatrix A μ hμ)⁻¹`
commutes with `M`. -/
theorem commute_block_leadingBlockSubmatrix_inv [CommRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (μ : ℕ) (hμ : μ ≤ n)
    {M : Matrix (Fin k) (Fin k) R} (hcomm : ∀ i j, Commute (block A i j) M) (i j : Fin μ) :
    Commute (block (leadingBlockSubmatrix A μ hμ)⁻¹ i j) M := by
  refine commute_block_inv (fun r s ↦ ?_) i j
  rw [block_leadingBlockSubmatrix]; exact hcomm (Fin.castLE hμ r) (Fin.castLE hμ s)

/-- If `A` is Hermitian and every block of `A` commutes with `M`, then the leading block Schur
complement `leadingBlockSchur A μ hμ` commutes with `M`. -/
theorem commute_leadingBlockSchur [CommRing R] [StarRing R]
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) R} (hA : A.IsHermitian) (μ : ℕ) (hμ : μ + 1 ≤ n)
    {M : Matrix (Fin k) (Fin k) R} (hcomm : ∀ i j, Commute (block A i j) M) :
    Commute (leadingBlockSchur A μ hμ) M := by
  have hμ_le : μ ≤ n := Nat.le_of_succ_le hμ
  rw [leadingBlockSchur_def]
  refine (hcomm ⟨μ, hμ⟩ ⟨μ, hμ⟩).sub_left ?_
  have hprod :
      (leadingBlockOffDiag A μ hμ)ᴴ * (leadingBlockSubmatrix A μ hμ_le)⁻¹ *
          leadingBlockOffDiag A μ hμ =
        ∑ r : Fin μ, ∑ s : Fin μ,
          (block A (Fin.castLE hμ_le r) ⟨μ, hμ⟩)ᴴ *
            block (leadingBlockSubmatrix A μ hμ_le)⁻¹ r s *
            block A (Fin.castLE hμ_le s) ⟨μ, hμ⟩ := by
    ext a b
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, conjTranspose_apply,
      leadingBlockOffDiag_apply, block_apply, Finset.sum_mul]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hprod]
  refine Commute.sum_left Finset.univ _ _ fun r _ ↦
    Commute.sum_left Finset.univ _ _ fun s _ ↦ ?_
  have hconj :
      (block A (Fin.castLE hμ_le r) ⟨μ, hμ⟩)ᴴ = block A ⟨μ, hμ⟩ (Fin.castLE hμ_le r) := by
    rw [← block_conjTranspose, hA.eq]
  rw [hconj]
  exact ((hcomm ⟨μ, hμ⟩ (Fin.castLE hμ_le r)).mul_left
    (commute_block_leadingBlockSubmatrix_inv μ hμ_le hcomm r s)).mul_left
    (hcomm (Fin.castLE hμ_le s) ⟨μ, hμ⟩)

/-! #### Günther–Klotz positivity for the block Hadamard product -/

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma exists_pos_smul_one_le_of_posDef {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ (A - (ε : 𝕜) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜)).PosSemidef := by
  rcases isEmpty_or_nonempty (Fin n × Fin k) with hι | hι
  · refine ⟨1, zero_lt_one, ?_⟩
    have h0 : A - ((1 : ℝ) : 𝕜) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) = 0 :=
      Subsingleton.elim _ _
    rw [h0]; exact PosSemidef.zero
  · obtain ⟨i₀, -, hmin⟩ :=
      Finset.exists_min_image Finset.univ hA.isHermitian.eigenvalues Finset.univ_nonempty
    let ε : ℝ := hA.isHermitian.eigenvalues i₀
    let U := hA.isHermitian.eigenvectorUnitary
    refine ⟨ε, hA.eigenvalues_pos i₀, ?_⟩
    have hsub :
        A - (ε : 𝕜) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) =
          Unitary.conjStarAlgAut 𝕜 _ U
            (diagonal fun i ↦ ((hA.isHermitian.eigenvalues i - ε : ℝ) : 𝕜)) := by
      have h1 :
          (ε : 𝕜) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) =
            Unitary.conjStarAlgAut 𝕜 _ U (diagonal fun _ ↦ (ε : 𝕜)) := by
        rw [← smul_one_eq_diagonal, map_smul, map_one]
      conv_lhs => rw [hA.isHermitian.spectral_theorem, h1]
      rw [← map_sub]; congr 1; ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsub, Unitary.conjStarAlgAut_apply,
      (IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))),
      posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hmin i (Finset.mem_univ i)))

/-- **Günther–Klotz positivity (positive-semidefinite version)**: if `A` and `B` are positive
semidefinite block matrices such that every block of `A` commutes with every block of `B`, then
the block Hadamard product `blockHadamard A B` is positive semidefinite. -/
theorem posSemidef_blockHadamard_of_commute {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hcomm : ∀ i j r s, Commute (block A i j) (block B r s)) :
    (blockHadamard A B).PosSemidef := by
  let P : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜 := CFC.sqrt A
  let Q : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜 := CFC.sqrt B
  have hP_herm : P.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  have hQ_herm : Q.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian
  have hPP : P * Pᴴ = A := by rw [hP_herm.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hQQ : Q * Qᴴ = B := by rw [hQ_herm.eq, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hPQ_comm : ∀ i j r s, Commute (block P i j) (block Q r s) := fun i j r s ↦
    (commute_block_cfc_sqrt hB
      (fun u v ↦ (commute_block_cfc_sqrt hA (fun x y ↦ hcomm x y u v) i j).symm) r s).symm
  let C : Fin n → Fin n → Matrix (Fin n × Fin k) (Fin k) 𝕜 :=
    fun t₁ t₂ ↦ Matrix.of fun p c ↦ (block P p.1 t₁ * block Q p.1 t₂) p.2 c
  have hdecomp :
      blockHadamard A B = ∑ t₁ : Fin n, ∑ t₂ : Fin n, C t₁ t₂ * (C t₁ t₂)ᴴ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (block A i j * block B i j) a b = _
    rw [← hPP, ← hQQ, block_mul, block_mul, Finset.sum_mul, Matrix.sum_apply]
    simp_rw [Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
    have hterm :
        block P i t₁ * block Pᴴ t₁ j * (block Q i t₂ * block Qᴴ t₂ j) =
          (block P i t₁ * block Q i t₂) * (block P j t₁ * block Q j t₂)ᴴ := by
      have hPt : block Pᴴ t₁ j = block P t₁ j := by rw [hP_herm.eq]
      have hQt : block Qᴴ t₂ j = block Q t₂ j := by rw [hQ_herm.eq]
      have hPconj : (block P j t₁)ᴴ = block P t₁ j := by rw [← block_conjTranspose, hP_herm.eq]
      have hQconj : (block Q j t₂)ᴴ = block Q t₂ j := by rw [← block_conjTranspose, hQ_herm.eq]
      simp only [conjTranspose_mul, hPt, hQt, hPconj, hQconj, Matrix.mul_assoc]
      congr 1
      calc block P t₁ j * (block Q i t₂ * block Q t₂ j)
          = (block P t₁ j * block Q i t₂) * block Q t₂ j := (Matrix.mul_assoc _ _ _).symm
        _ = (block Q i t₂ * block P t₁ j) * block Q t₂ j := by rw [(hPQ_comm t₁ j i t₂).eq]
        _ = block Q i t₂ * (block P t₁ j * block Q t₂ j) := Matrix.mul_assoc _ _ _
        _ = block Q i t₂ * (block Q t₂ j * block P t₁ j) := by rw [(hPQ_comm t₁ j t₂ j).eq]
    rw [hterm]; simp only [Matrix.mul_apply, conjTranspose_apply, C, Matrix.of_apply]
  rw [hdecomp]
  exact posSemidef_sum Finset.univ fun t₁ _ ↦
    posSemidef_sum Finset.univ fun t₂ _ ↦ posSemidef_self_mul_conjTranspose (C t₁ t₂)

/-- **Günther–Klotz positivity (positive-definite version)**: if `A` and `B` are positive definite
block matrices such that every block of `A` commutes with every block of `B`, then the block
Hadamard product `blockHadamard A B` is positive definite. -/
theorem posDef_blockHadamard_of_commute {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (hcomm : ∀ i j r s, Commute (block A i j) (block B r s)) :
    (blockHadamard A B).PosDef := by
  obtain ⟨ε, hε, hAε⟩ := exists_pos_smul_one_le_of_posDef hA
  have hcomm_sub :
      ∀ i j r s, Commute (block (A - (ε : 𝕜) • (1 : Matrix (Fin n × Fin k) _ 𝕜)) i j)
        (block B r s) := by
    intro i j r s
    rw [block_sub, block_smul, block_one_eq_ite]
    refine (hcomm i j r s).sub_left ?_
    split_ifs
    · rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · rw [smul_zero]; exact Commute.zero_left _
  have hpsd_part :
      (blockHadamard (A - (ε : 𝕜) • (1 : Matrix (Fin n × Fin k) _ 𝕜)) B).PosSemidef :=
    posSemidef_blockHadamard_of_commute hAε hB.posSemidef hcomm_sub
  let D := blockHadamard ((ε : 𝕜) • (1 : Matrix (Fin n × Fin k) _ 𝕜)) B
  have hdiag (r s : Fin n) (a b : Fin k) :
      D (r, a) (s, b) = if r = s then (ε : 𝕜) * block B r r a b else 0 := by
    change (block ((ε : 𝕜) • (1 : Matrix (Fin n × Fin k) _ 𝕜)) r s * block B r s) a b = _
    rw [block_smul, block_one_eq_ite]
    split_ifs with hrs
    · subst hrs; simp [RCLike.real_smul_eq_coe_mul]
    · simp
  have hpd_diag : D.PosDef := by
    have hHerm : D.IsHermitian := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [conjTranspose_apply, hdiag, hdiag]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, star_mul', RCLike.star_def, RCLike.conj_ofReal]
        rw [mul_comm, ← RCLike.star_def, ← conjTranspose_apply, ← block_conjTranspose,
          hB.isHermitian.eq, mul_comm]
      · simp [hij, Ne.symm hij]
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
    have hquad :
        star x ⬝ᵥ (D *ᵥ x) =
          ∑ r : Fin n, (ε : 𝕜) * (star (fun a : Fin k ↦ x (r, a)) ⬝ᵥ
            (block B r r *ᵥ fun a : Fin k ↦ x (r, a))) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [hdiag, ↓reduceIte, Pi.star_apply]; ring
      · intro s _ hs
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hdiag, hs.symm]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    rw [hquad]
    have hε_pos : (0 : 𝕜) < (ε : 𝕜) := RCLike.ofReal_pos.mpr hε
    have hex : ∃ r : Fin n, (fun a : Fin k ↦ x (r, a)) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun ⟨r, a⟩ ↦ congrFun (h0 r) a)
    obtain ⟨r₀, hr₀⟩ := hex
    refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · exact mul_nonneg hε_pos.le ((posDef_block_diag hB r).posSemidef.dotProduct_mulVec_nonneg _)
    · exact mul_pos hε_pos ((posDef_block_diag hB r₀).dotProduct_mulVec_pos hr₀)
  have hsplit :
      blockHadamard A B =
        blockHadamard (A - (ε : 𝕜) • (1 : Matrix (Fin n × Fin k) _ 𝕜)) B + D := by
    rw [← blockHadamard_add_left, sub_add_cancel]
  rw [hsplit]
  exact hpd_diag.posSemidef_add hpsd_part

end BlockHadamard

end

end Papers.arxiv_2109_02819

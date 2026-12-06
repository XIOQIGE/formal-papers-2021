module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002, https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Statistics.HighDimensional.MatrixRegression

/-!
# Kronecker-`vec` Linear Layers and Multi-Target Row Decoupling

This module formalizes the Kronecker-`vec` reformulation of separable final layers and the
multi-target row decoupling of Tikhonov-regularized mini-batch least-squares problems from
Newman, Chung, Chung, and Ruthotto (`arXiv:2109.14002`):

1. **Euclidean vectorization (`vecEuclideanEquiv`)**: real linear isometric equivalence between
   `Matrix m n ℝ` (equipped with the Frobenius norm) and `EuclideanSpace ℝ (n × m)`.
2. **Single-sample and mini-batch Kronecker matrices (`sampleKroneckerMatrix`,
   `batchFeatureMatrix`, `batchTargetMatrix`, `batchKroneckerMatrix`, `batchTargetVec`)**:
   equivalence between matrix action `W * Z_k(θ) ≈ C_k` and vectorized Kronecker action
   `(Z_k(θ)ᵀ ⊗ I_{nTarget}) vec(W) ≈ vec(C_k)`, and between population objectives
   `linStochTikMatrixObj` and `linStochTikVecObj`.
3. **Multi-target row decoupling (`batchRidge_eq_sum_rowTik`, `isMinOn_batchRidge_iff_forall_row`,
   `isMinOn_rowTik_iff_normalEq`, `isMinOn_batchRidge_iff_normalEq`, `posDef_batchNormalMatrix`)**:
   exact decoupling of the `nTarget × nOut` Tikhonov problem into `nTarget` independent `nOut`-size
   least-squares problems sharing the positive-definite `nOut × nOut` normal matrix
   `Z * Zᵀ + lam • 1`.

## Main declarations

- `Papers.arxiv_2109_14002.vecEuclideanEquiv`,
  `Papers.arxiv_2109_14002.sampleKroneckerMatrix`,
  `Papers.arxiv_2109_14002.batchFeatureMatrix`,
  `Papers.arxiv_2109_14002.batchTargetMatrix`,
  `Papers.arxiv_2109_14002.batchKroneckerMatrix`,
  `Papers.arxiv_2109_14002.batchTargetVec`,
  `Papers.arxiv_2109_14002.batchKroneckerMatrix_mulVec_vec`,
  `Papers.arxiv_2109_14002.frobenius_norm_sq_batch_sub_eq_sum`.
- `Papers.arxiv_2109_14002.batchRidge_eq_sum_rowTik`,
  `Papers.arxiv_2109_14002.isMinOn_batchRidge_iff_forall_row`,
  `Papers.arxiv_2109_14002.isMinOn_rowTik_iff_normalEq`,
  `Papers.arxiv_2109_14002.isMinOn_batchRidge_iff_normalEq`,
  `Papers.arxiv_2109_14002.posDef_batchNormalMatrix`.
- `Papers.arxiv_2109_14002.linStochTikMatrixObj`,
  `Papers.arxiv_2109_14002.linStochTikVecObj`,
  `Papers.arxiv_2109_14002.linStochTikVecObj_vecEuclideanEquiv`,
  `Papers.arxiv_2109_14002.isMinOn_linStochTikMatrixObj_iff`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- Section 3.1 (lines 268–288) & Section 2.1: `vecEuclideanEquiv`,
  `sampleKroneckerMatrix`,
  `unitKronecker_mulVec_vec`, `batchFeatureMatrix`, `batchTargetMatrix`, `batchKroneckerMatrix`,
  `batchTargetVec`, `batchKroneckerMatrix_mulVec_vec`, `frobenius_norm_sq_batch_sub_eq_sum`,
  `linStochTikMatrixObj`, `linStochTikVecObj`, `linStochTikVecObj_vecEuclideanEquiv`,
  `isMinOn_linStochTikMatrixObj_iff`.
- Section 3.3 (line 405) & Section 4.2 (line 538):
  `batchRidge_eq_sum_rowTik`, `isMinOn_batchRidge_iff_forall_row`,
  `isMinOn_rowTik_iff_normalEq`, `isMinOn_batchRidge_iff_normalEq`, `posDef_batchNormalMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_14002

open Finset Matrix MeasureTheory
open scoped Matrix Kronecker Matrix.Norms.Frobenius InnerProductSpace ENNReal

/-! ### 1. Euclidean Vectorization and Single-Sample Kronecker Action -/

section VecEuclideanEquiv
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared Euclidean `ℓ²` norm of `WithLp.toLp 2 W.vec` equals the squared Frobenius norm. -/
@[grind =] theorem norm_toLp_vec_sq (W : Matrix m n ℝ) :
    ‖WithLp.toLp 2 W.vec‖ ^ 2 = ‖W‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_eq_sum_sq]
  change (∑ ij : n × m, (W ij.2 ij.1) ^ 2) = ∑ i : m, ∑ j : n, (W i j) ^ 2
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Euclidean `ℓ²` norm of `WithLp.toLp 2 W.vec` equals the Frobenius norm `‖W‖`. -/
@[simp, grind =] theorem norm_toLp_vec (W : Matrix m n ℝ) : ‖WithLp.toLp 2 W.vec‖ = ‖W‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_toLp_vec_sq W)

variable (m n) in
/-- Column-stacking vectorization `Matrix.vec` bundled as a real linear isometric equivalence
from `Matrix m n ℝ` (equipped with the Frobenius norm) onto `EuclideanSpace ℝ (n × m)`. -/
noncomputable def vecEuclideanEquiv :
    Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × m) where
  toFun W := WithLp.toLp 2 W.vec
  invFun w := Matrix.of fun i j ↦ w (j, i)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  norm_map' := norm_toLp_vec

theorem vecEuclideanEquiv_def (W : Matrix m n ℝ) :
    vecEuclideanEquiv m n W = WithLp.toLp 2 W.vec := by rfl

@[simp, grind =] theorem ofLp_vecEuclideanEquiv (W : Matrix m n ℝ) :
    (vecEuclideanEquiv m n W).ofLp = W.vec := by rfl

theorem vecEuclideanEquiv_apply (W : Matrix m n ℝ) (ij : n × m) :
    vecEuclideanEquiv m n W ij = W ij.2 ij.1 := by rfl

@[simp, grind =] theorem vecEuclideanEquiv_symm_apply (w : EuclideanSpace ℝ (n × m)) (i : m)
    (j : n) : (vecEuclideanEquiv m n).symm w i j = w (j, i) := by rfl

/-- `vecEuclideanEquiv` preserves norms between Frobenius matrix space and Euclidean `ℓ²` space. -/
theorem norm_vecEuclideanEquiv (W : Matrix m n ℝ) : ‖vecEuclideanEquiv m n W‖ = ‖W‖ :=
  (vecEuclideanEquiv m n).norm_map W

/-- `vecEuclideanEquiv` preserves squared norms. -/
theorem norm_sq_vecEuclideanEquiv (W : Matrix m n ℝ) :
    ‖vecEuclideanEquiv m n W‖ ^ 2 = ‖W‖ ^ 2 := by
  rw [norm_vecEuclideanEquiv]

/-- `vecEuclideanEquiv` preserves inner products (`⟪vec W₁, vec W₂⟫ = ⟪W₁, W₂⟫_F`). -/
theorem inner_vecEuclideanEquiv (A B : Matrix m n ℝ) :
    ⟪vecEuclideanEquiv m n A, vecEuclideanEquiv m n B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, frobenius_real_inner_eq_sum_mul]
  change (∑ ij : n × m, B ij.2 ij.1 * A ij.2 ij.1) = ∑ i : m, ∑ j : n, A i j * B i j
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _

end VecEuclideanEquiv

section SingleSampleKronecker

/-- Single-sample Kronecker feature matrix `A(y, θ) = fᵀ ⊗ I_{nTarget}` indexed by
`nTarget × (nOut × nTarget)`, slicing `(Matrix.of fun (_ : Unit) j ↦ f j) ⊗ₖ 1`. -/
def sampleKroneckerMatrix (nTarget : Type*) [DecidableEq nTarget] {nOut : Type*}
    (f : nOut → ℝ) : Matrix nTarget (nOut × nTarget) ℝ :=
  ((Matrix.of fun (_ : Unit) j ↦ f j) ⊗ₖ (1 : Matrix nTarget nTarget ℝ)).submatrix
    (fun i ↦ ((), i)) id

theorem sampleKroneckerMatrix_def (nTarget : Type*) [DecidableEq nTarget] {nOut : Type*}
    (f : nOut → ℝ) : sampleKroneckerMatrix nTarget f =
      ((Matrix.of fun (_ : Unit) j ↦ f j) ⊗ₖ (1 : Matrix nTarget nTarget ℝ)).submatrix
        (fun i ↦ ((), i)) id := by rfl

@[simp, grind =] theorem sampleKroneckerMatrix_apply {nTarget nOut : Type*} [DecidableEq nTarget]
    (f : nOut → ℝ) (i : nTarget) (jr : nOut × nTarget) :
    sampleKroneckerMatrix nTarget f i jr = if i = jr.2 then f jr.1 else 0 := by
  simp [sampleKroneckerMatrix, Matrix.one_apply]

/-- Multiplying `sampleKroneckerMatrix nTarget f` by `W.vec` equals `W *ᵥ f`. -/
@[simp, grind =] theorem sampleKroneckerMatrix_mulVec_vec {nTarget nOut : Type*} [Fintype nTarget]
    [DecidableEq nTarget] [Fintype nOut] (W : Matrix nTarget nOut ℝ) (f : nOut → ℝ) :
    sampleKroneckerMatrix nTarget f *ᵥ W.vec = W *ᵥ f := by
  have hkr := kronecker_mulVec_vec (1 : Matrix nTarget nTarget ℝ) W
    (Matrix.of fun (_ : Unit) j ↦ f j)
  ext i
  simpa [sampleKroneckerMatrix, mulVec, dotProduct, Matrix.one_mul, Matrix.mul_apply, vec] using
    congrFun hkr ((), i)

section EuclideanSample
variable {nTarget nOut : Type*} [Fintype nTarget] [DecidableEq nTarget]
  [Fintype nOut] [DecidableEq nOut]

/-- Action of the `Unit × nTarget` Kronecker matrix `fᵀ ⊗ₖ I_{nTarget}` on `W.vec` reproduces
`(W.toEuclideanLin f)` along the second factor. -/
theorem unitKronecker_mulVec_vec (W : Matrix nTarget nOut ℝ) (f : EuclideanSpace ℝ nOut) :
    ((Matrix.of fun (_ : Unit) j ↦ f j) ⊗ₖ (1 : Matrix nTarget nTarget ℝ)) *ᵥ W.vec =
      fun p : Unit × nTarget ↦ (W.toEuclideanLin f) p.2 := by
  rw [kronecker_mulVec_vec, Matrix.one_mul]; ext ⟨⟨⟩, i⟩
  simp [vec, Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]

/-- Squared `ℓ²` residual norm of the `Unit × nTarget` Kronecker action equals
`‖W.toEuclideanLin f - c‖ ^ 2`. -/
theorem norm_sq_unitKronecker_sub (W : Matrix nTarget nOut ℝ)
    (f : EuclideanSpace ℝ nOut) (c : EuclideanSpace ℝ nTarget) :
    ‖WithLp.toLp 2 (((Matrix.of fun (_ : Unit) j ↦ f j) ⊗ₖ
        (1 : Matrix nTarget nTarget ℝ)) *ᵥ W.vec - fun p : Unit × nTarget ↦ c p.2)‖ ^ 2 =
      ‖W.toEuclideanLin f - c‖ ^ 2 := by
  rw [unitKronecker_mulVec_vec, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ p : Unit × nTarget, ((W.toEuclideanLin f) p.2 - c p.2) ^ 2) =
    ∑ i : nTarget, ((W.toEuclideanLin f - c) i) ^ 2
  simp [Fintype.sum_prod_type]

/-- Euclidean linear action of `sampleKroneckerMatrix nTarget f.ofLp` on `vecEuclideanEquiv W`
coincides with `W.toEuclideanLin f`. -/
@[simp, grind =] theorem toEuclideanLin_sampleKroneckerMatrix_vecEuclideanEquiv
    (W : Matrix nTarget nOut ℝ) (f : EuclideanSpace ℝ nOut) :
    (sampleKroneckerMatrix nTarget f.ofLp).toEuclideanLin (vecEuclideanEquiv nTarget nOut W) =
      W.toEuclideanLin f := by ext i; simp [toLpLin_apply]

/-- Exact single-sample `ℓ²` residual norm preservation under Kronecker vectorization. -/
theorem norm_sq_sampleKroneckerMatrix_sub (W : Matrix nTarget nOut ℝ)
    (f : EuclideanSpace ℝ nOut) (c : EuclideanSpace ℝ nTarget) :
    ‖(sampleKroneckerMatrix nTarget f.ofLp).toEuclideanLin
        (vecEuclideanEquiv nTarget nOut W) - c‖ ^ 2 = ‖W.toEuclideanLin f - c‖ ^ 2 := by
  rw [toEuclideanLin_sampleKroneckerMatrix_vecEuclideanEquiv]

end EuclideanSample
end SingleSampleKronecker

/-! ### 2. Mini-Batch Kronecker Matrices and Multi-Target Row Decoupling -/

section BatchKroneckerAndRowDecoupling

/-- Mini-batch nonlinear feature matrix `Z_k(θ) = [F(y_1, θ) ⋯ F(y_{|T_k|}, θ)]`. -/
def batchFeatureMatrix {α Θ nOut batch : Type*} (F : α → Θ → EuclideanSpace ℝ nOut)
    (y_b : batch → α) (θ : Θ) : Matrix nOut batch ℝ :=
  Matrix.of fun l s ↦ F (y_b s) θ l

theorem batchFeatureMatrix_def {α Θ nOut batch : Type*} (F : α → Θ → EuclideanSpace ℝ nOut)
    (y_b : batch → α) (θ : Θ) :
    batchFeatureMatrix F y_b θ = Matrix.of fun l s ↦ F (y_b s) θ l := by
  rfl

@[simp, grind =] theorem batchFeatureMatrix_apply {α Θ nOut batch : Type*}
    (F : α → Θ → EuclideanSpace ℝ nOut) (y_b : batch → α) (θ : Θ) (l : nOut) (s : batch) :
    batchFeatureMatrix F y_b θ l s = F (y_b s) θ l := by rfl

/-- Mini-batch target matrix `C_k = [c_1 ⋯ c_{|T_k|}]` of size `nTarget × batch`. -/
def batchTargetMatrix {nTarget batch : Type*} (c_b : batch → EuclideanSpace ℝ nTarget) :
    Matrix nTarget batch ℝ :=
  Matrix.of fun r s ↦ c_b s r

theorem batchTargetMatrix_def {nTarget batch : Type*} (c_b : batch → EuclideanSpace ℝ nTarget) :
    batchTargetMatrix c_b = Matrix.of fun r s ↦ c_b s r := by rfl

@[simp, grind =] theorem batchTargetMatrix_apply {nTarget batch : Type*}
    (c_b : batch → EuclideanSpace ℝ nTarget) (r : nTarget) (s : batch) :
    batchTargetMatrix c_b r s = c_b s r := by rfl

/-- Mini-batch Kronecker feature matrix `A_k(θ) = Z_k(θ)ᵀ ⊗ₖ I_{nTarget}`. -/
def batchKroneckerMatrix {nTarget nOut batch : Type*} [DecidableEq nTarget]
    (Z : Matrix nOut batch ℝ) : Matrix (batch × nTarget) (nOut × nTarget) ℝ :=
  Zᵀ ⊗ₖ (1 : Matrix nTarget nTarget ℝ)

theorem batchKroneckerMatrix_def {nTarget nOut batch : Type*} [DecidableEq nTarget]
    (Z : Matrix nOut batch ℝ) :
    batchKroneckerMatrix (nTarget := nTarget) Z = Zᵀ ⊗ₖ (1 : Matrix nTarget nTarget ℝ) := by rfl

@[simp, grind =] theorem batchKroneckerMatrix_apply {nTarget nOut batch : Type*}
    [DecidableEq nTarget] (Z : Matrix nOut batch ℝ) (sr : batch × nTarget) (lt : nOut × nTarget) :
    batchKroneckerMatrix Z sr lt = if sr.2 = lt.2 then Z lt.1 sr.1 else 0 := by
  simp [batchKroneckerMatrix, Matrix.one_apply]

/-- Vectorized mini-batch target vector `b_k = vec(C_k) : batch × nTarget → ℝ`. -/
def batchTargetVec {nTarget batch : Type*} (C : Matrix nTarget batch ℝ) : batch × nTarget → ℝ :=
  C.vec

theorem batchTargetVec_def {nTarget batch : Type*} (C : Matrix nTarget batch ℝ) :
    batchTargetVec C = C.vec := by rfl

@[simp, grind =] theorem batchTargetVec_apply {nTarget batch : Type*} (C : Matrix nTarget batch ℝ)
    (sr : batch × nTarget) : batchTargetVec C sr = C sr.2 sr.1 := by rfl

/-- Forward Kronecker-`vec` identity: `(Zᵀ ⊗ₖ I_{nTarget}) *ᵥ W.vec = (W * Z).vec`. -/
@[simp, grind =] theorem batchKroneckerMatrix_mulVec_vec {nTarget nOut batch : Type*}
    [Fintype nTarget] [DecidableEq nTarget] [Fintype nOut]
    (Z : Matrix nOut batch ℝ) (W : Matrix nTarget nOut ℝ) :
    batchKroneckerMatrix Z *ᵥ W.vec = (W * Z).vec := by
  rw [batchKroneckerMatrix_def, kronecker_mulVec_vec, Matrix.one_mul, transpose_transpose]

/-- Inverse `mat` identity: unstacking `batchKroneckerMatrix Z *ᵥ w` recovers `mat(w) * Z`. -/
@[simp, grind =] theorem vecLinearEquiv_symm_batchKroneckerMatrix_mulVec
    {nTarget nOut batch : Type*} [Fintype nTarget] [DecidableEq nTarget] [Fintype nOut]
    (Z : Matrix nOut batch ℝ) (w : nOut × nTarget → ℝ) :
    (vecLinearEquiv ℝ nTarget batch).symm (batchKroneckerMatrix Z *ᵥ w) =
      (vecLinearEquiv ℝ nTarget nOut).symm w * Z := by
  have hw : w = ((vecLinearEquiv ℝ nTarget nOut).symm w).vec := by ext ⟨l, r⟩; simp
  conv_lhs => rw [hw]
  rw [batchKroneckerMatrix_mulVec_vec, vecLinearEquiv_symm_vec]

section FintypeBatch
variable {nTarget nOut batch : Type*} [Fintype nTarget] [Fintype nOut] [Fintype batch]

/-- Squared Euclidean residual norm of the vectorized mini-batch system equals `‖W * Z - C‖ ^ 2`.
-/
theorem norm_sq_batchKroneckerMatrix_sub_eq_frobenius [DecidableEq nTarget]
    (Z : Matrix nOut batch ℝ) (C : Matrix nTarget batch ℝ) (W : Matrix nTarget nOut ℝ) :
    ‖WithLp.toLp 2 (batchKroneckerMatrix Z *ᵥ W.vec - batchTargetVec C)‖ ^ 2 =
      ‖W * Z - C‖ ^ 2 := by
  rw [batchKroneckerMatrix_mulVec_vec, batchTargetVec_def, ← vec_sub, norm_toLp_vec_sq]

/-- Squared Frobenius norm of `W * Z_k(θ) - C_k` equals the sum of per-sample squared Euclidean
residuals across the mini-batch. -/
theorem frobenius_norm_sq_batch_sub_eq_sum {α Θ : Type*} [DecidableEq nOut]
    (F : α → Θ → EuclideanSpace ℝ nOut) (y_b : batch → α)
    (c_b : batch → EuclideanSpace ℝ nTarget) (θ : Θ) (W : Matrix nTarget nOut ℝ) :
    ‖W * batchFeatureMatrix F y_b θ - batchTargetMatrix c_b‖ ^ 2 =
      ∑ s : batch, ‖W.toEuclideanLin (F (y_b s) θ) - c_b s‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_congr rfl fun r _ ↦ by simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]

/-- Combined mini-batch equivalence between the vectorized Kronecker residual and per-sample sum.
-/
theorem norm_sq_batchKroneckerMatrix_sub_eq_sum {α Θ : Type*} [DecidableEq nTarget]
    [DecidableEq nOut] (F : α → Θ → EuclideanSpace ℝ nOut) (y_b : batch → α)
    (c_b : batch → EuclideanSpace ℝ nTarget) (θ : Θ) (W : Matrix nTarget nOut ℝ) :
    ‖WithLp.toLp 2 (batchKroneckerMatrix (batchFeatureMatrix F y_b θ) *ᵥ W.vec -
        batchTargetVec (batchTargetMatrix c_b))‖ ^ 2 =
      ∑ s : batch, ‖W.toEuclideanLin (F (y_b s) θ) - c_b s‖ ^ 2 := by
  rw [norm_sq_batchKroneckerMatrix_sub_eq_frobenius, frobenius_norm_sq_batch_sub_eq_sum]

/-- Row-wise decoupling of multi-target Tikhonov regression into `Fintype.card nTarget` independent
`nOut`-variable Tikhonov least-squares objectives sharing the feature matrix `Zᵀ`. -/
theorem batchRidge_eq_sum_rowTik (Z : Matrix nOut batch ℝ) (C : Matrix nTarget batch ℝ) (lam : ℝ)
    (W : Matrix nTarget nOut ℝ) :
    ‖W * Z - C‖ ^ 2 + lam * ‖W‖ ^ 2 =
      ∑ r : nTarget,
        (‖WithLp.toLp 2 (Zᵀ *ᵥ W r - C r)‖ ^ 2 + lam * ‖WithLp.toLp 2 (W r)‖ ^ 2) := by
  have hres : ‖W * Z - C‖ ^ 2 = ∑ r : nTarget, ‖WithLp.toLp 2 (Zᵀ *ᵥ W r - C r)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun s _ ↦ ?_
    have hmul : (W * Z) r s = (Zᵀ *ᵥ W r) s := by
      simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    simp [hmul]
  have hreg : ‖W‖ ^ 2 = ∑ r : nTarget, ‖WithLp.toLp 2 (W r)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    exact sum_congr rfl fun r _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]
  rw [hres, hreg, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Global minimization of the multi-target Tikhonov objective over `W : Matrix nTarget nOut ℝ`
decouples into independent row-by-row minimizations over `W r : nOut → ℝ` for each `r : nTarget`.
-/
theorem isMinOn_batchRidge_iff_forall_row (Z : Matrix nOut batch ℝ) (C : Matrix nTarget batch ℝ)
    (lam : ℝ) (W : Matrix nTarget nOut ℝ) :
    IsMinOn (fun W' : Matrix nTarget nOut ℝ ↦ ‖W' * Z - C‖ ^ 2 + lam * ‖W'‖ ^ 2) Set.univ W ↔
      ∀ r : nTarget, IsMinOn (fun w_r : nOut → ℝ ↦
        ‖WithLp.toLp 2 (Zᵀ *ᵥ w_r - C r)‖ ^ 2 + lam * ‖WithLp.toLp 2 w_r‖ ^ 2) Set.univ (W r) := by
  classical
  simp only [isMinOn_univ_iff]
  let rowObj (r : nTarget) (w_r : nOut → ℝ) : ℝ :=
    ‖WithLp.toLp 2 (Zᵀ *ᵥ w_r - C r)‖ ^ 2 + lam * ‖WithLp.toLp 2 w_r‖ ^ 2
  constructor
  · intro hmin r v
    let W' : Matrix nTarget nOut ℝ := fun r' ↦ if r' = r then v else W r'
    have hW' : ∑ r' : nTarget, rowObj r' (W r') ≤ ∑ r' : nTarget, rowObj r' (W' r') := by
      have h1 := hmin W'; rwa [batchRidge_eq_sum_rowTik, batchRidge_eq_sum_rowTik] at h1
    rw [← Finset.add_sum_erase univ (fun r' ↦ rowObj r' (W r')) (mem_univ r),
      ← Finset.add_sum_erase univ (fun r' ↦ rowObj r' (W' r')) (mem_univ r)] at hW'
    have hself : W' r = v := by simp [W']
    have hrest : ∑ r' ∈ univ.erase r, rowObj r' (W' r') = ∑ r' ∈ univ.erase r, rowObj r' (W r') :=
      sum_congr rfl fun r' hr' ↦ by simp [W', ne_of_mem_erase hr']
    rw [hself, hrest] at hW'; dsimp only [rowObj] at hW'; linarith
  · intro hrows W'
    rw [batchRidge_eq_sum_rowTik, batchRidge_eq_sum_rowTik]
    exact sum_le_sum fun r _ ↦ hrows r (W' r)

end FintypeBatch

private lemma norm_toLp_sq_eq_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]; exact sum_congr rfl fun _ _ ↦ sq _

private lemma rowTik_add_expand {nOut batch : Type*} [Fintype nOut] [Fintype batch]
    [DecidableEq nOut] (Z : Matrix nOut batch ℝ) (c_r : batch → ℝ) (lam : ℝ) (w_r δ : nOut → ℝ) :
    (‖WithLp.toLp 2 (Zᵀ *ᵥ (w_r + δ) - c_r)‖ ^ 2 + lam * ‖WithLp.toLp 2 (w_r + δ)‖ ^ 2) =
      (‖WithLp.toLp 2 (Zᵀ *ᵥ w_r - c_r)‖ ^ 2 + lam * ‖WithLp.toLp 2 w_r‖ ^ 2) +
        2 * (δ ⬝ᵥ ((Z * Zᵀ + lam • (1 : Matrix nOut nOut ℝ)) *ᵥ w_r - Z *ᵥ c_r)) +
        (‖WithLp.toLp 2 (Zᵀ *ᵥ δ)‖ ^ 2 + lam * ‖WithLp.toLp 2 δ‖ ^ 2) := by
  simp only [norm_toLp_sq_eq_dotProduct]
  have h1 : Zᵀ *ᵥ (w_r + δ) - c_r = (Zᵀ *ᵥ w_r - c_r) + Zᵀ *ᵥ δ := by rw [mulVec_add]; abel
  have h2 : (Zᵀ *ᵥ w_r - c_r) ⬝ᵥ (Zᵀ *ᵥ δ) = δ ⬝ᵥ (Z *ᵥ (Zᵀ *ᵥ w_r - c_r)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  have h3 : Z *ᵥ (Zᵀ *ᵥ w_r - c_r) = (Z * Zᵀ) *ᵥ w_r - Z *ᵥ c_r := by rw [mulVec_sub, mulVec_mulVec]
  have h4 : (Z * Zᵀ + lam • (1 : Matrix nOut nOut ℝ)) *ᵥ w_r - Z *ᵥ c_r =
      ((Z * Zᵀ) *ᵥ w_r - Z *ᵥ c_r) + lam • w_r := by rw [add_mulVec, smul_mulVec, one_mulVec]; abel
  rw [h1, h4]; simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (Zᵀ *ᵥ δ) (Zᵀ *ᵥ w_r - c_r), h2, h3, dotProduct_comm w_r δ]; ring

/-- For `0 ≤ lam`, a row vector `w_r : nOut → ℝ` minimizes its decoupled Tikhonov objective if and
only if it satisfies the `nOut × nOut` normal equation `(Z * Zᵀ + lam • 1) *ᵥ w_r = Z *ᵥ c_r`. -/
theorem isMinOn_rowTik_iff_normalEq {nOut batch : Type*} [Fintype nOut] [DecidableEq nOut]
    [Fintype batch] (Z : Matrix nOut batch ℝ) (c_r : batch → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (w_r : nOut → ℝ) :
    IsMinOn (fun v : nOut → ℝ ↦
        ‖WithLp.toLp 2 (Zᵀ *ᵥ v - c_r)‖ ^ 2 + lam * ‖WithLp.toLp 2 v‖ ^ 2) Set.univ w_r ↔
      (Z * Zᵀ + lam • (1 : Matrix nOut nOut ℝ)) *ᵥ w_r = Z *ᵥ c_r := by
  simp only [isMinOn_univ_iff]
  let g : nOut → ℝ := (Z * Zᵀ + lam • (1 : Matrix nOut nOut ℝ)) *ᵥ w_r - Z *ᵥ c_r
  constructor
  · intro hmin
    have hstep (t : ℝ) : 0 ≤ 2 * ((-t • g) ⬝ᵥ g) +
        (‖WithLp.toLp 2 (Zᵀ *ᵥ (-t • g))‖ ^ 2 + lam * ‖WithLp.toLp 2 (-t • g)‖ ^ 2) := by
      have hle := hmin (w_r + (-t • g))
      have hexp : ‖WithLp.toLp 2 (Zᵀ *ᵥ (w_r + (-t • g)) - c_r)‖ ^ 2 +
            lam * ‖WithLp.toLp 2 (w_r + (-t • g))‖ ^ 2 =
          (‖WithLp.toLp 2 (Zᵀ *ᵥ w_r - c_r)‖ ^ 2 + lam * ‖WithLp.toLp 2 w_r‖ ^ 2) +
            2 * ((-t • g) ⬝ᵥ g) +
            (‖WithLp.toLp 2 (Zᵀ *ᵥ (-t • g))‖ ^ 2 + lam * ‖WithLp.toLp 2 (-t • g)‖ ^ 2) :=
        rowTik_add_expand Z c_r lam w_r (-t • g)
      linarith
    have hgg : g ⬝ᵥ g = 0 := by
      by_contra hne
      have hpos : 0 < g ⬝ᵥ g := lt_of_le_of_ne
        (by rw [← norm_toLp_sq_eq_dotProduct]; positivity) (Ne.symm hne)
      let q : ℝ := (Zᵀ *ᵥ g) ⬝ᵥ (Zᵀ *ᵥ g) + lam * (g ⬝ᵥ g)
      have hq_nn : 0 ≤ q := by
        simp only [q, ← norm_toLp_sq_eq_dotProduct]; positivity
      let t : ℝ := (g ⬝ᵥ g) / (q + 1)
      have ht_pos : 0 < t := div_pos hpos (by linarith)
      have hquad := hstep t
      simp only [norm_toLp_sq_eq_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at hquad
      have hquad' : 0 ≤ t * (-2 * (g ⬝ᵥ g) + t * q) := by
        dsimp [q]
        nlinarith [hquad]
      have htq : t * q < g ⬝ᵥ g := by
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      nlinarith
    have hnorm0 : ‖WithLp.toLp 2 g‖ ^ 2 = 0 := by rwa [norm_toLp_sq_eq_dotProduct]
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)))
  · intro hnorm v
    have hδ : v = w_r + (v - w_r) := by abel
    have hg0 : g = 0 := sub_eq_zero.mpr hnorm
    have hexp := rowTik_add_expand Z c_r lam w_r (v - w_r)
    rw [← hδ] at hexp
    have hq_nn : 0 ≤ ‖WithLp.toLp 2 (Zᵀ *ᵥ (v - w_r))‖ ^ 2 +
        lam * ‖WithLp.toLp 2 (v - w_r)‖ ^ 2 := by positivity
    rw [hexp]; change _ ≤ _ + 2 * ((v - w_r) ⬝ᵥ g) + _
    rw [hg0, dotProduct_zero, mul_zero, add_zero]; linarith

/-- For `0 ≤ lam`, `W : Matrix nTarget nOut ℝ` minimizes the multi-target Tikhonov objective if
and only if `W * (Z * Zᵀ + lam • 1) = C * Zᵀ`. -/
theorem isMinOn_batchRidge_iff_normalEq {nTarget nOut batch : Type*}
    [Fintype nTarget] [Fintype nOut] [DecidableEq nOut] [Fintype batch]
    (Z : Matrix nOut batch ℝ) (C : Matrix nTarget batch ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (W : Matrix nTarget nOut ℝ) :
    IsMinOn (fun W' : Matrix nTarget nOut ℝ ↦ ‖W' * Z - C‖ ^ 2 + lam * ‖W'‖ ^ 2) Set.univ W ↔
      W * (Z * Zᵀ + lam • (1 : Matrix nOut nOut ℝ)) = C * Zᵀ := by
  rw [isMinOn_batchRidge_iff_forall_row]; simp_rw [isMinOn_rowTik_iff_normalEq Z _ hlam]
  let M : Matrix nOut nOut ℝ := Z * Zᵀ + lam • (1 : Matrix nOut nOut ℝ)
  have hsymm : Mᵀ = M := by simp [M, transpose_add, transpose_mul, transpose_smul]
  have hmulM (r : nTarget) (l : nOut) : (W * M) r l = (M *ᵥ W r) l := by
    have ht : (W * M) r l = (Mᵀ *ᵥ W r) l := by
      simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [ht, hsymm]
  have hmulC (r : nTarget) (l : nOut) : (C * Zᵀ) r l = (Z *ᵥ C r) l := by
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  constructor
  · intro hrows; ext r l; rw [hmulM, hmulC, hrows r]
  · intro hmat r; ext l; have hr := congrFun (congrFun hmat r) l; rwa [hmulM, hmulC] at hr

/-- For `0 < lam`, the shared `nOut × nOut` normal matrix `Z * Zᵀ + lam • 1` is positive definite.
-/
theorem posDef_batchNormalMatrix {nOut batch : Type*} [Finite nOut] [DecidableEq nOut]
    [Fintype batch] (Z : Matrix nOut batch ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Z * Zᵀ + lam • (1 : Matrix nOut nOut ℝ)).PosDef := by
  have := Fintype.ofFinite nOut
  have hpsd : (Z * Zᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Z
  have hpd1 : (lam • (1 : Matrix nOut nOut ℝ)).PosDef := PosDef.one.smul hlam
  rw [posDef_iff_dotProduct_mulVec]
  exact ⟨hpsd.isHermitian.add hpd1.isHermitian, fun x hx ↦ by
    rw [add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hpsd.dotProduct_mulVec_nonneg x)
      (hpd1.dotProduct_mulVec_pos hx)⟩

end BatchKroneckerAndRowDecoupling

/-! ### 3. Population Stochastic Tikhonov Kronecker Equivalence -/

section PopulationKroneckerEquivalence

/-- Population matrix stochastic Tikhonov least-squares objective
`𝔼[(1/2) ‖W F(y, θ) - c‖_2^2] + (lam / 2) ‖W‖_F^2`. -/
noncomputable def linStochTikMatrixObj {Ω α Θ nTarget nOut : Type*} [MeasurableSpace Ω]
    [Fintype nTarget] [Fintype nOut] [DecidableEq nOut]
    (μ : Measure Ω) (F : α → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → α) (c : Ω → EuclideanSpace ℝ nTarget)
    (θ : Θ) (lam : ℝ) (W : Matrix nTarget nOut ℝ) : ℝ :=
  (∫ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y ω) θ) - c ω‖ ^ 2 ∂μ) + (lam / 2) * ‖W‖ ^ 2

theorem linStochTikMatrixObj_def {Ω α Θ nTarget nOut : Type*} [MeasurableSpace Ω]
    [Fintype nTarget] [Fintype nOut] [DecidableEq nOut]
    (μ : Measure Ω) (F : α → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → α) (c : Ω → EuclideanSpace ℝ nTarget) (θ : Θ) (lam : ℝ) (W : Matrix nTarget nOut ℝ) :
    linStochTikMatrixObj μ F y c θ lam W =
      (∫ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y ω) θ) - c ω‖ ^ 2 ∂μ) +
        (lam / 2) * ‖W‖ ^ 2 := by rfl

section VecEquiv
variable {Ω α Θ nTarget nOut : Type*} [MeasurableSpace Ω]
  [Fintype nTarget] [DecidableEq nTarget] [Fintype nOut] [DecidableEq nOut]
  (μ : Measure Ω) (F : α → Θ → EuclideanSpace ℝ nOut)
  (y : Ω → α) (c : Ω → EuclideanSpace ℝ nTarget) (θ : Θ)

/-- Population vectorized Kronecker stochastic Tikhonov least-squares objective
`𝔼[(1/2) ‖(F(y, θ)ᵀ ⊗ I) w - c‖_2^2] + (lam / 2) ‖w‖_2^2`. -/
noncomputable def linStochTikVecObj (lam : ℝ) (w : EuclideanSpace ℝ (nOut × nTarget)) : ℝ :=
  (∫ ω, (1 / 2 : ℝ) *
      ‖(sampleKroneckerMatrix nTarget (F (y ω) θ).ofLp).toEuclideanLin w - c ω‖ ^ 2 ∂μ) +
    (lam / 2) * ‖w‖ ^ 2

theorem linStochTikVecObj_def (lam : ℝ) (w : EuclideanSpace ℝ (nOut × nTarget)) :
    linStochTikVecObj μ F y c θ lam w =
      (∫ ω, (1 / 2 : ℝ) *
          ‖(sampleKroneckerMatrix nTarget (F (y ω) θ).ofLp).toEuclideanLin w -
            c ω‖ ^ 2 ∂μ) + (lam / 2) * ‖w‖ ^ 2 := by rfl

/-- Integrability of the matrix per-sample loss is equivalent to integrability of the vectorized
Kronecker per-sample loss under `vecEuclideanEquiv`. -/
theorem integrable_linStochTikVec_iff (W : Matrix nTarget nOut ℝ) :
    Integrable (fun ω ↦ (1 / 2 : ℝ) *
        ‖(sampleKroneckerMatrix nTarget (F (y ω) θ).ofLp).toEuclideanLin
          (vecEuclideanEquiv nTarget nOut W) - c ω‖ ^ 2) μ ↔
      Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y ω) θ) - c ω‖ ^ 2) μ := by
  simp_rw [toEuclideanLin_sampleKroneckerMatrix_vecEuclideanEquiv]

/-- Exact population equality between `linStochTikVecObj` at `vecEuclideanEquiv nTarget nOut W`
and `linStochTikMatrixObj` at `W`. -/
@[simp, grind =] theorem linStochTikVecObj_vecEuclideanEquiv (lam : ℝ)
    (W : Matrix nTarget nOut ℝ) :
    linStochTikVecObj μ F y c θ lam (vecEuclideanEquiv nTarget nOut W) =
      linStochTikMatrixObj μ F y c θ lam W := by
  simp only [linStochTikVecObj_def, linStochTikMatrixObj_def,
    toEuclideanLin_sampleKroneckerMatrix_vecEuclideanEquiv, norm_sq_vecEuclideanEquiv]

/-- Population equivalence for the `Unit × nTarget` Kronecker product formulation. -/
theorem linStochTikMatrixObj_eq_unitKronecker (lam : ℝ) (W : Matrix nTarget nOut ℝ) :
    linStochTikMatrixObj μ F y c θ lam W =
      (∫ ω, (1 / 2 : ℝ) * ‖WithLp.toLp 2
          (((Matrix.of fun (_ : Unit) j ↦ F (y ω) θ j) ⊗ₖ
              (1 : Matrix nTarget nTarget ℝ)) *ᵥ W.vec -
            fun p : Unit × nTarget ↦ c ω p.2)‖ ^ 2 ∂μ) +
        (lam / 2) * ‖WithLp.toLp 2 W.vec‖ ^ 2 := by
  simp_rw [norm_sq_unitKronecker_sub, norm_toLp_vec_sq, linStochTikMatrixObj_def]

/-- `W` globally minimizes `linStochTikMatrixObj` if and only if `vecEuclideanEquiv nTarget nOut W`
globally minimizes `linStochTikVecObj`. -/
theorem isMinOn_linStochTikMatrixObj_iff (lam : ℝ) (W : Matrix nTarget nOut ℝ) :
    IsMinOn (linStochTikMatrixObj μ F y c θ lam) Set.univ W ↔
      IsMinOn (linStochTikVecObj μ F y c θ lam) Set.univ
        (vecEuclideanEquiv nTarget nOut W) := by
  simp only [isMinOn_univ_iff]
  constructor
  · intro h w
    simpa [← linStochTikVecObj_vecEuclideanEquiv] using
      h ((vecEuclideanEquiv nTarget nOut).symm w)
  · intro h W'
    simpa [linStochTikVecObj_vecEuclideanEquiv] using
      h (vecEuclideanEquiv nTarget nOut W')

end VecEquiv
end PopulationKroneckerEquivalence

end Papers.arxiv_2109_14002

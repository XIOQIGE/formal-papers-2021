module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Snyder and Zhuoyuan Song,
   "Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition",
   arXiv:2110.08442v1 (2021-10-15), https://arxiv.org/abs/2110.08442v1.
   Original paper copyright (c) 2021 Gregory Snyder and Zhuoyuan Song, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Extended Dynamic Mode Decomposition and Data-Driven Koopman Eigenfunctions

This module formalizes Sections II-C and II-D of Gregory Snyder and Zhuoyuan Song,
"Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition"
(`arXiv:2110.08442v1`, 2021-10-15):

1. **Dictionary lifting and lifted snapshot matrices**: given a finite observable dictionary
   `θ : p → X → 𝕜`, the lifted state vector `liftState θ x`, the column-snapshot data matrix
   `edmdSnapshotCol θ xs`, and the row-snapshot observable matrix `edmdSnapshotRow θ xs`, together
   with their exact transpose duality.
2. **EDMD regression operators `A_Y` and `K_edmd`**: the column-space EDMD operator
   `edmdOperator θ xs xs' := edmdSnapshotCol θ xs' * (edmdSnapshotCol θ xs).pinv` and the
   Koopman-matrix approximation
   `edmdKoopmanMatrix θ xs xs' := (edmdSnapshotRow θ xs).pinv * edmdSnapshotRow θ xs'`, their
   conjugate-transpose and real transpose duality (converting left eigenvectors of `A_Y` into
   right eigenvectors of `K_edmd`), and exact Pythagorean Frobenius optimality for both operators.
3. **Data-driven Koopman eigenfunctions and exact invariant-subspace recovery**: the dictionary
   expansion `edmdApproxEigenfun θ ξ x := ∑ j, θ j x * ξ j`, the snapshot eigenfunction residual
   identity, the full-column-rank exact-data implication to the EDMD eigenvalue problem, the
   minimum-norm Euclidean least-squares characterization of `edmdKoopmanMatrix`, and exact
   operator and eigenfunction recovery on Koopman-invariant dictionaries (`IsKoopmanInvariantDict`).

## Main declarations

- `Papers.arxiv_2110_08442.liftState`: augmented observable vector `θ · x`.
- `Papers.arxiv_2110_08442.edmdSnapshotCol`, `Papers.arxiv_2110_08442.edmdSnapshotRow`:
  column-snapshot and row-snapshot lifted data matrices and their transpose duality.
- `Papers.arxiv_2110_08442.edmdOperator`, `Papers.arxiv_2110_08442.edmdKoopmanMatrix`:
  column-space EDMD operator `A_Y` and Koopman regression matrix `K_edmd`.
- `Papers.arxiv_2110_08442.edmdOperator_conjTranspose_eq`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_transpose_eq_edmdOperator`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_mulVec_eq_smul_iff_vecMul_edmdOperator`:
  conjugate-transpose duality, real transpose duality, and left/right eigenvector correspondence.
- `Papers.arxiv_2110_08442.frobenius_norm_sub_mul_edmdSnapshotCol_sq`,
  `Papers.arxiv_2110_08442.frobenius_norm_sub_edmdOperator_mul_le`,
  `Papers.arxiv_2110_08442.frobenius_norm_sub_edmdSnapshotRow_mul_sq`,
  `Papers.arxiv_2110_08442.frobenius_norm_sub_edmdSnapshotRow_mul_edmdKoopmanMatrix_le`:
  Pythagorean Frobenius decompositions and optimality of `edmdOperator` and `edmdKoopmanMatrix`.
- `Papers.arxiv_2110_08442.edmdApproxEigenfun`,
  `Papers.arxiv_2110_08442.edmdApproxEigenfun_snapshot_residual`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_mulVec_of_residual_eq_zero`: approximate Koopman
  eigenfunctions, snapshot residual equation, and exact-data reduction.
- `Papers.arxiv_2110_08442.existsUnique_isLeastSquaresSol_edmdKoopmanMatrix`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_eigenvector_residual_eq`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_eigenvector_residual_eq_zero_iff`: minimum-norm
  Euclidean least-squares and range-projection characterization.
- `Papers.arxiv_2110_08442.IsKoopmanInvariantDict`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_eq_of_isKoopmanInvariantDict`,
  `Papers.arxiv_2110_08442.edmdApproxEigenfun_comp_eq_smul_of_eigenvector`: exact Koopman matrix and
  eigenfunction recovery on finite-dimensional Koopman-invariant observable dictionaries.

## Source correspondence

- Section II-C, Eq. (24): `liftState`, `edmdSnapshotCol`, `edmdSnapshotRow`,
  `edmdSnapshotCol_transpose`, `edmdSnapshotRow_transpose`.
- Section II-C, Eq. (26): `edmdOperator`, `frobenius_norm_sub_mul_edmdSnapshotCol_sq`,
  `frobenius_norm_sub_edmdOperator_mul_le`.
- Section II-D, Eq. (27): `edmdApproxEigenfun`, `edmdApproxEigenfun_eq_dotProduct`,
  `edmdSnapshotRow_mulVec`.
- Section II-D, Eqs. (28)–(29): `edmdApproxEigenfun_snapshot_residual`,
  `edmdApproxEigenfun_snapshot_eq_iff`.
- Section II-D, Eq. (30): `edmdKoopmanMatrix`, `edmdKoopmanMatrix_transpose_eq_edmdOperator`,
  `edmdKoopmanMatrix_mulVec_eq_smul_iff_vecMul_edmdOperator`,
  `edmdOperator_conjTranspose_eq`, `frobenius_norm_sub_edmdSnapshotRow_mul_sq`,
  `frobenius_norm_sub_edmdSnapshotRow_mul_edmdKoopmanMatrix_le`,
  `edmdKoopmanMatrix_mulVec_of_residual_eq_zero`,
  `existsUnique_isLeastSquaresSol_edmdKoopmanMatrix`,
  `edmdKoopmanMatrix_eigenvector_residual_eq`,
  `edmdKoopmanMatrix_eigenvector_residual_eq_zero_iff`,
  `IsKoopmanInvariantDict`, `edmdKoopmanMatrix_eq_of_isKoopmanInvariantDict`,
  `edmdApproxEigenfun_comp_eq_smul_of_eigenvector`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2110_08442

/-! ### Dictionary lifting and snapshot matrices -/

section SnapshotMatrices

variable {X p s 𝕜 : Type*}

/-- The augmented observable state vector `liftState θ x : p → 𝕜` obtained by evaluating a
dictionary of observables `θ : p → X → 𝕜` at a state `x : X`. -/
@[expose, nolint defsWithUnderscore]
def liftState (θ : p → X → 𝕜) (x : X) : p → 𝕜 :=
  fun j ↦ θ j x

/-- Definitional formula for `liftState`. -/
theorem liftState_def (θ : p → X → 𝕜) (x : X) :
    liftState θ x = fun j ↦ θ j x := rfl

@[simp, grind =]
theorem liftState_apply (θ : p → X → 𝕜) (x : X) (j : p) :
    liftState θ x j = θ j x := rfl

/-- The column-snapshot lifted data matrix `edmdSnapshotCol θ xs : Matrix p s 𝕜` whose `k`-th
column is the lifted observable vector `liftState θ (xs k)`. -/
@[expose, nolint defsWithUnderscore]
def edmdSnapshotCol (θ : p → X → 𝕜) (xs : s → X) : Matrix p s 𝕜 :=
  Matrix.of fun j k ↦ θ j (xs k)

/-- Definitional formula for `edmdSnapshotCol`. -/
theorem edmdSnapshotCol_def (θ : p → X → 𝕜) (xs : s → X) :
    edmdSnapshotCol θ xs = Matrix.of fun j k ↦ θ j (xs k) := rfl

@[simp, grind =]
theorem edmdSnapshotCol_apply (θ : p → X → 𝕜) (xs : s → X) (j : p) (k : s) :
    edmdSnapshotCol θ xs j k = θ j (xs k) := rfl

/-- The row-snapshot observable matrix `edmdSnapshotRow θ xs : Matrix s p 𝕜` whose `k`-th row
records the dictionary observables evaluated at the `k`-th snapshot `xs k`. -/
@[expose, nolint defsWithUnderscore]
def edmdSnapshotRow (θ : p → X → 𝕜) (xs : s → X) : Matrix s p 𝕜 :=
  Matrix.of fun k j ↦ θ j (xs k)

/-- Definitional formula for `edmdSnapshotRow`. -/
theorem edmdSnapshotRow_def (θ : p → X → 𝕜) (xs : s → X) :
    edmdSnapshotRow θ xs = Matrix.of fun k j ↦ θ j (xs k) := rfl

@[simp, grind =]
theorem edmdSnapshotRow_apply (θ : p → X → 𝕜) (xs : s → X) (k : s) (j : p) :
    edmdSnapshotRow θ xs k j = θ j (xs k) := rfl

/-- The transpose of the column-snapshot lifted data matrix is the row-snapshot observable
matrix. -/
@[simp, grind =]
theorem edmdSnapshotCol_transpose (θ : p → X → 𝕜) (xs : s → X) :
    (edmdSnapshotCol θ xs)ᵀ = edmdSnapshotRow θ xs := rfl

/-- The transpose of the row-snapshot observable matrix is the column-snapshot lifted data
matrix. -/
@[simp, grind =]
theorem edmdSnapshotRow_transpose (θ : p → X → 𝕜) (xs : s → X) :
    (edmdSnapshotRow θ xs)ᵀ = edmdSnapshotCol θ xs := rfl

/-- Evaluating a column of `edmdSnapshotCol θ xs` recovers the lifted state `liftState θ (xs k)`. -/
theorem edmdSnapshotCol_col (θ : p → X → 𝕜) (xs : s → X) (k : s) :
    (fun j ↦ edmdSnapshotCol θ xs j k) = liftState θ (xs k) := rfl

/-- Evaluating a row of `edmdSnapshotRow θ xs` recovers the lifted state `liftState θ (xs k)`. -/
theorem edmdSnapshotRow_row (θ : p → X → 𝕜) (xs : s → X) (k : s) :
    edmdSnapshotRow θ xs k = liftState θ (xs k) := rfl

end SnapshotMatrices

/-! ### EDMD regression operators and transpose duality -/

section RegressionOperators

variable {X p s 𝕜 : Type*} [RCLike 𝕜] [Fintype p] [Fintype s]

/-- The column-space EDMD regression operator `A_Y = Y' Y⁺ : Matrix p p 𝕜` mapping lifted
column snapshots `edmdSnapshotCol θ xs` to `edmdSnapshotCol θ xs'`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edmdOperator (θ : p → X → 𝕜) (xs xs' : s → X) : Matrix p p 𝕜 :=
  edmdSnapshotCol θ xs' * (edmdSnapshotCol θ xs).pinv

/-- Definitional formula for `edmdOperator`. -/
theorem edmdOperator_def (θ : p → X → 𝕜) (xs xs' : s → X) :
    edmdOperator θ xs xs' = edmdSnapshotCol θ xs' * (edmdSnapshotCol θ xs).pinv := rfl

/-- The Koopman-matrix EDMD approximation `K_edmd = Θ(X)⁺ Θ(X') : Matrix p p 𝕜` obtained from
row-snapshot observable matrices. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edmdKoopmanMatrix (θ : p → X → 𝕜) (xs xs' : s → X) : Matrix p p 𝕜 :=
  (edmdSnapshotRow θ xs).pinv * edmdSnapshotRow θ xs'

/-- Definitional formula for `edmdKoopmanMatrix`. -/
theorem edmdKoopmanMatrix_def (θ : p → X → 𝕜) (xs xs' : s → X) :
    edmdKoopmanMatrix θ xs xs' = (edmdSnapshotRow θ xs).pinv * edmdSnapshotRow θ xs' := rfl

/-- Conjugate-transpose duality over `𝕜 ∈ {ℝ, ℂ}`: the adjoint of the column-space EDMD operator
`A_Y = Y' Y⁺` equals `(Yᴴ)⁺ (Y')ᴴ`. -/
theorem edmdOperator_conjTranspose_eq (θ : p → X → 𝕜) (xs xs' : s → X) :
    (edmdOperator θ xs xs')ᴴ =
      (edmdSnapshotCol θ xs)ᴴ.pinv * (edmdSnapshotCol θ xs')ᴴ := by
  rw [edmdOperator_def, Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose]

/-- Over `ℝ`, the transpose of the Koopman-matrix EDMD approximation `K_edmd = Θ(X)⁺ Θ(X')`
equals the column-space EDMD operator `A_Y = Y' Y⁺`. -/
theorem edmdKoopmanMatrix_transpose_eq_edmdOperator
    (θ : p → X → ℝ) (xs xs' : s → X) :
    (edmdKoopmanMatrix θ xs xs')ᵀ = edmdOperator θ xs xs' := by
  have hconj (A : Matrix p s ℝ) : Aᴴ = Aᵀ := by
    ext i j
    simp
  have hconj' (A : Matrix s p ℝ) : Aᴴ = Aᵀ := by
    ext i j
    simp
  have hpinv : (edmdSnapshotRow θ xs).pinvᵀ = (edmdSnapshotCol θ xs).pinv := by
    calc (edmdSnapshotRow θ xs).pinvᵀ
        = (edmdSnapshotRow θ xs).pinvᴴ := (hconj _).symm
      _ = (edmdSnapshotRow θ xs)ᴴ.pinv := (Matrix.pinv_conjTranspose _).symm
      _ = (edmdSnapshotRow θ xs)ᵀ.pinv := by rw [hconj']
      _ = (edmdSnapshotCol θ xs).pinv := rfl
  rw [edmdKoopmanMatrix_def, Matrix.transpose_mul, edmdSnapshotRow_transpose, hpinv,
    edmdOperator_def]

/-- Over `ℝ`, right eigenvectors of the EDMD Koopman matrix `K_edmd` coincide with left
eigenvectors of the column-space EDMD operator `A_Y` with the same eigenvalue. -/
theorem edmdKoopmanMatrix_mulVec_eq_smul_iff_vecMul_edmdOperator
    (θ : p → X → ℝ) (xs xs' : s → X) (lam : ℝ) (ξ : p → ℝ) :
    edmdKoopmanMatrix θ xs xs' *ᵥ ξ = lam • ξ ↔
      ξ ᵥ* edmdOperator θ xs xs' = lam • ξ := by
  rw [← edmdKoopmanMatrix_transpose_eq_edmdOperator θ xs xs', Matrix.vecMul_transpose]

end RegressionOperators

/-! ### Frobenius optimality of `edmdOperator` and `edmdKoopmanMatrix` -/

section FrobeniusOptimality

variable {X p s 𝕜 : Type*} [RCLike 𝕜] [Fintype p] [Fintype s]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_col_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq : ((∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
      ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sub_mul_sq_of_left_pinv {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m 𝕜) (B : Matrix l n 𝕜)
    (M : Matrix m n 𝕜) :
    ‖B - A * M‖ ^ 2 =
      ‖B - A * (A.pinv * B)‖ ^ 2 + ‖A * (M - A.pinv * B)‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_eq_sum_col_sq, frobenius_norm_sq_eq_sum_col_sq,
    frobenius_norm_sq_eq_sum_col_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let bj : EuclideanSpace 𝕜 l := WithLp.toLp 2 (fun i ↦ B i j)
  let mj : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun i ↦ M i j)
  have hcol1 : WithLp.toLp 2 (fun i ↦ (B - A * M) i j) = -(A.toEuclideanLin mj - bj) := by
    ext i
    simp [bj, mj, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
      dotProduct]
  have hcol2 : WithLp.toLp 2 (fun i ↦ (B - A * (A.pinv * B)) i j) =
      (1 - A * A.pinv).toEuclideanLin bj := by
    ext i
    have hmul : (A * (A.pinv * B)) i j = ((A * A.pinv) *ᵥ bj.ofLp) i := by
      rw [← Matrix.mul_assoc]
      rfl
    simp only [WithLp.ofLp_toLp, Matrix.sub_apply, hmul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rfl
  have hcol3 : WithLp.toLp 2 (fun i ↦ (A * (M - A.pinv * B)) i j) =
      A.toEuclideanLin (mj - A.pinv.toEuclideanLin bj) := by
    ext i
    have hmul : (A * (M - A.pinv * B)) i j =
        (A *ᵥ mj.ofLp) i - (A *ᵥ (A.pinv *ᵥ bj.ofLp)) i := by
      rw [Matrix.mul_sub, Matrix.sub_apply, ← Matrix.mul_assoc]
      simp only [Matrix.mulVec_mulVec]
      rfl
    simp only [hmul, map_sub, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hcol1, hcol2, hcol3, norm_neg, Matrix.norm_toEuclideanLin_sub_sq_eq_pinv A bj mj, add_comm]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius decomposition for `edmdKoopmanMatrix`.** For every candidate matrix
`M : Matrix p p 𝕜`, the squared Frobenius residual `‖Θ(X') - Θ(X) M‖_F ^ 2` splits orthogonally
around `edmdKoopmanMatrix θ xs xs'`. -/
theorem frobenius_norm_sub_edmdSnapshotRow_mul_sq
    (θ : p → X → 𝕜) (xs xs' : s → X) (M : Matrix p p 𝕜) :
    ‖edmdSnapshotRow θ xs' - edmdSnapshotRow θ xs * M‖ ^ 2 =
      ‖edmdSnapshotRow θ xs' - edmdSnapshotRow θ xs * edmdKoopmanMatrix θ xs xs'‖ ^ 2 +
        ‖edmdSnapshotRow θ xs * (M - edmdKoopmanMatrix θ xs xs')‖ ^ 2 := by
  rw [edmdKoopmanMatrix_def]
  exact frobenius_norm_sub_mul_sq_of_left_pinv (edmdSnapshotRow θ xs) (edmdSnapshotRow θ xs') M

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `edmdKoopmanMatrix`.** The EDMD Koopman matrix
`K_edmd = Θ(X)⁺ Θ(X')` minimizes `‖Θ(X') - Θ(X) M‖_F` over all `M : Matrix p p 𝕜`. -/
theorem frobenius_norm_sub_edmdSnapshotRow_mul_edmdKoopmanMatrix_le
    (θ : p → X → 𝕜) (xs xs' : s → X) (M : Matrix p p 𝕜) :
    ‖edmdSnapshotRow θ xs' - edmdSnapshotRow θ xs * edmdKoopmanMatrix θ xs xs'‖ ≤
      ‖edmdSnapshotRow θ xs' - edmdSnapshotRow θ xs * M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_edmdSnapshotRow_mul_sq θ xs xs' M]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius decomposition for `edmdOperator`.** For every candidate operator
`M : Matrix p p 𝕜`, the squared Frobenius residual `‖Y' - M Y‖_F ^ 2` splits orthogonally around
`edmdOperator θ xs xs'`. -/
theorem frobenius_norm_sub_mul_edmdSnapshotCol_sq
    (θ : p → X → 𝕜) (xs xs' : s → X) (M : Matrix p p 𝕜) :
    ‖edmdSnapshotCol θ xs' - M * edmdSnapshotCol θ xs‖ ^ 2 =
      ‖edmdSnapshotCol θ xs' - edmdOperator θ xs xs' * edmdSnapshotCol θ xs‖ ^ 2 +
        ‖(M - edmdOperator θ xs xs') * edmdSnapshotCol θ xs‖ ^ 2 := by
  have h1 : ‖edmdSnapshotCol θ xs' - M * edmdSnapshotCol θ xs‖ =
      ‖(edmdSnapshotCol θ xs')ᴴ - (edmdSnapshotCol θ xs)ᴴ * Mᴴ‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have h2 : ‖edmdSnapshotCol θ xs' - edmdOperator θ xs xs' * edmdSnapshotCol θ xs‖ =
      ‖(edmdSnapshotCol θ xs')ᴴ -
        (edmdSnapshotCol θ xs)ᴴ * ((edmdSnapshotCol θ xs)ᴴ.pinv * (edmdSnapshotCol θ xs')ᴴ)‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      edmdOperator_conjTranspose_eq]
  have h3 : ‖(M - edmdOperator θ xs xs') * edmdSnapshotCol θ xs‖ =
      ‖(edmdSnapshotCol θ xs)ᴴ *
        (Mᴴ - (edmdSnapshotCol θ xs)ᴴ.pinv * (edmdSnapshotCol θ xs')ᴴ)‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      edmdOperator_conjTranspose_eq]
  rw [h1, h2, h3]
  exact frobenius_norm_sub_mul_sq_of_left_pinv (edmdSnapshotCol θ xs)ᴴ (edmdSnapshotCol θ xs')ᴴ Mᴴ

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `edmdOperator`.** The column-space EDMD operator `A_Y = Y' Y⁺`
minimizes `‖Y' - M Y‖_F` over all `M : Matrix p p 𝕜`. -/
theorem frobenius_norm_sub_edmdOperator_mul_le
    (θ : p → X → 𝕜) (xs xs' : s → X) (M : Matrix p p 𝕜) :
    ‖edmdSnapshotCol θ xs' - edmdOperator θ xs xs' * edmdSnapshotCol θ xs‖ ≤
      ‖edmdSnapshotCol θ xs' - M * edmdSnapshotCol θ xs‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_mul_edmdSnapshotCol_sq θ xs xs' M]
  exact le_add_of_nonneg_right (sq_nonneg _)

end FrobeniusOptimality

/-! ### Approximating Koopman eigenfunctions from data -/

section ApproxEigenfunctions

variable {X p s 𝕜 : Type*} [Fintype p]

/-- The dictionary expansion `edmdApproxEigenfun θ ξ x = ∑ j, θ j x * ξ j` approximating a
Koopman eigenfunction from observable dictionary `θ : p → X → 𝕜` and coefficient vector
`ξ : p → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
def edmdApproxEigenfun [Semiring 𝕜] (θ : p → X → 𝕜) (ξ : p → 𝕜) (x : X) : 𝕜 :=
  ∑ j : p, θ j x * ξ j

/-- Definitional formula for `edmdApproxEigenfun`. -/
theorem edmdApproxEigenfun_def [Semiring 𝕜] (θ : p → X → 𝕜) (ξ : p → 𝕜) (x : X) :
    edmdApproxEigenfun θ ξ x = ∑ j : p, θ j x * ξ j := rfl

/-- The dictionary expansion `edmdApproxEigenfun θ ξ x` equals the dot product
`liftState θ x ⬝ᵥ ξ`. -/
theorem edmdApproxEigenfun_eq_dotProduct [Semiring 𝕜] (θ : p → X → 𝕜) (ξ : p → 𝕜) (x : X) :
    edmdApproxEigenfun θ ξ x = liftState θ x ⬝ᵥ ξ := rfl

/-- Applying the row-snapshot observable matrix `edmdSnapshotRow θ xs` to `ξ` evaluates the
approximate eigenfunction `edmdApproxEigenfun θ ξ` at every snapshot `xs k`. -/
@[simp, grind =]
theorem edmdSnapshotRow_mulVec [Semiring 𝕜] (θ : p → X → 𝕜) (xs : s → X) (ξ : p → 𝕜) :
    edmdSnapshotRow θ xs *ᵥ ξ = fun k ↦ edmdApproxEigenfun θ ξ (xs k) := by
  ext k
  rfl

/-- **Snapshot eigenfunction residual identity.** The snapshot discrepancy
`k ↦ lam * φ(xs k) - φ(xs' k)` equals `(lam • Θ(X) - Θ(X')) *ᵥ ξ`. -/
theorem edmdApproxEigenfun_snapshot_residual [CommRing 𝕜]
    (θ : p → X → 𝕜) (xs xs' : s → X) (lam : 𝕜) (ξ : p → 𝕜) :
    (fun k ↦ lam * edmdApproxEigenfun θ ξ (xs k) - edmdApproxEigenfun θ ξ (xs' k)) =
      (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ xs') *ᵥ ξ := by
  ext k
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- The snapshot eigenfunction equation `lam * φ(xs k) = φ(xs' k)` holds for every snapshot `k`
if and only if `(lam • Θ(X) - Θ(X')) *ᵥ ξ = 0`. -/
theorem edmdApproxEigenfun_snapshot_eq_iff [CommRing 𝕜]
    (θ : p → X → 𝕜) (xs xs' : s → X) (lam : 𝕜) (ξ : p → 𝕜) :
    (∀ k : s, lam * edmdApproxEigenfun θ ξ (xs k) = edmdApproxEigenfun θ ξ (xs' k)) ↔
      (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ xs') *ᵥ ξ = 0 := by
  rw [← edmdApproxEigenfun_snapshot_residual, funext_iff]
  simp [sub_eq_zero]

/-- A finite dictionary of observables `θ : p → X → 𝕜` is *Koopman-invariant* under discrete-time
dynamics `f : X → X` with finite-dimensional Koopman matrix `K : Matrix p p 𝕜` if every
time-shifted observable `θ j ∘ f` lies in the span of `θ` with coordinates given by the `j`-th
column of `K`: `θ j (f x) = ∑ l, θ l x * K l j`. -/
@[expose, nolint defsWithUnderscore]
def IsKoopmanInvariantDict [Semiring 𝕜] (f : X → X) (θ : p → X → 𝕜)
    (K : Matrix p p 𝕜) : Prop :=
  ∀ x j, θ j (f x) = ∑ l : p, θ l x * K l j

/-- Definitional characterization of `IsKoopmanInvariantDict`. -/
theorem isKoopmanInvariantDict_def [Semiring 𝕜] (f : X → X) (θ : p → X → 𝕜) (K : Matrix p p 𝕜) :
    IsKoopmanInvariantDict f θ K ↔ ∀ x j, θ j (f x) = ∑ l : p, θ l x * K l j := Iff.rfl

/-- Simplification characterization of `IsKoopmanInvariantDict`. -/
@[simp, grind =]
theorem isKoopmanInvariantDict_iff [Semiring 𝕜] {f : X → X} {θ : p → X → 𝕜} {K : Matrix p p 𝕜} :
    IsKoopmanInvariantDict f θ K ↔ ∀ x j, θ j (f x) = ∑ l : p, θ l x * K l j := Iff.rfl

/-- On a Koopman-invariant dictionary with matrix `K`, the time-shifted row-snapshot matrix equals
`edmdSnapshotRow θ xs * K`. -/
theorem edmdSnapshotRow_comp_eq_mul [Semiring 𝕜] {f : X → X} {θ : p → X → 𝕜} {K : Matrix p p 𝕜}
    (hinv : IsKoopmanInvariantDict f θ K) (xs : s → X) :
    edmdSnapshotRow θ (f ∘ xs) = edmdSnapshotRow θ xs * K := by
  ext k j
  simp only [edmdSnapshotRow_apply, Function.comp_apply, Matrix.mul_apply]
  exact hinv (xs k) j

/-- On a Koopman-invariant dictionary with matrix `K`, the Koopman composition action on any
dictionary expansion `edmdApproxEigenfun θ ξ` is represented by matrix-vector multiplication
`K *ᵥ ξ`. -/
theorem edmdApproxEigenfun_comp_eq [Semiring 𝕜] {f : X → X} {θ : p → X → 𝕜} {K : Matrix p p 𝕜}
    (hinv : IsKoopmanInvariantDict f θ K) (ξ : p → 𝕜) (x : X) :
    edmdApproxEigenfun θ ξ (f x) = edmdApproxEigenfun θ (K *ᵥ ξ) x := by
  simp only [edmdApproxEigenfun_def, hinv x, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end ApproxEigenfunctions

/-! ### Exact-data reduction, least-squares characterization, and invariant subspaces -/

section ExactRecovery

variable {X p s 𝕜 : Type*} [RCLike 𝕜] [Fintype p] [Fintype s]

private lemma pinv_mul_self_of_mulVec_injective [DecidableEq p] {A : Matrix s p 𝕜}
    (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hunit : IsUnit (Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

/-- **Exact-data reduction to the EDMD eigenvalue equation.** If
`(lam • Θ(X) - Θ(X')) *ᵥ ξ = 0` and `Θ(X)` has injective `mulVec` (full column rank), then
`lam • ξ = edmdKoopmanMatrix θ xs xs' *ᵥ ξ`. -/
theorem edmdKoopmanMatrix_mulVec_of_residual_eq_zero
    {θ : p → X → 𝕜} {xs xs' : s → X} {lam : 𝕜} {ξ : p → 𝕜}
    (hres : (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ xs') *ᵥ ξ = 0)
    (hinj : Function.Injective (edmdSnapshotRow θ xs).mulVec) :
    lam • ξ = edmdKoopmanMatrix θ xs xs' *ᵥ ξ := by
  classical
  have hmul : edmdSnapshotRow θ xs *ᵥ (lam • ξ) = edmdSnapshotRow θ xs' *ᵥ ξ := by
    rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec]
    exact sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec] using hres)
  have hpinv : (edmdSnapshotRow θ xs).pinv * edmdSnapshotRow θ xs = 1 :=
    pinv_mul_self_of_mulVec_injective hinj
  calc lam • ξ
      = (1 : Matrix p p 𝕜) *ᵥ (lam • ξ) := (Matrix.one_mulVec _).symm
    _ = ((edmdSnapshotRow θ xs).pinv * edmdSnapshotRow θ xs) *ᵥ (lam • ξ) := by rw [hpinv]
    _ = (edmdSnapshotRow θ xs).pinv *ᵥ (edmdSnapshotRow θ xs *ᵥ (lam • ξ)) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (edmdSnapshotRow θ xs).pinv *ᵥ (edmdSnapshotRow θ xs' *ᵥ ξ) := by rw [hmul]
    _ = edmdKoopmanMatrix θ xs xs' *ᵥ ξ := by
        rw [Matrix.mulVec_mulVec, edmdKoopmanMatrix_def]

/-- **Minimum-norm least-squares characterization of `edmdKoopmanMatrix`.** For every coefficient
vector `ξ : p → 𝕜`, `WithLp.toLp 2 (edmdKoopmanMatrix θ xs xs' *ᵥ ξ)` is the unique minimum-norm
Euclidean least-squares minimizer of `Θ(X) w ≈ Θ(X') ξ`. -/
theorem existsUnique_isLeastSquaresSol_edmdKoopmanMatrix [DecidableEq p]
    (θ : p → X → 𝕜) (xs xs' : s → X) (ξ : p → 𝕜) :
    let b : EuclideanSpace 𝕜 s := WithLp.toLp 2 (edmdSnapshotRow θ xs' *ᵥ ξ)
    let x₀ : EuclideanSpace 𝕜 p := WithLp.toLp 2 (edmdKoopmanMatrix θ xs xs' *ᵥ ξ)
    (edmdSnapshotRow θ xs).IsLeastSquaresSol b x₀ ∧
      (∀ y : EuclideanSpace 𝕜 p, (edmdSnapshotRow θ xs).IsLeastSquaresSol b y → ‖x₀‖ ≤ ‖y‖) ∧
      ∀ z : EuclideanSpace 𝕜 p,
        ((edmdSnapshotRow θ xs).IsLeastSquaresSol b z ∧
          ∀ y : EuclideanSpace 𝕜 p, (edmdSnapshotRow θ xs).IsLeastSquaresSol b y → ‖z‖ ≤ ‖y‖) →
        z = x₀ := by
  classical
  intro b x₀
  have hx₀ : x₀ = (edmdSnapshotRow θ xs).pinv.toEuclideanLin b := by
    ext i
    simp only [x₀, b, edmdKoopmanMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  obtain ⟨u, -, hu_uniq⟩ :=
    Matrix.existsUnique_isLeastSquaresSol_norm_eq (edmdSnapshotRow θ xs) b
  have hpinv_ls : (edmdSnapshotRow θ xs).IsLeastSquaresSol b x₀ :=
    hx₀ ▸ Matrix.isLeastSquaresSol_pinv (edmdSnapshotRow θ xs) b
  have hpinv_min : ∀ y : EuclideanSpace 𝕜 p,
      (edmdSnapshotRow θ xs).IsLeastSquaresSol b y → ‖x₀‖ ≤ ‖y‖ := fun y hy ↦
    hx₀ ▸ Matrix.norm_pinv_toEuclideanLin_le hy
  have hu_eq : u = x₀ := (hu_uniq x₀ ⟨hpinv_ls, hpinv_min⟩).symm
  exact ⟨hpinv_ls, hpinv_min, fun z hz ↦ (hu_uniq z hz).trans hu_eq⟩

/-- **Range-projection residual identity for EDMD eigenvectors.** Whenever
`edmdKoopmanMatrix θ xs xs' *ᵥ ξ = lam • ξ`, the snapshot residual `(lam • Θ(X) - Θ(X')) *ᵥ ξ`
equals `-(1 - Θ(X) Θ(X)⁺) *ᵥ (Θ(X') *ᵥ ξ)`. -/
theorem edmdKoopmanMatrix_eigenvector_residual_eq [DecidableEq s]
    {θ : p → X → 𝕜} {xs xs' : s → X} {lam : 𝕜} {ξ : p → 𝕜}
    (heig : edmdKoopmanMatrix θ xs xs' *ᵥ ξ = lam • ξ) :
    (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ xs') *ᵥ ξ =
      -(1 - edmdSnapshotRow θ xs * (edmdSnapshotRow θ xs).pinv) *ᵥ
        (edmdSnapshotRow θ xs' *ᵥ ξ) := by
  have hlam : (lam • edmdSnapshotRow θ xs) *ᵥ ξ =
      (edmdSnapshotRow θ xs * (edmdSnapshotRow θ xs).pinv) *ᵥ (edmdSnapshotRow θ xs' *ᵥ ξ) := by
    calc (lam • edmdSnapshotRow θ xs) *ᵥ ξ
        = edmdSnapshotRow θ xs *ᵥ (lam • ξ) := by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
      _ = edmdSnapshotRow θ xs *ᵥ (edmdKoopmanMatrix θ xs xs' *ᵥ ξ) := by rw [heig]
      _ = (edmdSnapshotRow θ xs * (edmdSnapshotRow θ xs).pinv) *ᵥ
            (edmdSnapshotRow θ xs' *ᵥ ξ) := by
          rw [edmdKoopmanMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.sub_mulVec, hlam, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, neg_sub]

/-- **Exact consistency criterion for EDMD eigenvectors.** For any eigenvector
`edmdKoopmanMatrix θ xs xs' *ᵥ ξ = lam • ξ`, the exact snapshot eigenfunction equation
`(lam • Θ(X) - Θ(X')) *ᵥ ξ = 0` holds if and only if `Θ(X') *ᵥ ξ` lies in the column space of
`Θ(X)`. -/
theorem edmdKoopmanMatrix_eigenvector_residual_eq_zero_iff
    {θ : p → X → 𝕜} {xs xs' : s → X} {lam : 𝕜} {ξ : p → 𝕜}
    (heig : edmdKoopmanMatrix θ xs xs' *ᵥ ξ = lam • ξ) :
    (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ xs') *ᵥ ξ = 0 ↔
      ∃ w : p → 𝕜, edmdSnapshotRow θ xs *ᵥ w = edmdSnapshotRow θ xs' *ᵥ ξ := by
  classical
  have hproj : (edmdSnapshotRow θ xs * (edmdSnapshotRow θ xs).pinv) *ᵥ
      (edmdSnapshotRow θ xs' *ᵥ ξ) = (lam • edmdSnapshotRow θ xs) *ᵥ ξ := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← heig, edmdKoopmanMatrix_def,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hinner := (Matrix.isMoorePenroseInverse_pinv (edmdSnapshotRow θ xs)).isInnerInverse
  rw [hinner.exists_mulVec_eq_iff, Matrix.mulVec_mulVec, hproj, Matrix.sub_mulVec, sub_eq_zero]

/-- **Exact EDMD recovery on a Koopman-invariant dictionary.** If `θ` is Koopman-invariant under
`f` with matrix `K` and the snapshot observable matrix `Θ(X)` has full column rank (injective
`mulVec`), then `edmdKoopmanMatrix θ xs (f ∘ xs) = K`. -/
theorem edmdKoopmanMatrix_eq_of_isKoopmanInvariantDict
    {f : X → X} {θ : p → X → 𝕜} {K : Matrix p p 𝕜} {xs : s → X}
    (hinv : IsKoopmanInvariantDict f θ K)
    (hinj : Function.Injective (edmdSnapshotRow θ xs).mulVec) :
    edmdKoopmanMatrix θ xs (f ∘ xs) = K := by
  classical
  rw [edmdKoopmanMatrix_def, edmdSnapshotRow_comp_eq_mul hinv xs, ← Matrix.mul_assoc,
    pinv_mul_self_of_mulVec_injective hinj, Matrix.one_mul]

/-- **Exact Koopman eigenfunction recovery from EDMD.** If `θ` is Koopman-invariant under `f`
with matrix `K`, `Θ(X)` has injective `mulVec`, and `ξ` is an eigenvector of
`edmdKoopmanMatrix θ xs (f ∘ xs)` with eigenvalue `lam`, then `edmdApproxEigenfun θ ξ` is an
exact Koopman eigenfunction of `f` on the entire state space `X`. -/
theorem edmdApproxEigenfun_comp_eq_smul_of_eigenvector
    {f : X → X} {θ : p → X → 𝕜} {K : Matrix p p 𝕜} {xs : s → X} {lam : 𝕜} {ξ : p → 𝕜}
    (hinv : IsKoopmanInvariantDict f θ K)
    (hinj : Function.Injective (edmdSnapshotRow θ xs).mulVec)
    (heig : edmdKoopmanMatrix θ xs (f ∘ xs) *ᵥ ξ = lam • ξ) (x : X) :
    edmdApproxEigenfun θ ξ (f x) = lam * edmdApproxEigenfun θ ξ x := by
  have hK : K *ᵥ ξ = lam • ξ := by
    rwa [← edmdKoopmanMatrix_eq_of_isKoopmanInvariantDict hinv hinj]
  rw [edmdApproxEigenfun_comp_eq hinv ξ x, hK, edmdApproxEigenfun_def, edmdApproxEigenfun_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end ExactRecovery

end Papers.arxiv_2110_08442

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudam Surasinghe, Erik M. Bollt,
   "Randomized Projection Learning Method for Dynamic Mode Decomposition", arXiv:2110.01718 (v1),
   https://arxiv.org/abs/2110.01718, DOI: https://doi.org/10.3390/math9212803. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Exact Dynamic Mode Decomposition and Separable Modal Factorization

This module formalizes the Exact Dynamic Mode Decomposition (Exact DMD) operator, its Frobenius
least-squares optimality and minimum-norm uniqueness, the spectral Vandermonde factorization, and
the separable `sech`-modal snapshot factorization from Surasinghe and Bollt
(`arXiv:2110.01718v1`, Section 2.2 and Section 4.2).

## Main declarations

- `exactDMD`: the Exact DMD matrix `Y * X.pinv`.
- `IsLeftMatrixLeastSquaresSol`: left-multiplication Frobenius least-squares minimizers
  `‖K * X - Y‖`.
- `isLeftMatrixLeastSquaresSol_iff_conjTranspose`, `frobenius_norm_mul_sub_sq_eq_sum_col`,
  `isLeftMatrixLeastSquaresSol_iff_sum_col`: transpose duality and column-wise least-squares
  equivalence.
- `frobenius_norm_mul_sub_sq_eq_exactDMD`, `isLeftMatrixLeastSquaresSol_exactDMD`,
  `frobenius_norm_sq_eq_exactDMD_add`, `existsUnique_minNorm_isLeftMatrixLeastSquaresSol`:
  Pythagorean residual splitting and unique minimum-Frobenius-norm optimality of `exactDMD X Y`.
- `vandermondeRect`, `isUnit_vandermondeRect_of_injective`, `rank_vandermondeRect_of_injective`,
  `pinv_mul_of_full_rank`, `exactDMD_of_spectral_factorization`,
  `erratum_spectral_factorization_col_indep_and_rank`: rectangular Vandermonde matrices,
  full-rank reverse-order pseudoinverse law, spectral DMD eigenpair recovery, and Vandermonde
  counterexamples for reduced-mode column dependence (`r < M`) and rank-deficient modes `Φ`.
- `sechModeAmplitude`, `sechModeMatrix`, `sechSnapshotX`, `sechSnapshotY`, `sechSnapshotX_eq_mul`,
  `sechSnapshotY_eq_mul`, `rank_sechSnapshotX_le`, `range_sechSnapshotY_le_range_sechSnapshotX`:
  separable spatial-temporal `sech`-mode factorization, rank bound, and range inclusion.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.01718v1`, Section 2.2 and
Section 4.2):

- Eq. (7) (`main.tex:218–228`): `exactDMD`, `IsLeftMatrixLeastSquaresSol`,
  `frobenius_norm_mul_sub_sq_eq_sum_col`, `isLeftMatrixLeastSquaresSol_exactDMD`,
  `existsUnique_minNorm_isLeftMatrixLeastSquaresSol`.
- Eq. (8), Eq. (9) (`main.tex:229–238`): `vandermondeRect`,
  `rank_vandermondeRect_of_injective`, `pinv_mul_of_full_rank`,
  `exactDMD_eq_mul_diagonal_mul_pinv_of_spectral_factorization`,
  `exactDMD_of_spectral_factorization`, `exactDMD_mulVec_col_of_spectral_factorization`.
- Eq. (14) (`main.tex:450–482`): `sechModeAmplitude`, `sechModeMatrix`,
  `sechSnapshotX`, `sechSnapshotY`, `sechSnapshotX_eq_mul`, `sechSnapshotY_eq_mul`,
  `rank_sechSnapshotX_le`, `range_sechSnapshotY_le_range_sechSnapshotX`,
  `sechSnapshot_twenty_mode_witness`.

## Formalization notes

- In Section 2.2 (`main.tex:237–238`), when `r < M` (`r << M`), `X = Φ * T` has rank at most `r < M`
  so its `M` columns cannot be linearly independent (`¬ Function.Injective (Φ * T).mulVec`), and
  distinct Vandermonde nodes `lam` with `r ≤ M` alone do not imply
  `exactDMD X Y = Φ * Matrix.diagonal lam * T * T.pinv * Φ.pinv` without full column rank of `Φ`;
  witnessed by `erratum_spectral_factorization_col_indep_and_rank`.
-/

noncomputable section

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2110_01718

/-! ### 1. Exact DMD operator and left Frobenius matrix least squares -/

section ExactDMDDefs

variable {𝕜 N M : Type*} [RCLike 𝕜] [Fintype N] [Fintype M]

/-- The **Exact Dynamic Mode Decomposition (Exact DMD) operator** `Y * X.pinv` associated with
input snapshot matrix `X : Matrix N M 𝕜` and one-step forward snapshot matrix
`Y : Matrix N M 𝕜`. -/
def exactDMD (X Y : Matrix N M 𝕜) : Matrix N N 𝕜 :=
  Y * X.pinv

/-- Definitional formula for `exactDMD`. -/
theorem exactDMD_def (X Y : Matrix N M 𝕜) : exactDMD X Y = Y * X.pinv := by rfl

/-- Entrywise simplification of `exactDMD`. -/
@[simp, grind =]
theorem exactDMD_apply (X Y : Matrix N M 𝕜) (i j : N) :
    exactDMD X Y i j = (Y * X.pinv) i j := by rfl

/-- The Exact DMD operator of a zero input snapshot matrix is zero. -/
@[simp, grind =]
theorem exactDMD_zero_left (Y : Matrix N M 𝕜) : exactDMD (0 : Matrix N M 𝕜) Y = 0 := by
  rw [exactDMD_def, Matrix.pinv_zero, Matrix.mul_zero]

/-- The Exact DMD operator of a zero output snapshot matrix is zero. -/
@[simp, grind =]
theorem exactDMD_zero_right (X : Matrix N M 𝕜) : exactDMD X (0 : Matrix N M 𝕜) = 0 := by
  rw [exactDMD_def, Matrix.zero_mul]

/-- Conjugate transpose of the Exact DMD operator: `(exactDMD X Y)ᴴ = Xᴴ.pinv * Yᴴ`. -/
theorem conjTranspose_exactDMD (X Y : Matrix N M 𝕜) : (exactDMD X Y)ᴴ = Xᴴ.pinv * Yᴴ := by
  rw [exactDMD_def, Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose]

open scoped Matrix.Norms.Frobenius in
/-- A matrix `K : Matrix N N 𝕜` is a **left Frobenius matrix least-squares minimizer** for
`(X, Y)` if `‖K * X - Y‖ ≤ ‖K' * X - Y‖` in the Frobenius norm for every `K' : Matrix N N 𝕜`. -/
def IsLeftMatrixLeastSquaresSol (X Y : Matrix N M 𝕜) (K : Matrix N N 𝕜) : Prop :=
  ∀ K' : Matrix N N 𝕜, ‖K * X - Y‖ ≤ ‖K' * X - Y‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional characterization of `IsLeftMatrixLeastSquaresSol`. -/
theorem isLeftMatrixLeastSquaresSol_def (X Y : Matrix N M 𝕜) (K : Matrix N N 𝕜) :
    IsLeftMatrixLeastSquaresSol X Y K ↔ ∀ K' : Matrix N N 𝕜, ‖K * X - Y‖ ≤ ‖K' * X - Y‖ := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Simplification characterization of `IsLeftMatrixLeastSquaresSol`. -/
@[simp, grind =]
theorem isLeftMatrixLeastSquaresSol_iff {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜} :
    IsLeftMatrixLeastSquaresSol X Y K ↔ ∀ K' : Matrix N N 𝕜, ‖K * X - Y‖ ≤ ‖K' * X - Y‖ := by
  rfl

/-- Any exact left linear model `K * X = Y` is a left Frobenius matrix least-squares minimizer. -/
theorem isLeftMatrixLeastSquaresSol_of_mul_eq {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜}
    (h : K * X = Y) : IsLeftMatrixLeastSquaresSol X Y K := by
  open scoped Matrix.Norms.Frobenius in
  intro K'
  rw [h, sub_self, norm_zero]
  exact norm_nonneg _

end ExactDMDDefs

/-! ### 2. Transpose duality and column-wise least-squares characterization -/

section LeastSquaresDuality

variable {𝕜 N M : Type*} [RCLike 𝕜] [Fintype N] [Fintype M]

/-- **Transpose duality for left matrix least squares**: `K` minimizes `‖K * X - Y‖` in the
Frobenius norm if and only if `Kᴴ` is a right Frobenius matrix least-squares minimizer for
`(Xᴴ, Yᴴ)`. -/
theorem isLeftMatrixLeastSquaresSol_iff_conjTranspose {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜} :
    IsLeftMatrixLeastSquaresSol X Y K ↔ Xᴴ.IsMatrixLeastSquaresSol Yᴴ Kᴴ := by
  open scoped Matrix.Norms.Frobenius in
  rw [isLeftMatrixLeastSquaresSol_iff, Matrix.isMatrixLeastSquaresSol_iff]
  constructor
  · intro hK K'
    have h1 := hK K'ᴴ
    rwa [← Matrix.frobenius_norm_conjTranspose (K * X - Y),
      ← Matrix.frobenius_norm_conjTranspose (K'ᴴ * X - Y),
      Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at h1
  · intro hK K'
    have h1 := hK K'ᴴ
    rwa [← Matrix.frobenius_norm_conjTranspose (K * X - Y),
      ← Matrix.frobenius_norm_conjTranspose (K' * X - Y),
      Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]

/-- **Left matrix normal equations (`K * X * Xᴴ = Y * Xᴴ`)**: `K` is a left Frobenius matrix
least-squares minimizer for `(X, Y)` if and only if `K * X * Xᴴ = Y * Xᴴ`. -/
theorem isLeftMatrixLeastSquaresSol_iff_mul_conjTranspose_eq {X Y : Matrix N M 𝕜}
    {K : Matrix N N 𝕜} :
    IsLeftMatrixLeastSquaresSol X Y K ↔ K * X * Xᴴ = Y * Xᴴ := by
  rw [isLeftMatrixLeastSquaresSol_iff_conjTranspose,
    Matrix.isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq, Matrix.conjTranspose_conjTranspose]
  constructor
  · intro h
    have h' := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h'
  · intro h
    have h' := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h'

/-- **Left matrix normal equations (`(K * X - Y) * Xᴴ = 0`)**: `K` is a left Frobenius matrix
least-squares minimizer for `(X, Y)` if and only if `(K * X - Y) * Xᴴ = 0`. -/
theorem isLeftMatrixLeastSquaresSol_iff_normal_eq {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜} :
    IsLeftMatrixLeastSquaresSol X Y K ↔ (K * X - Y) * Xᴴ = 0 := by
  rw [isLeftMatrixLeastSquaresSol_iff_mul_conjTranspose_eq, Matrix.sub_mul, sub_eq_zero]

/-- **Row-space projection characterization of left matrix least squares**:
`IsLeftMatrixLeastSquaresSol X Y K` holds if and only if `K * X = Y * X.pinv * X`. -/
theorem isLeftMatrixLeastSquaresSol_iff_mul_eq_mul_pinv_mul {X Y : Matrix N M 𝕜}
    {K : Matrix N N 𝕜} :
    IsLeftMatrixLeastSquaresSol X Y K ↔ K * X = Y * X.pinv * X := by
  rw [isLeftMatrixLeastSquaresSol_iff_conjTranspose,
    Matrix.isMatrixLeastSquaresSol_iff_mul_pinv_mul, Matrix.pinv_conjTranspose]
  constructor
  · intro h
    have h' := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h'
  · intro h
    have h' := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h'

open scoped Matrix.Norms.Frobenius in
/-- **Column-wise squared Euclidean decomposition of the Frobenius DMD objective**:
`‖K * X - Y‖ ^ 2 = ∑ j, ‖K *ᵥ (X.col j) - Y.col j‖₂ ^ 2`. -/
theorem frobenius_norm_mul_sub_sq_eq_sum_col (X Y : Matrix N M 𝕜) (K : Matrix N N 𝕜) :
    ‖K * X - Y‖ ^ 2 =
      ∑ j : M, ‖WithLp.toLp 2 (K *ᵥ (fun i ↦ X i j) - fun i ↦ Y i j)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvec : WithLp.toLp 2 (fun i : N ↦ (K * X - Y) i j) =
      WithLp.toLp 2 (K *ᵥ (fun i ↦ X i j) - fun i ↦ Y i j) := by
    apply WithLp.ofLp_injective 2
    ext i
    have hcol : (K * X) i j = (K *ᵥ (fun i' ↦ X i' j)) i :=
      congrFun (Matrix.col_mul_eq_mulVec_col (M := K) (N := X) (i := j)) i
    simp [hcol]
  rw [hvec]

open scoped Matrix.Norms.Frobenius in
/-- **Column-wise equivalence for left Frobenius least squares**: `K` minimizes `‖K * X - Y‖`
in the Frobenius norm if and only if `K` minimizes the sum of squared Euclidean column residuals
`∑ j, ‖K *ᵥ X.col j - Y.col j‖₂ ^ 2`. -/
theorem isLeftMatrixLeastSquaresSol_iff_sum_col {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜} :
    IsLeftMatrixLeastSquaresSol X Y K ↔
      ∀ K' : Matrix N N 𝕜,
        ∑ j : M, ‖WithLp.toLp 2 (K *ᵥ (fun i ↦ X i j) - fun i ↦ Y i j)‖ ^ 2 ≤
          ∑ j : M, ‖WithLp.toLp 2 (K' *ᵥ (fun i ↦ X i j) - fun i ↦ Y i j)‖ ^ 2 := by
  rw [isLeftMatrixLeastSquaresSol_iff]
  refine forall_congr' fun K' ↦ ?_
  rw [← frobenius_norm_mul_sub_sq_eq_sum_col X Y K,
    ← frobenius_norm_mul_sub_sq_eq_sum_col X Y K',
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

end LeastSquaresDuality

/-! ### 3. Pythagorean optimality and unique minimum-norm characterization -/

section OptimalityAndUniqueness

variable {𝕜 N M : Type*} [RCLike 𝕜] [Fintype N] [Fintype M]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius decomposition for Exact DMD**: for every `K : Matrix N N 𝕜`,
`‖K * X - Y‖ ^ 2 = ‖(K - exactDMD X Y) * X‖ ^ 2 + ‖exactDMD X Y * X - Y‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_sq_eq_exactDMD (X Y : Matrix N M 𝕜) (K : Matrix N N 𝕜) :
    ‖K * X - Y‖ ^ 2 = ‖(K - exactDMD X Y) * X‖ ^ 2 + ‖exactDMD X Y * X - Y‖ ^ 2 := by
  have hpyth := Matrix.frobenius_norm_mul_sub_sq_eq_pinv Xᴴ Yᴴ Kᴴ
  have hL : ‖K * X - Y‖ = ‖Xᴴ * Kᴴ - Yᴴ‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hR1 : ‖(K - exactDMD X Y) * X‖ = ‖Xᴴ * (Kᴴ - Xᴴ.pinv * Yᴴ)‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, conjTranspose_exactDMD]
  have hR2 : ‖exactDMD X Y * X - Y‖ = ‖Xᴴ * (Xᴴ.pinv * Yᴴ) - Yᴴ‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, conjTranspose_exactDMD]
  rw [hL, hR1, hR2]
  exact hpyth

/-- `exactDMD X Y = Y * X.pinv` is always a left Frobenius matrix least-squares minimizer for
`(X, Y)`. -/
theorem isLeftMatrixLeastSquaresSol_exactDMD (X Y : Matrix N M 𝕜) :
    IsLeftMatrixLeastSquaresSol X Y (exactDMD X Y) := by
  rw [isLeftMatrixLeastSquaresSol_iff_conjTranspose, conjTranspose_exactDMD]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul Xᴴ Yᴴ

/-- When `X` has linearly independent rows (`Function.Injective X.vecMul`), `exactDMD X Y` is the
unique left Frobenius matrix least-squares minimizer for `(X, Y)`. -/
theorem isLeftMatrixLeastSquaresSol_iff_eq_exactDMD_of_vecMul_injective {X Y : Matrix N M 𝕜}
    (hX : Function.Injective X.vecMul) {K : Matrix N N 𝕜} :
    IsLeftMatrixLeastSquaresSol X Y K ↔ K = exactDMD X Y := by
  have hX' : Function.Injective Xᴴ.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_conjTranspose,
      Matrix.rank_eq_card_iff_vecMul_injective]
    exact hX
  rw [isLeftMatrixLeastSquaresSol_iff_conjTranspose,
    Matrix.isMatrixLeastSquaresSol_iff_eq_pinv_mul_of_mulVec_injective hX',
    ← conjTranspose_exactDMD]
  exact ⟨fun h ↦ by simpa using congrArg Matrix.conjTranspose h, fun h ↦ by rw [h]⟩

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean minimum-norm decomposition for left matrix least squares**: every left
Frobenius least-squares minimizer `K` of `(X, Y)` decomposes orthogonally as
`‖K‖ ^ 2 = ‖exactDMD X Y‖ ^ 2 + ‖K - exactDMD X Y‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_exactDMD_add {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜}
    (hK : IsLeftMatrixLeastSquaresSol X Y K) :
    ‖K‖ ^ 2 = ‖exactDMD X Y‖ ^ 2 + ‖K - exactDMD X Y‖ ^ 2 := by
  let D : Matrix N N 𝕜 := K - exactDMD X Y
  have hDX : D * X = 0 := by
    have hmin : ‖K * X - Y‖ ^ 2 ≤ ‖exactDMD X Y * X - Y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hK (exactDMD X Y)) 2
    rw [frobenius_norm_mul_sub_sq_eq_exactDMD] at hmin
    have h0 : ‖D * X‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact norm_eq_zero.mp h0
  have hexact : exactDMD X Y = (Y * X.pinv * X.pinvᴴ) * Xᴴ := by
    calc exactDMD X Y
        = Y * X.pinv := exactDMD_def X Y
      _ = Y * (X.pinv * X * X.pinv) := by rw [Matrix.pinv_mul_self_mul_pinv]
      _ = Y * X.pinv * (X * X.pinv) := by simp only [Matrix.mul_assoc]
      _ = Y * X.pinv * (X * X.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv X).eq]
      _ = (Y * X.pinv * X.pinvᴴ) * Xᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  have horth : ⟪exactDMD X Y, D⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hexact, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm X,
      Matrix.mul_assoc _ D X, hDX, Matrix.mul_zero, Matrix.trace_zero]
  have hsplit : K = exactDMD X Y + D := by
    dsimp [D]
    abel
  change ‖K‖ ^ 2 = ‖exactDMD X Y‖ ^ 2 + ‖D‖ ^ 2
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    ← sq, ← sq]

open scoped Matrix.Norms.Frobenius in
/-- `exactDMD X Y` has minimal Frobenius norm among all left Frobenius least-squares minimizers
for `(X, Y)`. -/
theorem frobenius_norm_exactDMD_le {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜}
    (hK : IsLeftMatrixLeastSquaresSol X Y K) :
    ‖exactDMD X Y‖ ≤ ‖K‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_exactDMD_add hK]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- A left Frobenius least-squares minimizer `K` attains the minimal Frobenius norm
`‖K‖ = ‖exactDMD X Y‖` if and only if `K = exactDMD X Y`. -/
theorem frobenius_norm_eq_exactDMD_iff_eq {X Y : Matrix N M 𝕜} {K : Matrix N N 𝕜}
    (hK : IsLeftMatrixLeastSquaresSol X Y K) :
    ‖K‖ = ‖exactDMD X Y‖ ↔ K = exactDMD X Y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg norm h⟩
  have hsq := frobenius_norm_sq_eq_exactDMD_add hK
  rw [heq] at hsq
  have h0 : ‖K - exactDMD X Y‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

open scoped Matrix.Norms.Frobenius in
/-- **Uniqueness of the minimum-norm Exact DMD operator**: `exactDMD X Y` is the unique matrix `K`
that simultaneously minimizes `‖K * X - Y‖` and has minimum Frobenius norm among all minimizers.
-/
theorem existsUnique_minNorm_isLeftMatrixLeastSquaresSol (X Y : Matrix N M 𝕜) :
    ∃! K : Matrix N N 𝕜,
      IsLeftMatrixLeastSquaresSol X Y K ∧
        ∀ K' : Matrix N N 𝕜, IsLeftMatrixLeastSquaresSol X Y K' → ‖K‖ ≤ ‖K'‖ := by
  refine ⟨exactDMD X Y,
    ⟨isLeftMatrixLeastSquaresSol_exactDMD X Y, fun _ hK' ↦ frobenius_norm_exactDMD_le hK'⟩, ?_⟩
  rintro K ⟨hK, hmin⟩
  exact (frobenius_norm_eq_exactDMD_iff_eq hK).mp
    (le_antisymm (hmin (exactDMD X Y) (isLeftMatrixLeastSquaresSol_exactDMD X Y))
      (frobenius_norm_exactDMD_le hK))

end OptimalityAndUniqueness

/-! ### 4. Spectral Vandermonde decomposition and full-rank reverse-order law -/

section SpectralVandermonde

/-- **Rectangular Vandermonde matrix** `vandermondeRect r M lam : Matrix (Fin r) (Fin M) 𝕜`
with entries `(i, j) ↦ lam i ^ (j : ℕ)`. -/
def vandermondeRect {𝕜 : Type*} [Semiring 𝕜] (r M : ℕ) (lam : Fin r → 𝕜) :
    Matrix (Fin r) (Fin M) 𝕜 :=
  Matrix.of fun (i : Fin r) (j : Fin M) ↦ lam i ^ (j : ℕ)

/-- Definitional formula for `vandermondeRect`. -/
theorem vandermondeRect_def {𝕜 : Type*} [Semiring 𝕜] (r M : ℕ) (lam : Fin r → 𝕜) :
    vandermondeRect r M lam = Matrix.of fun (i : Fin r) (j : Fin M) ↦ lam i ^ (j : ℕ) := by rfl

/-- Entrywise simplification of `vandermondeRect`. -/
@[simp, grind =]
theorem vandermondeRect_apply {𝕜 : Type*} [Semiring 𝕜] (r M : ℕ) (lam : Fin r → 𝕜)
    (i : Fin r) (j : Fin M) :
    vandermondeRect r M lam i j = lam i ^ (j : ℕ) := by rfl

/-- When `r = M` over a commutative ring, `vandermondeRect r r lam` coincides with
`Matrix.vandermonde lam`. -/
theorem vandermondeRect_eq_vandermonde {𝕜 : Type*} [CommRing 𝕜] (r : ℕ) (lam : Fin r → 𝕜) :
    vandermondeRect r r lam = Matrix.vandermonde lam := by rfl

/-- When `r = M` and `lam` is injective over a field `𝕜`, the square Vandermonde matrix
`vandermondeRect M M lam` is invertible (`IsUnit`). -/
theorem isUnit_vandermondeRect_of_injective {𝕜 : Type*} [Field 𝕜] {M : ℕ} {lam : Fin M → 𝕜}
    (hlam : Function.Injective lam) : IsUnit (vandermondeRect M M lam) := by
  rw [vandermondeRect_eq_vandermonde, Matrix.isUnit_iff_isUnit_det]
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hlam).isUnit

/-- When `r ≤ M` and `lam` is injective over a field `𝕜`, the rectangular Vandermonde matrix
`vandermondeRect r M lam` has full row rank `r`. -/
theorem rank_vandermondeRect_of_injective {𝕜 : Type*} [Field 𝕜] {r M : ℕ} (hrM : r ≤ M)
    {lam : Fin r → 𝕜} (hlam : Function.Injective lam) :
    (vandermondeRect r M lam).rank = r := by
  suffices h : (vandermondeRect r M lam).rank = Fintype.card (Fin r) from
    h.trans (Fintype.card_fin r)
  rw [Matrix.rank_eq_card_iff_vecMul_injective]
  intro w₁ w₂ hw
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlam fun j ↦ ?_
  have hsub : (w₁ - w₂) ᵥ* vandermondeRect r M lam = 0 := by
    rw [Matrix.sub_vecMul, show w₁ ᵥ* vandermondeRect r M lam = w₂ ᵥ* vandermondeRect r M lam
      from hw, sub_self]
  have hj := congrFun hsub (Fin.castLE hrM j)
  simpa [Matrix.vecMul, dotProduct, vandermondeRect_apply] using hj

section FullRankPinv

variable {𝕜 N M r : Type*} [RCLike 𝕜] [Fintype N] [Fintype M] [Fintype r]

/-- A matrix `Φ : Matrix N r 𝕜` of full column rank `Φ.rank = Fintype.card r` satisfies
`Φ.pinv * Φ = 1`. -/
theorem pinv_mul_self_of_rank_eq_card [DecidableEq r] {Φ : Matrix N r 𝕜}
    (hΦ : Φ.rank = Fintype.card r) :
    Φ.pinv * Φ = 1 := by
  have hinj : Function.Injective Φ.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective Φ).mp hΦ
  have hunit : IsUnit (Φᴴ * Φ) := (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card Φ).mpr hΦ
  have hdet : IsUnit (Φᴴ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet]

/-- A matrix `T : Matrix r M 𝕜` of full row rank `T.rank = Fintype.card r` satisfies
`T * T.pinv = 1`. -/
theorem mul_pinv_self_of_rank_eq_card [DecidableEq r] {T : Matrix r M 𝕜}
    (hT : T.rank = Fintype.card r) :
    T * T.pinv = 1 := by
  have hinj : Function.Injective T.vecMul := (Matrix.rank_eq_card_iff_vecMul_injective T).mp hT
  have hunit : IsUnit (T * Tᴴ) := (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card T).mpr hT
  have hdet : IsUnit (T * Tᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet]

/-- **Full-rank reverse-order law for Moore–Penrose pseudoinverses**: if `Φ : Matrix N r 𝕜` has
full column rank `Fintype.card r` and `T : Matrix r M 𝕜` has full row rank `Fintype.card r`,
then `(Φ * T).pinv = T.pinv * Φ.pinv`. -/
theorem pinv_mul_of_full_rank {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜}
    (hΦ : Φ.rank = Fintype.card r) (hT : T.rank = Fintype.card r) :
    (Φ * T).pinv = T.pinv * Φ.pinv := by
  classical
  have hΦ_inj : Function.Injective Φ.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective Φ).mp hΦ
  have hT_inj : Function.Injective T.vecMul := (Matrix.rank_eq_card_iff_vecMul_injective T).mp hT
  have hMP := Matrix.isMoorePenroseInverse_of_full_rank_mul (A := Φ * T) rfl hΦ hT
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP,
    Matrix.pinv_eq_of_vecMul_injective hT_inj,
    Matrix.pinv_eq_of_mulVec_injective hΦ_inj]
  simp only [Matrix.mul_assoc]

/-- **Expanded spectral factorization of Exact DMD**: under `X = Φ * T` and
`Y = Φ * Matrix.diagonal lam * T` with `Φ` full column rank and `T` full row rank,
`exactDMD X Y = Φ * Matrix.diagonal lam * (T * T.pinv) * Φ.pinv`. -/
theorem exactDMD_eq_mul_diagonal_mul_pinv_of_spectral_factorization [DecidableEq r]
    {X Y : Matrix N M 𝕜} {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜} {lam : r → 𝕜}
    (hX : X = Φ * T) (hY : Y = Φ * Matrix.diagonal lam * T)
    (hΦ : Φ.rank = Fintype.card r) (hT : T.rank = Fintype.card r) :
    exactDMD X Y = Φ * Matrix.diagonal lam * (T * T.pinv) * Φ.pinv := by
  rw [exactDMD_def, hX, hY, pinv_mul_of_full_rank hΦ hT]
  simp only [Matrix.mul_assoc]

/-- **Spectral factorization of Exact DMD**: under `X = Φ * T` and
`Y = Φ * Matrix.diagonal lam * T` with `Φ` full column rank and `T` full row rank,
`exactDMD X Y = Φ * Matrix.diagonal lam * Φ.pinv`. -/
theorem exactDMD_of_spectral_factorization [DecidableEq r]
    {X Y : Matrix N M 𝕜} {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜} {lam : r → 𝕜}
    (hX : X = Φ * T) (hY : Y = Φ * Matrix.diagonal lam * T)
    (hΦ : Φ.rank = Fintype.card r) (hT : T.rank = Fintype.card r) :
    exactDMD X Y = Φ * Matrix.diagonal lam * Φ.pinv := by
  rw [exactDMD_eq_mul_diagonal_mul_pinv_of_spectral_factorization hX hY hΦ hT,
    mul_pinv_self_of_rank_eq_card hT, Matrix.mul_one]

/-- Under the spectral factorization `X = Φ * T` and `Y = Φ * Matrix.diagonal lam * T` with `Φ`
full column rank and `T` full row rank, `exactDMD X Y * Φ = Φ * Matrix.diagonal lam`. -/
theorem exactDMD_mul_left_of_spectral_factorization [DecidableEq r]
    {X Y : Matrix N M 𝕜} {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜} {lam : r → 𝕜}
    (hX : X = Φ * T) (hY : Y = Φ * Matrix.diagonal lam * T)
    (hΦ : Φ.rank = Fintype.card r) (hT : T.rank = Fintype.card r) :
    exactDMD X Y * Φ = Φ * Matrix.diagonal lam := by
  rw [exactDMD_of_spectral_factorization hX hY hΦ hT, Matrix.mul_assoc,
    pinv_mul_self_of_rank_eq_card hΦ, Matrix.mul_one]

/-- Under the spectral factorization `X = Φ * T` and `Y = Φ * Matrix.diagonal lam * T` with `Φ`
full column rank and `T` full row rank, `exactDMD X Y` satisfies `exactDMD X Y * X = Y`. -/
theorem exactDMD_mul_of_spectral_factorization [DecidableEq r]
    {X Y : Matrix N M 𝕜} {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜} {lam : r → 𝕜}
    (hX : X = Φ * T) (hY : Y = Φ * Matrix.diagonal lam * T)
    (hΦ : Φ.rank = Fintype.card r) (hT : T.rank = Fintype.card r) :
    exactDMD X Y * X = Y := by
  calc exactDMD X Y * X
      = exactDMD X Y * (Φ * T) := by rw [hX]
    _ = (exactDMD X Y * Φ) * T := (Matrix.mul_assoc _ _ _).symm
    _ = (Φ * Matrix.diagonal lam) * T := by
        rw [exactDMD_mul_left_of_spectral_factorization hX hY hΦ hT]
    _ = Y := hY.symm

/-- **DMD mode eigenpair theorem**: under the spectral factorization `X = Φ * T` and
`Y = Φ * Matrix.diagonal lam * T` with `Φ` full column rank and `T` full row rank, every column
`Φ.col k` is nonzero and is a right eigenvector of `exactDMD X Y` with eigenvalue `lam k`. -/
theorem exactDMD_mulVec_col_of_spectral_factorization [DecidableEq r]
    {X Y : Matrix N M 𝕜} {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜} {lam : r → 𝕜}
    (hX : X = Φ * T) (hY : Y = Φ * Matrix.diagonal lam * T)
    (hΦ : Φ.rank = Fintype.card r) (hT : T.rank = Fintype.card r) (k : r) :
    Φ.col k ≠ 0 ∧ exactDMD X Y *ᵥ Φ.col k = lam k • Φ.col k := by
  have hinj : Function.Injective Φ.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective Φ).mp hΦ
  have hcol_ne : Φ.col k ≠ 0 := by
    intro h0
    have hmul : Φ *ᵥ Pi.single k (1 : 𝕜) = Φ *ᵥ 0 := by
      rw [Matrix.mulVec_single_one, h0, Matrix.mulVec_zero]
    have h1 : (Pi.single k (1 : 𝕜) : r → 𝕜) ≠ 0 := fun h ↦
      one_ne_zero (α := 𝕜) (by simpa using congrFun h k)
    exact h1 (hinj hmul)
  have heig : exactDMD X Y *ᵥ Φ.col k = lam k • Φ.col k := by
    calc exactDMD X Y *ᵥ Φ.col k
        = exactDMD X Y *ᵥ (Φ *ᵥ Pi.single k 1) := by rw [Matrix.mulVec_single_one]
      _ = (exactDMD X Y * Φ) *ᵥ Pi.single k 1 := by rw [Matrix.mulVec_mulVec]
      _ = (Φ * Matrix.diagonal lam) *ᵥ Pi.single k 1 := by
          rw [exactDMD_mul_left_of_spectral_factorization hX hY hΦ hT]
      _ = Φ *ᵥ (Matrix.diagonal lam *ᵥ Pi.single k 1) := by rw [Matrix.mulVec_mulVec]
      _ = Φ *ᵥ (lam k • Pi.single k 1) := by
          rw [show Matrix.diagonal lam *ᵥ Pi.single k (1 : 𝕜) = lam k • Pi.single k 1 by
            ext i
            rcases eq_or_ne i k with rfl | hi
            · simp [Matrix.mulVec_diagonal]
            · simp [hi, Matrix.mulVec_diagonal]]
      _ = lam k • (Φ *ᵥ Pi.single k 1) := by rw [Matrix.mulVec_smul]
      _ = lam k • Φ.col k := by rw [Matrix.mulVec_single_one]
  exact ⟨hcol_ne, heig⟩

end FullRankPinv

/-- **Impossibility of linearly independent columns of `X = Φ * T` when `r < M`**: for any
`Φ : Matrix N (Fin r) 𝕜` and `T : Matrix (Fin r) (Fin M) 𝕜` over a field `𝕜`, if `r < M` then
`Φ * T` has rank at most `r < M` and therefore cannot have linearly independent columns
(`¬ Function.Injective (Φ * T).mulVec`). -/
theorem not_mulVec_injective_of_lt {𝕜 N : Type*} [Field 𝕜] [Finite N] {r M : ℕ} (hrM : r < M)
    (Φ : Matrix N (Fin r) 𝕜) (T : Matrix (Fin r) (Fin M) 𝕜) :
    (Φ * T).rank ≤ r ∧ ¬ Function.Injective (Φ * T).mulVec := by
  have := Fintype.ofFinite N
  have hle : (Φ * T).rank ≤ r :=
    (Matrix.rank_mul_le_left Φ T).trans
      ((Matrix.rank_le_card_width Φ).trans_eq (Fintype.card_fin r))
  refine ⟨hle, fun hinj ↦ ?_⟩
  have hcard : (Φ * T).rank = M :=
    ((Matrix.rank_eq_card_iff_mulVec_injective (Φ * T)).mpr hinj).trans (Fintype.card_fin M)
  omega

/-- **Vandermonde and Exact DMD counterexample when `Φ` lacks full column rank**:
1. Whenever `r < M`, the `M` columns of `X = Φ * vandermondeRect r M lam` cannot be linearly
   independent (`¬ Function.Injective X.mulVec`), showing that column independence must be placed on
   the `r` mode columns of `Φ` rather than the `M` columns of `X`.
2. Even with distinct eigenvalues `lam = ![1, 2]` (`Function.Injective lam`), `r ≤ M` (`r = M = 2`),
   and genuine Vandermonde factor `T = vandermondeRect 2 2 lam` (`T.rank = 2`), a rank-deficient
   mode matrix `Φ = !![1, 1; 0, 0]` (`X = Φ * T`, `Y = Φ * Matrix.diagonal lam * T`) violates both
   `(Φ * T).pinv = T.pinv * Φ.pinv` and
   `exactDMD X Y = Φ * Matrix.diagonal lam * T * T.pinv * Φ.pinv`. -/
theorem erratum_spectral_factorization_col_indep_and_rank :
    (∀ {N r M : ℕ}, r < M → ∀ (Φ : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ),
      ¬ Function.Injective (Φ * vandermondeRect r M lam).mulVec) ∧
    (let lam : Fin 2 → ℝ := ![(1 : ℝ), 2]
     let T : Matrix (Fin 2) (Fin 2) ℝ := vandermondeRect 2 2 lam
     let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
     let X : Matrix (Fin 2) (Fin 2) ℝ := Φ * T
     let Y : Matrix (Fin 2) (Fin 2) ℝ := Φ * Matrix.diagonal lam * T
     Function.Injective lam ∧
       T.rank = 2 ∧
       (Φ * T).pinv ≠ T.pinv * Φ.pinv ∧
       exactDMD X Y ≠ Φ * Matrix.diagonal lam * T * T.pinv * Φ.pinv) := by
  refine ⟨fun hrM Φ lam ↦ (not_mulVec_injective_of_lt hrM Φ (vandermondeRect _ _ lam)).2, ?_⟩
  intro lam T Φ X Y
  have hlam : Function.Injective lam := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hT_rank : T.rank = 2 := rank_vandermondeRect_of_injective le_rfl hlam
  have hT_eq : T = Matrix.of ![![(1 : ℝ), 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, lam, vandermondeRect_apply]
  have hX_eq : X = Matrix.of ![![(2 : ℝ), 3], ![0, 0]] := by
    ext i j; dsimp only [X]; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Φ, hT_eq] <;> norm_num
  have hY_eq : Y = Matrix.of ![![(3 : ℝ), 5], ![0, 0]] := by
    ext i j; dsimp only [Y]; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Φ, lam, hT_eq] <;> norm_num
  let GX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 / 13 : ℝ), 0], ![3 / 13, 0]]
  have hXpinv : X.pinv = GX := by
    rw [hX_eq]
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 3], ![0, 0]]
    have hAG : A * GX = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [A, GX]; norm_num
    have hGA : GX * A = Matrix.of ![![(4 / 13 : ℝ), 6 / 13], ![6 / 13, 9 / 13]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [A, GX] <;> norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp
    · rw [hGA]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [GX] <;> norm_num
    · rw [hAG]; exact Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    · rw [hGA]; exact Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  let GΦ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 2, 0]]
  have hΦpinv : Φ.pinv = GΦ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    have hΦG : Φ * GΦ = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Φ, GΦ]; norm_num
    have hGΦ' : GΦ * Φ = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Φ, GΦ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hΦG]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Φ]
    · rw [hGΦ']; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [GΦ] <;> norm_num
    · rw [hΦG]; exact Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    · rw [hGΦ']; exact Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  let Tinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 1]]
  have hTpinv : T.pinv = Tinv := by
    rw [hT_eq]
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 2]]
    have hBT : B * Tinv = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [B, Tinv] <;> norm_num
    have hTB : Tinv * B = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [B, Tinv] <;> norm_num
    exact ⟨by rw [hBT, Matrix.one_mul], by rw [Matrix.mul_assoc, hBT, Matrix.mul_one],
      hBT.symm ▸ Matrix.isHermitian_one, hTB.symm ▸ Matrix.isHermitian_one⟩
  have hTTpinv : T * T.pinv = 1 :=
    mul_pinv_self_of_rank_eq_card (by simpa [Fintype.card_fin] using hT_rank)
  refine ⟨hlam, hT_rank, ?_, ?_⟩
  · intro hrev
    have hrev' : X.pinv = T.pinv * Φ.pinv := hrev
    rw [hXpinv, hTpinv, hΦpinv] at hrev'
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hrev'
    simp only [GX, Tinv, GΦ, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    norm_num at h00
  · intro hdmd
    have hdmd' : Y * X.pinv = Φ * Matrix.diagonal lam * (T * T.pinv) * Φ.pinv := by
      simpa only [exactDMD_def, Matrix.mul_assoc] using hdmd
    rw [hY_eq, hXpinv, hTTpinv, Matrix.mul_one, hΦpinv] at hdmd'
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hdmd'
    simp only [Φ, lam, GX, GΦ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    norm_num at h00

end SpectralVandermonde

/-! ### 5. Separable `sech`-mode snapshot factorization (Section 4.2) -/

section SechModalExample

/-- Spatial `sech` mode amplitude
`((j + 1 : ℕ) : ℝ) * (Real.cosh ((1 / 10 : ℝ) * x + (j + 1)))⁻¹` corresponding to
`(j + 1) * sech(0.1 * x + (j + 1))`. -/
def sechModeAmplitude (x : ℝ) (j : ℕ) : ℝ :=
  ((j + 1 : ℕ) : ℝ) * (Real.cosh ((1 / 10 : ℝ) * x + ((j + 1 : ℕ) : ℝ)))⁻¹

/-- Definitional formula for `sechModeAmplitude`. -/
theorem sechModeAmplitude_def :
    sechModeAmplitude =
      fun (x : ℝ) (j : ℕ) ↦
        ((j + 1 : ℕ) : ℝ) * (Real.cosh ((1 / 10 : ℝ) * x + ((j + 1 : ℕ) : ℝ)))⁻¹ := by rfl

/-- Pointwise evaluation formula for `sechModeAmplitude`. -/
@[simp, grind =]
theorem sechModeAmplitude_apply (x : ℝ) (j : ℕ) :
    sechModeAmplitude x j =
      ((j + 1 : ℕ) : ℝ) * (Real.cosh ((1 / 10 : ℝ) * x + ((j + 1 : ℕ) : ℝ)))⁻¹ := by rfl

/-- Every spatial `sech` mode amplitude `sechModeAmplitude x j` is strictly positive. -/
theorem sechModeAmplitude_pos (x : ℝ) (j : ℕ) : 0 < sechModeAmplitude x j := by
  rw [sechModeAmplitude_apply]
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) (inv_pos.mpr (Real.cosh_pos _))

/-- Spatial mode matrix `Φ : Matrix N (Fin r) ℂ` for the `r`-mode `sech` signal evaluated at
spatial grid points `x : N → ℝ`. -/
def sechModeMatrix {N : Type*} (r : ℕ) (x : N → ℝ) : Matrix N (Fin r) ℂ :=
  Matrix.of fun (i : N) (j : Fin r) ↦ (sechModeAmplitude (x i) j : ℂ)

/-- Definitional formula for `sechModeMatrix`. -/
theorem sechModeMatrix_def {N : Type*} (r : ℕ) (x : N → ℝ) :
    sechModeMatrix r x = Matrix.of fun (i : N) (j : Fin r) ↦ (sechModeAmplitude (x i) j : ℂ) := by
  rfl

/-- Entrywise evaluation of `sechModeMatrix`. -/
@[simp, grind =]
theorem sechModeMatrix_apply {N : Type*} (r : ℕ) (x : N → ℝ) (i : N) (j : Fin r) :
    sechModeMatrix r x i j = (sechModeAmplitude (x i) j : ℂ) := by rfl

/-- Input snapshot matrix `X : Matrix N (Fin M) ℂ` for the `r`-mode separable `sech` signal with
temporal step `dt` and frequencies `gamma : Fin r → ℝ`, evaluated at times `t_k = k * dt`. -/
def sechSnapshotX {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ) :
    Matrix N (Fin M) ℂ :=
  Matrix.of fun (i : N) (k : Fin M) ↦
    ∑ j : Fin r, (sechModeAmplitude (x i) j : ℂ) *
      Complex.exp (Complex.I * (gamma j : ℂ) * (((k : ℕ) : ℝ) * dt : ℂ))

/-- Definitional formula for `sechSnapshotX`. -/
theorem sechSnapshotX_def {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ) :
    sechSnapshotX r M x gamma dt =
      Matrix.of fun (i : N) (k : Fin M) ↦
        ∑ j : Fin r, (sechModeAmplitude (x i) j : ℂ) *
          Complex.exp (Complex.I * (gamma j : ℂ) * (((k : ℕ) : ℝ) * dt : ℂ)) := by rfl

/-- Entrywise evaluation of `sechSnapshotX`. -/
@[simp, grind =]
theorem sechSnapshotX_apply {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ)
    (i : N) (k : Fin M) :
    sechSnapshotX r M x gamma dt i k =
      ∑ j : Fin r, (sechModeAmplitude (x i) j : ℂ) *
        Complex.exp (Complex.I * (gamma j : ℂ) * (((k : ℕ) : ℝ) * dt : ℂ)) := by rfl

/-- Shifted output snapshot matrix `Y : Matrix N (Fin M) ℂ` for the `r`-mode separable `sech`
signal evaluated at one-step forward times `t_{k+1} = (k + 1) * dt`. -/
def sechSnapshotY {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ) :
    Matrix N (Fin M) ℂ :=
  Matrix.of fun (i : N) (k : Fin M) ↦
    ∑ j : Fin r, (sechModeAmplitude (x i) j : ℂ) *
      Complex.exp (Complex.I * (gamma j : ℂ) * ((((k : ℕ) + 1 : ℕ) : ℝ) * dt : ℂ))

/-- Definitional formula for `sechSnapshotY`. -/
theorem sechSnapshotY_def {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ) :
    sechSnapshotY r M x gamma dt =
      Matrix.of fun (i : N) (k : Fin M) ↦
        ∑ j : Fin r, (sechModeAmplitude (x i) j : ℂ) *
          Complex.exp (Complex.I * (gamma j : ℂ) * ((((k : ℕ) + 1 : ℕ) : ℝ) * dt : ℂ)) := by rfl

/-- Entrywise evaluation of `sechSnapshotY`. -/
@[simp, grind =]
theorem sechSnapshotY_apply {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ)
    (i : N) (k : Fin M) :
    sechSnapshotY r M x gamma dt i k =
      ∑ j : Fin r, (sechModeAmplitude (x i) j : ℂ) *
        Complex.exp (Complex.I * (gamma j : ℂ) * ((((k : ℕ) + 1 : ℕ) : ℝ) * dt : ℂ)) := by rfl

/-- **Separable factorization of `sechSnapshotX`**: `sechSnapshotX r M x gamma dt = Φ * T` where
`Φ = sechModeMatrix r x` and `T = vandermondeRect r M (fun j ↦ exp(I * gamma j * dt))`. -/
theorem sechSnapshotX_eq_mul {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ) :
    sechSnapshotX r M x gamma dt =
      sechModeMatrix r x *
        vandermondeRect r M (fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ))) := by
  ext i k
  rw [sechSnapshotX_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sechModeMatrix_apply, vandermondeRect_apply, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **Separable factorization of `sechSnapshotY`**: `sechSnapshotY r M x gamma dt = Φ * Λ * T`
where `Λ = diagonal (fun j ↦ exp(I * gamma j * dt))`. -/
theorem sechSnapshotY_eq_mul {N : Type*} (r M : ℕ) (x : N → ℝ) (gamma : Fin r → ℝ) (dt : ℝ) :
    sechSnapshotY r M x gamma dt =
      sechModeMatrix r x *
        Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ))) *
        vandermondeRect r M (fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ))) := by
  ext i k
  rw [sechSnapshotY_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [sechModeMatrix_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vandermondeRect_apply]
  rw [← Complex.exp_nat_mul, mul_assoc (sechModeAmplitude (x i) ↑j : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The rank of the `r`-mode `sech` snapshot matrix `sechSnapshotX r M x gamma dt` is at most
`r`. -/
theorem rank_sechSnapshotX_le {N : Type*} (r M : ℕ) (x : N → ℝ)
    (gamma : Fin r → ℝ) (dt : ℝ) :
    (sechSnapshotX r M x gamma dt).rank ≤ r := by
  rw [sechSnapshotX_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin r))

/-- When the temporal Vandermonde matrix `T` has full row rank `r`, the column range of
`sechSnapshotY` is contained in the column range of `sechSnapshotX`. -/
theorem range_sechSnapshotY_le_range_sechSnapshotX {N : Type*} (r M : ℕ) (x : N → ℝ)
    (gamma : Fin r → ℝ) (dt : ℝ)
    (hT : (vandermondeRect r M
      (fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ)))).rank = r) :
    LinearMap.range (sechSnapshotY r M x gamma dt).mulVecLin ≤
      LinearMap.range (sechSnapshotX r M x gamma dt).mulVecLin := by
  let lam : Fin r → ℂ := fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ))
  let Φ : Matrix N (Fin r) ℂ := sechModeMatrix r x
  let T : Matrix (Fin r) (Fin M) ℂ := vandermondeRect r M lam
  have hTT : T * T.pinv = 1 :=
    mul_pinv_self_of_rank_eq_card (hT.trans (Fintype.card_fin r).symm)
  have hY : sechSnapshotY r M x gamma dt =
      sechSnapshotX r M x gamma dt * (T.pinv * Matrix.diagonal lam * T) := by
    calc sechSnapshotY r M x gamma dt
        = Φ * Matrix.diagonal lam * T := sechSnapshotY_eq_mul r M x gamma dt
      _ = Φ * (1 : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal lam * T := by
          rw [Matrix.mul_one]
      _ = Φ * (T * T.pinv) * Matrix.diagonal lam * T := by rw [hTT]
      _ = (Φ * T) * (T.pinv * Matrix.diagonal lam * T) := by simp only [Matrix.mul_assoc]
      _ = sechSnapshotX r M x gamma dt * (T.pinv * Matrix.diagonal lam * T) := by
          rw [← sechSnapshotX_eq_mul r M x gamma dt]
  rw [hY, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- Under injective frequencies `gamma`, nonzero time step `dt ≠ 0`, and non-aliasing separation
`|(gamma i - gamma j) * dt| < 2 * π` for distinct modes with `r ≤ M`, the temporal Vandermonde
matrix for the `sech` signal has full row rank `r`. -/
theorem rank_vandermondeRect_sech_eq {r M : ℕ} (hrM : r ≤ M) {gamma : Fin r → ℝ}
    (hgamma : Function.Injective gamma) {dt : ℝ} (hdt : dt ≠ 0)
    (hsep : ∀ i j : Fin r, i ≠ j → |(gamma i - gamma j) * dt| < 2 * Real.pi) :
    (vandermondeRect r M
      (fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ)))).rank = r := by
  refine rank_vandermondeRect_of_injective hrM fun i j hij ↦ ?_
  by_contra hne
  rw [Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨n, hn⟩ := hij
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, one_mul, zero_add, Complex.add_im,
    Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero, mul_one, add_zero,
    Complex.intCast_im] at him
  have hn0 : n = 0 := by
    have hdiff : (gamma i - gamma j) * dt = (n : ℝ) * (2 * Real.pi) := by linarith
    have hlt := hsep i j hne
    have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    rw [hdiff, abs_mul, abs_of_pos h2pi] at hlt
    have habs : |(n : ℝ)| < 1 := by nlinarith
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  have hzero : (gamma i - gamma j) * dt = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hsub | hdt0
  · exact hne (hgamma (sub_eq_zero.mp hsub))
  · exact hdt hdt0

/-- Under full row rank `r` of the temporal Vandermonde matrix, the orthogonal range projector
of `sechSnapshotX` fixes `sechSnapshotY`: `X * X.pinv * Y = Y`. -/
theorem sechSnapshotX_mul_pinv_mul_sechSnapshotY {N : Type*} [Fintype N] (r M : ℕ) (x : N → ℝ)
    (gamma : Fin r → ℝ) (dt : ℝ)
    (hT : (vandermondeRect r M
      (fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ)))).rank = r) :
    sechSnapshotX r M x gamma dt * (sechSnapshotX r M x gamma dt).pinv *
        sechSnapshotY r M x gamma dt =
      sechSnapshotY r M x gamma dt :=
  Matrix.range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp
    (range_sechSnapshotY_le_range_sechSnapshotX r M x gamma dt hT)

/-- Joint instantiation of the separable `sech`-mode factorization for `r = 20` modes and
`M = 5001` temporal samples with unit-spaced frequencies and step `dt = 1 / 100`. -/
theorem sechSnapshot_twenty_mode_witness {N : Type*} (x : N → ℝ) :
    let gamma : Fin 20 → ℝ := fun j ↦ ((j : ℕ) + 1 : ℝ)
    let dt : ℝ := 1 / 100
    (sechSnapshotX 20 5001 x gamma dt).rank ≤ 20 ∧
      LinearMap.range (sechSnapshotY 20 5001 x gamma dt).mulVecLin ≤
        LinearMap.range (sechSnapshotX 20 5001 x gamma dt).mulVecLin := by
  intro gamma dt
  have hgamma : Function.Injective gamma := fun i j hij ↦ by
    have hnat : (i : ℕ) = (j : ℕ) := by
      have hreal : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by simpa [gamma] using hij
      exact Nat.cast_injective hreal
    exact Fin.ext hnat
  have hsep : ∀ i j : Fin 20, i ≠ j → |(gamma i - gamma j) * dt| < 2 * Real.pi := by
    intro i j _
    have hi : ((i : ℕ) : ℝ) < 20 := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℝ) < 20 := by exact_mod_cast j.isLt
    have h0i : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h0j : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have habs : |(gamma i - gamma j) * dt| ≤ 1 := by
      rw [abs_le]
      constructor <;> dsimp [gamma, dt] <;> linarith
    exact habs.trans_lt (by linarith [Real.two_le_pi])
  have hT : (vandermondeRect 20 5001
      (fun j ↦ Complex.exp (Complex.I * (gamma j : ℂ) * (dt : ℂ)))).rank = 20 :=
    rank_vandermondeRect_sech_eq (by decide) hgamma (by norm_num [dt]) hsep
  exact ⟨rank_sechSnapshotX_le 20 5001 x gamma dt,
    range_sechSnapshotY_le_range_sechSnapshotX 20 5001 x gamma dt hT⟩

end SechModalExample

end Papers.arxiv_2110_01718

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v3, ICLR 2022), https://arxiv.org/abs/2103.01499. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.MatrixCompletion.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Euclidean, ReLU, Batch Normalization, and Whitened SVD Carriers

Foundational operators and geometric identities for full-batch Batch Normalization (BN) and ReLU
activations on `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin d) ℝ`, including batch centering,
positive homogeneity, closed-form unit-circle BN parameter recovery, strictly positive compact SVDs,
and the whitened feature orthogonality identity `U'ᵀ U' = I_{r+1}`.

## Main declarations

- **Centering and Euclidean geometry**: `colVec`, `matOfCols`, `onesVec`, `unitOnesVec`,
  `centeringMatrix`, `centerVec`, `centerMat`, `eq_centerVec_add_proj`,
  `norm_sq_eq_centerVec_add_proj`, `ones_vecMul_centerMat`.
- **ReLU and Batch Normalization**: `reluVec`, `reluMat`, `batchNormVec`, `batchNormMat`,
  `closedFormBNParams`, `batchNormVec_smul_input`, `batchNormVec_closedFormBNParams`.
- **Compact whitened SVD**: `isPosCompactSVD_mul_V_inv_diag`, `augmentedU`,
  `augmentedU_transpose_mul_self`.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022):
- Preliminaries and BN operator (`iclr2022_conference.tex:369-398`, Eq. (2)).
- Whitened feature matrix `U' = [U, 𝟏/√n]` and Remark 2.1 (`iclr2022_conference.tex:479, 489-491`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Euclidean Vectors, Column Extraction, and Batch Centering -/

/-- The `j`-th column of an `n × m` real matrix viewed in `EuclideanSpace ℝ (Fin n)`. -/
def colVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ A i j

lemma colVec_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec A j = WithLp.toLp 2 fun i ↦ A i j := by rfl

@[simp]
lemma colVec_ofLp_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    (colVec A j).ofLp i = A i j := by rfl

/-- Assemble `m` vectors in `EuclideanSpace ℝ (Fin n)` as the columns of an `n × m` matrix. -/
def matOfCols {n m : ℕ} (cols : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (cols j).ofLp i

lemma matOfCols_def {n m : ℕ} (cols : Fin m → EuclideanSpace ℝ (Fin n)) :
    matOfCols cols = Matrix.of fun i j ↦ (cols j).ofLp i := by rfl

@[simp]
lemma matOfCols_apply {n m : ℕ} (cols : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin m) :
    matOfCols cols i j = (cols j).ofLp i := by rfl

@[simp]
lemma colVec_matOfCols {n m : ℕ} (cols : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    colVec (matOfCols cols) j = cols j := by
  ext i; rfl

@[simp]
lemma matOfCols_colVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matOfCols (colVec A) = A := by
  ext i j; rfl

/-- The all-ones vector `𝟏 ∈ ℝⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

lemma onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl

@[simp]
lemma onesVec_ofLp_apply {n : ℕ} (i : Fin n) : (onesVec n).ofLp i = 1 := by rfl

/-- The normalized all-ones vector `𝟏 / √n ∈ ℝⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
def unitOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ • onesVec n

lemma unitOnesVec_def (n : ℕ) : unitOnesVec n = (Real.sqrt n)⁻¹ • onesVec n := by rfl

@[simp]
lemma unitOnesVec_ofLp_apply {n : ℕ} (i : Fin n) :
    (unitOnesVec n).ofLp i = (Real.sqrt n)⁻¹ := by
  simp [unitOnesVec]

/-- Norm squared of the all-ones vector `𝟏 ∈ ℝⁿ`. -/
lemma norm_onesVec_sq (n : ℕ) : ‖onesVec n‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp

/-- For `0 < n`, `unitOnesVec n` has unit Euclidean norm. -/
lemma norm_unitOnesVec {n : ℕ} (hn : 0 < n) : ‖unitOnesVec n‖ = 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖unitOnesVec n‖ ^ 2 = 1 := by
    rw [unitOnesVec, norm_smul, mul_pow, norm_onesVec_sq, Real.norm_eq_abs, abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr hn'), inv_pow, Real.sq_sqrt hn'.le, inv_mul_cancel₀ hn'.ne']
  nlinarith [norm_nonneg (unitOnesVec n)]

/-- Inner product with `onesVec n` equals the sum of coordinates. -/
lemma inner_onesVec_right {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, onesVec n⟫_ℝ = ∑ i : Fin n, z.ofLp i := by
  simp [PiLp.inner_apply]

/-- Inner product with `unitOnesVec n` equals `(√n)⁻¹` times the coordinate sum. -/
lemma inner_unitOnesVec_right {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, unitOnesVec n⟫_ℝ = (Real.sqrt n)⁻¹ * ∑ i : Fin n, z.ofLp i := by
  rw [unitOnesVec, inner_smul_right, inner_onesVec_right]

/-- The batch centering matrix `Cₙ = Iₙ - (1/n) 𝟏𝟏ᵀ ∈ ℝ^{n×n}`. -/
def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

lemma centeringMatrix_def (n : ℕ) :
    centeringMatrix n = 1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp]
lemma centeringMatrix_apply {n : ℕ} (i j : Fin n) :
    centeringMatrix n i j = (if i = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹ := by
  simp [centeringMatrix, Matrix.one_apply]

/-- The centering matrix is symmetric. -/
@[simp]
theorem centeringMatrix_transpose (n : ℕ) : (centeringMatrix n)ᵀ = centeringMatrix n := by
  ext i j
  simp [centeringMatrix, Matrix.one_apply, eq_comm]

/-- For `0 < n`, the centering matrix is idempotent: `Cₙ * Cₙ = Cₙ`. -/
theorem centeringMatrix_mul_self {n : ℕ} (hn : 0 < n) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  rw [Matrix.mul_apply]
  simp only [centeringMatrix_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0)) =
      if i = j then 1 else 0 := by simp
  have h2 : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by simp
  have h3 : (∑ k : Fin n, (n : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0)) = (n : ℝ)⁻¹ := by simp
  have h4 : (∑ _k : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn']
  linarith

/-- Centering of a Euclidean vector `z ∈ ℝⁿ` via `centeringMatrix n`. -/
def centerVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (centeringMatrix n).toEuclideanLin z

lemma centerVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    centerVec z = (centeringMatrix n).toEuclideanLin z := by rfl

@[simp]
lemma centerVec_ofLp_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (centerVec z).ofLp i = z.ofLp i - (n : ℝ)⁻¹ * ∑ k : Fin n, z.ofLp k := by
  have hmul : ((centeringMatrix n).toEuclideanLin z).ofLp i =
      ((centeringMatrix n).mulVec z.ofLp) i := by rfl
  rw [centerVec, hmul, Matrix.mulVec, dotProduct]
  simp only [centeringMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp
  · simp [Finset.mul_sum]

@[simp]
lemma centerVec_zero (n : ℕ) : centerVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [centerVec]

lemma centerVec_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    centerVec (c • z) = c • centerVec z :=
  map_smul (centeringMatrix n).toEuclideanLin c z

lemma centerVec_add {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) :
    centerVec (y + z) = centerVec y + centerVec z :=
  map_add (centeringMatrix n).toEuclideanLin y z

/-- For `0 < n`, `centerVec` annihilates `onesVec n`. -/
theorem centerVec_onesVec {n : ℕ} (hn : 0 < n) : centerVec (onesVec n) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i
  simp [inv_mul_cancel₀ hn']

/-- For `0 < n`, `centerVec` annihilates `unitOnesVec n`. -/
theorem centerVec_unitOnesVec {n : ℕ} (hn : 0 < n) : centerVec (unitOnesVec n) = 0 := by
  rw [unitOnesVec, centerVec_smul, centerVec_onesVec hn, smul_zero]

/-- For `0 < n`, `centerVec (z + c • onesVec n) = centerVec z`. -/
theorem centerVec_add_smul_onesVec {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    centerVec (z + c • onesVec n) = centerVec z := by
  rw [centerVec_add, centerVec_smul, centerVec_onesVec hn, smul_zero, add_zero]

/-- For `0 < n`, `z = centerVec z + ⟪z, unitOnesVec n⟫ • unitOnesVec n`. -/
theorem eq_centerVec_add_proj {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    z = centerVec z + ⟪z, unitOnesVec n⟫_ℝ • unitOnesVec n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, centerVec_ofLp_apply,
    inner_unitOnesVec_right, unitOnesVec_ofLp_apply]
  have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le]
  calc z.ofLp i
      = (z.ofLp i - (n : ℝ)⁻¹ * ∑ k, z.ofLp k) +
          ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) * ∑ k, z.ofLp k := by rw [hsq]; ring
    _ = _ := by ring

/-- For `0 < n`, `centerVec z` is orthogonal to `onesVec n`. -/
theorem inner_centerVec_onesVec {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪centerVec z, onesVec n⟫_ℝ = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [inner_onesVec_right]
  simp only [centerVec_ofLp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]

/-- For `0 < n`, `centerVec z` is orthogonal to `unitOnesVec n`. -/
theorem inner_centerVec_unitOnesVec {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪centerVec z, unitOnesVec n⟫_ℝ = 0 := by
  rw [unitOnesVec, inner_smul_right, inner_centerVec_onesVec hn, mul_zero]

/-- Orthogonal Pythagorean identity `‖z‖² = ‖centerVec z‖² + ⟪z, unitOnesVec n⟫²` for `0 < n`. -/
theorem norm_sq_eq_centerVec_add_proj {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = ‖centerVec z‖ ^ 2 + ⟪z, unitOnesVec n⟫_ℝ ^ 2 := by
  conv_lhs => rw [eq_centerVec_add_proj hn z]
  have horth : ⟪centerVec z, ⟪z, unitOnesVec n⟫_ℝ • unitOnesVec n⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_centerVec_unitOnesVec hn, mul_zero]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_unitOnesVec hn, one_pow, mul_one]

/-- Columnwise centered matrix `X⁰ = Cₙ X ∈ ℝ^{n×d}`. -/
def centerMat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  centeringMatrix n * X

lemma centerMat_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    centerMat X = centeringMatrix n * X := by rfl

/-- Multiplying `centerMat X` by a weight vector `w` centers `X *ᵥ w`. -/
lemma toEuclideanLin_centerMat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (centerMat X).toEuclideanLin w = centerVec (X.toEuclideanLin w) := by
  ext i
  simp [centerMat, centerVec, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- For `0 < n`, every column of `centerMat X` sums to zero (`𝟏ᵀ X⁰ = 0`). -/
theorem ones_vecMul_centerMat {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix.vecMul (fun _ : Fin n ↦ (1 : ℝ)) (centerMat X) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : Matrix.vecMul (fun _ : Fin n ↦ (1 : ℝ)) (centeringMatrix n) = 0 := by
    ext i
    simp only [Matrix.vecMul, dotProduct, centeringMatrix_apply, one_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hn', sub_self, Pi.zero_apply]
  rw [centerMat, ← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]

/-! ### 2. Elementwise ReLU on Vectors and Matrices -/

/-- Coordinatewise ReLU `(z)_+` on `EuclideanSpace ℝ (Fin n)` via `NeuralNetwork.relu`. -/
def reluVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ relu (z.ofLp i)

lemma reluVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    reluVec z = WithLp.toLp 2 fun i ↦ relu (z.ofLp i) := by rfl

@[simp]
lemma reluVec_ofLp_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (reluVec z).ofLp i = relu (z.ofLp i) := by rfl

@[simp]
lemma reluVec_zero (n : ℕ) : reluVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp [relu_zero]

lemma reluVec_nonneg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ (reluVec z).ofLp i :=
  relu_nonneg (z.ofLp i)

/-- Positive 1-homogeneity of `reluVec`: `(c • z)_+ = c • (z)_+` for `0 ≤ c`. -/
theorem reluVec_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (z : EuclideanSpace ℝ (Fin n)) :
    reluVec (c • z) = c • reluVec z := by
  ext i
  simp [relu_mul_of_nonneg hc]

/-- Jordan decomposition `z = (z)_+ - (-z)_+` in `EuclideanSpace ℝ (Fin n)`. -/
theorem reluVec_sub_reluVec_neg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    reluVec z - reluVec (-z) = z := by
  ext i
  simp

/-- Positive and negative ReLU parts are orthogonal: `⟪(z)_+, (-z)_+⟫ = 0`. -/
theorem inner_reluVec_reluVec_neg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ⟪reluVec z, reluVec (-z)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases le_total 0 (z.ofLp i) with h | h
  · have hneg : relu (-z.ofLp i) = 0 := relu_eq_zero_of_nonpos (neg_nonpos.mpr h)
    simp [hneg]
  · have hpos : relu (z.ofLp i) = 0 := relu_eq_zero_of_nonpos h
    simp [hpos]

/-- Norm decomposition `‖z‖² = ‖(z)_+‖² + ‖(-z)_+‖²`. -/
theorem norm_sq_eq_reluVec_add_neg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = ‖reluVec z‖ ^ 2 + ‖reluVec (-z)‖ ^ 2 := by
  conv_lhs => rw [← reluVec_sub_reluVec_neg z]
  rw [norm_sub_sq_real, inner_reluVec_reluVec_neg, mul_zero, sub_zero]

/-- Contraction bound `‖(z)_+‖ ≤ ‖z‖`. -/
theorem norm_reluVec_le {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ‖reluVec z‖ ≤ ‖z‖ := by
  have hsq : ‖reluVec z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_eq_reluVec_add_neg z]
    linarith [sq_nonneg ‖reluVec (-z)‖]
  nlinarith [norm_nonneg (reluVec z), norm_nonneg z]

/-- Dual pairing bound `|⟪v, (z)_+⟫| ≤ max ‖(v)_+‖ ‖(-v)_+‖ * ‖(z)_+‖`. -/
theorem abs_inner_reluVec_le {n : ℕ} (v z : EuclideanSpace ℝ (Fin n)) :
    |⟪v, reluVec z⟫_ℝ| ≤ max ‖reluVec v‖ ‖reluVec (-v)‖ * ‖reluVec z‖ := by
  have hdecomp : ⟪v, reluVec z⟫_ℝ = ⟪reluVec v, reluVec z⟫_ℝ - ⟪reluVec (-v), reluVec z⟫_ℝ := by
    conv_lhs => rw [← reluVec_sub_reluVec_neg v]
    rw [inner_sub_left]
  have hnn1 : 0 ≤ ⟪reluVec v, reluVec z⟫_ℝ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (reluVec_nonneg z i) (reluVec_nonneg v i)
  have hnn2 : 0 ≤ ⟪reluVec (-v), reluVec z⟫_ℝ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (reluVec_nonneg z i) (reluVec_nonneg (-v) i)
  have h1 : ⟪reluVec v, reluVec z⟫_ℝ ≤ ‖reluVec v‖ * ‖reluVec z‖ := real_inner_le_norm _ _
  have h2 : ⟪reluVec (-v), reluVec z⟫_ℝ ≤ ‖reluVec (-v)‖ * ‖reluVec z‖ := real_inner_le_norm _ _
  rw [abs_le]
  constructor
  · have hm : ‖reluVec (-v)‖ * ‖reluVec z‖ ≤ max ‖reluVec v‖ ‖reluVec (-v)‖ * ‖reluVec z‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  · have hm : ‖reluVec v‖ * ‖reluVec z‖ ≤ max ‖reluVec v‖ ‖reluVec (-v)‖ * ‖reluVec z‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    linarith

/-- Entrywise ReLU on matrices. -/
def reluMat {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ relu (A i j)

lemma reluMat_def {m n : Type*} (A : Matrix m n ℝ) :
    reluMat A = Matrix.of fun i j ↦ relu (A i j) := by rfl

@[simp]
lemma reluMat_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    reluMat A i j = relu (A i j) := by rfl

@[simp]
lemma colVec_reluMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec (reluMat A) j = reluVec (colVec A j) := by
  ext i; rfl

lemma reluMat_smul_of_nonneg {m n : Type*} {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n ℝ) :
    reluMat (c • A) = c • reluMat A := by
  ext i j
  simp [relu_mul_of_nonneg hc]

/-! ### 3. Full-Batch Normalization Operator and Closed-Form BN Parameters -/

/-- Full-batch normalization of a single pre-activation column `z ∈ ℝⁿ` with scale `γ` and shift
`α`: `BN_{γ,α}(z) = (γ / ‖Cₙ z‖₂) Cₙ z + (α / √n) 𝟏`. -/
def batchNormVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (γ α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (γ / ‖centerVec z‖) • centerVec z + α • unitOnesVec n

lemma batchNormVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (γ α : ℝ) :
    batchNormVec z γ α = (γ / ‖centerVec z‖) • centerVec z + α • unitOnesVec n := by rfl

/-- Columnwise full-batch normalization of an activation matrix `Z ∈ ℝ^{n×m}`. -/
def batchNormMat {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (γ α : Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  matOfCols fun j ↦ batchNormVec (colVec Z j) (γ j) (α j)

lemma batchNormMat_def {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (γ α : Fin m → ℝ) :
    batchNormMat Z γ α = matOfCols fun j ↦ batchNormVec (colVec Z j) (γ j) (α j) := by rfl

@[simp]
lemma colVec_batchNormMat {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (γ α : Fin m → ℝ) (j : Fin m) :
    colVec (batchNormMat Z γ α) j = batchNormVec (colVec Z j) (γ j) (α j) := by
  simp [batchNormMat]

/-- Positive 0-homogeneity of `batchNormVec` in its input vector `z`. -/
theorem batchNormVec_smul_input {n : ℕ} {c : ℝ} (hc : 0 < c)
    (z : EuclideanSpace ℝ (Fin n)) (γ α : ℝ) :
    batchNormVec (c • z) γ α = batchNormVec z γ α := by
  simp only [batchNormVec, centerVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 2
  by_cases hz : ‖centerVec z‖ = 0
  · simp [hz]
  · field_simp [hc.ne', hz]

/-- Columnwise positive 0-homogeneity of `batchNormMat` in its input matrix `Z`. -/
theorem batchNormMat_smul_input {n m : ℕ} {c : ℝ} (hc : 0 < c)
    (Z : Matrix (Fin n) (Fin m) ℝ) (γ α : Fin m → ℝ) :
    batchNormMat (c • Z) γ α = batchNormMat Z γ α := by
  ext i j
  have hcol : colVec (c • Z) j = c • colVec Z j := by ext k; rfl
  simp [batchNormMat, hcol, batchNormVec_smul_input hc]

/-- Linearity (homogeneity) of `batchNormVec` in `(γ, α)`. -/
theorem batchNormVec_smul_params {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) (γ α : ℝ) :
    batchNormVec z (c * γ) (c * α) = c • batchNormVec z γ α := by
  simp only [batchNormVec, smul_add, smul_smul, mul_div_assoc]

/-- At `(γ, α) = (0, 0)`, `batchNormVec` vanishes. -/
@[simp]
theorem batchNormVec_zero_params {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    batchNormVec z 0 0 = 0 := by
  simp [batchNormVec]

/-- Norm bound `‖BN_{γ,α}(z)‖² ≤ γ² + α²` for `0 < n`. -/
theorem norm_batchNormVec_sq_le {n : ℕ} (hn : 0 < n)
    (z : EuclideanSpace ℝ (Fin n)) (γ α : ℝ) :
    ‖batchNormVec z γ α‖ ^ 2 ≤ γ ^ 2 + α ^ 2 := by
  rw [batchNormVec, norm_add_sq_real]
  have horth : ⟪(γ / ‖centerVec z‖) • centerVec z, α • unitOnesVec n⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_centerVec_unitOnesVec hn, mul_zero, mul_zero]
  rw [horth, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_unitOnesVec hn, mul_one, mul_pow, sq_abs, sq_abs]
  by_cases hz : ‖centerVec z‖ = 0
  · simp [hz, sq_nonneg γ]
  · have hterm : (γ / ‖centerVec z‖) ^ 2 * ‖centerVec z‖ ^ 2 = γ ^ 2 := by
      field_simp [hz]
    linarith

/-- Unit-sphere BN parameters yield `‖BN_{γ,α}(z)‖ ≤ 1` for `0 < n`. -/
theorem norm_batchNormVec_le_one {n : ℕ} (hn : 0 < n)
    (z : EuclideanSpace ℝ (Fin n)) {γ α : ℝ} (hunit : γ ^ 2 + α ^ 2 = 1) :
    ‖batchNormVec z γ α‖ ≤ 1 := by
  have hsq : ‖batchNormVec z γ α‖ ^ 2 ≤ 1 := (norm_batchNormVec_sq_le hn z γ α).trans_eq hunit
  nlinarith [norm_nonneg (batchNormVec z γ α)]

/-- Closed-form unit-norm BN parameter pair `(γ*, α*)` associated to a target vector `u ∈ ℝⁿ`,
defaulting to `(1, 0)` at `u = 0` so `(γ*)² + (α*)² = 1` holds unconditionally. -/
def closedFormBNParams {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  if u = 0 then (1, 0) else (‖centerVec u‖ / ‖u‖, ⟪u, unitOnesVec n⟫_ℝ / ‖u‖)

lemma closedFormBNParams_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    closedFormBNParams u =
      if u = 0 then (1, 0) else (‖centerVec u‖ / ‖u‖, ⟪u, unitOnesVec n⟫_ℝ / ‖u‖) := by rfl

@[simp]
lemma closedFormBNParams_zero (n : ℕ) :
    closedFormBNParams (0 : EuclideanSpace ℝ (Fin n)) = (1, 0) := by
  simp [closedFormBNParams]

lemma closedFormBNParams_of_ne_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    closedFormBNParams u = (‖centerVec u‖ / ‖u‖, ⟪u, unitOnesVec n⟫_ℝ / ‖u‖) := by
  simp [closedFormBNParams, hu]

/-- For `0 < n`, `closedFormBNParams u` always lies on the unit circle `γ² + α² = 1`. -/
theorem closedFormBNParams_sq_add_sq {n : ℕ} (hn : 0 < n) (u : EuclideanSpace ℝ (Fin n)) :
    (closedFormBNParams u).1 ^ 2 + (closedFormBNParams u).2 ^ 2 = 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    rw [closedFormBNParams_of_ne_zero hu]
    dsimp only
    rw [div_pow, div_pow, ← add_div, ← norm_sq_eq_centerVec_add_proj hn u,
      div_self (pow_ne_zero 2 hnorm)]

/-- Exact BN direction recovery: for `0 < n` and `u ≠ 0`, `BN_{γ*,α*}(u) = ‖u‖⁻¹ • u` (even if
`centerVec u = 0`). -/
theorem batchNormVec_closedFormBNParams {n : ℕ} (hn : 0 < n) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) :
    batchNormVec u (closedFormBNParams u).1 (closedFormBNParams u).2 = ‖u‖⁻¹ • u := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [closedFormBNParams_of_ne_zero hu, batchNormVec]
  dsimp only
  have hfirst : (‖centerVec u‖ / ‖u‖ / ‖centerVec u‖) • centerVec u = ‖u‖⁻¹ • centerVec u := by
    by_cases hc : centerVec u = 0
    · simp [hc]
    · have hcn : ‖centerVec u‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      congr 1
      field_simp [hnorm, hcn]
  have hsecond : (⟪u, unitOnesVec n⟫_ℝ / ‖u‖) • unitOnesVec n =
      ‖u‖⁻¹ • (⟪u, unitOnesVec n⟫_ℝ • unitOnesVec n) := by
    rw [div_eq_inv_mul, mul_smul]
  rw [hfirst, hsecond, ← smul_add, ← eq_centerVec_add_proj hn u]

/-! ### 4. Strictly Positive Compact SVD and Augmented Whitened Matrix `U'` -/

/-- Right-inverse action of `V * (diagonal s)⁻¹` on `A = U * diagonal s * Vᵀ`. -/
theorem isPosCompactSVD_mul_V_inv_diag {n d r : ℕ}
    {D : Matrix.CompactSVD n d r} {A : Matrix (Fin n) (Fin d) ℝ}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V A) :
    A * (D.V * Matrix.diagonal (fun k ↦ (D.s k)⁻¹)) = D.U := by
  rcases hD with ⟨_, hV, hs, rfl⟩
  have hdiag : Matrix.diagonal D.s * Matrix.diagonal (fun k ↦ (D.s k)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hs i).ne']
    · simp [hij]
  calc D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * Matrix.diagonal (fun k ↦ (D.s k)⁻¹))
      = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal (fun k ↦ (D.s k)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun k ↦ (D.s k)⁻¹)) := by
          rw [hV, Matrix.mul_one, Matrix.mul_assoc]
    _ = D.U := by rw [hdiag, Matrix.mul_one]

/-- Augmented whitened feature matrix `U' = [U, 𝟏/√n] ∈ ℝ^{n×(r+1)}`. -/
def augmentedU {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin (r + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.lastCases ((unitOnesVec n).ofLp i) (fun k ↦ U i k)

lemma augmentedU_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    augmentedU U = Matrix.of fun i ↦ Fin.lastCases ((unitOnesVec n).ofLp i) (fun k ↦ U i k) := by
  rfl

@[simp]
lemma augmentedU_castSucc {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (k : Fin r) :
    augmentedU U i k.castSucc = U i k := by
  simp [augmentedU]

@[simp]
lemma augmentedU_last {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    augmentedU U i (Fin.last r) = (Real.sqrt n)⁻¹ := by
  simp [augmentedU]

/-- Whitening identity `U'ᵀ U' = I_{r+1}` for any strictly positive compact SVD of
`centerMat X`. -/
theorem augmentedU_transpose_mul_self {n d r : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X)) :
    (augmentedU D.U)ᵀ * augmentedU D.U = 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1U : Matrix.vecMul (fun _ : Fin n ↦ (1 : ℝ)) D.U = 0 := by
    rw [← isPosCompactSVD_mul_V_inv_diag hD, ← Matrix.vecMul_vecMul, ones_vecMul_centerMat hn X,
      Matrix.zero_vecMul]
  have hU_orth := hD.1
  ext p q
  refine Fin.lastCases ?_ (fun j ↦ ?_) q <;> refine Fin.lastCases ?_ (fun i ↦ ?_) p
  · rw [Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [Matrix.transpose_apply, augmentedU_last, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← mul_inv, Real.mul_self_sqrt hn'.le, mul_inv_cancel₀ hn'.ne']
  · rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
    have h0 := congrFun h1U i
    simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at h0
    simp only [Matrix.transpose_apply, augmentedU_castSucc, augmentedU_last, ← Finset.sum_mul, h0,
      zero_mul]
  · rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
    have h0 := congrFun h1U j
    simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at h0
    simp only [Matrix.transpose_apply, augmentedU_castSucc, augmentedU_last, ← Finset.mul_sum, h0,
      mul_zero]
  · have hij := congrArg (fun M ↦ M i j) hU_orth
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij

end Papers.arxiv_2103_01499

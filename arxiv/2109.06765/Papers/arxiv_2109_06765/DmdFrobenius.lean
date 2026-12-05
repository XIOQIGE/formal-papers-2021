module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Snapshot Matrices, Exact DMD Matrix, and Frobenius Minimum-Norm Optimality

This module formalizes the snapshot data matrices, the exact Dynamic Mode Decomposition (DMD)
matrix, DMD eigenvalues and modes, and the unique minimum-Frobenius-norm characterization of
$A_{\mathrm{DMD}} = Z X^\dagger$ from Section 2.2 of Jan Heiland and Benjamin Unger,
*Identification of linear time-invariant systems with Dynamic Mode Decomposition*
(`arXiv:2109.06765`, `HeiU21-ArXiv.tex`).

## Main declarations

- **Snapshot data matrices, DMD matrix, eigenvalues, and modes**:
  `Papers.arxiv_2109_06765.snapshotMatrixX`,
  `Papers.arxiv_2109_06765.snapshotMatrixZ`,
  `Papers.arxiv_2109_06765.dmdMatrix`,
  `Papers.arxiv_2109_06765.IsDmdEigenvalue`,
  `Papers.arxiv_2109_06765.IsDmdMode`,
  `Papers.arxiv_2109_06765.IsDmdMode.isDmdEigenvalue`.
- **Frobenius least-squares and minimum-norm optimality**:
  `Papers.arxiv_2109_06765.frobenius_norm_sq_sub_mul_eq`,
  `Papers.arxiv_2109_06765.isLeast_frobenius_norm_mul_pinv`,
  `Papers.arxiv_2109_06765.frobenius_norm_eq_min_iff_mul_eq`,
  `Papers.arxiv_2109_06765.frobenius_norm_sq_eq_add_sub_of_mul_eq`,
  `Papers.arxiv_2109_06765.dmd_frobenius_min_norm_iff`,
  `Papers.arxiv_2109_06765.existsUnique_dmd_frobenius_min_norm`,
  `Papers.arxiv_2109_06765.existsUnique_dmdMatrix_frobenius_min_norm`.

## Source correspondence

- `\eqref{eq:DMDdata}` (`HeiU21-ArXiv.tex`, lines 366–374):
  `snapshotMatrixX`, `snapshotMatrixZ`.
- `\eqref{eq:DMDminFrob}` (`HeiU21-ArXiv.tex`, lines 375–382):
  `frobenius_norm_sq_sub_mul_eq`, `isLeast_frobenius_norm_mul_pinv`,
  `frobenius_norm_eq_min_iff_mul_eq`, `frobenius_norm_sq_eq_add_sub_of_mul_eq`,
  `dmd_frobenius_min_norm_iff`, `existsUnique_dmd_frobenius_min_norm`,
  `existsUnique_dmdMatrix_frobenius_min_norm`.
- Definition 2.6 (``, `HeiU21-ArXiv.tex`, lines 383–386):
  `dmdMatrix`, `IsDmdEigenvalue`, `IsDmdMode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix

/-! ### 1. Snapshot data matrices and DMD matrix -/

section SnapshotMatrices

/-- Snapshot matrix `X ∈ ℝ^{n × m}` whose columns are the first `m` state snapshots
`x 0, …, x (m - 1)`. -/
def snapshotMatrixX {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ x j.castSucc i

/-- Definitional equation for `snapshotMatrixX`. -/
theorem snapshotMatrixX_def {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) :
    snapshotMatrixX x = Matrix.of fun i j ↦ x j.castSucc i :=
  rfl

/-- Entrywise evaluation of `snapshotMatrixX`. -/
@[simp, grind =]
theorem snapshotMatrixX_apply {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (i : Fin n) (j : Fin m) :
    snapshotMatrixX x i j = x j.castSucc i :=
  rfl

/-- The `j`-th column of `snapshotMatrixX x` is the snapshot `x j.castSucc`. -/
theorem snapshotMatrixX_col {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (j : Fin m) :
    (snapshotMatrixX x).col j = x j.castSucc :=
  rfl

/-- Shifted snapshot matrix `Z ∈ ℝ^{n × m}` whose columns are the shifted state snapshots
`x 1, …, x m`. -/
def snapshotMatrixZ {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ x j.succ i

/-- Definitional equation for `snapshotMatrixZ`. -/
theorem snapshotMatrixZ_def {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) :
    snapshotMatrixZ x = Matrix.of fun i j ↦ x j.succ i :=
  rfl

/-- Entrywise evaluation of `snapshotMatrixZ`. -/
@[simp, grind =]
theorem snapshotMatrixZ_apply {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (i : Fin n) (j : Fin m) :
    snapshotMatrixZ x i j = x j.succ i :=
  rfl

/-- The `j`-th column of `snapshotMatrixZ x` is the shifted snapshot `x j.succ`. -/
theorem snapshotMatrixZ_col {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (j : Fin m) :
    (snapshotMatrixZ x).col j = x j.succ :=
  rfl

/-- Exact Dynamic Mode Decomposition (DMD) matrix `Z * X.pinv` associated with snapshot data `x`. -/
noncomputable def dmdMatrix {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  snapshotMatrixZ x * (snapshotMatrixX x).pinv

/-- Definitional equation for `dmdMatrix`. -/
theorem dmdMatrix_def {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) :
    dmdMatrix x = snapshotMatrixZ x * (snapshotMatrixX x).pinv :=
  rfl

/-- Predicate stating that `μ : ℝ` is a DMD eigenvalue of `x`, i.e. an eigenvalue of
`(dmdMatrix x).mulVecLin`. -/
def IsDmdEigenvalue {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (μ : ℝ) : Prop :=
  Module.End.HasEigenvalue (dmdMatrix x).mulVecLin μ

/-- Definitional equivalence for `IsDmdEigenvalue`. -/
theorem isDmdEigenvalue_def {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (μ : ℝ) :
    IsDmdEigenvalue x μ ↔ Module.End.HasEigenvalue (dmdMatrix x).mulVecLin μ :=
  Iff.rfl

/-- Characterization of `IsDmdEigenvalue`. -/
@[simp, grind =]
theorem isDmdEigenvalue_iff {n m : ℕ} {x : Fin (m + 1) → Fin n → ℝ} {μ : ℝ} :
    IsDmdEigenvalue x μ ↔ Module.End.HasEigenvalue (dmdMatrix x).mulVecLin μ :=
  Iff.rfl

/-- Predicate stating that `v : Fin n → ℝ` is a DMD mode (nonzero eigenvector) of `dmdMatrix x`
with eigenvalue `μ : ℝ`. -/
def IsDmdMode {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (μ : ℝ) (v : Fin n → ℝ) : Prop :=
  v ≠ 0 ∧ dmdMatrix x *ᵥ v = μ • v

/-- Definitional equivalence for `IsDmdMode`. -/
theorem isDmdMode_def {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) (μ : ℝ) (v : Fin n → ℝ) :
    IsDmdMode x μ v ↔ v ≠ 0 ∧ dmdMatrix x *ᵥ v = μ • v :=
  Iff.rfl

/-- Characterization of `IsDmdMode`. -/
@[simp, grind =]
theorem isDmdMode_iff {n m : ℕ} {x : Fin (m + 1) → Fin n → ℝ} {μ : ℝ} {v : Fin n → ℝ} :
    IsDmdMode x μ v ↔ v ≠ 0 ∧ dmdMatrix x *ᵥ v = μ • v :=
  Iff.rfl

/-- Every DMD mode `v` for `μ` certifies that `μ` is a DMD eigenvalue. -/
theorem IsDmdMode.isDmdEigenvalue {n m : ℕ} {x : Fin (m + 1) → Fin n → ℝ} {μ : ℝ} {v : Fin n → ℝ}
    (hv : IsDmdMode x μ v) : IsDmdEigenvalue x μ := by
  rw [isDmdEigenvalue_iff]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hv.2, hv.1⟩

end SnapshotMatrices

/-! ### 2. Frobenius least-squares and minimum-norm optimality -/

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_trace_mul_transpose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma frobenius_norm_sq_add {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * (A * Bᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose, frobenius_norm_sq_eq_trace_mul_transpose,
    frobenius_norm_sq_eq_trace_mul_transpose, Matrix.transpose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have hsym : (B * Aᵀ).trace = (A * Bᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  linarith

private lemma pinv_mul_self_mul_transpose {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    (X.pinv * X) * Xᵀ = Xᵀ := by
  have hsym : (X.pinv * X)ᵀ = X.pinv * X := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (X.isHermitian_pinv_mul).eq
  calc
    (X.pinv * X) * Xᵀ = (X.pinv * X)ᵀ * Xᵀ := by rw [hsym]
    _ = (X * (X.pinv * X))ᵀ := (Matrix.transpose_mul _ _).symm
    _ = (X * X.pinv * X)ᵀ := by rw [Matrix.mul_assoc]
    _ = Xᵀ := by rw [X.mul_pinv_mul_self]

/-- Frobenius Pythagorean decomposition for the residual `Z - M * X` around `Z * X.pinv`. -/
theorem frobenius_norm_sq_sub_mul_eq {n m : ℕ} (X Z : Matrix (Fin n) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Z - M * X‖ ^ 2 = ‖Z - (Z * X.pinv) * X‖ ^ 2 + ‖(Z * X.pinv - M) * X‖ ^ 2 := by
  have hdecomp : Z - M * X = (Z - (Z * X.pinv) * X) + (Z * X.pinv - M) * X := by
    rw [Matrix.sub_mul]
    abel
  have hcross : ((Z - (Z * X.pinv) * X) * ((Z * X.pinv - M) * X)ᵀ).trace = 0 := by
    have hperp : (Z - (Z * X.pinv) * X) * Xᵀ = 0 := by
      calc
        (Z - (Z * X.pinv) * X) * Xᵀ = Z * Xᵀ - Z * ((X.pinv * X) * Xᵀ) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc Z X.pinv X, Matrix.mul_assoc]
        _ = Z * Xᵀ - Z * Xᵀ := by rw [pinv_mul_self_mul_transpose]
        _ = 0 := sub_self _
    calc
      ((Z - (Z * X.pinv) * X) * ((Z * X.pinv - M) * X)ᵀ).trace
          = (((Z - (Z * X.pinv) * X) * Xᵀ) * (Z * X.pinv - M)ᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hperp, Matrix.zero_mul, Matrix.trace_zero]
  rw [hdecomp, frobenius_norm_sq_add, hcross, mul_zero, add_zero]

/-- `Z * X.pinv` minimizes `M ↦ ‖Z - M * X‖` in the Frobenius norm. -/
theorem isLeast_frobenius_norm_mul_pinv {n m : ℕ} (X Z : Matrix (Fin n) (Fin m) ℝ) :
    ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖Z - (Z * X.pinv) * X‖ ≤ ‖Z - M * X‖ := by
  intro M
  have hsq := frobenius_norm_sq_sub_mul_eq X Z M
  have hle : ‖Z - (Z * X.pinv) * X‖ ^ 2 ≤ ‖Z - M * X‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(Z * X.pinv - M) * X‖]
  nlinarith [norm_nonneg (Z - (Z * X.pinv) * X), norm_nonneg (Z - M * X)]

/-- A matrix `M` minimizes `N ↦ ‖Z - N * X‖` in the Frobenius norm if and only if
`M * X = (Z * X.pinv) * X`. -/
theorem frobenius_norm_eq_min_iff_mul_eq {n m : ℕ} (X Z : Matrix (Fin n) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∀ N : Matrix (Fin n) (Fin n) ℝ, ‖Z - M * X‖ ≤ ‖Z - N * X‖) ↔ M * X = (Z * X.pinv) * X := by
  refine ⟨fun hmin ↦ ?_, fun heq N ↦ ?_⟩
  · have hle : ‖Z - M * X‖ ≤ ‖Z - (Z * X.pinv) * X‖ := hmin (Z * X.pinv)
    have hsq := frobenius_norm_sq_sub_mul_eq X Z M
    have hsq_le : ‖Z - M * X‖ ^ 2 ≤ ‖Z - (Z * X.pinv) * X‖ ^ 2 := by
      nlinarith [norm_nonneg (Z - M * X), norm_nonneg (Z - (Z * X.pinv) * X)]
    have hzero : ‖(Z * X.pinv - M) * X‖ = 0 := by
      nlinarith [sq_nonneg ‖(Z * X.pinv - M) * X‖, norm_nonneg ((Z * X.pinv - M) * X)]
    have hdiff : (Z * X.pinv - M) * X = 0 := norm_eq_zero.mp hzero
    rw [Matrix.sub_mul, sub_eq_zero] at hdiff
    exact hdiff.symm
  · rw [heq]
    exact isLeast_frobenius_norm_mul_pinv X Z N

/-- Frobenius Pythagorean identity for any matrix `M` satisfying `M * X = (Z * X.pinv) * X`. -/
theorem frobenius_norm_sq_eq_add_sub_of_mul_eq {n m : ℕ} {X Z : Matrix (Fin n) (Fin m) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M * X = (Z * X.pinv) * X) :
    ‖M‖ ^ 2 = ‖Z * X.pinv‖ ^ 2 + ‖M - Z * X.pinv‖ ^ 2 := by
  have hdecomp : M = Z * X.pinv + (M - Z * X.pinv) := by abel
  have hsym : (X * X.pinv)ᵀ = X * X.pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (X.isHermitian_mul_pinv).eq
  have hpinv : X.pinv = X.pinv * X.pinvᵀ * Xᵀ := by
    calc
      X.pinv = X.pinv * (X * X.pinv) := by
        rw [← Matrix.mul_assoc, X.pinv_mul_self_mul_pinv]
      _ = X.pinv * (X * X.pinv)ᵀ := by rw [hsym]
      _ = X.pinv * (X.pinvᵀ * Xᵀ) := by rw [Matrix.transpose_mul]
      _ = X.pinv * X.pinvᵀ * Xᵀ := (Matrix.mul_assoc _ _ _).symm
  have hdiff : (M - Z * X.pinv) * X = 0 := by
    rw [Matrix.sub_mul, hM, sub_self]
  have hZXp : Z * X.pinv = Z * X.pinv * X.pinvᵀ * Xᵀ := by
    conv_lhs => rw [hpinv]
    simp only [Matrix.mul_assoc]
  have hcross : ((Z * X.pinv) * (M - Z * X.pinv)ᵀ).trace = 0 := by
    calc
      ((Z * X.pinv) * (M - Z * X.pinv)ᵀ).trace
          = ((Z * X.pinv * X.pinvᵀ * Xᵀ) * (M - Z * X.pinv)ᵀ).trace := by rw [← hZXp]
      _ = (Z * X.pinv * X.pinvᵀ * ((M - Z * X.pinv) * X)ᵀ).trace := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hdiff, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]
  conv_lhs => rw [hdecomp]
  rw [frobenius_norm_sq_add, hcross, mul_zero, add_zero]

/-- A matrix `M` is a minimum-Frobenius-norm minimizer of `N ↦ ‖Z - N * X‖` if and only if
`M = Z * X.pinv`. -/
theorem dmd_frobenius_min_norm_iff {n m : ℕ} (X Z : Matrix (Fin n) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ((∀ N : Matrix (Fin n) (Fin n) ℝ, ‖Z - M * X‖ ≤ ‖Z - N * X‖) ∧
      (∀ N : Matrix (Fin n) (Fin n) ℝ,
        (∀ K : Matrix (Fin n) (Fin n) ℝ, ‖Z - N * X‖ ≤ ‖Z - K * X‖) → ‖M‖ ≤ ‖N‖)) ↔
      M = Z * X.pinv := by
  constructor
  · rintro ⟨hmin, hnorm⟩
    have hmul : M * X = (Z * X.pinv) * X :=
      (frobenius_norm_eq_min_iff_mul_eq X Z M).mp hmin
    have hle : ‖M‖ ≤ ‖Z * X.pinv‖ := hnorm (Z * X.pinv) (isLeast_frobenius_norm_mul_pinv X Z)
    have hsq := frobenius_norm_sq_eq_add_sub_of_mul_eq hmul
    have hsq_le : ‖M‖ ^ 2 ≤ ‖Z * X.pinv‖ ^ 2 := by
      nlinarith [norm_nonneg M, norm_nonneg (Z * X.pinv)]
    have hzero : ‖M - Z * X.pinv‖ = 0 := by
      nlinarith [sq_nonneg ‖M - Z * X.pinv‖, norm_nonneg (M - Z * X.pinv)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl
    refine ⟨isLeast_frobenius_norm_mul_pinv X Z, fun N hN ↦ ?_⟩
    have hmul : N * X = (Z * X.pinv) * X :=
      (frobenius_norm_eq_min_iff_mul_eq X Z N).mp hN
    have hsq := frobenius_norm_sq_eq_add_sub_of_mul_eq hmul
    have hsq_le : ‖Z * X.pinv‖ ^ 2 ≤ ‖N‖ ^ 2 := by
      nlinarith [sq_nonneg ‖N - Z * X.pinv‖]
    nlinarith [norm_nonneg (Z * X.pinv), norm_nonneg N]

/-- `Z * X.pinv` is the unique minimum-Frobenius-norm minimizer of `M ↦ ‖Z - M * X‖`. -/
theorem existsUnique_dmd_frobenius_min_norm {n m : ℕ} (X Z : Matrix (Fin n) (Fin m) ℝ) :
    (∃! M : Matrix (Fin n) (Fin n) ℝ,
      (∀ N : Matrix (Fin n) (Fin n) ℝ, ‖Z - M * X‖ ≤ ‖Z - N * X‖) ∧
      (∀ N : Matrix (Fin n) (Fin n) ℝ,
        (∀ K : Matrix (Fin n) (Fin n) ℝ, ‖Z - N * X‖ ≤ ‖Z - K * X‖) → ‖M‖ ≤ ‖N‖)) ∧
    ((∀ N : Matrix (Fin n) (Fin n) ℝ, ‖Z - (Z * X.pinv) * X‖ ≤ ‖Z - N * X‖) ∧
      (∀ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ N : Matrix (Fin n) (Fin n) ℝ, ‖Z - M * X‖ ≤ ‖Z - N * X‖) →
          ‖Z * X.pinv‖ ≤ ‖M‖ ∧ (‖M‖ ≤ ‖Z * X.pinv‖ → M = Z * X.pinv))) := by
  refine ⟨⟨Z * X.pinv, (dmd_frobenius_min_norm_iff X Z (Z * X.pinv)).mpr rfl,
    fun M hM ↦ (dmd_frobenius_min_norm_iff X Z M).mp hM⟩,
    ⟨isLeast_frobenius_norm_mul_pinv X Z, fun M hM ↦ ?_⟩⟩
  have hle : ‖Z * X.pinv‖ ≤ ‖M‖ :=
    ((dmd_frobenius_min_norm_iff X Z (Z * X.pinv)).mpr rfl).2 M hM
  refine ⟨hle, fun hge ↦ ?_⟩
  have hmul : M * X = (Z * X.pinv) * X := (frobenius_norm_eq_min_iff_mul_eq X Z M).mp hM
  have hsq := frobenius_norm_sq_eq_add_sub_of_mul_eq hmul
  have hsq_le : ‖M‖ ^ 2 ≤ ‖Z * X.pinv‖ ^ 2 := by
    nlinarith [norm_nonneg M, norm_nonneg (Z * X.pinv)]
  have hzero : ‖M - Z * X.pinv‖ = 0 := by
    nlinarith [sq_nonneg ‖M - Z * X.pinv‖, norm_nonneg (M - Z * X.pinv)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- `dmdMatrix x` is the unique minimum-Frobenius-norm minimizer of
`M ↦ ‖snapshotMatrixZ x - M * snapshotMatrixX x‖`. -/
theorem existsUnique_dmdMatrix_frobenius_min_norm {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) :
    (∃! M : Matrix (Fin n) (Fin n) ℝ,
      (∀ N : Matrix (Fin n) (Fin n) ℝ,
        ‖snapshotMatrixZ x - M * snapshotMatrixX x‖ ≤
          ‖snapshotMatrixZ x - N * snapshotMatrixX x‖) ∧
      (∀ N : Matrix (Fin n) (Fin n) ℝ,
        (∀ K : Matrix (Fin n) (Fin n) ℝ,
          ‖snapshotMatrixZ x - N * snapshotMatrixX x‖ ≤
            ‖snapshotMatrixZ x - K * snapshotMatrixX x‖) → ‖M‖ ≤ ‖N‖)) ∧
    ((∀ N : Matrix (Fin n) (Fin n) ℝ,
      ‖snapshotMatrixZ x - dmdMatrix x * snapshotMatrixX x‖ ≤
        ‖snapshotMatrixZ x - N * snapshotMatrixX x‖) ∧
      (∀ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ N : Matrix (Fin n) (Fin n) ℝ,
          ‖snapshotMatrixZ x - M * snapshotMatrixX x‖ ≤
            ‖snapshotMatrixZ x - N * snapshotMatrixX x‖) →
          ‖dmdMatrix x‖ ≤ ‖M‖ ∧ (‖M‖ ≤ ‖dmdMatrix x‖ → M = dmdMatrix x))) := by
  simpa only [dmdMatrix_def] using
    existsUnique_dmd_frobenius_min_norm (snapshotMatrixX x) (snapshotMatrixZ x)

end FrobeniusOptimality

end Papers.arxiv_2109_06765

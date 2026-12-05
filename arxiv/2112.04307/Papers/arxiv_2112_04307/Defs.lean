module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Core Definitions and Exact DMD for piDMD (`arXiv:2112.04307v1`)

This module defines the physics-informed dynamic mode decomposition (piDMD) constrained Procrustes
optimization problem (`Eq:procrustes`), the nearest-matrix specialization (`Eq:nearest`),
unitary invariance and row-wise decomposition of the Frobenius norm, the exact DMD
minimum-norm solution via the Moore–Penrose pseudoinverse (`Eq:exactDMD`), its SVD
factorization, and a general row-wise minimum-norm least-squares theorem used across the
shift-invariant, local, and causal piDMD modules.
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### Core piDMD and Nearest-Matrix Optimization Predicates -/

/-- `IsPiDMDMin M X Y A` states that `A` lies in the matrix constraint set `M` and minimizes the
Frobenius-norm regression residual `‖Y - B * X‖` over all `B ∈ M` (Eq. `Eq:procrustes`). -/
def IsPiDMDMin {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (M : Set (Matrix n n 𝕜)) (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) : Prop :=
  A ∈ M ∧ ∀ B ∈ M, ‖Y - A * X‖ ≤ ‖Y - B * X‖

/-- Definitional unfolding of `IsPiDMDMin`. -/
theorem isPiDMDMin_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (M : Set (Matrix n n 𝕜)) (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) :
    IsPiDMDMin M X Y A ↔ A ∈ M ∧ ∀ B ∈ M, ‖Y - A * X‖ ≤ ‖Y - B * X‖ :=
  Iff.rfl

/-- Characterization of `IsPiDMDMin`. -/
@[simp]
theorem isPiDMDMin_iff {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    {M : Set (Matrix n n 𝕜)} {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} :
    IsPiDMDMin M X Y A ↔ A ∈ M ∧ ∀ B ∈ M, ‖Y - A * X‖ ≤ ‖Y - B * X‖ :=
  Iff.rfl

/-- `IsMinNormPiDMDMin M X Y A` states that `A` is a piDMD minimizer in `M` with minimum Frobenius
norm among all minimizers in `M`. -/
def IsMinNormPiDMDMin {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (M : Set (Matrix n n 𝕜)) (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) : Prop :=
  IsPiDMDMin M X Y A ∧ ∀ B, IsPiDMDMin M X Y B → ‖A‖ ≤ ‖B‖

/-- Definitional unfolding of `IsMinNormPiDMDMin`. -/
theorem isMinNormPiDMDMin_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (M : Set (Matrix n n 𝕜)) (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) :
    IsMinNormPiDMDMin M X Y A ↔ IsPiDMDMin M X Y A ∧ ∀ B, IsPiDMDMin M X Y B → ‖A‖ ≤ ‖B‖ :=
  Iff.rfl

/-- Characterization of `IsMinNormPiDMDMin`. -/
@[simp]
theorem isMinNormPiDMDMin_iff {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    {M : Set (Matrix n n 𝕜)} {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} :
    IsMinNormPiDMDMin M X Y A ↔ IsPiDMDMin M X Y A ∧ ∀ B, IsPiDMDMin M X Y B → ‖A‖ ≤ ‖B‖ :=
  Iff.rfl

/-- `IsNearestMatrixMin M Ahat A` states that `A ∈ M` minimizes `‖Ahat - B‖` over `B ∈ M`
(Eq. `Eq:nearest` in Section 5.1). -/
def IsNearestMatrixMin {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (M : Set (Matrix n n 𝕜)) (Ahat A : Matrix n n 𝕜) : Prop :=
  A ∈ M ∧ ∀ B ∈ M, ‖Ahat - A‖ ≤ ‖Ahat - B‖

/-- Definitional unfolding of `IsNearestMatrixMin`. -/
theorem isNearestMatrixMin_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (M : Set (Matrix n n 𝕜)) (Ahat A : Matrix n n 𝕜) :
    IsNearestMatrixMin M Ahat A ↔ A ∈ M ∧ ∀ B ∈ M, ‖Ahat - A‖ ≤ ‖Ahat - B‖ :=
  Iff.rfl

/-- The nearest-matrix problem is the special case of piDMD with `X = 1` and `Y = Ahat`
(Section 5.1, `conclusions.tex:44`). -/
theorem isNearestMatrixMin_iff_isPiDMDMin_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : Set (Matrix n n 𝕜)} {Ahat A : Matrix n n 𝕜} :
    IsNearestMatrixMin M Ahat A ↔ IsPiDMDMin M 1 Ahat A := by
  simp [IsNearestMatrixMin, IsPiDMDMin]

/-- Exact DMD minimum-norm operator `Y * X.pinv` (Section 2.1, Eq. `Eq:exactDMD`). -/
noncomputable def exactDMD {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (Y X : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  Y * X.pinv

/-- Definitional unfolding of `exactDMD`. -/
theorem exactDMD_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (Y X : Matrix n m 𝕜) : exactDMD Y X = Y * X.pinv := by
  rfl

/-! ### Frobenius Norm Identities and Unitary Invariance -/

/-- Squared Frobenius norm of an `m × n` matrix over `𝕜` as the double sum of squared entry
norms. -/
theorem frobenius_norm_sq_eq_sum {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt hnonneg

/-- Squared Frobenius norm as the real part of `trace (Aᴴ * A)`. -/
theorem frobenius_norm_sq_eq_re_trace {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  rw [frobenius_norm_sq_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, RCLike.star_def, RCLike.mul_conj]
  simp

private lemma frobenius_norm_sq_eq_re_trace_mul_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (A * Aᴴ).trace := by
  rw [frobenius_norm_sq_eq_re_trace, Matrix.trace_mul_comm]

/-- Squared Frobenius norm decomposes as the sum of squared `ℓ²` row norms. -/
theorem frobenius_norm_sq_eq_sum_rows {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i : m, ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ j : n, ‖A i j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp [Real.sq_sqrt hnn]

/-- Left multiplication by a unitary matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_unitary_left {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_unitary_left {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖U * A‖ = ‖A‖ := by
  have h := frobenius_norm_sq_mul_unitary_left hU A
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Right multiplication by a unitary matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_unitary_right {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) {V : Matrix n n 𝕜} (hV : V ∈ Matrix.unitaryGroup n 𝕜) :
    ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hV)
  rw [frobenius_norm_sq_eq_re_trace_mul_conjTranspose,
    frobenius_norm_sq_eq_re_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Aᴴ, hVV, Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_unitary_right {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) {V : Matrix n n 𝕜} (hV : V ∈ Matrix.unitaryGroup n 𝕜) :
    ‖A * V‖ = ‖A‖ := by
  have h := frobenius_norm_sq_mul_unitary_right A hV
  nlinarith [norm_nonneg (A * V), norm_nonneg A]

/-- Expansion of `‖A + B‖ ^ 2` in the Frobenius norm over `[RCLike 𝕜]`. -/
theorem frobenius_norm_sq_add {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A B : Matrix m n 𝕜) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * RCLike.re (Aᴴ * B).trace + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace,
    frobenius_norm_sq_eq_re_trace]
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, map_add, map_add, map_add]
  have hcross : RCLike.re (Bᴴ * A).trace = RCLike.re (Aᴴ * B).trace := by
    have hconj : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
    rw [← hconj, Matrix.trace_conjTranspose]
    simp
  linarith

/-- Expansion of `‖A - B‖ ^ 2` in the Frobenius norm over `[RCLike 𝕜]`. -/
theorem frobenius_norm_sq_sub {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A B : Matrix m n 𝕜) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * RCLike.re (Aᴴ * B).trace + ‖B‖ ^ 2 := by
  have h := frobenius_norm_sq_add A (-B)
  rw [sub_eq_add_neg, h, norm_neg, Matrix.mul_neg, Matrix.trace_neg, map_neg]
  ring

/-! ### Exact DMD and General Matrix Least Squares over `ℝ` or `ℂ` -/

private lemma trace_pinv_residual_orth {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype m]
    (Y : Matrix l m 𝕜) (X : Matrix n m 𝕜) (D : Matrix l n 𝕜) :
    ((Y - (Y * X.pinv) * X)ᴴ * (D * X)).trace = 0 := by
  rw [Matrix.trace_mul_comm]
  have hzero : (D * X) * (Y - (Y * X.pinv) * X)ᴴ = 0 := by
    have hHerm : (X.pinv * X)ᴴ = X.pinv * X := X.isHermitian_pinv_mul.eq
    have hX : X * (X.pinv * X) = X := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    calc
      (D * X) * (Y - (Y * X.pinv) * X)ᴴ
        = D * (X * (Yᴴ - (X.pinv * X)ᴴ * Yᴴ)) := by
          simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D * (X * Yᴴ - (X * (X.pinv * X)) * Yᴴ) := by
          rw [hHerm, Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
      _ = D * (X * Yᴴ - X * Yᴴ) := by rw [hX]
      _ = 0 := by simp
  rw [hzero, Matrix.trace_zero]

/-- Pythagorean residual identity for unconstrained Frobenius-norm matrix regression over
`[RCLike 𝕜]`:
`‖Y - A * X‖ ^ 2 = ‖Y - (Y * X.pinv) * X‖ ^ 2 + ‖(Y * X.pinv - A) * X‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_mul_eq_pinv {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype m]
    (Y : Matrix l m 𝕜) (X : Matrix n m 𝕜) (A : Matrix l n 𝕜) :
    ‖Y - A * X‖ ^ 2 =
      ‖Y - (Y * X.pinv) * X‖ ^ 2 + ‖(Y * X.pinv - A) * X‖ ^ 2 := by
  have hsplit : Y - A * X = (Y - (Y * X.pinv) * X) + (Y * X.pinv - A) * X := by
    rw [Matrix.sub_mul]
    abel
  rw [hsplit, frobenius_norm_sq_add, trace_pinv_residual_orth]
  simp

/-- `Y * X.pinv` minimizes `‖Y - A * X‖` over all matrices `A : Matrix l n 𝕜`. -/
theorem frobenius_norm_sub_pinv_mul_le {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype m]
    (Y : Matrix l m 𝕜) (X : Matrix n m 𝕜) (A : Matrix l n 𝕜) :
    ‖Y - (Y * X.pinv) * X‖ ≤ ‖Y - A * X‖ := by
  have h := frobenius_norm_sq_sub_mul_eq_pinv Y X A
  have hnn : 0 ≤ ‖(Y * X.pinv - A) * X‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (Y - (Y * X.pinv) * X), norm_nonneg (Y - A * X)]

/-- A matrix `A` attains the minimum Frobenius residual `‖Y - (Y * X.pinv) * X‖` iff
`A * X = (Y * X.pinv) * X`. -/
theorem frobenius_norm_sub_mul_eq_pinv_iff {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype m]
    (Y : Matrix l m 𝕜) (X : Matrix n m 𝕜) (A : Matrix l n 𝕜) :
    ‖Y - A * X‖ = ‖Y - (Y * X.pinv) * X‖ ↔ A * X = (Y * X.pinv) * X := by
  constructor
  · intro hEq
    have h := frobenius_norm_sq_sub_mul_eq_pinv Y X A
    rw [hEq] at h
    have hzero : ‖(Y * X.pinv - A) * X‖ = 0 := by nlinarith [norm_nonneg ((Y * X.pinv - A) * X)]
    have hsub : (Y * X.pinv - A) * X = 0 := norm_eq_zero.mp hzero
    rw [Matrix.sub_mul, sub_eq_zero] at hsub
    exact hsub.symm
  · intro hEq
    rw [hEq]

/-- Minimum-norm Pythagorean decomposition: if `A * X = (Y * X.pinv) * X`, then
`‖A‖ ^ 2 = ‖Y * X.pinv‖ ^ 2 + ‖A - Y * X.pinv‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_add_pinv_of_mul_eq {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype m]
    {Y : Matrix l m 𝕜} {X : Matrix n m 𝕜} {A : Matrix l n 𝕜}
    (hA : A * X = (Y * X.pinv) * X) :
    ‖A‖ ^ 2 = ‖Y * X.pinv‖ ^ 2 + ‖A - Y * X.pinv‖ ^ 2 := by
  have hsplit : A = Y * X.pinv + (A - Y * X.pinv) := by abel
  conv_lhs => rw [hsplit]
  rw [frobenius_norm_sq_add]
  suffices hzero : ((Y * X.pinv)ᴴ * (A - Y * X.pinv)).trace = 0 by
    rw [hzero]
    simp
  rw [Matrix.trace_mul_comm]
  have hDX : (A - Y * X.pinv) * X = 0 := by rw [Matrix.sub_mul, hA, sub_self]
  have hHerm : (X * X.pinv)ᴴ = X * X.pinv := X.isHermitian_mul_pinv.eq
  have hDpinv : (A - Y * X.pinv) * (X.pinv)ᴴ = 0 := by
    calc
      (A - Y * X.pinv) * (X.pinv)ᴴ
        = (A - Y * X.pinv) * (X.pinv * X * X.pinv)ᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
      _ = (A - Y * X.pinv) * ((X * X.pinv)ᴴ * X.pinvᴴ) := by
          rw [Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = (A - Y * X.pinv) * ((X * X.pinv) * X.pinvᴴ) := by rw [hHerm]
      _ = ((A - Y * X.pinv) * X) * (X.pinv * X.pinvᴴ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hDX, Matrix.zero_mul]
  have hprod : (A - Y * X.pinv) * (Y * X.pinv)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hDpinv, Matrix.zero_mul]
  rw [hprod, Matrix.trace_zero]

/-- Minimum-norm inequality: among all least-squares solutions `A * X = (Y * X.pinv) * X`,
`Y * X.pinv` has minimum Frobenius norm. -/
theorem frobenius_norm_pinv_le_of_mul_eq {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype m]
    {Y : Matrix l m 𝕜} {X : Matrix n m 𝕜} {A : Matrix l n 𝕜}
    (hA : A * X = (Y * X.pinv) * X) :
    ‖Y * X.pinv‖ ≤ ‖A‖ := by
  have h := frobenius_norm_sq_eq_add_pinv_of_mul_eq hA
  nlinarith [norm_nonneg (Y * X.pinv), norm_nonneg A, sq_nonneg ‖A - Y * X.pinv‖]

/-- Uniqueness of the minimum-norm least-squares solution: if `A * X = (Y * X.pinv) * X` and
`‖A‖ = ‖Y * X.pinv‖`, then `A = Y * X.pinv`. -/
theorem eq_mul_pinv_of_mul_eq_of_norm_eq {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype m]
    {Y : Matrix l m 𝕜} {X : Matrix n m 𝕜} {A : Matrix l n 𝕜}
    (hA : A * X = (Y * X.pinv) * X) (hnorm : ‖A‖ = ‖Y * X.pinv‖) :
    A = Y * X.pinv := by
  have h := frobenius_norm_sq_eq_add_pinv_of_mul_eq hA
  rw [hnorm] at h
  have hzero : ‖A - Y * X.pinv‖ = 0 := by nlinarith [norm_nonneg (A - Y * X.pinv)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Characterization of unconstrained piDMD minimizers: `A` minimizes `‖Y - A * X‖` over
`Set.univ` iff `A * X = exactDMD Y X * X`. -/
theorem isPiDMDMin_univ_iff {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} :
    IsPiDMDMin Set.univ X Y A ↔ A * X = exactDMD Y X * X := by
  rw [isPiDMDMin_iff]
  constructor
  · intro ⟨_, hmin⟩
    have hle₁ := hmin (exactDMD Y X) (Set.mem_univ _)
    have hle₂ := frobenius_norm_sub_pinv_mul_le Y X A
    exact (frobenius_norm_sub_mul_eq_pinv_iff Y X A).mp (le_antisymm hle₁ hle₂)
  · intro hEq
    refine ⟨Set.mem_univ _, fun B _ ↦ ?_⟩
    rw [hEq, exactDMD_def]
    exact frobenius_norm_sub_pinv_mul_le Y X B

/-- Exact DMD `exactDMD Y X = Y * X.pinv` is a minimum-norm solution to unconstrained DMD
regression (Section 2.1, Eq. `Eq:exactDMD`). -/
theorem isMinNormPiDMDMin_exactDMD {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) :
    IsMinNormPiDMDMin Set.univ X Y (exactDMD Y X) := by
  refine ⟨isPiDMDMin_univ_iff.mpr rfl, fun B hB ↦ ?_⟩
  exact frobenius_norm_pinv_le_of_mul_eq (isPiDMDMin_univ_iff.mp hB)

/-- Exact DMD `Y * X.pinv` is the **unique** minimum-Frobenius-norm solution to unconstrained
DMD regression (Section 2.1, Eq. `Eq:exactDMD`). -/
theorem existsUnique_isMinNormPiDMDMin_univ {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) :
    ∃! A : Matrix n n 𝕜, IsMinNormPiDMDMin Set.univ X Y A := by
  refine ⟨exactDMD Y X, isMinNormPiDMDMin_exactDMD X Y, fun A hA ↦ ?_⟩
  have hAX : A * X = (Y * X.pinv) * X := isPiDMDMin_univ_iff.mp hA.1
  have hle₁ : ‖A‖ ≤ ‖exactDMD Y X‖ := hA.2 (exactDMD Y X) (isPiDMDMin_univ_iff.mpr rfl)
  have hle₂ : ‖exactDMD Y X‖ ≤ ‖A‖ := frobenius_norm_pinv_le_of_mul_eq hAX
  exact eq_mul_pinv_of_mul_eq_of_norm_eq hAX (le_antisymm hle₁ hle₂)

/-! ### SVD Formula for the Pseudoinverse and Exact DMD (`Eq:exactDMD`) -/

/-- Pseudoinverse of a unitary-equivalent matrix: if `U` and `V` are unitary and
`X = U * Σ * Vᴴ`, then `X.pinv = V * Σ.pinv * Uᴴ`. -/
theorem pinv_eq_of_unitary_factorization {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X S : Matrix n m 𝕜} {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hV : V ∈ Matrix.unitaryGroup m 𝕜)
    (hX : X = U * S * Vᴴ) :
    X.pinv = V * S.pinv * Uᴴ := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff, hX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      U * S * Vᴴ * (V * S.pinv * Uᴴ) * (U * S * Vᴴ)
        = U * S * (Vᴴ * V) * S.pinv * (Uᴴ * U) * S * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (S * S.pinv * S) * Vᴴ := by
          rw [hVV, hUU]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * S * Vᴴ := by rw [Matrix.mul_pinv_mul_self, Matrix.mul_assoc]
  · calc
      V * S.pinv * Uᴴ * (U * S * Vᴴ) * (V * S.pinv * Uᴴ)
        = V * S.pinv * (Uᴴ * U) * S * (Vᴴ * V) * S.pinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (S.pinv * S * S.pinv) * Uᴴ := by
          rw [hUU, hVV]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V * S.pinv * Uᴴ := by rw [Matrix.pinv_mul_self_mul_pinv, Matrix.mul_assoc]
  · have hmul : U * S * Vᴴ * (V * S.pinv * Uᴴ) = U * (S * S.pinv) * Uᴴ := by
      calc
        U * S * Vᴴ * (V * S.pinv * Uᴴ)
          = U * S * (Vᴴ * V) * S.pinv * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (S * S.pinv) * Uᴴ := by
            rw [hVV]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, S.isHermitian_mul_pinv.eq]
    simp only [Matrix.mul_assoc]
  · have hmul : V * S.pinv * Uᴴ * (U * S * Vᴴ) = V * (S.pinv * S) * Vᴴ := by
      calc
        V * S.pinv * Uᴴ * (U * S * Vᴴ)
          = V * S.pinv * (Uᴴ * U) * S * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (S.pinv * S) * Vᴴ := by
            rw [hUU]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, S.isHermitian_pinv_mul.eq]
    simp only [Matrix.mul_assoc]

/-- SVD formula for exact DMD (`Eq:exactDMD`, `dmd.tex:45`): if `X = U * S * Vᴴ` with unitary
`U, V`, then `exactDMD Y X = Y * V * S.pinv * Uᴴ`. -/
theorem exactDMD_eq_svd {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X Y S : Matrix n m 𝕜} {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hV : V ∈ Matrix.unitaryGroup m 𝕜)
    (hX : X = U * S * Vᴴ) :
    exactDMD Y X = Y * V * S.pinv * Uᴴ := by
  rw [exactDMD_def, pinv_eq_of_unitary_factorization hU hV hX]
  simp only [Matrix.mul_assoc]

/-! ### Row-Wise Minimum-Norm Least-Squares Characterization -/

/-- Minimum-norm row solution `y ᵥ* B.pinv` to `min_a ‖y - a ᵥ* B‖_2`, used in shift-invariant,
local, and causal piDMD. -/
noncomputable def rowMinNormSol {𝕜 k m : Type*} [RCLike 𝕜] [Fintype k] [Fintype m]
    (y : m → 𝕜) (B : Matrix k m 𝕜) : k → 𝕜 :=
  (Matrix.replicateRow (Fin 1) y * B.pinv) 0

/-- Definitional unfolding of `rowMinNormSol`. -/
theorem rowMinNormSol_def {𝕜 k m : Type*} [RCLike 𝕜] [Fintype k] [Fintype m]
    (y : m → 𝕜) (B : Matrix k m 𝕜) :
    rowMinNormSol y B = (Matrix.replicateRow (Fin 1) y * B.pinv) 0 := by
  rfl

/-- Frobenius norm of a single-row matrix equals the Euclidean `ℓ²` norm of the row vector. -/
theorem frobenius_norm_replicateRow {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] (v : m → 𝕜) :
    ‖Matrix.replicateRow (Fin 1) v‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖Matrix.replicateRow (Fin 1) v‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_rows]
    have h0 : Matrix.replicateRow (Fin 1) v 0 = v := rfl
    simp [h0]
  nlinarith [norm_nonneg (Matrix.replicateRow (Fin 1) v), norm_nonneg (WithLp.toLp 2 v)]

/-- Row-wise Pythagorean residual identity:
`‖y - a ᵥ* B‖_2 ^ 2 = ‖y - rowMinNormSol y B ᵥ* B‖_2 ^ 2 + ‖(rowMinNormSol y B - a) ᵥ* B‖_2 ^ 2`. -/
theorem row_norm_sq_sub_vecMul_eq_pinv {𝕜 k m : Type*} [RCLike 𝕜] [Fintype k] [Fintype m]
    (y : m → 𝕜) (B : Matrix k m 𝕜) (a : k → 𝕜) :
    ‖WithLp.toLp 2 (y - a ᵥ* B)‖ ^ 2 =
      ‖WithLp.toLp 2 (y - rowMinNormSol y B ᵥ* B)‖ ^ 2 +
        ‖WithLp.toLp 2 ((rowMinNormSol y B - a) ᵥ* B)‖ ^ 2 := by
  have h := frobenius_norm_sq_sub_mul_eq_pinv
    (Matrix.replicateRow (Fin 1) y) B (Matrix.replicateRow (Fin 1) a)
  have hrow1 : Matrix.replicateRow (Fin 1) y - Matrix.replicateRow (Fin 1) a * B =
      Matrix.replicateRow (Fin 1) (y - a ᵥ* B) := by
    ext i j
    simp [Matrix.replicateRow_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hrow2 : Matrix.replicateRow (Fin 1) y - (Matrix.replicateRow (Fin 1) y * B.pinv) * B =
      Matrix.replicateRow (Fin 1) (y - rowMinNormSol y B ᵥ* B) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [Matrix.replicateRow_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      rowMinNormSol_def]
  have hrow3 : (Matrix.replicateRow (Fin 1) y * B.pinv - Matrix.replicateRow (Fin 1) a) * B =
      Matrix.replicateRow (Fin 1) ((rowMinNormSol y B - a) ᵥ* B) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [Matrix.replicateRow_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      rowMinNormSol_def]
  rw [hrow1, hrow2, hrow3, frobenius_norm_replicateRow, frobenius_norm_replicateRow,
    frobenius_norm_replicateRow] at h
  exact h

/-- `rowMinNormSol y B` minimizes `‖y - a ᵥ* B‖_2` over all `a : k → 𝕜`. -/
theorem row_norm_sub_vecMul_le {𝕜 k m : Type*} [RCLike 𝕜] [Fintype k] [Fintype m]
    (y : m → 𝕜) (B : Matrix k m 𝕜) (a : k → 𝕜) :
    ‖WithLp.toLp 2 (y - rowMinNormSol y B ᵥ* B)‖ ≤ ‖WithLp.toLp 2 (y - a ᵥ* B)‖ := by
  have h := row_norm_sq_sub_vecMul_eq_pinv y B a
  nlinarith [norm_nonneg (WithLp.toLp 2 (y - rowMinNormSol y B ᵥ* B)),
    norm_nonneg (WithLp.toLp 2 (y - a ᵥ* B)),
    sq_nonneg ‖WithLp.toLp 2 ((rowMinNormSol y B - a) ᵥ* B)‖]

/-- Minimum-norm property of `rowMinNormSol y B`: any row minimizer `a` satisfies
`‖rowMinNormSol y B‖_2 ≤ ‖a‖_2`. -/
theorem row_norm_minNormSol_le_of_le {𝕜 k m : Type*} [RCLike 𝕜] [Fintype k] [Fintype m]
    {y : m → 𝕜} {B : Matrix k m 𝕜} {a : k → 𝕜}
    (ha : ∀ b : k → 𝕜, ‖WithLp.toLp 2 (y - a ᵥ* B)‖ ≤ ‖WithLp.toLp 2 (y - b ᵥ* B)‖) :
    ‖WithLp.toLp 2 (rowMinNormSol y B)‖ ≤ ‖WithLp.toLp 2 a‖ := by
  have heq : ‖WithLp.toLp 2 (y - a ᵥ* B)‖ = ‖WithLp.toLp 2 (y - rowMinNormSol y B ᵥ* B)‖ :=
    le_antisymm (ha (rowMinNormSol y B)) (row_norm_sub_vecMul_le y B a)
  have hsq := row_norm_sq_sub_vecMul_eq_pinv y B a
  rw [heq] at hsq
  have hz : ‖WithLp.toLp 2 ((rowMinNormSol y B - a) ᵥ* B)‖ = 0 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ((rowMinNormSol y B - a) ᵥ* B))]
  have hsub : (rowMinNormSol y B - a) ᵥ* B = 0 := by
    have h0 := norm_eq_zero.mp hz
    ext j
    exact congrArg (fun v : EuclideanSpace 𝕜 m ↦ v.ofLp j) h0
  have hAX : Matrix.replicateRow (Fin 1) a * B =
      (Matrix.replicateRow (Fin 1) y * B.pinv) * B := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hj := congrFun hsub j
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero] at hj
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, rowMinNormSol_def] at hj ⊢
    exact hj.symm
  have hle := frobenius_norm_pinv_le_of_mul_eq hAX
  have hrowS : Matrix.replicateRow (Fin 1) y * B.pinv =
      Matrix.replicateRow (Fin 1) (rowMinNormSol y B) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  rw [hrowS, frobenius_norm_replicateRow, frobenius_norm_replicateRow] at hle
  exact hle

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness: on `2 × 2` real matrices, `X = 1` and `Y = diagonal ![2, 3]` admit
`exactDMD Y X = diagonal ![2, 3]` as a nontrivial minimum-norm piDMD minimizer. -/
theorem exists_isMinNormPiDMDMin_witness :
    ∃ (X Y A : Matrix (Fin 2) (Fin 2) ℝ),
      X ≠ 0 ∧ Y ≠ 0 ∧ A ≠ 0 ∧ IsMinNormPiDMDMin Set.univ X Y A := by
  refine ⟨1, Matrix.diagonal ![2, 3], Matrix.diagonal ![2, 3], ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · have hEq : exactDMD (Matrix.diagonal (![2, 3] : Fin 2 → ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![2, 3] := by
      rw [exactDMD_def, Matrix.pinv_one, Matrix.mul_one]
    simpa [hEq] using isMinNormPiDMDMin_exactDMD
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.diagonal (![2, 3] : Fin 2 → ℝ))

end

end Papers.arxiv_2112_04307

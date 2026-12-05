module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Motta, "Joint Mean-Vector and
   Var-Matrix estimation for Locally Stationary VAR(1) processes", arXiv:2104.11358 (v1),
   https://arxiv.org/abs/2104.11358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions for Locally Stationary VAR(1) Processes and Weighted Least Squares

This module defines the locally stationary vector autoregression of order one (`LS-VAR(1)`),
design and kernel weight matrices, weighted least squares objectives, and closed-form
local-constant and local-linear estimators from Sections 2 and 3 of Motta (`arXiv:2104.11358v1`).

## Main declarations

* `Papers.arxiv_2104_11358.rescaledTime`, `Papers.arxiv_2104_11358.prevRescaledTime`:
  rescaled observation times `t / T` and `(t - 1) / T` indexed by `t : Fin T`.
* `Papers.arxiv_2104_11358.IsZeroMeanLSVAR1` and
  `Papers.arxiv_2104_11358.IsLSVAR1WithMean`: zero-mean and time-varying-mean `LS-VAR(1)`
  recurrences.
* `Papers.arxiv_2104_11358.lagDesignMatrix`, `Papers.arxiv_2104_11358.leadDesignMatrix`,
  `Papers.arxiv_2104_11358.augDesignMatrix`, `Papers.arxiv_2104_11358.kernelWeightDiag`,
  `Papers.arxiv_2104_11358.timeOffsetDiag`, `Papers.arxiv_2104_11358.localLinearDesign`:
  design, kernel weight, and local-linear covariate matrices.
* `Papers.arxiv_2104_11358.localConstWlsLoss`,
  `Papers.arxiv_2104_11358.localLinearWlsLoss`: local-constant and local-linear weighted least
  squares loss functions.
* `Papers.arxiv_2104_11358.ywMatrixEst`, `Papers.arxiv_2104_11358.localConstRegEst`,
  `Papers.arxiv_2104_11358.localLinearWeightMatrix`,
  `Papers.arxiv_2104_11358.localLinearRegEst`: localized Yule–Walker, local-constant WLS, and
  local-linear WLS closed-form estimators.

## Source correspondence

* Section 2, Equations (``), (``), (``), (``),
  (``), (``).
* Section 3, Equations (``), (``), (``), (``),
  (``), (``), (``), (``), (``),
  (``), (``), (``), (``), (``),
  (``), (``), (``), (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11358

open scoped Matrix

section TimeGrid

/-- Rescaled observation time `((t : ℕ) + 1) / T` for `t : Fin T`. -/
noncomputable def rescaledTime (T : ℕ) (t : Fin T) : ℝ :=
  ((t : ℕ) + 1 : ℝ) / (T : ℝ)

/-- Definitional equation for `rescaledTime`. -/
theorem rescaledTime_def (T : ℕ) (t : Fin T) :
    rescaledTime T t = ((t : ℕ) + 1 : ℝ) / (T : ℝ) := by
  rfl

/-- Rescaled lagged observation time `(t : ℕ) / T` corresponding to index `t ∈ {0,…,T-1}`. -/
noncomputable def prevRescaledTime (T : ℕ) (t : Fin T) : ℝ :=
  (t : ℕ) / (T : ℝ)

/-- Definitional equation for `prevRescaledTime`. -/
theorem prevRescaledTime_def (T : ℕ) (t : Fin T) :
    prevRescaledTime T t = (t : ℕ) / (T : ℝ) := by
  rfl

@[simp, grind =]
theorem prevRescaledTime_zero (T : ℕ) [NeZero T] :
    prevRescaledTime T 0 = 0 := by
  simp [prevRescaledTime]

end TimeGrid

section Models

/-- Zero-mean locally stationary `VAR(1)` recurrence `X_t = A(t/T) X_{t-1} + ε_t` for `t = 1,…,T`
with initial condition `X_0 = 0`. -/
def IsZeroMeanLSVAR1 {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (ε : Fin T → Fin r → ℝ) : Prop :=
  X 0 = 0 ∧ ∀ t : Fin T, X t.succ = A (rescaledTime T t) *ᵥ X t.castSucc + ε t

/-- Definitional equation for `IsZeroMeanLSVAR1`. -/
theorem isZeroMeanLSVAR1_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (ε : Fin T → Fin r → ℝ) :
    IsZeroMeanLSVAR1 X A ε =
      (X 0 = 0 ∧ ∀ t : Fin T, X t.succ = A (rescaledTime T t) *ᵥ X t.castSucc + ε t) := by
  rfl

@[simp, grind =]
theorem isZeroMeanLSVAR1_iff {T r : ℕ} {X : Fin (T + 1) → Fin r → ℝ}
    {A : ℝ → Matrix (Fin r) (Fin r) ℝ} {ε : Fin T → Fin r → ℝ} :
    IsZeroMeanLSVAR1 X A ε ↔
      (X 0 = 0 ∧ ∀ t : Fin T, X t.succ = A (rescaledTime T t) *ᵥ X t.castSucc + ε t) := by
  rfl

/-- Locally stationary `VAR(1)` recurrence with time-varying mean `μ`:
`X_t - μ(t/T) = A(t/T) (X_{t-1} - μ((t-1)/T)) + ε_t` with `X_0 = 0` and `μ(0) = 0`. -/
def IsLSVAR1WithMean {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (μ : ℝ → Fin r → ℝ) (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (ε : Fin T → Fin r → ℝ) : Prop :=
  X 0 = 0 ∧ μ 0 = 0 ∧
    ∀ t : Fin T,
      X t.succ - μ (rescaledTime T t) =
        A (rescaledTime T t) *ᵥ (X t.castSucc - μ (prevRescaledTime T t)) + ε t

/-- Definitional equation for `IsLSVAR1WithMean`. -/
theorem isLSVAR1WithMean_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (μ : ℝ → Fin r → ℝ) (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (ε : Fin T → Fin r → ℝ) :
    IsLSVAR1WithMean X μ A ε =
      (X 0 = 0 ∧ μ 0 = 0 ∧
        ∀ t : Fin T,
          X t.succ - μ (rescaledTime T t) =
            A (rescaledTime T t) *ᵥ (X t.castSucc - μ (prevRescaledTime T t)) + ε t) := by
  rfl

@[simp, grind =]
theorem isLSVAR1WithMean_iff {T r : ℕ} {X : Fin (T + 1) → Fin r → ℝ}
    {μ : ℝ → Fin r → ℝ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ} {ε : Fin T → Fin r → ℝ} :
    IsLSVAR1WithMean X μ A ε ↔
      (X 0 = 0 ∧ μ 0 = 0 ∧
        ∀ t : Fin T,
          X t.succ - μ (rescaledTime T t) =
            A (rescaledTime T t) *ᵥ (X t.castSucc - μ (prevRescaledTime T t)) + ε t) := by
  rfl

/-- Time-varying intercept `m(t/T) = μ(t/T) - A(t/T) μ((t-1)/T)`. -/
def interceptVec {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (μ : ℝ → Fin r → ℝ)
    (uCurr uPrev : ℝ) : Fin r → ℝ :=
  μ uCurr - A uCurr *ᵥ μ uPrev

/-- Definitional equation for `interceptVec`. -/
theorem interceptVec_def {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (μ : ℝ → Fin r → ℝ)
    (uCurr uPrev : ℝ) :
    interceptVec A μ uCurr uPrev = μ uCurr - A uCurr *ᵥ μ uPrev := by
  rfl

@[simp, grind =]
theorem interceptVec_apply {r : ℕ} (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (μ : ℝ → Fin r → ℝ)
    (uCurr uPrev : ℝ) (i : Fin r) :
    interceptVec A μ uCurr uPrev i = μ uCurr i - (A uCurr *ᵥ μ uPrev) i := by
  rfl

/-- Combined `r × (1 + r)` parameter matrix `B = [m | A]`. -/
def augRegMatrix {r : ℕ} (m : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Unit ⊕ Fin r) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun _ ↦ m i) (A i) j

/-- Definitional equation for `augRegMatrix`. -/
theorem augRegMatrix_def {r : ℕ} (m : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    augRegMatrix m A = Matrix.of fun i j ↦ Sum.elim (fun _ ↦ m i) (A i) j := by
  rfl

@[simp, grind =]
theorem augRegMatrix_apply_inl {r : ℕ} (m : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (i : Fin r) (u : Unit) :
    augRegMatrix m A i (Sum.inl u) = m i := by
  rfl

@[simp, grind =]
theorem augRegMatrix_apply_inr {r : ℕ} (m : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) :
    augRegMatrix m A i (Sum.inr j) = A i j := by
  rfl

/-- Augmented `(1 + r)` regressor vector `Z_t = [1; X_{t-1}]`. -/
def augLagVec {r : ℕ} (x : Fin r → ℝ) : Unit ⊕ Fin r → ℝ :=
  Sum.elim (fun _ ↦ (1 : ℝ)) x

/-- Definitional equation for `augLagVec`. -/
theorem augLagVec_def {r : ℕ} (x : Fin r → ℝ) :
    augLagVec x = Sum.elim (fun _ ↦ (1 : ℝ)) x := by
  rfl

@[simp, grind =]
theorem augLagVec_inl {r : ℕ} (x : Fin r → ℝ) (u : Unit) :
    augLagVec x (Sum.inl u) = 1 := by
  rfl

@[simp, grind =]
theorem augLagVec_inr {r : ℕ} (x : Fin r → ℝ) (j : Fin r) :
    augLagVec x (Sum.inr j) = x j := by
  rfl

@[simp]
theorem augRegMatrix_mulVec_augLagVec {r : ℕ} (m : Fin r → ℝ)
    (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) :
    augRegMatrix m A *ᵥ augLagVec x = m + A *ᵥ x := by
  ext i
  simp [Matrix.mulVec, dotProduct, augRegMatrix, augLagVec]

/-- Rewriting the mean-adjusted `LS-VAR(1)` equation in augmented regression form
`X_t = B(t/T) Z_t + ε_t`. -/
theorem isLSVAR1WithMean_iff_augReg {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (μ : ℝ → Fin r → ℝ) (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (ε : Fin T → Fin r → ℝ) :
    IsLSVAR1WithMean X μ A ε ↔
      (X 0 = 0 ∧ μ 0 = 0 ∧
        ∀ t : Fin T,
          X t.succ =
            augRegMatrix (interceptVec A μ (rescaledTime T t) (prevRescaledTime T t))
              (A (rescaledTime T t)) *ᵥ augLagVec (X t.castSucc) + ε t) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [augRegMatrix_mulVec_augLagVec, interceptVec_def, Matrix.mulVec_sub]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith

end Models

section DesignMatrices

/-- `T × r` lagged design matrix `X_0` whose rows are `X_0ᵀ, …, X_{T-1}ᵀ`. -/
def lagDesignMatrix {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) : Matrix (Fin T) (Fin r) ℝ :=
  Matrix.of fun t j ↦ X t.castSucc j

/-- Definitional equation for `lagDesignMatrix`. -/
theorem lagDesignMatrix_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) :
    lagDesignMatrix X = Matrix.of fun t j ↦ X t.castSucc j := by
  rfl

@[simp, grind =]
theorem lagDesignMatrix_apply {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) (t : Fin T) (j : Fin r) :
    lagDesignMatrix X t j = X t.castSucc j := by
  rfl

/-- `T × r` response design matrix `X_1` whose rows are `X_1ᵀ, …, X_Tᵀ`. -/
def leadDesignMatrix {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) : Matrix (Fin T) (Fin r) ℝ :=
  Matrix.of fun t j ↦ X t.succ j

/-- Definitional equation for `leadDesignMatrix`. -/
theorem leadDesignMatrix_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) :
    leadDesignMatrix X = Matrix.of fun t j ↦ X t.succ j := by
  rfl

@[simp, grind =]
theorem leadDesignMatrix_apply {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) (t : Fin T) (j : Fin r) :
    leadDesignMatrix X t j = X t.succ j := by
  rfl

/-- `T × 1` column matrix `1_T` of ones. -/
def onesCol (T : ℕ) : Matrix (Fin T) Unit ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional equation for `onesCol`. -/
theorem onesCol_def (T : ℕ) : onesCol T = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem onesCol_apply (T : ℕ) (t : Fin T) (u : Unit) : onesCol T t u = 1 := by
  rfl

/-- `T × (1 + r)` augmented design matrix `Z_0 = [1_T | X_0]`. -/
def augDesignMatrix {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) :
    Matrix (Fin T) (Unit ⊕ Fin r) ℝ :=
  Matrix.of fun t j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (lagDesignMatrix X t) j

/-- Definitional equation for `augDesignMatrix`. -/
theorem augDesignMatrix_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) :
    augDesignMatrix X = Matrix.of fun t j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (lagDesignMatrix X t) j := by
  rfl

@[simp, grind =]
theorem augDesignMatrix_apply_inl {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (t : Fin T) (u : Unit) :
    augDesignMatrix X t (Sum.inl u) = 1 := by
  rfl

@[simp, grind =]
theorem augDesignMatrix_apply_inr {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (t : Fin T) (j : Fin r) :
    augDesignMatrix X t (Sum.inr j) = X t.castSucc j := by
  rfl

/-- Rescaled kernel function `K_h(x) = h⁻¹ * K(x / h)`. -/
noncomputable def scaledKernel (K : ℝ → ℝ) (h x : ℝ) : ℝ :=
  h⁻¹ * K (x / h)

/-- Definitional equation for `scaledKernel`. -/
theorem scaledKernel_def (K : ℝ → ℝ) (h x : ℝ) :
    scaledKernel K h x = h⁻¹ * K (x / h) := by
  rfl

/-- `T × T` diagonal kernel weight matrix `K_T(u) = diag(K_h(t/T - u))_{1 ≤ t ≤ T}`. -/
noncomputable def kernelWeightDiag (T : ℕ) (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal fun t : Fin T ↦ scaledKernel K h (rescaledTime T t - u)

/-- Definitional equation for `kernelWeightDiag`. -/
theorem kernelWeightDiag_def (T : ℕ) (K : ℝ → ℝ) (h u : ℝ) :
    kernelWeightDiag T K h u =
      Matrix.diagonal fun t : Fin T ↦ scaledKernel K h (rescaledTime T t - u) := by
  rfl

@[simp, grind =]
theorem kernelWeightDiag_apply (T : ℕ) (K : ℝ → ℝ) (h u : ℝ) (s t : Fin T) :
    kernelWeightDiag T K h u s t =
      if s = t then scaledKernel K h (rescaledTime T s - u) else 0 := by
  simp [kernelWeightDiag, Matrix.diagonal_apply]

/-- `T × T` diagonal time-offset matrix `Δ_1(u) = diag(t/T - u)_{1 ≤ t ≤ T}`. -/
noncomputable def timeOffsetDiag (T : ℕ) (u : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal fun t : Fin T ↦ rescaledTime T t - u

/-- Definitional equation for `timeOffsetDiag`. -/
theorem timeOffsetDiag_def (T : ℕ) (u : ℝ) :
    timeOffsetDiag T u = Matrix.diagonal fun t : Fin T ↦ rescaledTime T t - u := by
  rfl

@[simp, grind =]
theorem timeOffsetDiag_apply (T : ℕ) (u : ℝ) (s t : Fin T) :
    timeOffsetDiag T u s t = if s = t then rescaledTime T s - u else 0 := by
  simp [timeOffsetDiag, Matrix.diagonal_apply]

/-- `T × 2(1 + r)` local-linear design matrix `Z̃_0 = [Z_0 | Δ_1(u) Z_0]`. -/
noncomputable def localLinearDesign {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) (u : ℝ) :
    Matrix (Fin T) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ :=
  Matrix.of fun t j ↦ Sum.elim (augDesignMatrix X t) ((timeOffsetDiag T u * augDesignMatrix X) t) j

/-- Definitional equation for `localLinearDesign`. -/
theorem localLinearDesign_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) (u : ℝ) :
    localLinearDesign X u =
      Matrix.of fun t j ↦
        Sum.elim (augDesignMatrix X t) ((timeOffsetDiag T u * augDesignMatrix X) t) j := by
  rfl

@[simp, grind =]
theorem localLinearDesign_apply_inl {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) (u : ℝ)
    (t : Fin T) (j : Unit ⊕ Fin r) :
    localLinearDesign X u t (Sum.inl j) = augDesignMatrix X t j := by
  rfl

@[simp, grind =]
theorem localLinearDesign_apply_inr {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ) (u : ℝ)
    (t : Fin T) (j : Unit ⊕ Fin r) :
    localLinearDesign X u t (Sum.inr j) = (timeOffsetDiag T u * augDesignMatrix X) t j := by
  rfl

/-- Combined `r × 2(1 + r)` local-linear parameter matrix `B̃_1 = [B | B^(1)]`. -/
def augSlopeMatrix {r : ℕ} (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (B i) (B₁ i) j

/-- Definitional equation for `augSlopeMatrix`. -/
theorem augSlopeMatrix_def {r : ℕ} (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    augSlopeMatrix B B₁ = Matrix.of fun i j ↦ Sum.elim (B i) (B₁ i) j := by
  rfl

@[simp, grind =]
theorem augSlopeMatrix_apply_inl {r : ℕ} (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ)
    (i : Fin r) (j : Unit ⊕ Fin r) :
    augSlopeMatrix B B₁ i (Sum.inl j) = B i j := by
  rfl

@[simp, grind =]
theorem augSlopeMatrix_apply_inr {r : ℕ} (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ)
    (i : Fin r) (j : Unit ⊕ Fin r) :
    augSlopeMatrix B B₁ i (Sum.inr j) = B₁ i j := by
  rfl

end DesignMatrices

section LossAndEstimators

/-- Local-constant weighted least squares loss function
`∑_{t=1}^T ‖X_t - B Z_t‖^2 K_h(t/T - u)`. -/
noncomputable def localConstWlsLoss {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (B : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) : ℝ :=
  ∑ t : Fin T,
    (∑ i : Fin r, (X t.succ i - (B *ᵥ augLagVec (X t.castSucc)) i) ^ 2) *
      scaledKernel K h (rescaledTime T t - u)

/-- Definitional equation for `localConstWlsLoss`. -/
theorem localConstWlsLoss_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (B : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localConstWlsLoss X K h u B =
      ∑ t : Fin T,
        (∑ i : Fin r, (X t.succ i - (B *ᵥ augLagVec (X t.castSucc)) i) ^ 2) *
          scaledKernel K h (rescaledTime T t - u) := by
  rfl

/-- Local-linear weighted least squares loss function
`∑_{t=1}^T ‖X_t - [B + (t/T - u) B_1] Z_t‖^2 K_h(t/T - u)`. -/
noncomputable def localLinearWlsLoss {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) : ℝ :=
  ∑ t : Fin T,
    (∑ i : Fin r,
      (X t.succ i - ((B + (rescaledTime T t - u) • B₁) *ᵥ augLagVec (X t.castSucc)) i) ^ 2) *
      scaledKernel K h (rescaledTime T t - u)

/-- Definitional equation for `localLinearWlsLoss`. -/
theorem localLinearWlsLoss_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localLinearWlsLoss X K h u B B₁ =
      ∑ t : Fin T,
        (∑ i : Fin r,
          (X t.succ i - ((B + (rescaledTime T t - u) • B₁) *ᵥ augLagVec (X t.castSucc)) i) ^ 2) *
          scaledKernel K h (rescaledTime T t - u) := by
  rfl

/-- Zero-mean localized Yule–Walker matrix estimator
`Â(u) = (X_1ᵀ K_T(u) X_0) (X_0ᵀ K_T(u) X_0)⁻¹`. -/
noncomputable def ywMatrixEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ((leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * lagDesignMatrix X) *
    ((lagDesignMatrix X)ᵀ * kernelWeightDiag T K h u * lagDesignMatrix X)⁻¹

/-- Definitional equation for `ywMatrixEst`. -/
theorem ywMatrixEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    ywMatrixEst X K h u =
      ((leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * lagDesignMatrix X) *
        ((lagDesignMatrix X)ᵀ * kernelWeightDiag T K h u * lagDesignMatrix X)⁻¹ := by
  rfl

/-- Total scalar weight `1_Tᵀ W 1_T` associated with a `T × T` weight matrix `W`. -/
def weightedWeightSum {T : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ((onesCol T)ᵀ * W * onesCol T) () ()

/-- Definitional equation for `weightedWeightSum`. -/
theorem weightedWeightSum_def {T : ℕ} (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedWeightSum W = ((onesCol T)ᵀ * W * onesCol T) () () := by
  rfl

/-- Weighted sample mean `X_0ᵀ W 1_T / (1_Tᵀ W 1_T)` of lagged observations. -/
noncomputable def weightedLagMean {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) : Fin r → ℝ :=
  fun i ↦ (weightedWeightSum W)⁻¹ * ((lagDesignMatrix X)ᵀ * W * onesCol T) i ()

/-- Definitional equation for `weightedLagMean`. -/
theorem weightedLagMean_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedLagMean X W =
      fun i ↦ (weightedWeightSum W)⁻¹ * ((lagDesignMatrix X)ᵀ * W * onesCol T) i () := by
  rfl

@[simp, grind =]
theorem weightedLagMean_apply {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) (i : Fin r) :
    weightedLagMean X W i =
      (weightedWeightSum W)⁻¹ * ((lagDesignMatrix X)ᵀ * W * onesCol T) i () := by
  rfl

/-- Weighted sample mean `X_1ᵀ W 1_T / (1_Tᵀ W 1_T)` of lead observations. -/
noncomputable def weightedLeadMean {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) : Fin r → ℝ :=
  fun i ↦ (weightedWeightSum W)⁻¹ * ((leadDesignMatrix X)ᵀ * W * onesCol T) i ()

/-- Definitional equation for `weightedLeadMean`. -/
theorem weightedLeadMean_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedLeadMean X W =
      fun i ↦ (weightedWeightSum W)⁻¹ * ((leadDesignMatrix X)ᵀ * W * onesCol T) i () := by
  rfl

@[simp, grind =]
theorem weightedLeadMean_apply {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) (i : Fin r) :
    weightedLeadMean X W i =
      (weightedWeightSum W)⁻¹ * ((leadDesignMatrix X)ᵀ * W * onesCol T) i () := by
  rfl

/-- Weighted sample lag-0 scatter matrix
`G(u, 0) = X_0ᵀ W X_0 - (X_0ᵀ W 1_T 1_Tᵀ W X_0)/(1_Tᵀ W 1_T)`. -/
noncomputable def weightedLagCov {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (lagDesignMatrix X)ᵀ * W * lagDesignMatrix X -
    (weightedWeightSum W)⁻¹ •
      (((lagDesignMatrix X)ᵀ * W * onesCol T) * ((onesCol T)ᵀ * W * lagDesignMatrix X))

/-- Definitional equation for `weightedLagCov`. -/
theorem weightedLagCov_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedLagCov X W =
      (lagDesignMatrix X)ᵀ * W * lagDesignMatrix X -
        (weightedWeightSum W)⁻¹ •
          (((lagDesignMatrix X)ᵀ * W * onesCol T) * ((onesCol T)ᵀ * W * lagDesignMatrix X)) := by
  rfl

/-- Weighted sample lag-1 cross-scatter matrix
`G(u, 1) = X_1ᵀ W X_0 - (X_1ᵀ W 1_T 1_Tᵀ W X_0)/(1_Tᵀ W 1_T)`. -/
noncomputable def weightedCrossCov {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (leadDesignMatrix X)ᵀ * W * lagDesignMatrix X -
    (weightedWeightSum W)⁻¹ •
      (((leadDesignMatrix X)ᵀ * W * onesCol T) * ((onesCol T)ᵀ * W * lagDesignMatrix X))

/-- Definitional equation for `weightedCrossCov`. -/
theorem weightedCrossCov_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedCrossCov X W =
      (leadDesignMatrix X)ᵀ * W * lagDesignMatrix X -
        (weightedWeightSum W)⁻¹ •
          (((leadDesignMatrix X)ᵀ * W * onesCol T) * ((onesCol T)ᵀ * W * lagDesignMatrix X)) := by
  rfl

/-- Weighted `VAR(1)` matrix estimator `A_W = G_W(u, 1) G_W(u, 0)⁻¹`. -/
noncomputable def weightedVarEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  weightedCrossCov X W * (weightedLagCov X W)⁻¹

/-- Definitional equation for `weightedVarEst`. -/
theorem weightedVarEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedVarEst X W = weightedCrossCov X W * (weightedLagCov X W)⁻¹ := by
  rfl

/-- Weighted intercept vector estimator `m_W = μ_{1,W} - A_W μ_{0,W}`. -/
noncomputable def weightedInterceptEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) : Fin r → ℝ :=
  weightedLeadMean X W - weightedVarEst X W *ᵥ weightedLagMean X W

/-- Definitional equation for `weightedInterceptEst`. -/
theorem weightedInterceptEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedInterceptEst X W =
      weightedLeadMean X W - weightedVarEst X W *ᵥ weightedLagMean X W := by
  rfl

/-- Joint `r × (1 + r)` weighted least squares regression matrix `(X_1ᵀ W Z_0)(Z_0ᵀ W Z_0)⁻¹`. -/
noncomputable def weightedRegEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin r) (Unit ⊕ Fin r) ℝ :=
  ((leadDesignMatrix X)ᵀ * W * augDesignMatrix X) *
    ((augDesignMatrix X)ᵀ * W * augDesignMatrix X)⁻¹

/-- Definitional equation for `weightedRegEst`. -/
theorem weightedRegEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    weightedRegEst X W =
      ((leadDesignMatrix X)ᵀ * W * augDesignMatrix X) *
        ((augDesignMatrix X)ᵀ * W * augDesignMatrix X)⁻¹ := by
  rfl

/-- Local-constant joint WLS estimator `B̂(u)`. -/
noncomputable def localConstRegEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin r) (Unit ⊕ Fin r) ℝ :=
  weightedRegEst X (kernelWeightDiag T K h u)

/-- Definitional equation for `localConstRegEst`. -/
theorem localConstRegEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localConstRegEst X K h u = weightedRegEst X (kernelWeightDiag T K h u) := by
  rfl

/-- Local-constant `VAR(1)` matrix estimator `Â(u)`. -/
noncomputable def localConstVarEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  weightedVarEst X (kernelWeightDiag T K h u)

/-- Definitional equation for `localConstVarEst`. -/
theorem localConstVarEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localConstVarEst X K h u = weightedVarEst X (kernelWeightDiag T K h u) := by
  rfl

/-- Local-constant intercept vector estimator `m̂(u)`. -/
noncomputable def localConstInterceptEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Fin r → ℝ :=
  weightedInterceptEst X (kernelWeightDiag T K h u)

/-- Definitional equation for `localConstInterceptEst`. -/
theorem localConstInterceptEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localConstInterceptEst X K h u = weightedInterceptEst X (kernelWeightDiag T K h u) := by
  rfl

/-- `(1 + r) × (1 + r)` second-moment block `D = Z_0ᵀ Δ_1(u) K_T(u) Δ_1(u) Z_0`. -/
noncomputable def localLinearSecondMoment {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) ℝ :=
  (augDesignMatrix X)ᵀ * timeOffsetDiag T u * kernelWeightDiag T K h u *
    timeOffsetDiag T u * augDesignMatrix X

/-- Definitional equation for `localLinearSecondMoment`. -/
theorem localLinearSecondMoment_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localLinearSecondMoment X K h u =
      (augDesignMatrix X)ᵀ * timeOffsetDiag T u * kernelWeightDiag T K h u *
        timeOffsetDiag T u * augDesignMatrix X := by
  rfl

/-- Closed-form `T × T` local-linear weighting matrix
`W_T(u; X) = K_T(u) - K_T(u) Δ_1(u) Z_0 D⁻¹ Z_0ᵀ Δ_1(u) K_T(u)`. -/
noncomputable def localLinearWeightMatrix {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  kernelWeightDiag T K h u -
    kernelWeightDiag T K h u * timeOffsetDiag T u * augDesignMatrix X *
      (localLinearSecondMoment X K h u)⁻¹ *
      (augDesignMatrix X)ᵀ * timeOffsetDiag T u * kernelWeightDiag T K h u

/-- Definitional equation for `localLinearWeightMatrix`. -/
theorem localLinearWeightMatrix_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localLinearWeightMatrix X K h u =
      kernelWeightDiag T K h u -
        kernelWeightDiag T K h u * timeOffsetDiag T u * augDesignMatrix X *
          (localLinearSecondMoment X K h u)⁻¹ *
          (augDesignMatrix X)ᵀ * timeOffsetDiag T u * kernelWeightDiag T K h u := by
  rfl

/-- Full `r × 2(1 + r)` local-linear WLS regression estimator
`B̃_1(u) = (X_1ᵀ K_T(u) Z̃_0)(Z̃_0ᵀ K_T(u) Z̃_0)⁻¹`. -/
noncomputable def localLinearFullEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ :=
  ((leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u) *
    ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u)⁻¹

/-- Definitional equation for `localLinearFullEst`. -/
theorem localLinearFullEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localLinearFullEst X K h u =
      ((leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u) *
        ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u)⁻¹ := by
  rfl

/-- Local-linear joint WLS estimator `B̃(u) = (X_1ᵀ W_T(u; X) Z_0)(Z_0ᵀ W_T(u; X) Z_0)⁻¹`. -/
noncomputable def localLinearRegEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin r) (Unit ⊕ Fin r) ℝ :=
  weightedRegEst X (localLinearWeightMatrix X K h u)

/-- Definitional equation for `localLinearRegEst`. -/
theorem localLinearRegEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localLinearRegEst X K h u = weightedRegEst X (localLinearWeightMatrix X K h u) := by
  rfl

/-- Local-linear `VAR(1)` matrix estimator `Ã(u)`. -/
noncomputable def localLinearVarEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  weightedVarEst X (localLinearWeightMatrix X K h u)

/-- Definitional equation for `localLinearVarEst`. -/
theorem localLinearVarEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localLinearVarEst X K h u = weightedVarEst X (localLinearWeightMatrix X K h u) := by
  rfl

/-- Local-linear intercept vector estimator `m̃(u)`. -/
noncomputable def localLinearInterceptEst {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) : Fin r → ℝ :=
  weightedInterceptEst X (localLinearWeightMatrix X K h u)

/-- Definitional equation for `localLinearInterceptEst`. -/
theorem localLinearInterceptEst_def {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    localLinearInterceptEst X K h u = weightedInterceptEst X (localLinearWeightMatrix X K h u) := by
  rfl

end LossAndEstimators

end Papers.arxiv_2104_11358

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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2104_11358.LocalConstantWLS

import Mathlib.Tactic.NormNum

/-!
# Local-Linear Weighted Least Squares Estimator and Simulation Models

This module formalizes Section 3 (``, Theorem 1 ``), Appendix B
(``), Section 3 simulation specifications (``, equations
``, ``, ``), Section 4 ridge-penalized WLS
objectives (``, ``), and a joint non-vacuity witness for Motta
(`arXiv:2104.11358v1`).

## Main declarations

* `Papers.arxiv_2104_11358.localLinearWlsLoss_eq_trace`: matrix trace identity (``)
  for the local-linear WLS objective.
* `Papers.arxiv_2104_11358.localLinearFullEst_isMinOn` and
  `Papers.arxiv_2104_11358.localLinearWlsLoss_eq_min_iff`: global optimality and uniqueness of
  `B̃_1(u) = (X_1ᵀ K_T(u) Z̃_0)(Z̃_0ᵀ K_T(u) Z̃_0)⁻¹`.
* `Papers.arxiv_2104_11358.localLinearWeightMatrix_transpose`: symmetry of the closed-form
  local-linear weighting matrix `W_T(u; X)` (``).
* `Papers.arxiv_2104_11358.localLinearGram_eq_fromBlocks` and
  `Papers.arxiv_2104_11358.localLinearGram_schurComplement_eq`: `2 × 2` block partition of
  `Z̃_0ᵀ K_T(u) Z̃_0` and its Schur complement `Z_0ᵀ W_T(u; X) Z_0`.
* `Papers.arxiv_2104_11358.localLinearRegEst_eq_fullEst_toBlocks₁₁` and
  `Papers.arxiv_2104_11358.thm_localin`: **Theorem 1** (``), proving global
  minimality of `B̃_1(u)`, extraction of its first `r + 1` columns as
  `B̃(u) = (X_1ᵀ W_T(u; X) Z_0)(Z_0ᵀ W_T(u; X) Z_0)⁻¹` (``), and block
  decomposition `B̃(u) = [m̃(u) | Ã(u)]` (``).
* `Papers.arxiv_2104_11358.sim1VarMatrix`, `Papers.arxiv_2104_11358.sim2MeanVec`,
  `Papers.arxiv_2104_11358.sim2VarMatrix`, `Papers.arxiv_2104_11358.wlsRidgeLoss`,
  `Papers.arxiv_2104_11358.genRidgeLoss`, and
  `Papers.arxiv_2104_11358.exists_joint_valid_lsvar1_example`: Section 3 simulation curve
  specifications, Section 4 penalized WLS losses, and a concrete `T = 4, r = 1` witness
  satisfying all hypotheses of Proposition 1 and Theorem 1 simultaneously.

## Source correspondence

* Section 3, Equations (``), (``), (``),
  (``), (``), (``), (``), and
  Theorem 1 (``): `Papers.arxiv_2104_11358.thm_localin`.
* Appendix B (``), Equation (``) and block inverse derivation:
  `Papers.arxiv_2104_11358.localLinearWlsLoss_eq_trace`,
  `Papers.arxiv_2104_11358.localLinearGram_eq_fromBlocks`,
  `Papers.arxiv_2104_11358.localLinearGram_schurComplement_eq`,
  `Papers.arxiv_2104_11358.localLinearRegEst_eq_fullEst_toBlocks₁₁`.
* Section 3 (``), Equations (``), (``),
  (``): `Papers.arxiv_2104_11358.sim1VarMatrix`,
  `Papers.arxiv_2104_11358.sim2MeanVec`, `Papers.arxiv_2104_11358.sim2VarMatrix`.
* Section 4 (``), Equations (``) and (``):
  `Papers.arxiv_2104_11358.wlsRidgeLoss`, `Papers.arxiv_2104_11358.genRidgeLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11358

open scoped Matrix Matrix.Norms.Frobenius

private lemma sum_unit {M : Type*} [AddCommMonoid M] (f : Unit → M) :
    (∑ u : Unit, f u) = f () := by
  simp

private lemma augSlopeMatrix_submatrix_eq {r : ℕ}
    (M : Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ) :
    augSlopeMatrix (Matrix.submatrix M id Sum.inl) (Matrix.submatrix M id Sum.inr) = M := by
  ext i (j | j) <;> simp [augSlopeMatrix_apply_inl, augSlopeMatrix_apply_inr]

private lemma fromBlocks_top_mul_toBlocks₁₁ {m n₁ n₂ p : Type*}
    [Fintype n₁] [Fintype n₂]
    (L : Matrix m (n₁ ⊕ n₂) ℝ) (G : Matrix (n₁ ⊕ n₂) (n₁ ⊕ p) ℝ) :
    ((Matrix.fromBlocks (Matrix.submatrix L id Sum.inl) (Matrix.submatrix L id Sum.inr)
      (0 : Matrix Empty n₁ ℝ) (0 : Matrix Empty n₂ ℝ)) * G).toBlocks₁₁ =
      Matrix.submatrix (L * G) id Sum.inl := by
  ext i j
  simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]

section LocalLinearTraceAndOptimality

/-- Matrix trace identity (``) for the local-linear WLS objective:
`∑_{t=1}^T ‖X_t - [B + (t/T - u) B_1] Z_t‖^2 K_h(t/T - u) =`
`tr((X_1 - Z̃_0 B̃_1ᵀ)ᵀ K_T(u) (X_1 - Z̃_0 B̃_1ᵀ))`. -/
theorem localLinearWlsLoss_eq_trace {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localLinearWlsLoss X K h u B B₁ =
      Matrix.trace
        ((leadDesignMatrix X - localLinearDesign X u * (augSlopeMatrix B B₁)ᵀ)ᵀ *
          kernelWeightDiag T K h u *
          (leadDesignMatrix X - localLinearDesign X u * (augSlopeMatrix B B₁)ᵀ)) := by
  rw [localLinearWlsLoss_def, Matrix.trace]
  have hrow : ∀ (t : Fin T) (i : Fin r),
      (localLinearDesign X u * (augSlopeMatrix B B₁)ᵀ) t i =
        ((B + (rescaledTime T t - u) • B₁) *ᵥ augLagVec (X t.castSucc)) i := by
    intro t i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      localLinearDesign_apply_inl, localLinearDesign_apply_inr, augSlopeMatrix_apply_inl,
      augSlopeMatrix_apply_inr, timeOffsetDiag_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, sum_unit, augDesignMatrix_apply_inl, augDesignMatrix_apply_inr,
      augLagVec_inl, augLagVec_inr, one_mul, mul_one]
    calc _ = (B i (Sum.inl ()) + (rescaledTime T t - u) * B₁ i (Sum.inl ())) +
            ∑ x, (X t.castSucc x * B i (Sum.inr x) +
              (rescaledTime T t * X t.castSucc x * B₁ i (Sum.inr x) -
                u * X t.castSucc x * B₁ i (Sum.inr x))) := by
          rw [Finset.sum_add_distrib]
          ring_nf
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
  have hdiag : ∀ i : Fin r,
      ((leadDesignMatrix X - localLinearDesign X u * (augSlopeMatrix B B₁)ᵀ)ᵀ *
        kernelWeightDiag T K h u *
        (leadDesignMatrix X - localLinearDesign X u * (augSlopeMatrix B B₁)ᵀ)).diag i =
      ∑ t : Fin T,
        (X t.succ i - ((B + (rescaledTime T t - u) • B₁) *ᵥ augLagVec (X t.castSucc)) i) ^ 2 *
          scaledKernel K h (rescaledTime T t - u) := by
    intro i
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      leadDesignMatrix_apply, kernelWeightDiag_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hrow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  simp_rw [hdiag]
  rw [Finset.sum_comm (f := fun (i : Fin r) (t : Fin T) ↦
    (X t.succ i - ((B + (rescaledTime T t - u) • B₁) *ᵥ augLagVec (X t.castSucc)) i) ^ 2 *
      scaledKernel K h (rescaledTime T t - u))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul]

/-- Normal equation satisfied by `B̃_1(u) = (X_1ᵀ K_T(u) Z̃_0)(Z̃_0ᵀ K_T(u) Z̃_0)⁻¹`. -/
theorem localLinearFullEst_mul_gram {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hG : IsUnit ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u *
      localLinearDesign X u).det) :
    localLinearFullEst X K h u *
        ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u) =
      (leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u := by
  rw [localLinearFullEst_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]

/-- `B̃_1(u)` globally minimizes the local-linear WLS objective whenever the kernel weights are
nonnegative and `Z̃_0ᵀ K_T(u) Z̃_0` is nonsingular. -/
theorem localLinearFullEst_isMinOn {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hw : ∀ t : Fin T, 0 ≤ scaledKernel K h (rescaledTime T t - u))
    (hG : IsUnit ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u *
      localLinearDesign X u).det)
    (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localLinearWlsLoss X K h u
        (Matrix.submatrix (localLinearFullEst X K h u) id Sum.inl)
        (Matrix.submatrix (localLinearFullEst X K h u) id Sum.inr) ≤
      localLinearWlsLoss X K h u B B₁ := by
  set B₀ : Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ := localLinearFullEst X K h u
  set Y : Matrix (Fin T) (Fin r) ℝ := leadDesignMatrix X
  set Z : Matrix (Fin T) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ := localLinearDesign X u
  set Kmat : Matrix (Fin T) (Fin T) ℝ := kernelWeightDiag T K h u
  have hsym : Kmatᵀ = Kmat := by simp [Kmat, kernelWeightDiag_def]
  have hnorm : B₀ * (Zᵀ * Kmat * Z) = Yᵀ * Kmat * Z :=
    localLinearFullEst_mul_gram X K h u hG
  have hquad := trace_weighted_sq_eq_add Y Z Kmat hsym hnorm (augSlopeMatrix B B₁)
  rw [localLinearWlsLoss_eq_trace, localLinearWlsLoss_eq_trace, augSlopeMatrix_submatrix_eq]
  change Matrix.trace ((Y - Z * B₀ᵀ)ᵀ * Kmat * (Y - Z * B₀ᵀ)) ≤
    Matrix.trace ((Y - Z * (augSlopeMatrix B B₁)ᵀ)ᵀ * Kmat *
      (Y - Z * (augSlopeMatrix B B₁)ᵀ))
  rw [hquad]
  have hKdiag : Kmat = Matrix.diagonal fun t ↦ scaledKernel K h (rescaledTime T t - u) :=
    kernelWeightDiag_def T K h u
  rw [hKdiag]
  exact le_add_of_nonneg_right (trace_mul_gram_diag_mul_transpose_nonneg Z
    (fun t ↦ scaledKernel K h (rescaledTime T t - u)) hw (augSlopeMatrix B B₁ - B₀))

/-- Uniqueness of the global minimizer `B̃_1(u)` of the local-linear WLS objective. -/
theorem localLinearWlsLoss_eq_min_iff {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hw : ∀ t : Fin T, 0 ≤ scaledKernel K h (rescaledTime T t - u))
    (hG : IsUnit ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u *
      localLinearDesign X u).det)
    (B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localLinearWlsLoss X K h u B B₁ =
        localLinearWlsLoss X K h u
          (Matrix.submatrix (localLinearFullEst X K h u) id Sum.inl)
          (Matrix.submatrix (localLinearFullEst X K h u) id Sum.inr) ↔
      augSlopeMatrix B B₁ = localLinearFullEst X K h u := by
  set B₀ : Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ := localLinearFullEst X K h u
  set Y : Matrix (Fin T) (Fin r) ℝ := leadDesignMatrix X
  set Z : Matrix (Fin T) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ := localLinearDesign X u
  set Kmat : Matrix (Fin T) (Fin T) ℝ := kernelWeightDiag T K h u
  have hsym : Kmatᵀ = Kmat := by simp [Kmat, kernelWeightDiag_def]
  have hnorm : B₀ * (Zᵀ * Kmat * Z) = Yᵀ * Kmat * Z :=
    localLinearFullEst_mul_gram X K h u hG
  have hquad := trace_weighted_sq_eq_add Y Z Kmat hsym hnorm (augSlopeMatrix B B₁)
  have hKdiag : Kmat = Matrix.diagonal fun t ↦ scaledKernel K h (rescaledTime T t - u) :=
    kernelWeightDiag_def T K h u
  constructor
  · intro heq
    rw [localLinearWlsLoss_eq_trace, localLinearWlsLoss_eq_trace,
      augSlopeMatrix_submatrix_eq] at heq
    change Matrix.trace ((Y - Z * (augSlopeMatrix B B₁)ᵀ)ᵀ * Kmat *
      (Y - Z * (augSlopeMatrix B B₁)ᵀ)) =
      Matrix.trace ((Y - Z * B₀ᵀ)ᵀ * Kmat * (Y - Z * B₀ᵀ)) at heq
    rw [hquad, add_eq_left, hKdiag] at heq
    rw [hKdiag] at hG
    exact sub_eq_zero.mp (eq_zero_of_trace_mul_gram_diag_mul_transpose_eq_zero Z
      (fun t ↦ scaledKernel K h (rescaledTime T t - u)) hw hG _ heq)
  · intro hB
    have h1 : B = Matrix.submatrix B₀ id Sum.inl := by
      ext i j
      simpa using congrFun (congrFun hB i) (Sum.inl j)
    have h2 : B₁ = Matrix.submatrix B₀ id Sum.inr := by
      ext i j
      simpa using congrFun (congrFun hB i) (Sum.inr j)
    rw [h1, h2]

end LocalLinearTraceAndOptimality

section BlockPartitionAndTheorem1

/-- Symmetry of the closed-form local-linear weighting matrix `W_T(u; X)` (``). -/
theorem localLinearWeightMatrix_transpose {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    (localLinearWeightMatrix X K h u)ᵀ = localLinearWeightMatrix X K h u := by
  have hK : (kernelWeightDiag T K h u)ᵀ = kernelWeightDiag T K h u := by
    simp [kernelWeightDiag_def]
  have hΔ : (timeOffsetDiag T u)ᵀ = timeOffsetDiag T u := by
    simp [timeOffsetDiag_def]
  have hD : (localLinearSecondMoment X K h u)ᵀ = localLinearSecondMoment X K h u := by
    simp only [localLinearSecondMoment_def, Matrix.transpose_mul, hK, hΔ,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hDinv : ((localLinearSecondMoment X K h u)⁻¹)ᵀ = (localLinearSecondMoment X K h u)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD]
  rw [localLinearWeightMatrix_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, hK, hΔ, hDinv,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `2 × 2` block partition of the local-linear Gram matrix `Z̃_0ᵀ K_T(u) Z̃_0`
(``). -/
theorem localLinearGram_eq_fromBlocks {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    (localLinearDesign X u)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u =
      Matrix.fromBlocks
        ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X)
        ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u *
          (timeOffsetDiag T u * augDesignMatrix X))
        ((augDesignMatrix X)ᵀ * timeOffsetDiag T u *
          kernelWeightDiag T K h u * augDesignMatrix X)
        (localLinearSecondMoment X K h u) := by
  ext (a | a) (b | b)
  · simp [Matrix.mul_apply, Matrix.transpose_apply, localLinearDesign_apply_inl]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, localLinearDesign_apply_inl,
      localLinearDesign_apply_inr]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.transpose_apply,
      localLinearDesign_apply_inl, localLinearDesign_apply_inr, timeOffsetDiag_apply,
      kernelWeightDiag_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  · simp only [Matrix.fromBlocks_apply₂₂, localLinearSecondMoment_def, Matrix.mul_apply,
      Matrix.transpose_apply, localLinearDesign_apply_inr, timeOffsetDiag_apply,
      kernelWeightDiag_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring

/-- The Schur complement `A - B D⁻¹ C` of `Z̃_0ᵀ K_T(u) Z̃_0` with respect to the bottom-right
block `D = Z_0ᵀ Δ_1(u) K_T(u) Δ_1(u) Z_0` equals `Z_0ᵀ W_T(u; X) Z_0`. -/
theorem localLinearGram_schurComplement_eq {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X) -
      ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u *
        (timeOffsetDiag T u * augDesignMatrix X)) *
        (localLinearSecondMoment X K h u)⁻¹ *
        ((augDesignMatrix X)ᵀ * timeOffsetDiag T u *
          kernelWeightDiag T K h u * augDesignMatrix X) =
      (augDesignMatrix X)ᵀ * localLinearWeightMatrix X K h u * augDesignMatrix X := by
  rw [localLinearWeightMatrix_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Nonsingularity of `Z̃_0ᵀ K_T(u) Z̃_0` from nonsingularity of `D` and `Z_0ᵀ W_T(u; X) Z_0`. -/
theorem isUnit_det_localLinearGram {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hD : IsUnit (localLinearSecondMoment X K h u).det)
    (hS : IsUnit ((augDesignMatrix X)ᵀ * localLinearWeightMatrix X K h u *
      augDesignMatrix X).det) :
    IsUnit ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u *
      localLinearDesign X u).det := by
  rw [localLinearGram_eq_fromBlocks]
  refine isUnit_det_fromBlocks_of_isUnit₂₂ _ _ _ _ hD ?_
  rw [localLinearGram_schurComplement_eq]
  exact hS

/-- Extraction of the first `r + 1` columns of `B̃_1(u)` yields the closed-form local-linear
estimator `B̃(u) = (X_1ᵀ W_T(u; X) Z_0)(Z_0ᵀ W_T(u; X) Z_0)⁻¹` (``). -/
theorem localLinearRegEst_eq_fullEst_submatrix_inl {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hD : IsUnit (localLinearSecondMoment X K h u).det)
    (hS : IsUnit ((augDesignMatrix X)ᵀ * localLinearWeightMatrix X K h u *
      augDesignMatrix X).det) :
    Matrix.submatrix (localLinearFullEst X K h u) id Sum.inl = localLinearRegEst X K h u := by
  set L : Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ :=
    (leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u
  set G : Matrix ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ :=
    (localLinearDesign X u)ᵀ * kernelWeightDiag T K h u * localLinearDesign X u
  have hL₁ : Matrix.submatrix L id Sum.inl =
      (leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X := by
    ext i j
    simp [L, Matrix.submatrix_apply, Matrix.mul_apply, localLinearDesign_apply_inl]
  have hL₂ : Matrix.submatrix L id Sum.inr =
      (leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u *
        (timeOffsetDiag T u * augDesignMatrix X) := by
    ext i j
    simp [L, Matrix.submatrix_apply, Matrix.mul_apply, localLinearDesign_apply_inr]
  have hS' : IsUnit
      (((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X) -
        ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u *
          (timeOffsetDiag T u * augDesignMatrix X)) *
          (localLinearSecondMoment X K h u)⁻¹ *
          ((augDesignMatrix X)ᵀ * timeOffsetDiag T u *
            kernelWeightDiag T K h u * augDesignMatrix X)).det := by
    rw [localLinearGram_schurComplement_eq]
    exact hS
  rw [localLinearFullEst_def]
  change Matrix.submatrix (L * G⁻¹) id Sum.inl = localLinearRegEst X K h u
  rw [← fromBlocks_top_mul_toBlocks₁₁ L G⁻¹]
  have hGeq : G = Matrix.fromBlocks
      ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X)
      ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u *
        (timeOffsetDiag T u * augDesignMatrix X))
      ((augDesignMatrix X)ᵀ * timeOffsetDiag T u *
        kernelWeightDiag T K h u * augDesignMatrix X)
      (localLinearSecondMoment X K h u) :=
    localLinearGram_eq_fromBlocks X K h u
  rw [hGeq, hL₁, hL₂, mul_partinv2_fromBlocks_toBlocks₁₁ _ _ _ _ _ _ hD hS',
    localLinearGram_schurComplement_eq, localLinearRegEst_def, weightedRegEst_def]
  congr 1
  rw [localLinearWeightMatrix_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- **Theorem 1** (``): Under nonnegative kernel weights, nonsingular
second-moment block `D = Z_0ᵀ Δ_1(u) K_T(u) Δ_1(u) Z_0`, nonzero total local-linear weight
`1_Tᵀ W_T(u; X) 1_T ≠ 0`, and nonsingular local-linear lag-0 scatter matrix `G̃(u, 0)`:
1. `B̃_1(u)` globally minimizes the local-linear WLS objective;
2. the first `r + 1` columns of `B̃_1(u)` equal
   `B̃(u) = (X_1ᵀ W_T(u; X) Z_0)(Z_0ᵀ W_T(u; X) Z_0)⁻¹` (``);
3. `B̃(u) = [m̃(u) | Ã(u)]` (``) with `Ã(u) = G̃(u, 1) G̃(u, 0)⁻¹` and
   `m̃(u) = μ̃_1(u) - Ã(u) μ̃_0(u)`. -/
theorem thm_localin {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hw : ∀ t : Fin T, 0 ≤ scaledKernel K h (rescaledTime T t - u))
    (hD : IsUnit (localLinearSecondMoment X K h u).det)
    (hsum : weightedWeightSum (localLinearWeightMatrix X K h u) ≠ 0)
    (hG0 : IsUnit (weightedLagCov X (localLinearWeightMatrix X K h u)).det) :
    (∀ B B₁ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ,
      localLinearWlsLoss X K h u
          (Matrix.submatrix (localLinearFullEst X K h u) id Sum.inl)
          (Matrix.submatrix (localLinearFullEst X K h u) id Sum.inr) ≤
        localLinearWlsLoss X K h u B B₁) ∧
    Matrix.submatrix (localLinearFullEst X K h u) id Sum.inl = localLinearRegEst X K h u ∧
    localLinearRegEst X K h u =
      augRegMatrix (localLinearInterceptEst X K h u) (localLinearVarEst X K h u) := by
  have hS : IsUnit ((augDesignMatrix X)ᵀ * localLinearWeightMatrix X K h u *
      augDesignMatrix X).det :=
    isUnit_det_augGram_of_weightedLagCov X (localLinearWeightMatrix X K h u) hsum hG0
  have hGram : IsUnit ((localLinearDesign X u)ᵀ * kernelWeightDiag T K h u *
      localLinearDesign X u).det :=
    isUnit_det_localLinearGram X K h u hD hS
  refine ⟨localLinearFullEst_isMinOn X K h u hw hGram,
    localLinearRegEst_eq_fullEst_submatrix_inl X K h u hD hS, ?_⟩
  rw [localLinearRegEst_def, localLinearInterceptEst_def, localLinearVarEst_def]
  exact weightedRegEst_eq_augRegMatrix X (localLinearWeightMatrix X K h u) hsum hG0

end BlockPartitionAndTheorem1

section SimulationSpecificationsAndRidge

/-- Section 3, Simulation 1 (``, `r = 6`): time-varying `VAR(1)` matrix `A(u)`
with `a_1 = 0.2`, `a_2 = 0.1`. -/
noncomputable def sim1VarMatrix (u : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun j k ↦
    let kv : ℝ := (k.1 + 1 : ℝ)
    match j.1 with
    | 0 => (0.2 : ℝ) * (Real.sqrt 4 / Real.log (kv + 3)) *
        Real.sin (4 * Real.pi * u * (Real.sqrt 5 / Real.log (kv + 4)))
    | 1 => (0.2 : ℝ) * (Real.sqrt 3 / Real.log (kv + 3)) *
        Real.cos (2 * Real.pi * u * (Real.sqrt 5 / Real.log (kv + 2)))
    | 2 => (0.1 : ℝ) * (Real.sqrt 2 / Real.log (kv + 3)) *
        Real.sin (Real.pi * u * (Real.sqrt 5 / Real.log (kv + 2)))
    | 3 => (0.2 : ℝ) * (Real.sqrt 7 / Real.log (kv + 3)) *
        Real.sin (4 * Real.pi * u * (Real.sqrt 8 / Real.log (kv + 4)))
    | 4 => (0.2 : ℝ) * (Real.sqrt 6 / Real.log (kv + 3)) *
        Real.cos (2 * Real.pi * u * (Real.sqrt 8 / Real.log (kv + 2)))
    | _ => (0.1 : ℝ) * (Real.sqrt 5 / Real.log (kv + 3)) *
        Real.sin (Real.pi * u * (Real.sqrt 8 / Real.log (kv + 2)))

/-- Section 3, Simulation 2 (``, `r = 3`): time-varying mean vector `μ(u)` with
`ω_k = 0.5 + k` and `φ_k = 0.2 + k / 3` (`k = 1, 2, 3`). -/
noncomputable def sim2MeanVec (u : ℝ) : Fin 3 → ℝ :=
  fun k ↦
    let kv : ℝ := (k.1 + 1 : ℝ)
    Real.sqrt 6 * Real.sin (Real.pi * (0.5 + kv) * u - (0.2 + kv / 3))

/-- Uniform entrywise bound `|μ_k(u)| ≤ √6` for the Simulation 2 mean curve (``). -/
theorem abs_sim2MeanVec_le (u : ℝ) (k : Fin 3) :
    |sim2MeanVec u k| ≤ Real.sqrt 6 := by
  rw [sim2MeanVec, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 6)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 6) (Real.abs_sin_le_one _)

/-- Section 3, Simulation 2 (``, `r = 3`): time-varying `VAR(1)` matrix `A(u)`
with `a_1 = 0.3`, `a_2 = 0.2`. -/
noncomputable def sim2VarMatrix (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k ↦
    let kv : ℝ := (k.1 + 1 : ℝ)
    match j.1 with
    | 0 => (0.3 : ℝ) * (Real.sqrt 6 / Real.log (kv + 3)) *
        Real.sin (1.2 + 2 * Real.pi * u * (Real.sqrt 7 / Real.log (kv + 4)))
    | 1 => (0.3 : ℝ) * (Real.sqrt 5 / Real.log (kv + 3)) *
        Real.cos (1.2 + 2 * Real.pi * u * (Real.sqrt 7 / Real.log (kv + 2)))
    | _ => (0.2 : ℝ) * (Real.sqrt 4 / Real.log (kv + 3)) *
        Real.sin (1.2 + Real.pi * u * (Real.sqrt 7 / Real.log (kv + 2)))

/-- Section 4, Equation (``): WLS-Ridge penalized loss
`tr((X_1 - Z̃_0 B̃ᵀ)ᵀ K(u) (X_1 - Z̃_0 B̃ᵀ)) + λ ‖B̃‖_F^2`. -/
noncomputable def wlsRidgeLoss {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u lam : ℝ)
    (Bfull : Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ) : ℝ :=
  Matrix.trace
      ((leadDesignMatrix X - localLinearDesign X u * Bfullᵀ)ᵀ * kernelWeightDiag T K h u *
        (leadDesignMatrix X - localLinearDesign X u * Bfullᵀ)) +
    lam * ‖Bfull‖ ^ 2

/-- Section 4, Equation (``): Generalized-Ridge WLS loss
`tr((X_1 - Z̃_0 B̃ᵀ)ᵀ K(u) (X_1 - Z̃_0 B̃ᵀ)) + tr(B̃ᵀ Λ B̃)`. -/
noncomputable def genRidgeLoss {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (Lam : Matrix (Fin r) (Fin r) ℝ)
    (Bfull : Matrix (Fin r) ((Unit ⊕ Fin r) ⊕ (Unit ⊕ Fin r)) ℝ) : ℝ :=
  Matrix.trace
      ((leadDesignMatrix X - localLinearDesign X u * Bfullᵀ)ᵀ * kernelWeightDiag T K h u *
        (leadDesignMatrix X - localLinearDesign X u * Bfullᵀ)) +
    Matrix.trace (Bfullᵀ * Lam * Bfull)

end SimulationSpecificationsAndRidge

section JointNonVacuityWitness

private noncomputable def witnessSeries : Fin 5 → Fin 1 → ℝ
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, _ => 1
  | ⟨2, _⟩, _ => 0
  | ⟨3, _⟩, _ => 1
  | ⟨4, _⟩, _ => 0

private def witnessMean (x : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 4 * x * (1 - x)

private noncomputable def witnessVarMatrix (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ x / 2

private noncomputable def witnessInnov : Fin 4 → Fin 1 → ℝ
  | ⟨0, _⟩, _ => 1 / 4
  | ⟨1, _⟩, _ => -17 / 16
  | ⟨2, _⟩, _ => 5 / 8
  | ⟨3, _⟩, _ => -1 / 8

/-- Joint non-vacuity witness on a genuine non-stationary, non-zero-mean `LS-VAR(1)` process
(`T = 4, r = 1`, `μ(x) = 4 x (1 - x)`, `A(x) = [x / 2]`): verifies simultaneously that `X`
satisfies `IsLSVAR1WithMean X μ A ε` with causal spectral radius `|A(u)_{0,0}| < 1` on `(0, 1)`
and satisfies all hypotheses of both **Proposition 1** (`prop_localco`) and **Theorem 1**
(`thm_localin`) at `u = 1/2`, `h = 1`, `K(x) = 1`. -/
theorem exists_joint_valid_lsvar1_example :
    ∃ (X : Fin 5 → Fin 1 → ℝ) (μ : ℝ → Fin 1 → ℝ)
      (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (ε : Fin 4 → Fin 1 → ℝ)
      (K : ℝ → ℝ) (h u : ℝ),
      IsLSVAR1WithMean X μ A ε ∧
      (∀ v ∈ Set.Ioo (0 : ℝ) 1, |A v 0 0| < 1) ∧
      (∀ t : Fin 4, 0 ≤ scaledKernel K h (rescaledTime 4 t - u)) ∧
      weightedWeightSum (kernelWeightDiag 4 K h u) ≠ 0 ∧
      IsUnit (weightedLagCov X (kernelWeightDiag 4 K h u)).det ∧
      IsUnit (localLinearSecondMoment X K h u).det ∧
      weightedWeightSum (localLinearWeightMatrix X K h u) ≠ 0 ∧
      IsUnit (weightedLagCov X (localLinearWeightMatrix X K h u)).det := by
  have hDinv : (localLinearSecondMoment witnessSeries (fun _ ↦ 1) 1 (1 / 2))⁻¹ =
      Matrix.of fun a b ↦ match a, b with
        | Sum.inl (), Sum.inl () => 8
        | Sum.inl (), Sum.inr 0 => -8
        | Sum.inr 0, Sum.inl () => -8
        | Sum.inr 0, Sum.inr 0 => 12 := by
    refine Matrix.inv_eq_right_inv ?_
    ext (a | a) (b | b) <;>
      fin_cases a <;> fin_cases b <;>
      simp [localLinearSecondMoment_def, Matrix.mul_apply, Fintype.sum_sum_type,
        timeOffsetDiag_apply, kernelWeightDiag_apply, scaledKernel_def, rescaledTime_def,
        witnessSeries, Fin.sum_univ_four]
    all_goals norm_num
  refine ⟨witnessSeries, witnessMean, witnessVarMatrix, witnessInnov,
    fun _ ↦ 1, 1, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLSVAR1WithMean_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i
      rfl
    · ext i
      fin_cases i
      simp [witnessMean]
    · intro t
      fin_cases t <;>
        (ext i; fin_cases i;
          simp [witnessSeries, witnessMean, witnessVarMatrix, witnessInnov, rescaledTime_def,
            prevRescaledTime_def, Matrix.mulVec, dotProduct])
      all_goals norm_num
  · intro v hv
    simp only [witnessVarMatrix, Matrix.of_apply]
    rw [abs_of_pos (half_pos hv.1)]
    linarith [hv.2]
  · intro t
    simp [scaledKernel_def]
  · have hsum : weightedWeightSum (kernelWeightDiag 4 (fun _ ↦ 1) 1 (1 / 2)) = 4 := by
      simp [weightedWeightSum_def, Matrix.mul_apply, kernelWeightDiag_apply, scaledKernel_def]
    rw [hsum]
    norm_num
  · have hcov : weightedLagCov witnessSeries (kernelWeightDiag 4 (fun _ ↦ 1) 1 (1 / 2)) =
        Matrix.of fun _ _ ↦ 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [weightedLagCov_def, weightedWeightSum_def, Matrix.mul_apply, kernelWeightDiag_apply,
        scaledKernel_def, witnessSeries, Fin.sum_univ_four]
      norm_num
    rw [hcov, Matrix.det_unique]
    norm_num
  · refine (Matrix.isUnit_iff_isUnit_det _).mp ?_
    refine ⟨⟨localLinearSecondMoment witnessSeries (fun _ ↦ 1) 1 (1 / 2),
      (localLinearSecondMoment witnessSeries (fun _ ↦ 1) 1 (1 / 2))⁻¹, ?_, ?_⟩, rfl⟩
    · rw [hDinv]
      ext (a | a) (b | b) <;>
        fin_cases a <;> fin_cases b <;>
        simp [localLinearSecondMoment_def, Matrix.mul_apply, Fintype.sum_sum_type,
          timeOffsetDiag_apply, kernelWeightDiag_apply, scaledKernel_def, rescaledTime_def,
          witnessSeries, Fin.sum_univ_four]
      all_goals norm_num
    · rw [hDinv]
      ext (a | a) (b | b) <;>
        fin_cases a <;> fin_cases b <;>
        simp [localLinearSecondMoment_def, Matrix.mul_apply, Fintype.sum_sum_type,
          timeOffsetDiag_apply, kernelWeightDiag_apply, scaledKernel_def, rescaledTime_def,
          witnessSeries, Fin.sum_univ_four]
      all_goals norm_num
  · have hsum : weightedWeightSum
        (localLinearWeightMatrix witnessSeries (fun _ ↦ 1) 1 (1 / 2)) = 3 := by
      rw [weightedWeightSum_def, localLinearWeightMatrix_def, hDinv]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, timeOffsetDiag_apply, kernelWeightDiag_apply,
        scaledKernel_def, rescaledTime_def, witnessSeries, Fin.sum_univ_four]
      norm_num
    rw [hsum]
    norm_num
  · have hcov : weightedLagCov witnessSeries
        (localLinearWeightMatrix witnessSeries (fun _ ↦ 1) 1 (1 / 2)) =
        Matrix.of fun _ _ ↦ 2 / 3 := by
      ext i j
      fin_cases i; fin_cases j
      rw [weightedLagCov_def, weightedWeightSum_def, localLinearWeightMatrix_def, hDinv]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, timeOffsetDiag_apply, kernelWeightDiag_apply,
        scaledKernel_def, rescaledTime_def, witnessSeries, Fin.sum_univ_four]
      norm_num
    rw [hcov, Matrix.det_unique]
    norm_num

end JointNonVacuityWitness

end Papers.arxiv_2104_11358

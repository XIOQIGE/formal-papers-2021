/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "On the power of
   standard information for tractability for $L_2$-approximation in the average case setting",
   arXiv:2101.05200v1, https://arxiv.org/abs/2101.05200, DOI:
   https://doi.org/10.1016/j.jco.2021.101618. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05200.ChristoffelSampling

import Mathlib.Probability.Independence.Integration

/-!
# Weighted Least Squares Estimator and Conditional Error Bound

This module formalizes the weighted least squares estimator, its optimality and subspace
reproduction properties, the conditional `L_2` residual bound on the well-conditioned Gram event,
joint product measurability of point evaluations, and conditional-expectation sample node selection
from Section 3 of Lu and Wang, *On the power of standard information for tractability for
`L_2`-approximation in the average case setting* (`arXiv:2101.05200`).

## Main declarations

- **Weighted least squares estimator, optimality, and conditional error bound**:
  `Papers.«arxiv-2101.05200».wlsCoeff`, `Papers.«arxiv-2101.05200».wlsRecon`,
  `Papers.«arxiv-2101.05200».wlsEstimator`,
  `Papers.«arxiv-2101.05200».stronglyMeasurable_wlsRecon`,
  `Papers.«arxiv-2101.05200».memLp_wlsEstimator`,
  `Papers.«arxiv-2101.05200».wlsCoeff_sum_eta`,
  `Papers.«arxiv-2101.05200».wlsRecon_sum_eta`,
  `Papers.«arxiv-2101.05200».wlsCoeff_least_squares`,
  `Papers.«arxiv-2101.05200».wlsCoeff_eq_of_least_squares`,
  `Papers.«arxiv-2101.05200».existsUnique_wlsCoeff_minimizer`,
  `Papers.«arxiv-2101.05200».integrableOn_norm_app_sub_wlsEstimator_sq`,
  `Papers.«arxiv-2101.05200».setIntegral_norm_app_sub_wlsEstimator_sq_le`.
- **Joint measurability and sample node selection**:
  `Papers.«arxiv-2101.05200».aestronglyMeasurable_app_sub_wlsEstimator_prod`,
  `Papers.«arxiv-2101.05200».exists_wls_nodes_integral_le`,
  `Papers.«arxiv-2101.05200».avgMinError_std_sq_le_integral_wlsEstimator`.

## Source correspondence

`main.tex` (Section 3, lines 855–1036):

- Section 3, `\label{3.5}` (lines 870–914):
  `Papers.«arxiv-2101.05200».wlsCoeff`, `Papers.«arxiv-2101.05200».wlsRecon`,
  `Papers.«arxiv-2101.05200».wlsEstimator`,
  `Papers.«arxiv-2101.05200».stronglyMeasurable_wlsRecon`,
  `Papers.«arxiv-2101.05200».memLp_wlsEstimator`,
  `Papers.«arxiv-2101.05200».wlsCoeff_sum_eta`,
  `Papers.«arxiv-2101.05200».wlsRecon_sum_eta`,
  `Papers.«arxiv-2101.05200».wlsCoeff_least_squares`,
  `Papers.«arxiv-2101.05200».wlsCoeff_eq_of_least_squares`,
  `Papers.«arxiv-2101.05200».existsUnique_wlsCoeff_minimizer`.
- Section 3, `\label{3.111}` (lines 919–1026):
  `Papers.«arxiv-2101.05200».integrableOn_norm_app_sub_wlsEstimator_sq`,
  `Papers.«arxiv-2101.05200».setIntegral_norm_app_sub_wlsEstimator_sq_le`,
  `Papers.«arxiv-2101.05200».aestronglyMeasurable_app_sub_wlsEstimator_prod`,
  `Papers.«arxiv-2101.05200».exists_wls_nodes_integral_le`,
  `Papers.«arxiv-2101.05200».avgMinError_std_sq_le_integral_wlsEstimator`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory
  MatrixOrder Matrix.Norms.L2Operator

/-! ### 3. Weighted Least Squares Estimator, Optimality & Conditional Error Bound -/

section WeightedLeastSquaresEstimator

variable {d : ℕ}

/-- Weighted least squares coefficient vector
`c̃ = ((L̃_m(X)ᵀ L̃_m(X))⁻¹ L̃_m(X)ᵀ) (y_i / √(h_{m,d}(X_i)))_{i < n}`. -/
noncomputable def wlsCoeff (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (y : Fin n → ℝ) : Fin m → ℝ :=
  (((wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X)⁻¹ *
    (wlsDesignMatrix D ρ η m n X)ᵀ).mulVec
      (fun i ↦ y i / √(christoffelWeight D ρ η m (X i)))

theorem wlsCoeff_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) (y : Fin n → ℝ) :
    wlsCoeff D ρ η m n X y =
      (((wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X)⁻¹ *
        (wlsDesignMatrix D ρ η m n X)ᵀ).mulVec
          (fun i ↦ y i / √(christoffelWeight D ρ η m (X i))) := (rfl)

@[simp, grind =]
theorem wlsCoeff_zero (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    wlsCoeff D ρ η m n X 0 = 0 := by
  rw [wlsCoeff_def]
  simp_rw [Pi.zero_apply, zero_div]
  exact Matrix.mulVec_zero _

theorem wlsCoeff_add (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (y₁ y₂ : Fin n → ℝ) :
    wlsCoeff D ρ η m n X (y₁ + y₂) = wlsCoeff D ρ η m n X y₁ + wlsCoeff D ρ η m n X y₂ := by
  rw [wlsCoeff_def, wlsCoeff_def, wlsCoeff_def, ← Matrix.mulVec_add]
  congr 1
  ext i
  exact add_div (y₁ i) (y₂ i) _

theorem wlsCoeff_smul (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (c : ℝ) (y : Fin n → ℝ) :
    wlsCoeff D ρ η m n X (c • y) = c • wlsCoeff D ρ η m n X y := by
  rw [wlsCoeff_def, wlsCoeff_def, ← Matrix.mulVec_smul]
  congr 1
  ext i
  exact mul_div_assoc c (y i) _

theorem wlsCoeff_sub (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (y₁ y₂ : Fin n → ℝ) :
    wlsCoeff D ρ η m n X (y₁ - y₂) = wlsCoeff D ρ η m n X y₁ - wlsCoeff D ρ η m n X y₂ := by
  rw [sub_eq_add_neg, wlsCoeff_add, ← neg_one_smul ℝ y₂, wlsCoeff_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Weighted least squares reconstruction map `φ(y) = ∑_{k < m} c̃_k(y) η_k` into
`L_2(D, ρ(x) dx)`. -/
noncomputable def wlsRecon (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (y : Fin n → ℝ) : Lp ℝ 2 (weightedL2Measure D ρ) :=
  ∑ k : Fin m, wlsCoeff D ρ η m n X y k • η k.1

theorem wlsRecon_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) (y : Fin n → ℝ) :
    wlsRecon D ρ η m n X y = ∑ k : Fin m, wlsCoeff D ρ η m n X y k • η k.1 := (rfl)

@[simp, grind =]
theorem wlsRecon_zero (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    wlsRecon D ρ η m n X 0 = 0 := by
  simp [wlsRecon_def]

theorem wlsRecon_add (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (y₁ y₂ : Fin n → ℝ) :
    wlsRecon D ρ η m n X (y₁ + y₂) = wlsRecon D ρ η m n X y₁ + wlsRecon D ρ η m n X y₂ := by
  simp_rw [wlsRecon_def, wlsCoeff_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem wlsRecon_smul (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (c : ℝ) (y : Fin n → ℝ) :
    wlsRecon D ρ η m n X (c • y) = c • wlsRecon D ρ η m n X y := by
  simp_rw [wlsRecon_def, wlsCoeff_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem wlsRecon_sub (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    (y₁ y₂ : Fin n → ℝ) :
    wlsRecon D ρ η m n X (y₁ - y₂) = wlsRecon D ρ η m n X y₁ - wlsRecon D ρ η m n X y₂ := by
  rw [sub_eq_add_neg, wlsRecon_add, ← neg_one_smul ℝ y₂, wlsRecon_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- For fixed sample nodes `X : Fin n → D`, the reconstruction map `wlsRecon` is continuous. -/
theorem continuous_wlsRecon (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    Continuous (wlsRecon D ρ η m n X) := by
  rw [funext (wlsRecon_def D ρ η m n X)]
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  have hcoeff : Continuous (fun y : Fin n → ℝ ↦ wlsCoeff D ρ η m n X y k) := by
    simp only [wlsCoeff_def, mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).div_const _)
  exact hcoeff.smul continuous_const

/-- For fixed sample nodes `X : Fin n → D`, the reconstruction map `wlsRecon` is strongly
measurable. -/
theorem stronglyMeasurable_wlsRecon (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    StronglyMeasurable (wlsRecon D ρ η m n X) :=
  (continuous_wlsRecon D ρ η m n X).stronglyMeasurable

/-- Weighted least squares estimator `S_X^m(f) = wlsRecon D ρ η m n X (f ∘ X)` using standard
function evaluations at `X : Fin n → D`. -/
noncomputable def wlsEstimator (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    {F : Type*} [FunLike F D ℝ] (f : F) : Lp ℝ 2 (weightedL2Measure D ρ) :=
  wlsRecon D ρ η m n X (fun i ↦ f (X i))

theorem wlsEstimator_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    {F : Type*} [FunLike F D ℝ] (f : F) :
    wlsEstimator D ρ η m n X f = wlsRecon D ρ η m n X (fun i ↦ f (X i)) := (rfl)

private noncomputable def wlsEstimatorCLM (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FunLike F D ℝ]
    [IsLinearFunctionSpace F D] :
    F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ) :=
  let reconCLM : (Fin n → ℝ) →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ) :=
    { toFun := wlsRecon D ρ η m n X
      map_add' := wlsRecon_add D ρ η m n X
      map_smul' := wlsRecon_smul D ρ η m n X
      cont := continuous_wlsRecon D ρ η m n X }
  reconCLM.comp (ContinuousLinearMap.pi fun i ↦ pointEvalCLM (X i))

/-- Under `IsAvgCaseL2Setting`, `wlsEstimator D ρ η m n X` is square-integrable with respect to
the Gaussian measure `μ` for every sample tuple `X : Fin n → D`. -/
theorem memLp_wlsEstimator (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    MemLp (wlsEstimator D ρ η m n X) 2 μ := by
  have := h.toIsLinearFunctionSpace
  have heq : (wlsEstimatorCLM D ρ η m n X : F → Lp ℝ 2 (weightedL2Measure D ρ)) =
      wlsEstimator D ρ η m n X := by
    ext1 f
    simp [wlsEstimatorCLM, wlsEstimator_def]
  rw [← heq]
  exact (wlsEstimatorCLM D ρ η m n X).comp_memLp' (IsAvgCaseL2Setting.memLp_id_two D ρ APP μ)

/-- Under `IsAvgCaseL2Setting`, the squared `L_2` approximation error
`f ↦ ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2` is Bochner integrable with respect to `μ` for
every sample tuple `X : Fin n → D`. -/
theorem integrable_norm_app_sub_wlsEstimator_sq (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [IsAvgCaseL2Setting D ρ APP μ]
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    Integrable (fun f ↦ ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2) μ :=
  ((IsAvgCaseL2Setting.memLp_app_two D ρ APP μ).sub
    (memLp_wlsEstimator D ρ APP μ η m n X)).integrable_norm_pow (by norm_num)

/-- Every sample tuple `X : Fin n → D` yields a standard-information nonadaptive algorithm whose
mean-square error upper-bounds `(avgMinError D ρ APP μ .std n) ^ 2`. -/
theorem avgMinError_std_sq_le_integral_wlsEstimator (D : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : D → ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    (avgMinError D ρ APP μ .std n) ^ 2 ≤
      ∫ f, ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2 ∂μ := by
  have := h.toIsLinearFunctionSpace
  have heq : (fun f : F ↦ wlsRecon D ρ η m n X (fun i ↦ pointEvalCLM (X i) f)) =
      wlsEstimator D ρ η m n X := by
    ext1 f
    simp [wlsEstimator_def]
  have hmem : MemLp (fun f : F ↦ wlsRecon D ρ η m n X (fun i ↦ pointEvalCLM (X i) f)) 2 μ := by
    rw [heq]
    exact memLp_wlsEstimator D ρ APP μ η m n X
  have hbound := avgMinError_sq_le_of_memLp D ρ APP μ (Λ := .std)
    (L := fun i ↦ pointEvalCLM (X i)) (fun i ↦ (mem_infoSubspace_std D F _).2 ⟨X i, rfl⟩)
    (stronglyMeasurable_wlsRecon D ρ η m n X) hmem
  simpa only [pointEvalCLM_apply, ← wlsEstimator_def] using hbound

private lemma rescaled_sum_eta_eq_mulVec {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) {m n : ℕ} (X : Fin n → D) (c : Fin m → ℝ)
    (i : Fin n) :
    (∑ k : Fin m, c k * (η k.1 : D → ℝ) (X i)) / √(christoffelWeight D ρ η m (X i)) =
      ((wlsDesignMatrix D ρ η m n X).mulVec c) i := by
  simp only [mulVec, dotProduct, wlsDesignMatrix_apply]
  rcases (christoffelWeight_nonneg D ρ η m (X i)).eq_or_lt with h0 | hpos
  · simp_rw [rescaledBasisFun_def, ← h0, Real.sqrt_zero, div_zero, zero_mul, Finset.sum_const_zero]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rescaledBasisFun_def, mul_div_assoc, mul_comm]

/-- Subspace reproduction for `wlsCoeff`: when `1 ≤ n` and
`‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2`, evaluating `wlsCoeff` on samples of `∑_{k < m} c_k η_k`
recovers `c` exactly. -/
theorem wlsCoeff_sum_eta {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n) {X : Fin n → D}
    (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) (c : Fin m → ℝ) :
    wlsCoeff D ρ η m n X (fun i ↦ ∑ k : Fin m, c k * (η k.1 : D → ℝ) (X i)) = c := by
  set L : Matrix (Fin n) (Fin m) ℝ := wlsDesignMatrix D ρ η m n X
  have hunit := isUnit_transpose_mul_wlsDesignMatrix hn hH
  have hdet : IsUnit (Lᵀ * L).det := (Matrix.isUnit_iff_isUnit_det (Lᵀ * L)).1 hunit
  rw [wlsCoeff_def]
  have hvec : (fun i : Fin n ↦
      (∑ k : Fin m, c k * (η k.1 : D → ℝ) (X i)) / √(christoffelWeight D ρ η m (X i))) =
      L.mulVec c := funext (rescaled_sum_eta_eq_mulVec η X c)
  rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Subspace reproduction for `wlsRecon`: when `1 ≤ n` and
`‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2`, `wlsRecon` reproduces every linear combination
`∑_{k < m} c_k η_k` from its node values. -/
theorem wlsRecon_sum_eta {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n) {X : Fin n → D}
    (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) (c : Fin m → ℝ) :
    wlsRecon D ρ η m n X (fun i ↦ ∑ k : Fin m, c k * (η k.1 : D → ℝ) (X i)) =
      ∑ k : Fin m, c k • η k.1 := by
  rw [wlsRecon_def, wlsCoeff_sum_eta hn hH c]

private lemma wls_pythagorean_residual {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n) {X : Fin n → D}
    (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) (y : Fin n → ℝ) (c : Fin m → ℝ) :
    (∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
        ∑ k : Fin m, c k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2) =
      (∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
          ∑ k : Fin m, wlsCoeff D ρ η m n X y k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2) +
        ∑ i : Fin n,
          (((wlsDesignMatrix D ρ η m n X).mulVec (wlsCoeff D ρ η m n X y - c)) i) ^ 2 := by
  set L : Matrix (Fin n) (Fin m) ℝ := wlsDesignMatrix D ρ η m n X
  set y_tilde : Fin n → ℝ := fun i ↦ y i / √(christoffelWeight D ρ η m (X i))
  set c₀ : Fin m → ℝ := wlsCoeff D ρ η m n X y
  have hunit := isUnit_transpose_mul_wlsDesignMatrix hn hH
  have hdet : IsUnit (Lᵀ * L).det := (Matrix.isUnit_iff_isUnit_det (Lᵀ * L)).1 hunit
  have hnormal : (Lᵀ * L).mulVec c₀ = Lᵀ.mulVec y_tilde := by
    dsimp only [c₀, y_tilde, L]
    rw [wlsCoeff_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul]
  have horth : ∑ i : Fin n, (y_tilde i - (L.mulVec c₀) i) * (L.mulVec (c₀ - c)) i = 0 := by
    have hLtLc₀ : (Lᵀ * L).mulVec c₀ = Lᵀ.mulVec (L.mulVec c₀) := by rw [← Matrix.mulVec_mulVec]
    have hswap : ∑ i : Fin n, (y_tilde i - (L.mulVec c₀) i) * (L.mulVec (c₀ - c)) i =
        ∑ k : Fin m, ((Lᵀ.mulVec y_tilde) k - ((Lᵀ * L).mulVec c₀) k) * (c₀ - c) k := by
      rw [hLtLc₀]
      have hlhs : ∑ i : Fin n, (y_tilde i - (L.mulVec c₀) i) * (L.mulVec (c₀ - c)) i =
          ∑ i : Fin n, ∑ k : Fin m, (y_tilde i - (L.mulVec c₀) i) * (L i k * (c₀ - c) k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrhs : ((Lᵀ.mulVec y_tilde) k - (Lᵀ.mulVec (L.mulVec c₀)) k) * (c₀ - c) k =
          ∑ i : Fin n, (L i k * y_tilde i - L i k * (L.mulVec c₀) i) * (c₀ - c) k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib,
          Finset.sum_mul]
      rw [hrhs]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap, hnormal]
    simp_rw [sub_self, zero_mul, Finset.sum_const_zero]
  have hmulVec_eq (v : Fin m → ℝ) (i : Fin n) :
      (∑ k : Fin m, v k * rescaledBasisFun D ρ η m k.1 (X i)) = (L.mulVec v) i := by
    simp [L, mulVec, dotProduct, mul_comm]
  simp_rw [hmulVec_eq]
  have hsplit (i : Fin n) :
      (y_tilde i - (L.mulVec c) i) ^ 2 =
        (y_tilde i - (L.mulVec c₀) i) ^ 2 + ((L.mulVec (c₀ - c)) i) ^ 2 +
          2 * ((y_tilde i - (L.mulVec c₀) i) * (L.mulVec (c₀ - c)) i) := by
    have hdiff : (L.mulVec (c₀ - c)) i = (L.mulVec c₀) i - (L.mulVec c) i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hdiff]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, horth, mul_zero, add_zero]

/-- Weighted least squares optimality: when `1 ≤ n` and `‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2`,
`wlsCoeff D ρ η m n X y` minimizes the rescaled empirical squared residual over `Fin m → ℝ`. -/
theorem wlsCoeff_least_squares {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n) {X : Fin n → D}
    (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) (y : Fin n → ℝ) (c : Fin m → ℝ) :
    (∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
        ∑ k : Fin m, wlsCoeff D ρ η m n X y k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2) ≤
      ∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
        ∑ k : Fin m, c k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2 := by
  rw [wls_pythagorean_residual hn hH y c]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    sq_nonneg (((wlsDesignMatrix D ρ η m n X).mulVec (wlsCoeff D ρ η m n X y - c)) i)]

/-- Uniqueness of the weighted least squares minimizer: when `1 ≤ n` and
`‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2`, any `c : Fin m → ℝ` achieving empirical residual at most
that of `wlsCoeff D ρ η m n X y` equals `wlsCoeff D ρ η m n X y`. -/
theorem wlsCoeff_eq_of_least_squares {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n) {X : Fin n → D}
    (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) (y : Fin n → ℝ) {c : Fin m → ℝ}
    (hc : (∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
        ∑ k : Fin m, c k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2) ≤
      ∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
        ∑ k : Fin m, wlsCoeff D ρ η m n X y k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2) :
    c = wlsCoeff D ρ η m n X y := by
  set L : Matrix (Fin n) (Fin m) ℝ := wlsDesignMatrix D ρ η m n X
  set c₀ : Fin m → ℝ := wlsCoeff D ρ η m n X y
  rw [wls_pythagorean_residual hn hH y c] at hc
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ((L.mulVec (c₀ - c)) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_zero : ∑ i : Fin n, ((L.mulVec (c₀ - c)) i) ^ 2 = 0 := by linarith
  have hL_zero : L.mulVec (c₀ - c) = 0 := by
    ext i
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum_zero i
      (Finset.mem_univ i))
  have hunit := isUnit_transpose_mul_wlsDesignMatrix hn hH
  have hdet : IsUnit (Lᵀ * L).det := (Matrix.isUnit_iff_isUnit_det (Lᵀ * L)).1 hunit
  have hdiff_zero : c₀ - c = 0 := by
    calc c₀ - c = ((Lᵀ * L)⁻¹ * (Lᵀ * L)).mulVec (c₀ - c) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (Lᵀ * L)⁻¹.mulVec ((Lᵀ * L).mulVec (c₀ - c)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = (Lᵀ * L)⁻¹.mulVec (Lᵀ.mulVec (L.mulVec (c₀ - c))) := by
          rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hL_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact (sub_eq_zero.1 hdiff_zero).symm

/-- Existence and uniqueness of the weighted least squares coefficient minimizer when `1 ≤ n` and
`‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2`. -/
theorem existsUnique_wlsCoeff_minimizer {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n) {X : Fin n → D}
    (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) (y : Fin n → ℝ) :
    ∃! c₀ : Fin m → ℝ, ∀ c : Fin m → ℝ,
      (∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
          ∑ k : Fin m, c₀ k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2) ≤
        ∑ i : Fin n, (y i / √(christoffelWeight D ρ η m (X i)) -
          ∑ k : Fin m, c k * rescaledBasisFun D ρ η m k.1 (X i)) ^ 2 :=
  ⟨wlsCoeff D ρ η m n X y, wlsCoeff_least_squares hn hH y,
    fun _ hc ↦ wlsCoeff_eq_of_least_squares hn hH y (hc (wlsCoeff D ρ η m n X y))⟩

private lemma matrix_inv_eq_det_inv_smul_adjugate {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M⁻¹ = (M.det)⁻¹ • M.adjugate := by
  by_cases h : IsUnit M.det
  · rw [Matrix.nonsing_inv_apply M h]
    congr 1
    have hmul : M.det * (↑h.unit⁻¹ : ℝ) = 1 := h.mul_val_inv
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  · have hzero : M.det = 0 := not_ne_iff.1 (mt isUnit_iff_ne_zero.2 h)
    rw [Matrix.nonsing_inv_apply_not_isUnit M h, hzero, _root_.inv_zero, zero_smul]

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) := by
  have hdet_cont : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.det) := by
    simp_rw [Matrix.det_apply]
    exact continuous_finsetSum Finset.univ fun σ _ ↦
      continuous_const.smul (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).comp (continuous_apply (σ i)))
  have hadj_cont (i j : Fin m) :
      Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.adjugate i j) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    exact continuous_finsetSum Finset.univ fun σ _ ↦
      continuous_const.smul (continuous_finsetProd Finset.univ fun l _ ↦ by
        simp only [Matrix.updateRow_apply]
        split_ifs
        · exact continuous_const
        · exact (continuous_apply l).comp (continuous_apply (σ l)))
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp_rw [matrix_inv_eq_det_inv_smul_adjugate, Matrix.smul_apply, smul_eq_mul]
  exact hdet_cont.measurable.inv.mul (hadj_cont i j).measurable

private lemma aestronglyMeasurable_finset_sum_fn {ι Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {ν : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) ν) :
    AEStronglyMeasurable (fun ω ↦ ∑ k ∈ s, f k ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma aestronglyMeasurable_wlsRecon_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) {m n : ℕ}
    {X_fn : Ω → Fin n → D} (hX : Measurable X_fn)
    {y_fn : Ω → Fin n → ℝ} (hy : ∀ i, AEMeasurable (fun ω ↦ y_fn ω i) ν) :
    AEStronglyMeasurable (fun ω ↦ wlsRecon D ρ η m n (X_fn ω) (y_fn ω)) ν := by
  simp_rw [wlsRecon_def]
  refine aestronglyMeasurable_finset_sum_fn Finset.univ fun k _ ↦ ?_
  have hL_entry (i : Fin n) (j : Fin m) :
      Measurable (fun ω ↦ wlsDesignMatrix D ρ η m n (X_fn ω) i j) := by
    simp_rw [wlsDesignMatrix_apply]
    exact (measurable_rescaledBasisFun D ρ η m j.1).comp ((measurable_pi_apply i).comp hX)
  have hLtL : Measurable (fun ω ↦
      (wlsDesignMatrix D ρ η m n (X_fn ω))ᵀ * wlsDesignMatrix D ρ η m n (X_fn ω)) := by
    refine Measurable.of_eval fun j₁ ↦ Measurable.of_eval fun j₂ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hL_entry i j₁).mul (hL_entry i j₂)
  have hInv_entry (j₁ j₂ : Fin m) : Measurable (fun ω ↦
      ((wlsDesignMatrix D ρ η m n (X_fn ω))ᵀ * wlsDesignMatrix D ρ η m n (X_fn ω))⁻¹ j₁ j₂) := by
    have hInv := measurable_matrix_inv.comp hLtL
    exact (measurable_pi_apply j₂).comp ((measurable_pi_apply j₁).comp hInv)
  have hM (i : Fin n) : Measurable (fun ω ↦
      ((((wlsDesignMatrix D ρ η m n (X_fn ω))ᵀ * wlsDesignMatrix D ρ η m n (X_fn ω))⁻¹ *
        (wlsDesignMatrix D ρ η m n (X_fn ω))ᵀ) k i)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (hInv_entry k j).mul (hL_entry i j)
  have hytilde (i : Fin n) : AEMeasurable (fun ω ↦
      y_fn ω i / √(christoffelWeight D ρ η m (X_fn ω i))) ν :=
    (hy i).div ((Real.continuous_sqrt.measurable.comp
      ((measurable_christoffelWeight D ρ η m).comp ((measurable_pi_apply i).comp hX))).aemeasurable)
  have hcoeff : AEStronglyMeasurable (fun ω ↦ wlsCoeff D ρ η m n (X_fn ω) (y_fn ω) k) ν := by
    simp only [wlsCoeff_def, mulVec, dotProduct]
    exact aestronglyMeasurable_finset_sum_fn Finset.univ fun i _ ↦
      ((hM i).aemeasurable.mul (hytilde i)).aestronglyMeasurable
  exact hcoeff.smul_const (η k.1)

private lemma coeFn_finset_sum_smul_ae {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (c : ℕ → ℝ) (m : ℕ) :
    ((∑ k ∈ Finset.range m, c k • η k : Lp ℝ 2 (weightedL2Measure D ρ)) : D → ℝ)
        =ᵐ[weightedL2Measure D ρ]
      fun x ↦ ∑ k ∈ Finset.range m, c k * (η k : D → ℝ) x := by
  induction m with
  | zero =>
    exact (Lp.coeFn_zero ℝ 2 (weightedL2Measure D ρ)).trans (ae_of_all _ fun _ ↦ by simp)
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m, c k • η k) (c m • η m),
      ih, Lp.coeFn_smul (c m) (η m)] with x hadd hsum hsmul
    rw [hadd, Pi.add_apply, hsum, hsmul, Pi.smul_apply, smul_eq_mul]

private lemma norm_wlsRecon_sq_le_of_good {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η) {m n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → D} (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) (y : Fin n → ℝ) :
    ‖wlsRecon D ρ η m n X y‖ ^ 2 ≤
      (4 / (n : ℝ) ^ 2) *
        ∑ k : Fin m,
          (∑ i : Fin n,
            rescaledBasisFun D ρ η m k.1 (X i) *
              (y i / √(christoffelWeight D ρ η m (X i)))) ^ 2 := by
  set L : Matrix (Fin n) (Fin m) ℝ := wlsDesignMatrix D ρ η m n X
  set y_tilde : Fin n → ℝ := fun i ↦ y i / √(christoffelWeight D ρ η m (X i))
  set v : Fin m → ℝ := Lᵀ.mulVec y_tilde
  have hη_fin : Orthonormal ℝ (fun k : Fin m ↦ η k.1) := hη.comp Fin.val Fin.val_injective
  have hnorm_recon : ‖wlsRecon D ρ η m n X y‖ ^ 2 =
      ∑ k : Fin m, (wlsCoeff D ρ η m n X y k) ^ 2 := by
    rw [wlsRecon_def, ← real_inner_self_eq_norm_sq, hη_fin.inner_sum]
    simp [sq]
  have hcoeff_eq : wlsCoeff D ρ η m n X y = (Lᵀ * L)⁻¹.mulVec v := by
    rw [wlsCoeff_def, ← Matrix.mulVec_mulVec]
  have hinv_norm : ‖(Lᵀ * L)⁻¹‖ ≤ 2 / (n : ℝ) :=
    (norm_inv_transpose_mul_wlsDesignMatrix_le hn hH).2
  let v_euc : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm v
  have hmul_norm : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm ((Lᵀ * L)⁻¹.mulVec v_euc)‖ ≤
      (2 / (n : ℝ)) * ‖v_euc‖ :=
    (Matrix.l2_opNorm_mulVec (Lᵀ * L)⁻¹ v_euc).trans
      (mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg v_euc))
  have hlhs_sq : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm ((Lᵀ * L)⁻¹.mulVec v_euc)‖ ^ 2 =
      ∑ k : Fin m, (wlsCoeff D ρ η m n X y k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hcoeff_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [v_euc, Real.norm_eq_abs, sq_abs]
  have hrhs_sq : ‖v_euc‖ ^ 2 = ∑ k : Fin m, (v k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [v_euc, Real.norm_eq_abs, sq_abs]
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hmul_norm 2
  rw [hlhs_sq, mul_pow, hrhs_sq, show (2 / (n : ℝ)) ^ 2 = 4 / (n : ℝ) ^ 2 by ring] at hsq_le
  rw [hnorm_recon]
  refine hsq_le.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))
  simp [v, L, y_tilde, mulVec, dotProduct]

private lemma integrable_eval_pi {n : ℕ} {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Integrable g ν) (i : Fin n) :
    Integrable (fun X : Fin n → α ↦ g (X i)) (Measure.pi (fun _ : Fin n ↦ ν)) := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
  have hg' : Integrable g ((Measure.pi (fun _ : Fin n ↦ ν)).map (Function.eval i)) :=
    hmp.map_eq.symm ▸ hg
  exact (integrable_map_measure hg'.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 hg'

private lemma integral_orthogonal_design_adj_sq_le {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} [IsProbDensityOn D ρ] {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hη : Orthonormal ℝ η) {m n : ℕ} (hm : 1 ≤ m)
    {g : Lp ℝ 2 (weightedL2Measure D ρ)} (hg_orth : ∀ k < m, ⟪g, η k⟫_ℝ = 0) :
    let ν := christoffelMeasure D ρ η m
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let F_sum : (Fin n → D) → ℝ := fun X ↦
      ∑ k : Fin m,
        (∑ i : Fin n,
          rescaledBasisFun D ρ η m k.1 (X i) *
            (((g : D → ℝ) (X i)) / √(christoffelWeight D ρ η m (X i)))) ^ 2
    Integrable F_sum P ∧ ∫ X, F_sum X ∂P ≤ (n : ℝ) * (m : ℝ) * ‖g‖ ^ 2 := by
  intro ν P F_sum
  have : IsProbabilityMeasure ν := isProbabilityMeasure_christoffelMeasure hη hm
  set g_tilde : D → ℝ := fun x ↦ ((g : D → ℝ) x) / √(christoffelWeight D ρ η m x)
  set ψ : Fin m → D → ℝ := fun k x ↦ rescaledBasisFun D ρ η m k.1 x * g_tilde x
  have hψ_meas (k : Fin m) : Measurable (ψ k) :=
    (measurable_rescaledBasisFun D ρ η m k.1).mul
      ((Lp.stronglyMeasurable g).measurable.div
        (Real.continuous_sqrt.measurable.comp (measurable_christoffelWeight D ρ η m)))
  have hgtilde_sq_mul (x : D) :
      (g_tilde x) ^ 2 * christoffelWeight D ρ η m x ≤ ((g : D → ℝ) x) ^ 2 := by
    dsimp only [g_tilde]
    rcases (christoffelWeight_nonneg D ρ η m x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact sq_nonneg _
    · rw [div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']
  have hsum_ψ_sq_mul (x : D) :
      (∑ k : Fin m, (ψ k x) ^ 2) * christoffelWeight D ρ η m x ≤
        (m : ℝ) * ((g : D → ℝ) x) ^ 2 := by
    have hfact : ∑ k : Fin m, (ψ k x) ^ 2 =
        (∑ k : Fin m, (rescaledBasisFun D ρ η m k.1 x) ^ 2) * (g_tilde x) ^ 2 := by
      simp_rw [ψ, mul_pow, ← Finset.sum_mul]
    rw [hfact, mul_assoc]
    have hsum_le : ∑ k : Fin m, (rescaledBasisFun D ρ η m k.1 x) ^ 2 ≤ (m : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (rescaledBasisFun D ρ η m k x) ^ 2) m]
      exact sum_rescaledBasisFun_sq_le D ρ η m x
    exact mul_le_mul hsum_le (hgtilde_sq_mul x)
      (mul_nonneg (sq_nonneg _) (christoffelWeight_nonneg D ρ η m x)) (Nat.cast_nonneg m)
  have hψ_sq_int (k : Fin m) : Integrable (fun x ↦ (ψ k x) ^ 2) ν := by
    dsimp only [ν]
    rw [christoffelMeasure_eq_withDensity,
      integrable_withDensity_iff (measurable_christoffelWeight D ρ η m).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hdom : Integrable (fun x : D ↦ (m : ℝ) * ((g : D → ℝ) x) ^ 2)
        (weightedL2Measure D ρ) := (Lp.memLp g).integrable_sq.const_mul (m : ℝ)
    refine hdom.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (Measurable.mul ((hψ_meas k).pow_const 2)
        (measurable_christoffelWeight D ρ η m).ennreal_ofReal.ennreal_toReal
          ).stronglyMeasurable.aestronglyMeasurable
    · rw [ENNReal.toReal_ofReal (christoffelWeight_nonneg D ρ η m x),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (christoffelWeight_nonneg D ρ η m x))]
      have hle_sum : (ψ k x) ^ 2 ≤ ∑ j : Fin m, (ψ j x) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (ψ j x)) (Finset.mem_univ k)
      exact (mul_le_mul_of_nonneg_right hle_sum (christoffelWeight_nonneg D ρ η m x)).trans
        (hsum_ψ_sq_mul x)
  have hψ_memLp (k : Fin m) : MemLp (ψ k) 2 ν :=
    memLp_two_iff_integrable_sq (hψ_meas k).stronglyMeasurable.aestronglyMeasurable |>.2
      (hψ_sq_int k)
  have hψ_int (k : Fin m) : Integrable (ψ k) ν := (hψ_memLp k).integrable one_le_two
  have hψ_mean_zero (k : Fin m) : ∫ x, ψ k x ∂ν = 0 := by
    dsimp only [ν]
    rw [christoffelMeasure_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_christoffelWeight D ρ η m).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt (x : D) :
        (ENNReal.ofReal (christoffelWeight D ρ η m x)).toReal • ψ k x =
          (g : D → ℝ) x * (η k.1 : D → ℝ) x := by
      rw [ENNReal.toReal_ofReal (christoffelWeight_nonneg D ρ η m x), smul_eq_mul]
      dsimp only [ψ, g_tilde]
      rcases (christoffelWeight_nonneg D ρ η m x).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, eta_apply_eq_zero_of_christoffelWeight_eq_zero k.2 h0.symm, mul_zero]
      · have hsq : √(christoffelWeight D ρ η m x) * √(christoffelWeight D ρ η m x) =
            christoffelWeight D ρ η m x := Real.mul_self_sqrt hpos.le
        rw [rescaledBasisFun_def, div_mul_div_comm, hsq, mul_div_cancel₀ _ hpos.ne', mul_comm]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_Lp_mul_eq_inner]
    exact hg_orth k.1 k.2
  have hterm_int_and_eq (k : Fin m) :
      Integrable (fun X : Fin n → D ↦ (∑ i : Fin n, ψ k (X i)) ^ 2) P ∧
        ∫ X : Fin n → D, (∑ i : Fin n, ψ k (X i)) ^ 2 ∂P =
          (n : ℝ) * ∫ x, (ψ k x) ^ 2 ∂ν := by
    set Y : Fin n → (Fin n → D) → ℝ := fun i X ↦ ψ k (X i)
    have hY_ind : iIndepFun Y P := iIndepFun_pi fun _ ↦ (hψ_meas k).aemeasurable
    have hY_int (i : Fin n) : Integrable (Y i) P := integrable_eval_pi (hψ_int k) i
    have hY_sq_int (i : Fin n) : Integrable (fun X ↦ (Y i X) ^ 2) P :=
      integrable_eval_pi (hψ_sq_int k) i
    have hY_prod_int (i j : Fin n) : Integrable (fun X ↦ Y i X * Y j X) P := by
      rcases eq_or_ne i j with rfl | hij
      · simpa only [sq] using hY_sq_int i
      · exact (hY_ind.indepFun hij).integrable_mul (hY_int i) (hY_int j)
    have hexpand (X : Fin n → D) :
        (∑ i : Fin n, Y i X) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Y i X * Y j X := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    have hsum_int : Integrable (fun X : Fin n → D ↦ (∑ i : Fin n, Y i X) ^ 2) P := by
      simp_rw [hexpand]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j
    refine ⟨hsum_int, ?_⟩
    rw [integral_congr_ae (ae_of_all _ hexpand), integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j]
    have hrow (i : Fin n) :
        ∫ X, (∑ j : Fin n, Y i X * Y j X) ∂P = ∫ x, (ψ k x) ^ 2 ∂ν := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j]
      have hij_val (j : Fin n) :
          ∫ X, Y i X * Y j X ∂P = if j = i then ∫ x, (ψ k x) ^ 2 ∂ν else 0 := by
        split_ifs with hji
        · subst hji
          simp_rw [← sq]
          have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) j
          have hmap := integral_map (measurable_pi_apply j).aemeasurable
            (f := fun x ↦ (ψ k x) ^ 2) (μ := P)
            (hmp.map_eq.symm ▸ (hψ_sq_int k).aestronglyMeasurable)
          rw [← hmap, hmp.map_eq]
        · have hij : i ≠ j := Ne.symm hji
          rw [(hY_ind.indepFun hij).integral_fun_mul_eq_mul_integral
            (hY_int i).aestronglyMeasurable (hY_int j).aestronglyMeasurable]
          have hmean_i : P[Y i] = 0 := by
            have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
            have hmap := integral_map (measurable_pi_apply i).aemeasurable (f := ψ k) (μ := P)
              (hmp.map_eq.symm ▸ (hψ_int k).aestronglyMeasurable)
            change ∫ X, ψ k (X i) ∂P = 0
            rw [← hmap, hmp.map_eq, hψ_mean_zero k]
          rw [hmean_i, zero_mul]
      simp_rw [hij_val]
      simp
    simp_rw [hrow]
    simp
  have hF_int : Integrable F_sum P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hterm_int_and_eq k).1
  refine ⟨hF_int, ?_⟩
  dsimp only [F_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hterm_int_and_eq k).1,
    Finset.sum_congr rfl fun k _ ↦ (hterm_int_and_eq k).2,
    ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun k _ ↦ hψ_sq_int k]
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)).trans_eq (mul_assoc _ _ _).symm
  dsimp only [ν]
  rw [christoffelMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_christoffelWeight D ρ η m).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hdom_int : Integrable (fun x : D ↦ (m : ℝ) * ((g : D → ℝ) x) ^ 2)
      (weightedL2Measure D ρ) := (Lp.memLp g).integrable_sq.const_mul (m : ℝ)
  have hsum_int_w : Integrable (fun x : D ↦
      (ENNReal.ofReal (christoffelWeight D ρ η m x)).toReal • ∑ k : Fin m, (ψ k x) ^ 2)
      (weightedL2Measure D ρ) := by
    have htot : Integrable (fun x : D ↦ ∑ k : Fin m, (ψ k x) ^ 2) (christoffelMeasure D ρ η m) :=
      integrable_finsetSum Finset.univ fun k _ ↦ hψ_sq_int k
    rw [christoffelMeasure_eq_withDensity,
      integrable_withDensity_iff (measurable_christoffelWeight D ρ η m).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at htot
    exact htot.congr (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  calc ∫ x : D, (ENNReal.ofReal (christoffelWeight D ρ η m x)).toReal • ∑ k : Fin m, (ψ k x) ^ 2
        ∂(weightedL2Measure D ρ)
      ≤ ∫ x : D, (m : ℝ) * ((g : D → ℝ) x) ^ 2 ∂(weightedL2Measure D ρ) := by
        refine integral_mono_ae hsum_int_w hdom_int (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (christoffelWeight_nonneg D ρ η m x), smul_eq_mul, mul_comm]
        exact hsum_ψ_sq_mul x
    _ = (m : ℝ) * ‖g‖ ^ 2 := by
        rw [integral_const_mul, integral_Lp_sq_eq_norm_sq]

private lemma norm_sub_wlsEstimator_sq_le_pointwise {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {F : Type*} [FunLike F D ℝ] {u P_m g : Lp ℝ 2 (weightedL2Measure D ρ)}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m n : ℕ} (hn : 1 ≤ n) (f : F)
    (hPm_def : P_m = ∑ k ∈ Finset.range m, ⟪u, η k⟫_ℝ • η k)
    (hu_eq : g = u - P_m)
    {X : Fin n → D} (hX_good : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ))
    (hX_g : ∀ i : Fin n, (g : D → ℝ) (X i) =
      f (X i) - ∑ k : Fin m, ⟪u, η k.1⟫_ℝ * (η k.1 : D → ℝ) (X i)) :
    ‖u - wlsEstimator D ρ η m n X f‖ ^ 2 ≤
      ‖g‖ ^ 2 + (4 / (n : ℝ) ^ 2) *
        ∑ k : Fin m,
          (∑ i : Fin n,
            rescaledBasisFun D ρ η m k.1 (X i) *
              (((g : D → ℝ) (X i)) / √(christoffelWeight D ρ η m (X i)))) ^ 2 := by
  have hg_orth : ∀ k < m, ⟪g, η k⟫_ℝ = 0 := fun k hk ↦ by
    rw [hu_eq, hPm_def, inner_sub_left,
      hη.inner_left_sum (fun j ↦ ⟪u, η j⟫_ℝ) (Finset.mem_range.2 hk),
      starRingEnd_apply, star_trivial, sub_self]
  have hP_m_eq : P_m = ∑ k : Fin m, ⟪u, η k.1⟫_ℝ • η k.1 :=
    hPm_def.trans (Fin.sum_univ_eq_sum_range (fun k ↦ ⟪u, η k⟫_ℝ • η k) m).symm
  set δ_est : Lp ℝ 2 (weightedL2Measure D ρ) := wlsEstimator D ρ η m n X f - P_m
  have horth_diff : ⟪g, δ_est⟫_ℝ = 0 := by
    have hdiff_sum : δ_est =
        ∑ k : Fin m, (wlsCoeff D ρ η m n X (fun i ↦ f (X i)) k - ⟪u, η k.1⟫_ℝ) • η k.1 := by
      dsimp only [δ_est]
      rw [wlsEstimator_def, wlsRecon_def, hP_m_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
    rw [hdiff_sum, inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right, hg_orth k.1 k.2, mul_zero]
  have hpyth : ‖u - wlsEstimator D ρ η m n X f‖ ^ 2 = ‖g‖ ^ 2 + ‖δ_est‖ ^ 2 := by
    have hsplit : u - wlsEstimator D ρ η m n X f = g - δ_est := by
      dsimp only [δ_est]
      rw [hu_eq]
      exact (sub_sub_sub_cancel_right u (wlsEstimator D ρ η m n X f) P_m).symm
    rw [hsplit, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right g g δ_est,
      inner_sub_right δ_est g δ_est, horth_diff, real_inner_comm g δ_est, horth_diff]
    ring
  have hP_m_recon : P_m = wlsRecon D ρ η m n X
      (fun i ↦ ∑ k : Fin m, ⟪u, η k.1⟫_ℝ * (η k.1 : D → ℝ) (X i)) :=
    hP_m_eq.trans (wlsRecon_sum_eta hn hX_good (fun k : Fin m ↦ ⟪u, η k.1⟫_ℝ)).symm
  have hrecon_eq : δ_est = wlsRecon D ρ η m n X (fun i ↦ (g : D → ℝ) (X i)) := by
    dsimp only [δ_est]
    rw [wlsEstimator_def, hP_m_recon, ← wlsRecon_sub]
    congr 1
    ext i
    rw [Pi.sub_apply, hX_g i]
  rw [hpyth, hrecon_eq]
  exact add_le_add_right
    (norm_wlsRecon_sq_le_of_good hη hn hX_good (fun i ↦ (g : D → ℝ) (X i))) (‖g‖ ^ 2)

private lemma ae_norm_app_sub_wlsEstimator_sq_le {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : F)
    {g : Lp ℝ 2 (weightedL2Measure D ρ)}
    (hg_eq : g = APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k) :
    ∀ᵐ X ∂((Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)).restrict
        {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)}),
      ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2 ≤
        ‖g‖ ^ 2 + (4 / (n : ℝ) ^ 2) *
          ∑ k : Fin m,
            (∑ i : Fin n,
              rescaledBasisFun D ρ η m k.1 (X i) *
                (((g : D → ℝ) (X i)) / √(christoffelWeight D ρ η m (X i)))) ^ 2 := by
  have := h.toIsProbDensityOn
  have : IsProbabilityMeasure (christoffelMeasure D ρ η m) :=
    isProbabilityMeasure_christoffelMeasure hη hm
  have hg_ae_w : ∀ᵐ x ∂(weightedL2Measure D ρ),
      (g : D → ℝ) x = f x - ∑ k : Fin m, ⟪APP f, η k.1⟫_ℝ * (η k.1 : D → ℝ) x := by
    filter_upwards [Lp.coeFn_sub (APP f) (∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k),
      IsAvgCaseL2Setting.app_coe_ae (D := D) (ρ := ρ) (APP := APP) (μ := μ) f,
      coeFn_finset_sum_smul_ae η (fun k ↦ ⟪APP f, η k⟫_ℝ) m] with x hsub happ hsum
    rw [hg_eq, hsub, Pi.sub_apply, happ, hsum,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ ⟪APP f, η k⟫_ℝ * (η k : D → ℝ) x) m]
  have hg_ae_ν : ∀ᵐ x ∂(christoffelMeasure D ρ η m),
      (g : D → ℝ) x = f x - ∑ k : Fin m, ⟪APP f, η k.1⟫_ℝ * (η k.1 : D → ℝ) x :=
    Filter.Eventually.filter_mono (christoffelMeasure_absolutelyContinuous D ρ η m).ae_le hg_ae_w
  have hg_ae_P : ∀ᵐ X ∂(Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)),
      ∀ i : Fin n, (g : D → ℝ) (X i) =
        f (X i) - ∑ k : Fin m, ⟪APP f, η k.1⟫_ℝ * (η k.1 : D → ℝ) (X i) :=
    ae_all_iff.2 fun i ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ christoffelMeasure D ρ η m)
        (i := i)).eventually hg_ae_ν
  filter_upwards [ae_restrict_mem (measurableSet_wlsGramMatrix_norm_sub_one_le D ρ η m n),
    ae_restrict_of_ae hg_ae_P] with X hX_E hX_g
  exact norm_sub_wlsEstimator_sq_le_pointwise hη hn f rfl hg_eq hX_E hX_g

/-- On the well-conditioned Gram event `{X | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2}`, the
squared `L_2` residual `X ↦ ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2` is Bochner integrable under
independent Christoffel sampling. -/
theorem integrableOn_norm_app_sub_wlsEstimator_sq {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : F) :
    IntegrableOn (fun X : Fin n → D ↦ ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2)
      {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)}
      (Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)) := by
  have := h.toIsProbDensityOn
  set ν : Measure D := christoffelMeasure D ρ η m
  have : IsProbabilityMeasure ν := isProbabilityMeasure_christoffelMeasure hη hm
  set P : Measure (Fin n → D) := Measure.pi (fun _ : Fin n ↦ ν)
  set E : Set (Fin n → D) := {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)}
  set g : Lp ℝ 2 (weightedL2Measure D ρ) := APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k
  have hg_orth : ∀ k < m, ⟪g, η k⟫_ℝ = 0 := fun k hk ↦ by
    dsimp only [g]
    rw [inner_sub_left, hη.inner_left_sum (fun j ↦ ⟪APP f, η j⟫_ℝ) (Finset.mem_range.2 hk),
      starRingEnd_apply, star_trivial, sub_self]
  obtain ⟨hF_int, _⟩ := integral_orthogonal_design_adj_sq_le hη hm hg_orth (n := n)
  have hf_ae_ν : (f : D → ℝ) =ᵐ[ν] (APP f : D → ℝ) :=
    Filter.Eventually.filter_mono (christoffelMeasure_absolutelyContinuous D ρ η m).ae_le
      (IsAvgCaseL2Setting.app_coe_ae (D := D) (ρ := ρ) (APP := APP) (μ := μ) f).symm
  have hy_aem (i : Fin n) : AEMeasurable (fun X : Fin n → D ↦ f (X i)) P := by
    have hae_i : (fun X : Fin n → D ↦ f (X i)) =ᵐ[P] fun X ↦ (APP f : D → ℝ) (X i) :=
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ ν) (i := i)).eventually hf_ae_ν
    exact (((Lp.stronglyMeasurable (APP f)).measurable).comp
      (measurable_pi_apply i)).aemeasurable.congr hae_i.symm
  have hrec_meas : AEStronglyMeasurable (fun X : Fin n → D ↦ wlsEstimator D ρ η m n X f) P :=
    aestronglyMeasurable_wlsRecon_of_aemeasurable η measurable_id hy_aem
  have hnorm_meas : AEStronglyMeasurable
      (fun X : Fin n → D ↦ ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2) (P.restrict E) :=
    (((continuous_norm.pow 2).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub hrec_meas)).mono_measure Measure.restrict_le_self)
  have hdom_int : IntegrableOn
      (fun X : Fin n → D ↦ ‖g‖ ^ 2 + (4 / (n : ℝ) ^ 2) *
        ∑ k : Fin m,
          (∑ i : Fin n,
            rescaledBasisFun D ρ η m k.1 (X i) *
              (((g : D → ℝ) (X i)) / √(christoffelWeight D ρ η m (X i)))) ^ 2) E P :=
    ((integrable_const (‖g‖ ^ 2)).add (hF_int.const_mul (4 / (n : ℝ) ^ 2))).integrableOn
  refine hdom_int.mono' hnorm_meas ?_
  filter_upwards [ae_norm_app_sub_wlsEstimator_sq_le APP μ hη hm hn f (rfl : g = _)] with X hX
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- Conditional expectation `L_2` error bound on the well-conditioned Gram event: for `1 ≤ m`,
`1 ≤ n`, and every `f : F`,
`∫_{‖H̃_m(X) - I_m‖ ≤ 1/2} ‖APP f - S_X^m(f)‖^2 dμ_{m,d}^⊗n ≤ (1 + 4m/n) ‖APP f - P_m(APP f)‖^2`. -/
theorem setIntegral_norm_app_sub_wlsEstimator_sq_le {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : F) :
    ∫ X in {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)},
        ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2
        ∂(Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)) ≤
      (1 + 4 * (m : ℝ) / (n : ℝ)) *
        ‖APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k‖ ^ 2 := by
  have := h.toIsProbDensityOn
  set ν : Measure D := christoffelMeasure D ρ η m
  have : IsProbabilityMeasure ν := isProbabilityMeasure_christoffelMeasure hη hm
  set P : Measure (Fin n → D) := Measure.pi (fun _ : Fin n ↦ ν)
  set E : Set (Fin n → D) := {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)}
  set g : Lp ℝ 2 (weightedL2Measure D ρ) := APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k
  have hg_orth : ∀ k < m, ⟪g, η k⟫_ℝ = 0 := fun k hk ↦ by
    dsimp only [g]
    rw [inner_sub_left, hη.inner_left_sum (fun j ↦ ⟪APP f, η j⟫_ℝ) (Finset.mem_range.2 hk),
      starRingEnd_apply, star_trivial, sub_self]
  obtain ⟨hF_int, hF_bound⟩ := integral_orthogonal_design_adj_sq_le hη hm hg_orth (n := n)
  set F_sum : (Fin n → D) → ℝ := fun X ↦
    ∑ k : Fin m,
      (∑ i : Fin n,
        rescaledBasisFun D ρ η m k.1 (X i) *
          (((g : D → ℝ) (X i)) / √(christoffelWeight D ρ η m (X i)))) ^ 2
  have hint_lhs := integrableOn_norm_app_sub_wlsEstimator_sq APP μ hη hm hn f
  have hint_rhs : IntegrableOn (fun X : Fin n → D ↦ ‖g‖ ^ 2 + (4 / (n : ℝ) ^ 2) * F_sum X) E P :=
    ((integrable_const (‖g‖ ^ 2)).add (hF_int.const_mul (4 / (n : ℝ) ^ 2))).integrableOn
  have hae_le := ae_norm_app_sub_wlsEstimator_sq_le APP μ hη hm hn f (rfl : g = _)
  have hF_set_le : ∫ X in E, F_sum X ∂P ≤ (n : ℝ) * (m : ℝ) * ‖g‖ ^ 2 :=
    (setIntegral_le_integral hF_int (ae_of_all _ fun X ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hF_bound
  have hP_E_le : P.real E ≤ 1 := by
    calc P.real E ≤ P.real Set.univ := measureReal_mono (Set.subset_univ E)
      _ = 1 := probReal_univ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  calc ∫ X in E, ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2 ∂P
      ≤ ∫ X in E, (‖g‖ ^ 2 + (4 / (n : ℝ) ^ 2) * F_sum X) ∂P :=
        integral_mono_ae hint_lhs hint_rhs hae_le
    _ = P.real E * ‖g‖ ^ 2 + (4 / (n : ℝ) ^ 2) * ∫ X in E, F_sum X ∂P := by
        rw [integral_add (integrable_const _).integrableOn
          (hF_int.const_mul _).integrableOn, setIntegral_const, smul_eq_mul, integral_const_mul]
    _ ≤ 1 * ‖g‖ ^ 2 + (4 / (n : ℝ) ^ 2) * ((n : ℝ) * (m : ℝ) * ‖g‖ ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hP_E_le (sq_nonneg _)) ?_
        exact mul_le_mul_of_nonneg_left hF_set_le (by positivity)
    _ = (1 + 4 * (m : ℝ) / (n : ℝ)) * ‖g‖ ^ 2 := by
        field_simp [hn_ne]

end WeightedLeastSquaresEstimator

/-! ### 4. Joint Product Measurability & Conditional-Expectation Node Selection -/

section JointMeasurabilityAndNodeSelection

variable {d : ℕ}

private lemma aemeasurable_eval_prod_of_absolutelyContinuous {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    {ν : Measure D} (hν : ν ≪ weightedL2Measure D ρ) :
    AEMeasurable (fun p : F × D ↦ p.1 p.2) (μ.prod ν) := by
  have := h.toIsProbDensityOn
  have := h.toIsLinearFunctionSpace
  have := h.toIsGaussian
  classical
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq F
  have hexists (j : ℕ) (f : F) : ∃ k : ℕ, f ∈ Metric.ball (u k) (((j : ℝ) + 1)⁻¹) := by
    have hr : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨k, hk⟩ := hu_dense.exists_dist_lt f hr
    exact ⟨k, Metric.mem_ball.2 hk⟩
  let κ : ℕ → F → ℕ := fun j f ↦ Nat.find (hexists j f)
  have hκ_meas (j : ℕ) : Measurable (κ j) := by
    intro S _
    have hS : (κ j) ⁻¹' S = ⋃ k ∈ S, (κ j) ⁻¹' {k} := by ext f; simp
    rw [hS]
    refine MeasurableSet.biUnion S.to_countable fun k _ ↦ ?_
    have hpre : (κ j) ⁻¹' {k} =
        Metric.ball (u k) (((j : ℝ) + 1)⁻¹) ∩
          ⋂ l ∈ Finset.range k, (Metric.ball (u l) (((j : ℝ) + 1)⁻¹))ᶜ := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, κ, Nat.find_eq_iff, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
    rw [hpre]
    exact Metric.isOpen_ball.measurableSet.inter
      (Finset.measurableSet_biInter (Finset.range k) fun l _ ↦
        Metric.isOpen_ball.measurableSet.compl)
  have hκ_tendsto (f : F) (x : D) :
      Tendsto (fun j : ℕ ↦ u (κ j f) x) atTop (𝓝 (f x)) := by
    have h_f : Tendsto (fun j : ℕ ↦ u (κ j f)) atTop (𝓝 f) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun j hj ↦ ?_⟩
      have hspec : f ∈ Metric.ball (u (κ j f)) (((j : ℝ) + 1)⁻¹) := Nat.find_spec (hexists j f)
      rw [Metric.mem_ball, dist_comm] at hspec
      refine hspec.trans_le ?_
      have hjN : (N : ℝ) < (j : ℝ) + 1 := by
        have : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith
      exact inv_le_of_inv_le₀ hε (hN.le.trans hjN.le)
    exact (continuous_eval_const x).tendsto f |>.comp h_f
  let g_seq : ℕ → D → ℝ := fun k x ↦ (APP (u k) : D → ℝ) x
  have hg_meas_uncurry : Measurable (Function.uncurry g_seq) := by
    intro s hs
    have hpre : Function.uncurry g_seq ⁻¹' s = ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ (g_seq k ⁻¹' s) := by
      ext ⟨k, x⟩
      simp [Function.uncurry]
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (measurableSet_singleton k).prod ((Lp.stronglyMeasurable (APP (u k))).measurable hs)
  let Ψ : ℕ → F × D → ℝ := fun j p ↦ g_seq (κ j p.1) p.2
  have hΨ_meas (j : ℕ) : Measurable (Ψ j) :=
    hg_meas_uncurry.comp (((hκ_meas j).comp measurable_fst).prodMk measurable_snd)
  have hae_D : ∀ᵐ x ∂ν, ∀ k : ℕ, g_seq k x = u k x := by
    rw [ae_all_iff]
    intro k
    exact Filter.Eventually.filter_mono hν.ae_le
      (IsAvgCaseL2Setting.app_coe_ae (D := D) (ρ := ρ) (μ := μ) (u k))
  have hae_prod : ∀ᵐ p ∂(μ.prod ν), ∀ k : ℕ, g_seq k p.2 = u k p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_D
  have hae_tendsto : ∀ᵐ p ∂(μ.prod ν), Tendsto (fun j : ℕ ↦ Ψ j p) atTop (𝓝 (p.1 p.2)) := by
    filter_upwards [hae_prod] with p hp
    have heq : (fun j : ℕ ↦ Ψ j p) = fun j : ℕ ↦ u (κ j p.1) p.2 :=
      funext fun j ↦ hp (κ j p.1)
    rw [heq]
    exact hκ_tendsto p.1 p.2
  exact (aestronglyMeasurable_of_tendsto_ae atTop
    (fun j ↦ (hΨ_meas j).stronglyMeasurable.aestronglyMeasurable) hae_tendsto).aemeasurable

/-- Joint `AEStronglyMeasurable` of `(f, X) ↦ APP f - wlsEstimator D ρ η m n X f` with respect to
the product measure `μ.prod (Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m))` for `1 ≤ m`,
derived purely from `[IsAvgCaseL2Setting D ρ APP μ]` without extra measurability assumptions. -/
theorem aestronglyMeasurable_app_sub_wlsEstimator_prod {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    AEStronglyMeasurable
      (fun p : F × (Fin n → D) ↦ APP p.1 - wlsEstimator D ρ η m n p.2 p.1)
      (μ.prod (Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m))) := by
  have := h.toIsProbDensityOn
  have := h.toIsGaussian
  set ν : Measure D := christoffelMeasure D ρ η m
  have : IsProbabilityMeasure ν := isProbabilityMeasure_christoffelMeasure hη hm
  set P : Measure (Fin n → D) := Measure.pi (fun _ : Fin n ↦ ν)
  have happ_meas : AEStronglyMeasurable (fun p : F × (Fin n → D) ↦ APP p.1) (μ.prod P) := by
    let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
    have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
    exact ((APP.continuous.measurable.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
  have heval_single : AEMeasurable (fun q : F × D ↦ q.1 q.2) (μ.prod ν) :=
    aemeasurable_eval_prod_of_absolutelyContinuous APP μ
      (christoffelMeasure_absolutelyContinuous D ρ η m)
  have hy_meas (i : Fin n) : AEMeasurable (fun p : F × (Fin n → D) ↦ p.1 (p.2 i)) (μ.prod P) := by
    have hmp : MeasurePreserving (Prod.map (id : F → F) (Function.eval i)) (μ.prod P) (μ.prod ν) :=
      (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
    exact heval_single.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hwls_meas : AEStronglyMeasurable
      (fun p : F × (Fin n → D) ↦ wlsEstimator D ρ η m n p.2 p.1) (μ.prod P) :=
    aestronglyMeasurable_wlsRecon_of_aemeasurable η measurable_snd hy_meas
  exact happ_meas.sub hwls_meas

/-- Non-constructive sample node existence via Tonelli's theorem and conditional expectation:
for `δ ∈ (0, 1)`, `1 ≤ n`, and `m = ⌊n / (48 (√2 ln(2 n) - ln δ))⌋₊ ≥ 1`, there exist sample nodes
`X : Fin n → D` satisfying `‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2` and achieving average-case
squared `L_2` error at most `(1 + 4m/n) (1 / (1 - δ)) ∫_F ‖APP f - P_m(APP f)‖^2 dμ`. -/
theorem exists_wls_nodes_integral_le {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
    [h : IsAvgCaseL2Setting D ρ APP μ]
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm_eq : m = ⌊(n : ℝ) / (48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ))⌋₊)
    (hm : 1 ≤ m) :
    ∃ X : Fin n → D,
      ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ) ∧
        ∫ f, ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2 ∂μ ≤
          (1 + 4 * (m : ℝ) / (n : ℝ)) * (1 / (1 - δ)) *
            ∫ f, ‖APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k‖ ^ 2 ∂μ := by
  have := h.toIsProbDensityOn
  have := h.toIsGaussian
  set ν : Measure D := christoffelMeasure D ρ η m
  have : IsProbabilityMeasure ν := isProbabilityMeasure_christoffelMeasure hη hm
  set P : Measure (Fin n → D) := Measure.pi (fun _ : Fin n ↦ ν)
  set E : Set (Fin n → D) := {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)}
  have hE_meas : MeasurableSet E := measurableSet_wlsGramMatrix_norm_sub_one_le D ρ η m n
  set Q : Measure (Fin n → D) := P.restrict E
  have hPE_ge : 1 - δ ≤ P.real E := wlsGramMatrix_norm_sub_one_le_prob_ge hη hn hδ hm_eq hm
  have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ.2
  have hPE_pos : 0 < P.real E := h1δ_pos.trans_le hPE_ge
  have hQ_univ_eq : Q Set.univ = ENNReal.ofReal (P.real E) := by
    rw [Measure.restrict_apply_univ, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P E)]
  have hQ_pos : 0 < Q Set.univ := by
    rw [hQ_univ_eq]
    exact ENNReal.ofReal_pos.2 hPE_pos
  set projCLM : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ) :=
    APP - ∑ k ∈ Finset.range m, ((innerSL ℝ (η k)).comp APP).smulRight (η k)
  have hproj_apply (f : F) :
      projCLM f = APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k := by
    simp only [projCLM, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, real_inner_comm]
  have hproj_int : Integrable (fun f : F ↦ ‖APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k‖ ^ 2)
      μ := by
    simp_rw [← hproj_apply]
    exact (projCLM.comp_memLp' (IsAvgCaseL2Setting.memLp_id_two D ρ APP μ)).integrable_norm_pow
      (by norm_num)
  set Ψ : F × (Fin n → D) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖APP p.1 - wlsEstimator D ρ η m n p.2 p.1‖ ^ 2)
  have hΨ_meas_P : AEMeasurable Ψ (μ.prod P) :=
    ((continuous_norm.pow 2).comp_aestronglyMeasurable
      (aestronglyMeasurable_app_sub_wlsEstimator_prod APP μ hη hm n)).aemeasurable.ennreal_ofReal
  have hprod_restrict : μ.prod Q = (μ.prod P).restrict (Set.univ ×ˢ E) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hΨ_meas_Q : AEMeasurable Ψ (μ.prod Q) := by
    rw [hprod_restrict]
    exact hΨ_meas_P.mono_measure Measure.restrict_le_self
  have htonelli : ∫⁻ X, (∫⁻ f, Ψ (f, X) ∂μ) ∂Q = ∫⁻ f, (∫⁻ X, Ψ (f, X) ∂Q) ∂μ :=
    (lintegral_prod_symm Ψ hΨ_meas_Q).symm.trans (lintegral_prod Ψ hΨ_meas_Q)
  set C_factor : ℝ := 1 + 4 * (m : ℝ) / (n : ℝ)
  have hC_nonneg : 0 ≤ C_factor := by positivity
  have hinner_le (f : F) :
      ∫⁻ X, Ψ (f, X) ∂Q ≤
        ENNReal.ofReal (C_factor * ‖APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k‖ ^ 2) := by
    have hint_f := integrableOn_norm_app_sub_wlsEstimator_sq APP μ hη hm hn f
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (setIntegral_norm_app_sub_wlsEstimator_sq_le APP μ hη hm hn f)
  set J : ℝ := ∫ f, ‖APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k‖ ^ 2 ∂μ
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have hrhs_le : ∫⁻ f, (∫⁻ X, Ψ (f, X) ∂Q) ∂μ ≤ ENNReal.ofReal (C_factor * J) := by
    calc ∫⁻ f, (∫⁻ X, Ψ (f, X) ∂Q) ∂μ
        ≤ ∫⁻ f, ENNReal.ofReal
            (C_factor * ‖APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k‖ ^ 2) ∂μ :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal (∫ f, C_factor *
            ‖APP f - ∑ k ∈ Finset.range m, ⟪APP f, η k⟫_ℝ • η k‖ ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hproj_int.const_mul C_factor)
            (ae_of_all _ fun _ ↦ mul_nonneg hC_nonneg (sq_nonneg _))).symm
      _ = ENNReal.ofReal (C_factor * J) := by rw [integral_const_mul]
  set B_val : ℝ := C_factor * (1 / (1 - δ)) * J
  have hB_nonneg : 0 ≤ B_val := by positivity
  have hCJ_le : C_factor * J ≤ P.real E * B_val := by
    have heq : C_factor * J = (1 - δ) * B_val := by
      dsimp only [B_val]
      field_simp [h1δ_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hPE_ge hB_nonneg
  have hconst_int :
      ENNReal.ofReal (P.real E * B_val) = ∫⁻ _ : Fin n → D, ENNReal.ofReal B_val ∂Q := by
    rw [ENNReal.ofReal_mul (measureReal_nonneg), lintegral_const, mul_comm, hQ_univ_eq]
  set I_fn : (Fin n → D) → ℝ := fun X ↦ ∫ f, ‖APP f - wlsEstimator D ρ η m n X f‖ ^ 2 ∂μ
  have hI_ofReal (X : Fin n → D) : ∫⁻ f, Ψ (f, X) ∂μ = ENNReal.ofReal (I_fn X) :=
    (ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_app_sub_wlsEstimator_sq D ρ APP μ η m n X)
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hlintegral_le :
      ∫⁻ X, (∫⁻ f, Ψ (f, X) ∂μ) ∂Q ≤ ∫⁻ _ : Fin n → D, ENNReal.ofReal B_val ∂Q :=
    (htonelli.trans_le hrhs_le).trans ((ENNReal.ofReal_le_ofReal hCJ_le).trans_eq hconst_int)
  by_contra hnot
  push Not at hnot
  have hae_lt : ∀ᵐ X ∂Q, ENNReal.ofReal B_val < ∫⁻ f, Ψ (f, X) ∂μ := by
    filter_upwards [ae_restrict_mem hE_meas] with X hX_E
    rw [hI_ofReal X]
    have hlt : B_val < I_fn X := hnot X hX_E
    exact (ENNReal.ofReal_lt_ofReal_iff (hB_nonneg.trans_lt hlt)).2 hlt
  have hae_le : (fun _ : Fin n → D ↦ ENNReal.ofReal B_val) ≤ᵐ[Q] fun X ↦ ∫⁻ f, Ψ (f, X) ∂μ :=
    hae_lt.mono fun _ hlt ↦ hlt.le
  have hconst_ne_top : (∫⁻ _ : Fin n → D, ENNReal.ofReal B_val ∂Q) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q Set.univ)
  have hg_meas : AEMeasurable (fun X : Fin n → D ↦ ∫⁻ f, Ψ (f, X) ∂μ) Q := by
    have hswap : AEMeasurable (Ψ ∘ Prod.swap) (Q.prod μ) :=
      hΨ_meas_Q.comp_quasiMeasurePreserving (Measure.measurePreserving_swap).quasiMeasurePreserving
    exact hswap.lintegral_prod_right'
  have hae_eq := ae_eq_of_ae_le_of_lintegral_le hae_le hconst_ne_top hg_meas hlintegral_le
  have hae_false : ∀ᵐ _ ∂Q, False := by
    filter_upwards [hae_lt, hae_eq] with X hlt heq
    exact hlt.ne heq
  have hQ_zero : Q Set.univ = 0 := by
    rw [ae_iff] at hae_false
    simpa using hae_false
  exact hQ_pos.ne' hQ_zero

end JointMeasurabilityAndNodeSelection

end Papers.arxiv_2101_05200

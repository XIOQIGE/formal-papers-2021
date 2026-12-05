/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darinka Dentcheva, Yang Lin, "Bias
   Reduction in Sample-Based Optimization", arXiv:2103.07553 (v1),
   https://arxiv.org/abs/2103.07553, DOI: https://doi.org/10.1137/20m1326428. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2103_07553.Moduli
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2103_07553.Consistency
import Papers.arxiv_2103_07553.ConvexBias

/-!
# Kernel-Smoothed LASSO Regression, Consistency, Bias Bounds, and Gaussian Ridge Equivalence

Complete formalization of Section 4.1 (LASSO problem) of Dentcheva and Lin, *"Bias Reduction in
Sample-Based Optimization"* (`arXiv:2103.07553v1`), together with the normalized and unnormalized
multivariate-Gaussian ridge-regularization equivalences:

1. **Canonical LASSO Feasible Ball, Augmented Embeddings, and Squared-Error Integrand**:
   `lassoBall m t` in `EuclideanSpace ℝ (Fin m)` (closedness, convexity, compactness for all $t$,
   $\ell_2 \le \ell_1$ bound, and `[Nontrivial]` witnesses), augmented embeddings `lassoAugParam`
   $(-1, \beta)$, `lassoAugObs` $(y, x)$, intercept-inclusive `lassoInterceptAugParam`
   $(-1, \beta_0, \beta)$, `lassoInterceptAugObs` $(y, 1, x)$, and squared-error `lassoLoss`.
2. **Modulus of Continuity, Strong Consistency, Exact Quadratic Expansion, and Bias Bounds**:
   algebraic/norm shift bounds, `HasUniformKernelModulus` under finite second moments without
   bounded-support assumptions, a.s. consistency as $h_N \to 0$, exact symmetric-kernel quadratic
   expansion, and unconditional $O(h^2)$ sandwich, bias-reduction threshold, and MAD/SD/RMSE bounds.
3. **Multivariate Gaussian Kernel Smoothing as Weighted Ridge Regularization**: `(k1)` and `(k2)`
   for `TauCeti.Probability.multivariateGaussianPDFReal 0 A` ($A \succ 0$), quadratic moment
   $\int \langle v, z \rangle^2 K_A(z)\,dz = \langle v, A v \rangle$, single-observation convolution
   identity, and both $1/N$-normalized ($\kappa = h^2$) and unnormalized
   `\eqref{regression-smoothed}` ($\kappa = N h^2$) regularized LASSO equivalences and
   `kernelOptSet` equality.
4. **Active `[Nontrivial]` Gaussian-LASSO Bias-Reduction Witness**: stochastic regression witness
   exhibiting strict downward SAA bias and strict Gaussian-kernel / ridge bias reduction on
   $(0, 1)$.

## Main declarations

* `lassoBall`, `isCompact_lassoBall`,
  `norm_le_of_mem_lassoBall`, `lassoAugParam`,
  `lassoAugObs`, `lassoInterceptAugParam`,
  `lassoInterceptAugObs`, `lassoLoss`.
* `abs_lassoLoss_add_sub_le`,
  `abs_lassoLoss_add_sub_le_of_norm_le`,
  `lassoKernelModulus`,
  `hasUniformKernelModulus_lassoLoss`,
  `ae_tendsto_lasso_kernelOptVal_and_excessDist`.
* `integral_lassoLoss_shift_mul_eq`,
  `kernelSampleObjective_lassoLoss_eq_saaObjective_add`,
  `lasso_saaOptVal_le_and_kernelOptVal_le_add`,
  `exists_bandwidth_lasso_abs_kernelOptVal_bias_le`,
  `lasso_convex_kernel_dispersion_and_rmse_bounds`.
* `isSymmetricDensityKernel_multivariateGaussianPDFReal`,
  `hasPosFiniteSecondMoment_multivariateGaussianPDFReal`,
  `integral_inner_sq_multivariateGaussianPDFReal`,
  `integral_inner_sq_conv_multivariateGaussianPDFReal`,
  `kernelSampleObjective_lassoLoss_multivariateGaussianPDFReal`,
  `sum_integral_lassoLoss_multivariateGaussianPDFReal`,
  `kernelOptSet_lassoLoss_multivariateGaussianPDFReal`.
* `exists_mem_and_notMem_lassoBall_fin_one`,
  `exists_nontrivial_lasso_gaussian_bias_reduction_witness`.

## Source correspondence

* `main.tex`: lines 755–774 (`\eqref{regression-smoothed}`),
  lines 775–793 (modulus, consistency, convexity), lines 794–807 (`\eqref{regression-reg}`), and
  lines 808–821 (Gaussian kernel ridge equivalence).

## Formalization Notes

* Lines 814–821: the unnormalized smoothed sum `\eqref{regression-smoothed}` over $i = 1, \dots, N$
  adds $h_N^2 \langle \tilde{\beta}, A \tilde{\beta} \rangle$ per observation, giving total penalty
  $\kappa = N h_N^2$ rather than $\kappa = h_N^2$
  (`counterexample_corollary10_unnormalized_lasso_penalty` in `Errata.lean`), while
  the $1/N$-normalized `kernelSampleObjective` carries $\kappa = h_N^2$. Both exact identities and
  the `kernelOptSet` equivalence are proved in Section 3.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2103_07553

/-! ### 1. Canonical LASSO Feasible Ball, Augmented Embeddings, and Squared-Error Integrand -/
section LassoBall
/-- Closed $\ell_1$-norm feasible ball
$\{\beta \in \mathbb{R}^m \mid \sum_{j=1}^m |\beta_j| \le t\}$ in `EuclideanSpace ℝ (Fin m)`. -/
def lassoBall (m : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {β | ∑ j : Fin m, |β.ofLp j| ≤ t}
theorem lassoBall_def (m : ℕ) (t : ℝ) :
    lassoBall m t = {β | ∑ j : Fin m, |β.ofLp j| ≤ t} := rfl
@[simp, grind =]
theorem mem_lassoBall_iff {m : ℕ} {t : ℝ} {β : EuclideanSpace ℝ (Fin m)} :
    β ∈ lassoBall m t ↔ ∑ j : Fin m, |β.ofLp j| ≤ t := Iff.rfl
/-- The LASSO feasible ball `lassoBall m t` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_lassoBall (m : ℕ) (t : ℝ) : IsClosed (lassoBall m t) :=
  isClosed_le (by fun_prop) continuous_const
/-- The LASSO feasible ball `lassoBall m t` is convex in `EuclideanSpace ℝ (Fin m)`. -/
theorem convex_lassoBall (m : ℕ) (t : ℝ) : Convex ℝ (lassoBall m t) :=
  fun x hx y hy a b ha hb h ↦ by
  rw [mem_lassoBall_iff] at hx hy ⊢
  calc ∑ j : Fin m, |(a • x + b • y).ofLp j|
      ≤ ∑ j : Fin m, (a * |x.ofLp j| + b * |y.ofLp j|) := Finset.sum_le_sum fun j _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ = a * (∑ j : Fin m, |x.ofLp j|) + b * (∑ j : Fin m, |y.ofLp j|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * t + b * t :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = t := by linear_combination t * h
/-- For $t \ge 0$, the origin belongs to `lassoBall m t`. -/
theorem zero_mem_lassoBall_of_nonneg {m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ lassoBall m t := by simpa [mem_lassoBall_iff] using ht
/-- For $t < 0$, `lassoBall m t` is empty. -/
theorem lassoBall_eq_empty_of_neg {m : ℕ} {t : ℝ} (ht : t < 0) : lassoBall m t = ∅ := by
  ext β; simp only [mem_lassoBall_iff, mem_empty_iff_false, iff_false, not_le]
  exact ht.trans_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- `lassoBall m t` is nonempty if and only if $t \ge 0$. -/
theorem lassoBall_nonempty_iff {m : ℕ} {t : ℝ} : (lassoBall m t).Nonempty ↔ 0 ≤ t :=
  ⟨fun ⟨_, hβ⟩ ↦ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hβ,
    fun ht ↦ ⟨0, zero_mem_lassoBall_of_nonneg ht⟩⟩
private lemma norm_le_sum_abs_ofLp {m : ℕ} (β : EuclideanSpace ℝ (Fin m)) :
    ‖β‖ ≤ ∑ j : Fin m, |β.ofLp j| := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt ?_).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (β.ofLp k)) hj) (abs_nonneg _)
/-- Every vector $\beta \in \mathrm{lassoBall}(m, t)$ satisfies $\|\beta\|_2 \le t$. -/
theorem norm_le_of_mem_lassoBall {m : ℕ} {t : ℝ} {β : EuclideanSpace ℝ (Fin m)}
    (hβ : β ∈ lassoBall m t) : ‖β‖ ≤ t := (norm_le_sum_abs_ofLp β).trans hβ
/-- The LASSO feasible ball `lassoBall m t` is compact in `EuclideanSpace ℝ (Fin m)` for all
$m \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem isCompact_lassoBall (m : ℕ) (t : ℝ) : IsCompact (lassoBall m t) :=
  (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) t).of_isClosed_subset
    (isClosed_lassoBall m t) fun _ hβ ↦ by simpa using norm_le_of_mem_lassoBall hβ
/-- Positive and negative `[Nontrivial]` membership witnesses for `lassoBall 1 1` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_mem_and_notMem_lassoBall_fin_one :
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      EuclideanSpace.single 0 (1 : ℝ) ∈ lassoBall 1 1 ∧
      EuclideanSpace.single 0 (2 : ℝ) ∉ lassoBall 1 1 := by
  refine ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h; norm_num at h0⟩,
    ?_, ?_⟩ <;> simp [mem_lassoBall_iff]
end LassoBall

section LassoEmbeddingsAndLoss
variable {m : ℕ}
/-- Augmented parameter embedding $\tilde{\beta} = (-1, \beta) \in \mathbb{R}^{m+1}$ for
zero-intercept LASSO regression. -/
def lassoAugParam (β : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.cases (-1 : ℝ) fun j ↦ β.ofLp j)
theorem lassoAugParam_def (β : EuclideanSpace ℝ (Fin m)) :
    lassoAugParam β =
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.cases (-1 : ℝ) fun j ↦ β.ofLp j) := rfl
@[simp, grind =]
theorem lassoAugParam_zero (β : EuclideanSpace ℝ (Fin m)) : (lassoAugParam β).ofLp 0 = -1 := rfl
@[simp, grind =]
theorem lassoAugParam_succ (β : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (lassoAugParam β).ofLp j.succ = β.ofLp j := rfl
/-- Continuity of the augmented parameter embedding `lassoAugParam`. -/
theorem continuous_lassoAugParam :
    Continuous (lassoAugParam : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi <|
    Fin.cases continuous_const fun j ↦ PiLp.continuous_apply 2 _ j
/-- Exact squared Euclidean norm $\|\tilde{\beta}\|_2^2 = 1 + \|\beta\|_2^2$ of
`lassoAugParam β`. -/
theorem norm_sq_lassoAugParam (β : EuclideanSpace ℝ (Fin m)) :
    ‖lassoAugParam β‖ ^ 2 = 1 + ‖β‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_succ]; simp
/-- For $\beta \in \mathrm{lassoBall}(m, t)$, $\|\tilde{\beta}\|_2 \le \sqrt{1 + t^2}$. -/
theorem norm_lassoAugParam_le_sqrt {t : ℝ} {β : EuclideanSpace ℝ (Fin m)}
    (hβ : β ∈ lassoBall m t) : ‖lassoAugParam β‖ ≤ √(1 + t ^ 2) := by
  have hsq : ‖lassoAugParam β‖ ^ 2 ≤ 1 + t ^ 2 := by
    rw [norm_sq_lassoAugParam]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg β) (norm_le_of_mem_lassoBall hβ) 2) 1
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
/-- Augmented observation vector $\tilde{x} = (y, x) \in \mathbb{R}^{m+1}$ pairing scalar outcome
$y \in \mathbb{R}$ with covariate vector $x \in \mathbb{R}^m$. -/
def lassoAugObs (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.cases y fun j ↦ x.ofLp j)
theorem lassoAugObs_def (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lassoAugObs y x =
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.cases y fun j ↦ x.ofLp j) := rfl
@[simp, grind =]
theorem lassoAugObs_zero (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (lassoAugObs y x).ofLp 0 = y := rfl
@[simp, grind =]
theorem lassoAugObs_succ (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (lassoAugObs y x).ofLp j.succ = x.ofLp j := rfl
/-- Exact squared Euclidean norm $\|(y, x)\|_2^2 = y^2 + \|x\|_2^2$ of `lassoAugObs y x`. -/
theorem norm_sq_lassoAugObs (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖lassoAugObs y x‖ ^ 2 = y ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_succ]; simp [Real.norm_eq_abs, sq_abs]
/-- Residual inner-product identity $\langle (-1, \beta), (y, x) \rangle = \langle \beta, x \rangle
- y$. -/
theorem inner_lassoAugParam_lassoAugObs (β : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ⟪lassoAugParam β, lassoAugObs y x⟫ = ⟪β, x⟫ - y := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [lassoAugParam_zero, lassoAugObs_zero, lassoAugParam_succ, lassoAugObs_succ,
    RCLike.inner_apply, conj_trivial]; ring
/-- Intercept-inclusive augmented parameter vector $(-1, \beta_0, \beta) \in \mathbb{R}^{m+2}$ for
LASSO regression with explicit intercept $\beta_0 \in \mathbb{R}$. -/
def lassoInterceptAugParam (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  (WithLp.equiv 2 (Fin (m + 2) → ℝ)).symm (Fin.cases (-1 : ℝ) (Fin.cases β₀ fun j ↦ β.ofLp j))
theorem lassoInterceptAugParam_def (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin m)) :
    lassoInterceptAugParam β₀ β =
      (WithLp.equiv 2 (Fin (m + 2) → ℝ)).symm
        (Fin.cases (-1 : ℝ) (Fin.cases β₀ fun j ↦ β.ofLp j)) := rfl
@[simp, grind =]
theorem lassoInterceptAugParam_zero (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin m)) :
    (lassoInterceptAugParam β₀ β).ofLp 0 = -1 := rfl
@[simp, grind =]
theorem lassoInterceptAugParam_one (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin m)) :
    (lassoInterceptAugParam β₀ β).ofLp 1 = β₀ := by
  rw [← Fin.succ_zero_eq_one]; rfl
@[simp, grind =]
theorem lassoInterceptAugParam_succ_succ (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (lassoInterceptAugParam β₀ β).ofLp j.succ.succ = β.ofLp j := rfl
/-- Intercept-inclusive augmented observation vector $(y, 1, x) \in \mathbb{R}^{m+2}$ pairing
outcome $y \in \mathbb{R}$, constant intercept feature $1$, and covariates $x \in \mathbb{R}^m$. -/
def lassoInterceptAugObs (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 2)) :=
  (WithLp.equiv 2 (Fin (m + 2) → ℝ)).symm (Fin.cases y (Fin.cases (1 : ℝ) fun j ↦ x.ofLp j))
theorem lassoInterceptAugObs_def (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lassoInterceptAugObs y x =
      (WithLp.equiv 2 (Fin (m + 2) → ℝ)).symm
        (Fin.cases y (Fin.cases (1 : ℝ) fun j ↦ x.ofLp j)) := rfl
@[simp, grind =]
theorem lassoInterceptAugObs_zero (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (lassoInterceptAugObs y x).ofLp 0 = y := rfl
@[simp, grind =]
theorem lassoInterceptAugObs_one (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (lassoInterceptAugObs y x).ofLp 1 = 1 := by
  rw [← Fin.succ_zero_eq_one]; rfl
@[simp, grind =]
theorem lassoInterceptAugObs_succ_succ (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (lassoInterceptAugObs y x).ofLp j.succ.succ = x.ofLp j := rfl
/-- Intercept-inclusive residual identity
$\langle (-1, \beta_0, \beta), (y, 1, x) \rangle = \beta_0 + \langle \beta, x \rangle - y$. -/
theorem inner_lassoInterceptAugParam_lassoInterceptAugObs (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin m))
    (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪lassoInterceptAugParam β₀ β, lassoInterceptAugObs y x⟫ = β₀ + ⟪β, x⟫ - y := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, lassoInterceptAugParam_zero, lassoInterceptAugObs_zero,
    lassoInterceptAugParam_one, lassoInterceptAugObs_one,
    lassoInterceptAugParam_succ_succ, lassoInterceptAugObs_succ_succ,
    RCLike.inner_apply, conj_trivial]; ring
/-- Squared residual identity
$\langle (-1, \beta_0, \beta), (y, 1, x) \rangle^2 = (y - \beta_0 - \langle \beta, x \rangle)^2$
for the intercept-inclusive LASSO embedding. -/
theorem sq_inner_lassoInterceptAugParam_lassoInterceptAugObs (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin m)) (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪lassoInterceptAugParam β₀ β, lassoInterceptAugObs y x⟫ ^ 2 = (y - β₀ - ⟪β, x⟫) ^ 2 := by
  rw [inner_lassoInterceptAugParam_lassoInterceptAugObs]; ring
/-- Squared-error LASSO integrand $F(\beta, \tilde{x}) = \langle (-1, \beta), \tilde{x} \rangle^2$
on $\mathbb{R}^m \times \mathbb{R}^{m+1}$. -/
def lassoLoss (β : EuclideanSpace ℝ (Fin m)) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ⟪lassoAugParam β, x_tilde⟫ ^ 2
theorem lassoLoss_def (β : EuclideanSpace ℝ (Fin m)) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) :
    lassoLoss β x_tilde = ⟪lassoAugParam β, x_tilde⟫ ^ 2 := rfl
@[simp, grind =]
theorem lassoLoss_apply (β : EuclideanSpace ℝ (Fin m)) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) :
    lassoLoss β x_tilde = ⟪lassoAugParam β, x_tilde⟫ ^ 2 := rfl
/-- Nonnegativity of `lassoLoss`. -/
theorem lassoLoss_nonneg (β : EuclideanSpace ℝ (Fin m)) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) :
    0 ≤ lassoLoss β x_tilde := sq_nonneg _
/-- Evaluated on $\tilde{x} = (y, x)$, `lassoLoss` equals $(y - \langle \beta, x \rangle)^2$. -/
theorem lassoLoss_lassoAugObs (β : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : lassoLoss β (lassoAugObs y x) = (y - ⟪β, x⟫) ^ 2 := by
  rw [lassoLoss_apply, inner_lassoAugParam_lassoAugObs]; ring
/-- Quadratic envelope bound $|F(\beta, \tilde{x})| \le (1 + t^2)\|\tilde{x}\|_2^2$ on
`lassoBall m t`. -/
theorem lassoLoss_le_mul_norm_sq {t : ℝ} {β : EuclideanSpace ℝ (Fin m)}
    (hβ : β ∈ lassoBall m t) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) :
    |lassoLoss β x_tilde| ≤ (1 + t ^ 2) * ‖x_tilde‖ ^ 2 := by
  rw [lassoLoss_apply, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hparam : ‖lassoAugParam β‖ ^ 2 ≤ 1 + t ^ 2 := by
    rw [norm_sq_lassoAugParam]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg β) (norm_le_of_mem_lassoBall hβ) 2) 1
  exact ((pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
    (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_right hparam (sq_nonneg _))
/-- Spatial convexity of `lassoLoss β` on `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem convexOn_lassoLoss (β : EuclideanSpace ℝ (Fin m)) : ConvexOn ℝ univ (lassoLoss β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [lassoLoss_apply, inner_add_right, inner_smul_right, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  have hdiff : a * ⟪lassoAugParam β, x⟫ ^ 2 + (1 - a) * ⟪lassoAugParam β, y⟫ ^ 2 -
      (a * ⟪lassoAugParam β, x⟫ + (1 - a) * ⟪lassoAugParam β, y⟫) ^ 2 =
      a * (1 - a) * (⟪lassoAugParam β, x⟫ - ⟪lassoAugParam β, y⟫) ^ 2 := by ring
  nlinarith [mul_nonneg ha (hb_eq ▸ hb), sq_nonneg (⟪lassoAugParam β, x⟫ - ⟪lassoAugParam β, y⟫)]
/-- Continuity of `β ↦ lassoLoss β x_tilde` at any fixed observation `x_tilde`. -/
theorem continuous_lassoLoss_left (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) :
    Continuous fun β : EuclideanSpace ℝ (Fin m) ↦ lassoLoss β x_tilde := by
  simp_rw [lassoLoss_apply]; exact (continuous_lassoAugParam.inner continuous_const).pow 2
/-- Continuity of `x_tilde ↦ lassoLoss β x_tilde` at any fixed parameter `β`. -/
theorem continuous_lassoLoss_right (β : EuclideanSpace ℝ (Fin m)) : Continuous (lassoLoss β) :=
  funext (lassoLoss_apply β) ▸ (continuous_const.inner continuous_id).pow 2
end LassoEmbeddingsAndLoss

/-! ### 2. Modulus of Continuity, Consistency, Exact Quadratic Expansion, and Bias Bounds -/
section LassoModulusAndConsistency
variable {m : ℕ}
/-- Exact difference-of-squares factorization
$F(\beta, \tilde{x} + z) - F(\beta, \tilde{x}) =
\langle \tilde{\beta}, z \rangle \langle \tilde{\beta}, 2\tilde{x} + z \rangle$. -/
theorem lassoLoss_add_sub_eq (β : EuclideanSpace ℝ (Fin m))
    (x_tilde z : EuclideanSpace ℝ (Fin (m + 1))) :
    lassoLoss β (x_tilde + z) - lassoLoss β x_tilde =
      ⟪lassoAugParam β, z⟫ * ⟪lassoAugParam β, (2 : ℝ) • x_tilde + z⟫ := by
  simp only [lassoLoss_apply, inner_add_right, inner_smul_right]; ring
/-- Unbounded-observation modulus bound for `lassoLoss`: whenever $\|\tilde{\beta}\|_2 \le c_1$,
$|F(\beta, \tilde{x} + z) - F(\beta, \tilde{x})| \le 2 c_1^2 \|\tilde{x}\|_2 \|z\|_2 +
c_1^2 \|z\|_2^2$. -/
theorem abs_lassoLoss_add_sub_le {β : EuclideanSpace ℝ (Fin m)} {c₁ : ℝ}
    (hβ : ‖lassoAugParam β‖ ≤ c₁) (x_tilde z : EuclideanSpace ℝ (Fin (m + 1))) :
    |lassoLoss β (x_tilde + z) - lassoLoss β x_tilde| ≤
      2 * c₁ ^ 2 * ‖x_tilde‖ * ‖z‖ + c₁ ^ 2 * ‖z‖ ^ 2 := by
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans hβ
  have h1 : |⟪lassoAugParam β, z⟫| ≤ c₁ * ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg z))
  have h2 : |⟪lassoAugParam β, (2 : ℝ) • x_tilde + z⟫| ≤ 2 * c₁ * ‖x_tilde‖ + c₁ * ‖z‖ := by
    rw [inner_add_right, inner_smul_right]; refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _)))
      zero_le_two
  rw [lassoLoss_add_sub_eq, abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hc₁ (norm_nonneg z))).trans_eq (by ring)
/-- Bounded-observation specialization of `abs_lassoLoss_add_sub_le`: when $\|\tilde{\beta}\|_2 \le
c_1$ and $\|\tilde{x}\|_2 \le c_2$,
$|F(\beta, \tilde{x} + z) - F(\beta, \tilde{x})| \le c_1^2 \|z\|_2 (2 c_2 + \|z\|_2)$. -/
theorem abs_lassoLoss_add_sub_le_of_norm_le {β : EuclideanSpace ℝ (Fin m)} {c₁ c₂ : ℝ}
    (hβ : ‖lassoAugParam β‖ ≤ c₁) {x_tilde : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : ‖x_tilde‖ ≤ c₂) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    |lassoLoss β (x_tilde + z) - lassoLoss β x_tilde| ≤ c₁ ^ 2 * ‖z‖ * (2 * c₂ + ‖z‖) := by
  refine (abs_lassoLoss_add_sub_le hβ x_tilde z).trans ?_
  have hterm : 2 * c₁ ^ 2 * ‖x_tilde‖ * ‖z‖ ≤ 2 * c₁ ^ 2 * c₂ * ‖z‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (norm_nonneg z)
  linarith [show 2 * c₁ ^ 2 * c₂ * ‖z‖ + c₁ ^ 2 * ‖z‖ ^ 2 = c₁ ^ 2 * ‖z‖ * (2 * c₂ + ‖z‖) by ring]
/-- Spatial-observation-dependent modulus of continuity
$\omega_t(\tilde{x}, r) = (1 + t^2)\max(0, r)(2\|\tilde{x}\|_2 + \max(0, r))$ for `lassoLoss` on
`lassoBall m t`. -/
def lassoKernelModulus (t : ℝ) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) : ℝ :=
  (1 + t ^ 2) * max 0 r * (2 * ‖x_tilde‖ + max 0 r)
theorem lassoKernelModulus_def (t : ℝ) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    lassoKernelModulus t x_tilde r = (1 + t ^ 2) * max 0 r * (2 * ‖x_tilde‖ + max 0 r) := rfl
@[simp, grind =]
theorem lassoKernelModulus_apply (t : ℝ) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    lassoKernelModulus t x_tilde r = (1 + t ^ 2) * max 0 r * (2 * ‖x_tilde‖ + max 0 r) := rfl
/-- Joint Borel measurability of `Function.uncurry (lassoKernelModulus t)`. -/
theorem measurable_uncurry_lassoKernelModulus (t : ℝ) :
    Measurable (Function.uncurry (lassoKernelModulus (m := m) t)) := by
  change Measurable fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
    (1 + t ^ 2) * max 0 p.2 * (2 * ‖p.1‖ + max 0 p.2)
  fun_prop
private lemma abs_lassoLoss_add_sub_le_modulus {t : ℝ} {β : EuclideanSpace ℝ (Fin m)}
    (hβ : β ∈ lassoBall m t) (x_tilde z : EuclideanSpace ℝ (Fin (m + 1))) :
    |lassoLoss β (x_tilde + z) - lassoLoss β x_tilde| ≤ lassoKernelModulus t x_tilde ‖z‖ := by
  have hb := abs_lassoLoss_add_sub_le_of_norm_le (norm_lassoAugParam_le_sqrt hβ)
    (x_tilde := x_tilde) le_rfl z
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)] at hb
  simpa [lassoKernelModulus_apply, max_eq_right (norm_nonneg z)] using hb
private lemma integrable_norm_of_integrable_norm_sq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hint_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) : Integrable (fun x : E ↦ ‖x‖) P := by
  refine ((integrable_const (1 : ℝ)).add hint_sq).mono'
    continuous_norm.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1)]
/-- Under finite second observation moment $\mathbb{E}[\|\tilde{X}\|_2^2] < \infty$ (without any
bounded-support restriction), `IsSymmetricDensityKernel K`, and `HasPosFiniteSecondMoment K`,
`lassoLoss` on `lassoBall m t` satisfies `HasUniformKernelModulus` at scale $h_0 = 1$ with
$P$-integrable envelope $(1 + t^2)\|\tilde{x}\|_2^2$. -/
theorem hasUniformKernelModulus_lassoLoss
    {P : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsFiniteMeasure P]
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (t : ℝ)
    (hint_sq : Integrable (fun x_tilde ↦ ‖x_tilde‖ ^ 2) P) :
    HasUniformKernelModulus P K 1 (lassoBall m t) lassoLoss (lassoKernelModulus t) ∧
      Integrable (fun x_tilde ↦ (1 + t ^ 2) * ‖x_tilde‖ ^ 2) P ∧
      ∀ β ∈ lassoBall m t, ∀ x_tilde, |lassoLoss β x_tilde| ≤ (1 + t ^ 2) * ‖x_tilde‖ ^ 2 := by
  have hint1 :=
    integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨zero_le_one, one_le_two⟩
  have hint2 := integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨by norm_num, le_rfl⟩
  have hω_expand : ∀ x_tilde : EuclideanSpace ℝ (Fin (m + 1)),
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ lassoKernelModulus t x_tilde (1 * ‖z‖) * K z) =
        fun z ↦ (2 * (1 + t ^ 2) * ‖x_tilde‖) * (‖z‖ ^ (1 : ℝ) * K z) +
          (1 + t ^ 2) * (‖z‖ ^ (2 : ℝ) * K z) := fun x_tilde ↦ by
    ext z; simp only [lassoKernelModulus_apply, one_mul, max_eq_right (norm_nonneg z),
      Real.rpow_one, Real.rpow_two]; ring
  refine ⟨hasUniformKernelModulus_iff.mpr ⟨zero_lt_one,
    fun _ _ _ ↦ by rw [lassoKernelModulus_apply]; positivity, fun x_tilde ↦ ?_,
    fun _ a _ b _ hab ↦ ?_, fun _ hβ x_tilde z ↦ abs_lassoLoss_add_sub_le_modulus hβ x_tilde z,
    fun x_tilde ↦ by rw [hω_expand x_tilde]; exact (hint1.const_mul _).add (hint2.const_mul _),
    ?_⟩, hint_sq.const_mul (1 + t ^ 2), fun _ hβ x_tilde ↦ lassoLoss_le_mul_norm_sq hβ x_tilde⟩
  · have hc : Continuous (lassoKernelModulus t x_tilde) := by
      change Continuous fun r ↦ (1 + t ^ 2) * max 0 r * (2 * ‖x_tilde‖ + max 0 r); fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [lassoKernelModulus_apply] using hc.tendsto 0)
  · simp only [lassoKernelModulus_apply]
    have hm : max 0 a ≤ max 0 b := max_le_max_left 0 hab
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) (by linarith)
      (by positivity) (by positivity)
  · have heq_P : (fun x_tilde : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ∫ z, lassoKernelModulus t x_tilde (1 * ‖z‖) * K z ∂volume) =
        fun x_tilde ↦ (2 * (1 + t ^ 2) * kernelAbsMoment K 1) * ‖x_tilde‖ +
          (1 + t ^ 2) * kernelAbsMoment K 2 := by
      ext x_tilde
      rw [hω_expand x_tilde, integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, ← kernelAbsMoment_apply, ← kernelAbsMoment_apply]
      ring
    rw [heq_P]
    exact ((integrable_norm_of_integrable_norm_sq hint_sq).const_mul _).add (integrable_const _)
/-- Almost-sure uniform convergence of the kernel-smoothed LASSO sample objective on
`lassoBall m t` under finite second observation moment and $h_N \to 0$. -/
theorem ae_tendstoUniformlyOn_lasso_kernelSampleObjective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsFiniteMeasure P]
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (t : ℝ)
    (hint_sq : Integrable (fun x_tilde ↦ ‖x_tilde‖ ^ 2) P)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) {μ : Measure Ω}
    {X_seq : ℕ → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (β : EuclideanSpace ℝ (Fin m)) ↦
        kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω) lassoLoss β)
      (expectedObjective P lassoLoss) atTop (lassoBall m t) := by
  obtain ⟨hmod, hg, hdom⟩ := hasUniformKernelModulus_lassoLoss hK hK2 t hint_sq
  exact ae_tendstoUniformlyOn_kernelSampleObjective_of_hasUniformKernelModulus hK
    (isCompact_lassoBall m t) hmod (measurable_uncurry_lassoKernelModulus t) hg hdom
    (fun x_tilde ↦ (continuous_lassoLoss_left x_tilde).continuousOn) hh hX hmap hindep
/-- **Strong Consistency of Kernel-Smoothed LASSO Optimal Values and Optimal Solution Sets**: for
any symmetric density kernel $K$ with finite positive coordinate second moments, $h_N \to 0$, and
pairwise independent identically distributed augmented observations $\tilde{X}_n \sim P$ with
$\mathbb{E}[\|\tilde{X}\|_2^2] < \infty$, $\theta_K^{(N)} \to \theta$ and
$\mathsf{D}(S_K^{(N)}, S) \to 0$ $\mu$-almost surely on `lassoBall m t`. -/
theorem ae_tendsto_lasso_kernelOptVal_and_excessDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsFiniteMeasure P]
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (t : ℝ)
    (hint_sq : Integrable (fun x_tilde ↦ ‖x_tilde‖ ^ 2) P)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) {μ : Measure Ω}
    {X_seq : ℕ → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦
        kernelOptVal K (h N) (fun i : Fin N ↦ X_seq i ω) (lassoBall m t) lassoLoss)
        atTop (𝓝 (stochOptVal P (lassoBall m t) lassoLoss)) ∧
      Tendsto (fun N ↦ excessDist
        (kernelOptSet K (h N) (fun i : Fin N ↦ X_seq i ω) (lassoBall m t) lassoLoss)
        (stochOptSet P (lassoBall m t) lassoLoss)) atTop (𝓝 0) := by
  obtain ⟨hmod, hg, hdom⟩ := hasUniformKernelModulus_lassoLoss hK hK2 t hint_sq
  exact ae_tendsto_kernelOptVal_and_excessDist_of_hasUniformKernelModulus hK
    (isCompact_lassoBall m t) hmod (measurable_uncurry_lassoKernelModulus t) hg hdom
    (fun x_tilde ↦ (continuous_lassoLoss_left x_tilde).continuousOn) hh hX hmap hindep
end LassoModulusAndConsistency

section LassoQuadraticExpansionAndBias
private lemma integrable_inner_mul_and_sq_of_hasPosFiniteSecondMoment {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ⟪v, z⟫ * K z) volume ∧
      (∫ z, ⟪v, z⟫ * K z ∂volume = 0) ∧ Integrable (fun z ↦ ⟪v, z⟫ ^ 2 * K z) volume := by
  have hint1 :=
    integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨zero_le_one, one_le_two⟩
  have hint2 := integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨by norm_num, le_rfl⟩
  have hlin : Integrable (fun z ↦ ⟪v, z⟫ * K z) volume :=
    (hint1.const_mul ‖v‖).mono'
      (((continuous_const.inner continuous_id).measurable.aestronglyMeasurable).mul
        hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg z), Real.rpow_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v z) (hK.nonneg z))
  have hsq : Integrable (fun z ↦ ⟪v, z⟫ ^ 2 * K z) volume :=
    (hint2.const_mul (‖v‖ ^ 2)).mono'
      ((((continuous_const.inner continuous_id).pow 2).measurable.aestronglyMeasurable).mul
        hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hK.nonneg z),
          Real.rpow_two, ← sq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v z) 2).trans_eq
            (mul_pow _ _ 2)) (hK.nonneg z))
  have hzero : ∫ z, ⟪v, z⟫ * K z ∂volume = 0 := by
    have hneg := integral_neg_eq_self (fun z ↦ ⟪v, z⟫ * K z) volume
    have hodd : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, -z⟫ * K (-z)) =
        fun z ↦ -(⟪v, z⟫ * K z) := by ext z; simp [hK.symm z]
    rw [hodd, integral_neg] at hneg; linarith
  exact ⟨hlin, hzero, hsq⟩
private lemma integral_inner_add_smul_sq_mul_eq {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (v x : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ∫ z, ⟪v, x + h • z⟫ ^ 2 * K z ∂volume =
      ⟪v, x⟫ ^ 2 + h ^ 2 * ∫ z, ⟪v, z⟫ ^ 2 * K z ∂volume := by
  obtain ⟨hlin, hzero, hsq⟩ := integrable_inner_mul_and_sq_of_hasPosFiniteSecondMoment hK hK2 v
  have hexpand : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x + h • z⟫ ^ 2 * K z) =
      fun z ↦ (⟪v, x⟫ ^ 2 * K z + (2 * h * ⟪v, x⟫) * (⟪v, z⟫ * K z)) +
        h ^ 2 * (⟪v, z⟫ ^ 2 * K z) := by ext z; rw [inner_add_right, inner_smul_right]; ring
  have hint_left : Integrable
      (fun z ↦ ⟪v, x⟫ ^ 2 * K z + (2 * h * ⟪v, x⟫) * (⟪v, z⟫ * K z)) volume :=
    (hK.integrable.const_mul _).add (hlin.const_mul _)
  rw [hexpand, integral_add hint_left (hsq.const_mul _),
    integral_add (hK.integrable.const_mul _) (hlin.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hK.integral_eq_one, hzero, mul_one, mul_zero, add_zero]
/-- Exact symmetric-kernel quadratic shift expansion for `lassoLoss`: for any symmetric density
kernel $K$ on $\mathbb{R}^{m+1}$ with finite positive coordinate second moments and $h \in
\mathbb{R}$, $\int_{\mathbb{R}^{m+1}} F(\beta, \tilde{x} + h z) K(z)\,dz =
F(\beta, \tilde{x}) + h^2 \int_{\mathbb{R}^{m+1}} \langle \tilde{\beta}, z \rangle^2 K(z)\,dz$. -/
theorem integral_lassoLoss_shift_mul_eq {m : ℕ} {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (β : EuclideanSpace ℝ (Fin m)) (x_tilde : EuclideanSpace ℝ (Fin (m + 1))) (h : ℝ) :
    ∫ z, lassoLoss β (x_tilde + h • z) * K z ∂volume =
      lassoLoss β x_tilde + h ^ 2 * ∫ z, ⟪lassoAugParam β, z⟫ ^ 2 * K z ∂volume := by
  simp_rw [lassoLoss_apply]
  exact integral_inner_add_smul_sq_mul_eq hK hK2 (lassoAugParam β) x_tilde h
/-- Exact decomposition of the kernel-smoothed LASSO sample objective ($N > 0$, $h \in \mathbb{R}$)
into the SAA objective plus the sample-independent quadratic kernel penalty
$h^2 \int_{\mathbb{R}^{m+1}} \langle \tilde{\beta}, z \rangle^2 K(z)\,dz$. -/
theorem kernelSampleObjective_lassoLoss_eq_saaObjective_add {m N : ℕ} (hN : 0 < N)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (h : ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin (m + 1))) (β : EuclideanSpace ℝ (Fin m)) :
    kernelSampleObjective K h ξ lassoLoss β =
      saaObjective ξ lassoLoss β + h ^ 2 * ∫ z, ⟪lassoAugParam β, z⟫ ^ 2 * K z ∂volume := by
  rw [kernelSampleObjective_apply, saaObjective_apply]
  simp_rw [integral_lassoLoss_shift_mul_eq hK hK2 β _ h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
/-- **Unconditional $O(h^2)$ Samplewise LASSO Optimal-Value Sandwich**: for every symmetric density
kernel $K$ with finite positive coordinate second moments, sample $\xi$ ($N > 0$), $t \in
\mathbb{R}$, and $h \in \mathbb{R}$ (with neither bounded-data nor $h \le 1$ restrictions),
$\theta_{\mathrm{SAA}}^{(N)} \le \theta_K^{(N)} \le \theta_{\mathrm{SAA}}^{(N)} +
(1 + t^2)\bar{m}_2(K) h^2$. -/
theorem lasso_saaOptVal_le_and_kernelOptVal_le_add {m N : ℕ} (hN : 0 < N)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (t h : ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin (m + 1))) :
    saaOptVal ξ (lassoBall m t) lassoLoss ≤
        kernelOptVal K h ξ (lassoBall m t) lassoLoss ∧
      kernelOptVal K h ξ (lassoBall m t) lassoLoss ≤
        saaOptVal ξ (lassoBall m t) lassoLoss +
          (1 + t ^ 2) * kernelAbsMoment K 2 * h ^ 2 := by
  have hC_nonneg : 0 ≤ (1 + t ^ 2) * kernelAbsMoment K 2 * h ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (kernelAbsMoment_nonneg hK.nonneg 2)) (sq_nonneg h)
  rcases (lassoBall m t).eq_empty_or_nonempty with hemp | hne
  · simp only [saaOptVal_def, kernelOptVal_def, hemp, image_empty, Real.sInf_empty, zero_add]
    exact ⟨le_rfl, hC_nonneg⟩
  · have hsaa_nn : ∀ β, 0 ≤ saaObjective ξ lassoLoss β := fun β ↦ by
      rw [saaObjective_apply]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ lassoLoss_nonneg β _)
    have hpen_nn : ∀ β, 0 ≤ h ^ 2 * ∫ z, ⟪lassoAugParam β, z⟫ ^ 2 * K z ∂volume := fun _ ↦
      mul_nonneg (sq_nonneg h) (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hK.nonneg z))
    have hbdd_saa : BddBelow (saaObjective ξ lassoLoss '' lassoBall m t) :=
      ⟨0, forall_mem_image.mpr fun β _ ↦ hsaa_nn β⟩
    have hbdd_kern : BddBelow (kernelSampleObjective K h ξ lassoLoss '' lassoBall m t) :=
      ⟨0, forall_mem_image.mpr fun β _ ↦ by
        rw [kernelSampleObjective_lassoLoss_eq_saaObjective_add hN hK hK2 h ξ β]
        exact add_nonneg (hsaa_nn β) (hpen_nn β)⟩
    have hpen_le : ∀ β ∈ lassoBall m t,
        h ^ 2 * ∫ z, ⟪lassoAugParam β, z⟫ ^ 2 * K z ∂volume ≤
          (1 + t ^ 2) * kernelAbsMoment K 2 * h ^ 2 := fun β hβ ↦ by
      obtain ⟨_, _, hsq⟩ := integrable_inner_mul_and_sq_of_hasPosFiniteSecondMoment hK hK2
        (lassoAugParam β)
      have hint2 :=
        integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨by norm_num, le_rfl⟩
      have hparam : ‖lassoAugParam β‖ ^ 2 ≤ 1 + t ^ 2 := by
        rw [norm_sq_lassoAugParam]
        exact add_le_add_right
          (pow_le_pow_left₀ (norm_nonneg β) (norm_le_of_mem_lassoBall hβ) 2) 1
      have hint_le : ∫ z, ⟪lassoAugParam β, z⟫ ^ 2 * K z ∂volume ≤
          (1 + t ^ 2) * kernelAbsMoment K 2 := by
        rw [kernelAbsMoment_apply, ← integral_const_mul]
        refine integral_mono hsq (hint2.const_mul _) fun z ↦ ?_
        rw [Real.rpow_two, ← mul_assoc, ← sq_abs]
        exact mul_le_mul_of_nonneg_right
          (((pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
            (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_right hparam (sq_nonneg _))) (hK.nonneg z)
      linarith [mul_le_mul_of_nonneg_left hint_le (sq_nonneg h)]
    refine ⟨le_kernelOptVal hne fun β hβ ↦ (saaOptVal_le_saaObjective hbdd_saa hβ).trans ?_, ?_⟩
    · rw [kernelSampleObjective_lassoLoss_eq_saaObjective_add hN hK hK2 h ξ β]
      exact le_add_of_nonneg_right (hpen_nn β)
    · rw [← sub_le_iff_le_add]; refine le_saaOptVal hne fun β hβ ↦ ?_
      have h1 := kernelOptVal_le_kernelSampleObjective hbdd_kern hβ
      rw [kernelSampleObjective_lassoLoss_eq_saaObjective_add hN hK hK2 h ξ β] at h1
      linarith [hpen_le β hβ]

section LassoStochasticBounds
variable {Ω : Type*} {m N : ℕ} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
private lemma memLp_lasso_saa_and_kernelOptVal {p : ℝ≥0∞} (hN : 0 < N)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (t h : ℝ)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P)
    (hmem_sq : MemLp (fun x_tilde ↦ ‖x_tilde‖ ^ 2) p P) :
    MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss) p μ ∧
      MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss) p μ := by
  have hmem_saa := memLp_saaOptVal (isCompact_lassoBall m t)
    (fun β _ ↦ (continuous_lassoLoss_right β).measurable)
    (fun x_tilde ↦ (continuous_lassoLoss_left x_tilde).continuousOn)
    (hmem_sq.const_mul (1 + t ^ 2))
    (fun _ hβ x_tilde ↦ lassoLoss_le_mul_norm_sq hβ x_tilde) hX hident
  have hint1 :=
    integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨zero_le_one, one_le_two⟩
  have hint2 := integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨by norm_num, le_rfl⟩
  have hω_vol : ∀ x_tilde : EuclideanSpace ℝ (Fin (m + 1)),
      Integrable (fun z ↦ lassoKernelModulus t x_tilde (|h| * ‖z‖) * K z) volume :=
    fun x_tilde ↦ by
      have heq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
          lassoKernelModulus t x_tilde (|h| * ‖z‖) * K z) =
          fun z ↦ (2 * (1 + t ^ 2) * ‖x_tilde‖ * |h|) * (‖z‖ ^ (1 : ℝ) * K z) +
            ((1 + t ^ 2) * |h| ^ 2) * (‖z‖ ^ (2 : ℝ) * K z) := by
        ext z; simp only [lassoKernelModulus_apply,
          max_eq_right (mul_nonneg (abs_nonneg h) (norm_nonneg z)), Real.rpow_one, Real.rpow_two]
        ring
      rw [heq]; exact (hint1.const_mul _).add (hint2.const_mul _)
  have hm_kern := measurable_kernelOptVal hK.nonneg hK.integrable (isCompact_lassoBall m t)
    (fun β _ ↦ (continuous_lassoLoss_right β).measurable)
    (fun x_tilde ↦ (continuous_lassoLoss_left x_tilde).continuousOn)
    (fun _ hβ x_tilde z ↦ abs_lassoLoss_add_sub_le_modulus hβ x_tilde z) hω_vol hX
  let C : ℝ := (1 + t ^ 2) * kernelAbsMoment K 2 * h ^ 2
  refine ⟨hmem_saa, (hmem_saa.norm.add (memLp_const C)).mono' hm_kern.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)⟩
  obtain ⟨hlo, hhi⟩ := lasso_saaOptVal_le_and_kernelOptVal_le_add hN hK hK2 t h
    (fun i ↦ X_seq i ω)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (saaOptVal (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss)],
    by linarith [le_abs_self (saaOptVal (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss)]⟩
/-- **LASSO Convex Kernel Bias-Magnitude Reduction**: for identically distributed augmented
observations $\tilde{X}_1, \dots, \tilde{X}_N \sim P$ ($N > 0$) with
$\mathbb{E}[\|\tilde{X}\|_2^2] < \infty$, if $\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] < \theta$,
there exists $h^* > 0$ such that $|\mathbb{E}[\theta_K^{(N)}] - \theta| \le
|\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] - \theta|$ for all $h \in (0, h^*)$. -/
theorem exists_bandwidth_lasso_abs_kernelOptVal_bias_le (hN : 0 < N)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (t : ℝ)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P)
    (hint_sq : Integrable (fun x_tilde ↦ ‖x_tilde‖ ^ 2) P)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss ∂μ <
      stochOptVal P (lassoBall m t) lassoLoss) :
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      |∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss ∂μ -
          stochOptVal P (lassoBall m t) lassoLoss| ≤
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss ∂μ -
          stochOptVal P (lassoBall m t) lassoLoss| := by
  let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss
  let θ : ℝ := stochOptVal P (lassoBall m t) lassoLoss
  let C : ℝ := (1 + t ^ 2) * kernelAbsMoment K 2
  have hC_pos : 0 < C := mul_pos (by positivity)
    (kernelAbsMoment_pos_of_hasPosFiniteSecondMoment (Nat.succ_pos m) hK hK2 ⟨by norm_num, le_rfl⟩)
  have hΔ_pos : 0 < θ - ∫ ω, θ_S ω ∂μ := sub_pos.mpr hsaa_lt
  refine ⟨√(2 * (θ - ∫ ω, θ_S ω ∂μ) / C),
    Real.sqrt_pos.mpr (div_pos (by positivity) hC_pos), fun h hh ↦ ?_⟩
  obtain ⟨hmem_S, hmem_K⟩ := memLp_lasso_saa_and_kernelOptVal hN hK hK2 t h hX hident
    (memLp_one_iff_integrable.mpr hint_sq)
  have hint_S := memLp_one_iff_integrable.mp hmem_S
  have hint_K := memLp_one_iff_integrable.mp hmem_K
  have hlo := integral_mono hint_S hint_K fun ω ↦
    (lasso_saaOptVal_le_and_kernelOptVal_le_add hN hK hK2 t h (fun i ↦ X_seq i ω)).1
  have hhi : ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss ∂μ ≤
      ∫ ω, θ_S ω ∂μ + C * h ^ 2 := by
    have hle := integral_mono hint_K (hint_S.add (integrable_const (C * h ^ 2))) fun ω ↦
      (lasso_saaOptVal_le_and_kernelOptVal_le_add hN hK hK2 t h (fun i ↦ X_seq i ω)).2
    dsimp only [Pi.add_apply] at hle
    rwa [integral_add hint_S (integrable_const _), integral_const, probReal_univ, one_smul] at hle
  have hCh_lt : C * h ^ 2 < 2 * (θ - ∫ ω, θ_S ω ∂μ) := (lt_div_iff₀' hC_pos).mp <|
    (pow_lt_pow_left₀ hh.2 hh.1.le two_ne_zero).trans_eq
      (Real.sq_sqrt (div_nonneg (by positivity) hC_pos.le))
  rw [abs_of_neg (sub_neg.mpr hsaa_lt), neg_sub, abs_le]
  exact ⟨by linarith, by linarith⟩
private lemma sqrt_integral_sq_le_add {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ ω, |f ω| ≤ |g ω| + C) :
    (∫ ω, (f ω) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤ (∫ ω, (g ω) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C := by
  simp_rw [← Real.sqrt_eq_rpow]
  have hg_abs : Integrable (fun ω ↦ |g ω|) μ :=
    (hg.norm.integrable one_le_two).congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  let m_g : ℝ := ∫ ω, |g ω| ∂μ
  let s_g : ℝ := √(∫ ω, (g ω) ^ 2 ∂μ)
  have hs_g_sq : s_g ^ 2 = ∫ ω, (g ω) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hm_le_s : m_g ≤ s_g := by
    have hvar : 0 ≤ ∫ ω, (|g ω| - m_g) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (|g ω| - m_g) ^ 2) = fun ω ↦ (g ω) ^ 2 - (2 * m_g) * |g ω| + m_g ^ 2 := by
      ext ω; have hsq : |g ω| ^ 2 = (g ω) ^ 2 := sq_abs (g ω); linear_combination hsq
    have hint_diff : Integrable (fun ω ↦ (g ω) ^ 2 - (2 * m_g) * |g ω|) μ :=
      hg.integrable_sq.sub (hg_abs.const_mul (2 * m_g))
    rw [hexp, integral_add hint_diff (integrable_const (m_g ^ 2)),
      integral_sub hg.integrable_sq (hg_abs.const_mul (2 * m_g)), integral_const_mul,
      integral_const, probReal_univ, one_smul, ← hs_g_sq] at hvar
    change 0 ≤ s_g ^ 2 - 2 * m_g * m_g + m_g ^ 2 at hvar
    nlinarith [Real.sqrt_nonneg (∫ ω, (g ω) ^ 2 ∂μ)]
  have hpt_sq : ∀ ω, (f ω) ^ 2 ≤ ((g ω) ^ 2 + (2 * C) * |g ω|) + C ^ 2 := fun ω ↦ by
    have h1 : |f ω| ^ 2 ≤ (|g ω| + C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbound ω) 2
    rw [sq_abs] at h1; linarith [sq_abs (g ω)]
  have hint_mid : Integrable (fun ω ↦ (g ω) ^ 2 + (2 * C) * |g ω|) μ :=
    hg.integrable_sq.add (hg_abs.const_mul (2 * C))
  have hint_le := integral_mono hf.integrable_sq (hint_mid.add (integrable_const (C ^ 2))) hpt_sq
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add hint_mid (integrable_const (C ^ 2)),
    integral_add hg.integrable_sq (hg_abs.const_mul (2 * C)), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hs_g_sq] at hint_le
  change ∫ ω, (f ω) ^ 2 ∂μ ≤ s_g ^ 2 + 2 * C * m_g + C ^ 2 at hint_le
  exact (Real.sqrt_le_sqrt (by nlinarith : ∫ ω, (f ω) ^ 2 ∂μ ≤ (s_g + C) ^ 2)).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hC))
/-- **Unconditional $O(h^2)$ LASSO Dispersion, Standard Deviation, and RMSE Bounds**: under
fourth-moment finiteness $\mathbb{E}[\|\tilde{X}\|_2^4] < \infty$ (`MemLp (fun x ↦ ‖x‖ ^ 2) 2 P`)
and $N > 0$, the MAD, standard deviation, and RMSE of the kernel-smoothed LASSO optimal value
exceed those of SAA by at most $(1 + t^2)\bar{m}_2(K) h^2$ for all $t, h \in \mathbb{R}$. -/
theorem lasso_convex_kernel_dispersion_and_rmse_bounds (hN : 0 < N)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (t h : ℝ)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P)
    (hmem_sq : MemLp (fun x_tilde ↦ ‖x_tilde‖ ^ 2) 2 P) :
    (let C : ℝ := (1 + t ^ 2) * kernelAbsMoment K 2 * h ^ 2
    let θ_K : Ω → ℝ := fun ω ↦
      kernelOptVal K h (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) (lassoBall m t) lassoLoss
    (∫ ω, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ∂μ ≤ ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + C) ∧
    ((∫ ω, (θ_K ω - ∫ ω', θ_K ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C) ∧
    ((∫ ω, (θ_K ω - stochOptVal P (lassoBall m t) lassoLoss) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - stochOptVal P (lassoBall m t) lassoLoss) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C)) := by
  intro C θ_K θ_S
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by positivity) (kernelAbsMoment_nonneg hK.nonneg 2)) (sq_nonneg h)
  obtain ⟨hmem_S, hmem_K⟩ := memLp_lasso_saa_and_kernelOptVal hN hK hK2 t h hX hident hmem_sq
  have hint_S := hmem_S.integrable one_le_two
  have hint_K := hmem_K.integrable one_le_two
  have hsand : ∀ ω, θ_S ω ≤ θ_K ω ∧ θ_K ω ≤ θ_S ω + C := fun ω ↦
    lasso_saaOptVal_le_and_kernelOptVal_le_add hN hK hK2 t h (fun i ↦ X_seq i ω)
  have hmean_lo := integral_mono hint_S hint_K fun ω ↦ (hsand ω).1
  have hmean_hi : ∫ ω, θ_K ω ∂μ ≤ ∫ ω, θ_S ω ∂μ + C := by
    have hle := integral_mono hint_K (hint_S.add (integrable_const C)) fun ω ↦ (hsand ω).2
    dsimp only [Pi.add_apply] at hle
    rwa [integral_add hint_S (integrable_const C), integral_const, probReal_univ, one_smul] at hle
  have hcent : ∀ ω, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ≤ |θ_S ω - ∫ ω', θ_S ω' ∂μ| + C := fun ω ↦ by
    obtain ⟨hlo, hhi⟩ := hsand ω
    have hd : |(θ_K ω - ∫ ω', θ_K ω' ∂μ) - (θ_S ω - ∫ ω', θ_S ω' ∂μ)| ≤ C :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_sub_abs_le_abs_sub (θ_K ω - ∫ ω', θ_K ω' ∂μ) (θ_S ω - ∫ ω', θ_S ω' ∂μ)]
  have hmad : ∫ ω, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ∂μ ≤ ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + C := by
    have hS_abs : Integrable (fun ω ↦ |θ_S ω - ∫ ω', θ_S ω' ∂μ|) μ :=
      (hint_S.sub (integrable_const _)).abs
    have hle := integral_mono (hint_K.sub (integrable_const _)).abs
      (hS_abs.add (integrable_const C)) hcent
    dsimp only [Pi.add_apply] at hle
    rwa [integral_add hS_abs (integrable_const C), integral_const, probReal_univ, one_smul] at hle
  have hrmse : ∀ ω, |θ_K ω - stochOptVal P (lassoBall m t) lassoLoss| ≤
      |θ_S ω - stochOptVal P (lassoBall m t) lassoLoss| + C := fun ω ↦ by
    obtain ⟨hlo, hhi⟩ := hsand ω
    have hd : |(θ_K ω - stochOptVal P (lassoBall m t) lassoLoss) -
        (θ_S ω - stochOptVal P (lassoBall m t) lassoLoss)| ≤ C :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_sub_abs_le_abs_sub (θ_K ω - stochOptVal P (lassoBall m t) lassoLoss)
      (θ_S ω - stochOptVal P (lassoBall m t) lassoLoss)]
  exact ⟨hmad,
    sqrt_integral_sq_le_add (hmem_K.sub (memLp_const _)) (hmem_S.sub (memLp_const _))
      hC_nonneg hcent,
    sqrt_integral_sq_le_add (hmem_K.sub (memLp_const _)) (hmem_S.sub (memLp_const _))
      hC_nonneg hrmse⟩
end LassoStochasticBounds
end LassoQuadraticExpansionAndBias

/-! ### 3. Multivariate Gaussian Kernel Smoothing as Weighted Ridge Regularization -/
section MultivariateGaussianRidge
private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪v, A.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
  have happly : (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  rw [PiLp.inner_apply, happly, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
private lemma integral_multivariateGaussian_eq_mul_pdf {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z, φ z ∂multivariateGaussian 0 A =
      ∫ z, φ z * TauCeti.Probability.multivariateGaussianPDFReal 0 A z ∂volume := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hA 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 A)
      (ae_of_all volume (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 A))]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm])
/-- For every positive-definite matrix $A \in \mathbb{R}^{d \times d}$, the centered multivariate
Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal 0 A` is a symmetric probability
density kernel (`IsSymmetricDensityKernel`). -/
theorem isSymmetricDensityKernel_multivariateGaussianPDFReal {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    IsSymmetricDensityKernel (TauCeti.Probability.multivariateGaussianPDFReal 0 A) := by
  have hK_one : ∫ z, TauCeti.Probability.multivariateGaussianPDFReal 0 A z ∂volume = 1 := by
    have h1 : ∫ _z, (1 : ℝ) ∂multivariateGaussian 0 A = 1 := by simp
    rw [integral_multivariateGaussian_eq_mul_pdf hA] at h1; simpa using h1
  refine isSymmetricDensityKernel_iff.mpr ⟨integrable_of_integral_eq_one hK_one,
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 A, hK_one, fun z ↦ ?_⟩
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp
/-- Second-moment quadratic identity for the centered multivariate Gaussian kernel: for $A \succ 0$
and every $v \in \mathbb{R}^d$,
$\int_{\mathbb{R}^d} \langle v, z \rangle^2 K_A(z)\,dz = \langle v, A v \rangle$. -/
theorem integral_inner_sq_multivariateGaussianPDFReal {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪v, z⟫ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 A z ∂volume =
      ⟪v, A.toEuclideanLin v⟫ := by
  rw [← integral_multivariateGaussian_eq_mul_pdf hA]
  have hcov := covarianceBilin_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
    hA.posSemidef v v
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, integral_id_multivariateGaussian',
    show (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z - 0⟫ * ⟪v, z - 0⟫) = fun z ↦ ⟪v, z⟫ ^ 2 by
      ext z; simp [sq]] at hcov
  exact hcov.trans (inner_toEuclideanLin_eq_dotProduct A v).symm
/-- For every positive-definite matrix $A \in \mathbb{R}^{d \times d}$, the centered multivariate
Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal 0 A` has finite strictly positive
coordinate second moments (`HasPosFiniteSecondMoment`). -/
theorem hasPosFiniteSecondMoment_multivariateGaussianPDFReal {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    HasPosFiniteSecondMoment (TauCeti.Probability.multivariateGaussianPDFReal 0 A) := by
  refine hasPosFiniteSecondMoment_iff.mpr fun j ↦ ?_
  let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hinner_ej : ∀ z : EuclideanSpace ℝ (Fin d), ⟪e_j, z⟫ = z.ofLp j :=
    fun z ↦ by simp [e_j, PiLp.inner_apply]
  have hmem2 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪e_j, z⟫) 2
      (multivariateGaussian 0 A) := (innerSL ℝ e_j).comp_memLp' IsGaussian.memLp_two_id
  have hint_γ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z.ofLp j) ^ 2)
      (multivariateGaussian 0 A) := by simpa only [hinner_ej] using hmem2.integrable_sq
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hA 0,
    integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF 0 A)
      (ae_of_all volume (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 A))] at hint_γ
  refine ⟨hint_γ.congr (ae_of_all _ fun z ↦ by
    dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF]), ?_⟩
  have heq_int : ∫ z, (z.ofLp j) ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 A z
      ∂volume = ⟪e_j, A.toEuclideanLin e_j⟫ := by
    simpa only [hinner_ej] using integral_inner_sq_multivariateGaussianPDFReal hA e_j
  rw [heq_int, inner_toEuclideanLin_eq_dotProduct]
  have hej_ne : e_j.ofLp ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 j; simp [e_j] at h1
  simpa using hA.dotProduct_mulVec_pos hej_ne
/-- Single-observation Gaussian convolution identity: for $A \succ 0$, $h > 0$, and $v, X_i \in
\mathbb{R}^d$,
$\int_{\mathbb{R}^d} \langle v, \tilde{x} \rangle^2 K_A(h^{-1}(X_i - \tilde{x})) h^{-d}\,d\tilde{x}
= \langle v, X_i \rangle^2 + h^2 \langle v, A v \rangle$. -/
theorem integral_inner_sq_conv_multivariateGaussianPDFReal {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {h : ℝ} (hh : 0 < h)
    (v X_i : EuclideanSpace ℝ (Fin d)) :
    ∫ x_tilde, ⟪v, x_tilde⟫ ^ 2 *
        TauCeti.Probability.multivariateGaussianPDFReal 0 A (h⁻¹ • (X_i - x_tilde)) *
        (h ^ d)⁻¹ ∂volume =
      ⟪v, X_i⟫ ^ 2 + h ^ 2 * ⟪v, A.toEuclideanLin v⟫ := by
  have hK := isSymmetricDensityKernel_multivariateGaussianPDFReal hA
  have hK2 := hasPosFiniteSecondMoment_multivariateGaussianPDFReal hA
  have hcov := integral_add_smul_mul_eq_inv_pow_mul_integral
    (fun x_tilde : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x_tilde⟫ ^ 2)
    (TauCeti.Probability.multivariateGaussianPDFReal 0 A) X_i hh
  have hsym : ∫ x_tilde, ⟪v, x_tilde⟫ ^ 2 *
      TauCeti.Probability.multivariateGaussianPDFReal 0 A (h⁻¹ • (X_i - x_tilde)) *
      (h ^ d)⁻¹ ∂volume =
      (h ^ d)⁻¹ * ∫ y, ⟪v, y⟫ ^ 2 *
        TauCeti.Probability.multivariateGaussianPDFReal 0 A (h⁻¹ • (y - X_i)) ∂volume := by
    rw [integral_mul_const, mul_comm]; congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ congrArg (⟪v, y⟫ ^ 2 * ·) ?_)
    rw [show X_i - y = -(y - X_i) by abel, smul_neg, hK.symm]
  rw [hsym, ← hcov, integral_inner_add_smul_sq_mul_eq hK hK2 v X_i h,
    integral_inner_sq_multivariateGaussianPDFReal hA v]
/-- **$1/N$-Normalized Gaussian-Smoothed LASSO Objective Identity**: for $N > 0$, $A \succ 0$, and
any $h \in \mathbb{R}$, `kernelSampleObjective` with Gaussian kernel
`TauCeti.Probability.multivariateGaussianPDFReal 0 A` equals the $1/N$-normalized empirical squared
error plus weighted ridge penalty $h^2 \langle \tilde{\beta}, A \tilde{\beta} \rangle$
($\kappa = h^2$). -/
theorem kernelSampleObjective_lassoLoss_multivariateGaussianPDFReal {m N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef) (h : ℝ)
    (y : Fin N → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin m)) :
    kernelSampleObjective (TauCeti.Probability.multivariateGaussianPDFReal 0 A) h
        (fun i ↦ lassoAugObs (y i) (X i)) lassoLoss β =
      (N : ℝ)⁻¹ * (∑ i : Fin N, (y i - ⟪β, X i⟫) ^ 2) +
        h ^ 2 * ⟪lassoAugParam β, A.toEuclideanLin (lassoAugParam β)⟫ := by
  have hK := isSymmetricDensityKernel_multivariateGaussianPDFReal hA
  have hK2 := hasPosFiniteSecondMoment_multivariateGaussianPDFReal hA
  rw [kernelSampleObjective_lassoLoss_eq_saaObjective_add hN hK hK2 h, saaObjective_apply,
    integral_inner_sq_multivariateGaussianPDFReal hA (lassoAugParam β)]
  simp_rw [lassoLoss_lassoAugObs]
/-- **Unnormalized Gaussian-Smoothed LASSO Sum Identity**: for $A \succ 0$ and $h > 0$, the
unnormalized smoothed sum over $i = 1, \dots, N$ equals the empirical residual sum of squares plus
repaired weighted ridge penalty $(N h^2) \langle \tilde{\beta}, A \tilde{\beta} \rangle$
($\kappa = N h^2$). -/
theorem sum_integral_lassoLoss_multivariateGaussianPDFReal {m N : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef) {h : ℝ} (hh : 0 < h)
    (y : Fin N → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin N, ∫ x_tilde, lassoLoss β x_tilde *
        TauCeti.Probability.multivariateGaussianPDFReal 0 A
          (h⁻¹ • (lassoAugObs (y i) (X i) - x_tilde)) * (h ^ (m + 1))⁻¹ ∂volume) =
      (∑ i : Fin N, (y i - ⟪β, X i⟫) ^ 2) +
        ((N : ℝ) * h ^ 2) * ⟪lassoAugParam β, A.toEuclideanLin (lassoAugParam β)⟫ := by
  have hterm : ∀ i : Fin N, ∫ x_tilde, lassoLoss β x_tilde *
      TauCeti.Probability.multivariateGaussianPDFReal 0 A
        (h⁻¹ • (lassoAugObs (y i) (X i) - x_tilde)) * (h ^ (m + 1))⁻¹ ∂volume =
      (y i - ⟪β, X i⟫) ^ 2 + h ^ 2 * ⟪lassoAugParam β, A.toEuclideanLin (lassoAugParam β)⟫ :=
    fun i ↦ by
      simp_rw [lassoLoss_apply]
      rw [integral_inner_sq_conv_multivariateGaussianPDFReal hA hh (lassoAugParam β)
        (lassoAugObs (y i) (X i)), ← lassoLoss_apply, lassoLoss_lassoAugObs]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]
/-- **Exact Equivalence of Gaussian-Smoothed LASSO Optimal Solution Sets**: for $N > 0$, $h > 0$,
and $A \succ 0$, both `kernelOptSet` and the minimizer set of the unnormalized smoothed objective
on `lassoBall m t` coincide with the minimizer set of the weighted-ridge-regularized LASSO objective
with penalty $\kappa = N h^2$. -/
theorem kernelOptSet_lassoLoss_multivariateGaussianPDFReal {m N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef) {h : ℝ} (hh : 0 < h)
    (t : ℝ) (y : Fin N → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin m)) :
    (let regSum : EuclideanSpace ℝ (Fin m) → ℝ := fun β' ↦
      (∑ i : Fin N, (y i - ⟪β', X i⟫) ^ 2) +
        ((N : ℝ) * h ^ 2) * ⟪lassoAugParam β', A.toEuclideanLin (lassoAugParam β')⟫
    let smoothedSum : EuclideanSpace ℝ (Fin m) → ℝ := fun β' ↦
      ∑ i : Fin N, ∫ x_tilde, lassoLoss β' x_tilde *
        TauCeti.Probability.multivariateGaussianPDFReal 0 A
          (h⁻¹ • (lassoAugObs (y i) (X i) - x_tilde)) * (h ^ (m + 1))⁻¹ ∂volume
    kernelOptSet (TauCeti.Probability.multivariateGaussianPDFReal 0 A) h
        (fun i ↦ lassoAugObs (y i) (X i)) (lassoBall m t) lassoLoss =
      {β ∈ lassoBall m t | IsMinOn regSum (lassoBall m t) β} ∧
    {β ∈ lassoBall m t | IsMinOn smoothedSum (lassoBall m t) β} =
      {β ∈ lassoBall m t | IsMinOn regSum (lassoBall m t) β}) := by
  intro regSum smoothedSum
  have hsm_eq : smoothedSum = regSum :=
    funext fun β' ↦ sum_integral_lassoLoss_multivariateGaussianPDFReal hA hh y X β'
  have hk_eq : kernelSampleObjective (TauCeti.Probability.multivariateGaussianPDFReal 0 A) h
      (fun i ↦ lassoAugObs (y i) (X i)) lassoLoss = fun β' ↦ (N : ℝ)⁻¹ * regSum β' := by
    ext β'; rw [kernelSampleObjective_lassoLoss_multivariateGaussianPDFReal hN hA h y X β']
    dsimp only [regSum]
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  have hN_inv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  refine ⟨?_, by rw [hsm_eq]⟩
  ext β; rw [mem_kernelOptSet_iff, hk_eq]; simp only [Set.mem_ofPred_eq, isMinOn_iff]
  exact ⟨fun ⟨hβ, hm⟩ ↦ ⟨hβ, fun β' hβ' ↦ le_of_mul_le_mul_left (hm β' hβ') hN_inv_pos⟩,
    fun ⟨hβ, hm⟩ ↦ ⟨hβ, fun β' hβ' ↦ mul_le_mul_of_nonneg_left (hm β' hβ') hN_inv_pos.le⟩⟩
/-- Isotropic standard Gaussian specialization ($A = I_{m+1}$): smoothing LASSO data with the
isotropic normal density adds classical Euclidean ridge regularization
$(N h^2)(1 + \|\beta\|_2^2)$ to the empirical residual sum of squares. -/
theorem sum_integral_lassoLoss_isotropicGaussianPDFReal {m N : ℕ} {h : ℝ} (hh : 0 < h)
    (y : Fin N → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin N, ∫ x_tilde, lassoLoss β x_tilde *
        TauCeti.Probability.multivariateGaussianPDFReal 0 1
          (h⁻¹ • (lassoAugObs (y i) (X i) - x_tilde)) * (h ^ (m + 1))⁻¹ ∂volume) =
      (∑ i : Fin N, (y i - ⟪β, X i⟫) ^ 2) + ((N : ℝ) * h ^ 2) * (1 + ‖β‖ ^ 2) := by
  rw [sum_integral_lassoLoss_multivariateGaussianPDFReal Matrix.PosDef.one hh y X β]
  simp [norm_sq_lassoAugParam]
end MultivariateGaussianRidge

/-! ### 4. Active `[Nontrivial]` LASSO Separation and Gaussian-Ridge Bias-Reduction Witness -/
section LassoWitness
private lemma integral_bool_coin (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) =
      (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have hf := Integrable.smul_measure (μ := Measure.dirac false) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  have ht := Integrable.smul_measure (μ := Measure.dirac true) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  rw [integral_add_measure hf ht, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]; simp [ENNReal.toReal_inv]
/-- Active `[Nontrivial]` LASSO Gaussian-smoothing / ridge-regularization bias-reduction witness on
`EuclideanSpace ℝ (Fin 1)` over `lassoBall 1 1` with $N = 1$, $X = 1$, symmetric Rademacher outcome
$Y \in \{-1, 1\}$, and isotropic Gaussian kernel $K = \mathcal{N}(0, I_2)$:
$\theta = 1$ with unique minimizer $\{0\}$, $\mathbb{E}[\theta_{\mathrm{SAA}}] = 0 < 1$, and for all
$h \in (0, 1)$, $\theta_K(h) = \frac{h^2(2 + h^2)}{1 + h^2}$ strictly reduces bias magnitude. -/
theorem exists_nontrivial_lasso_gaussian_bias_reduction_witness :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 A
    let U : Set (EuclideanSpace ℝ (Fin 1)) := lassoBall 1 1
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let y_obs : Bool → ℝ := fun b ↦ if b then 1 else -1
    let x_obs : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let X_tilde : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ lassoAugObs (y_obs b) x_obs
    let ξ : Bool → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun b _ ↦ X_tilde b
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := μ.map X_tilde
    let θ_S : Bool → ℝ := fun ω ↦ saaOptVal (ξ ω) U lassoLoss
    let θ_K : ℝ → Bool → ℝ := fun h ω ↦ kernelOptVal K h (ξ ω) U lassoLoss
    Nontrivial Bool ∧ Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      A.PosDef ∧ IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      IsCompact U ∧ U.Nontrivial ∧
      stochOptVal P U lassoLoss = 1 ∧ stochOptSet P U lassoLoss = {0} ∧
      ∫ ω, θ_S ω ∂μ = 0 ∧ ∫ ω, θ_S ω ∂μ < stochOptVal P U lassoLoss ∧
      ∀ h ∈ Ioo (0 : ℝ) 1,
        ∫ ω, θ_K h ω ∂μ = h ^ 2 * (2 + h ^ 2) / (1 + h ^ 2) ∧
        |∫ ω, θ_K h ω ∂μ - stochOptVal P U lassoLoss| <
          |∫ ω, θ_S ω ∂μ - stochOptVal P U lassoLoss|) := by
  intro A K U μ y_obs x_obs X_tilde ξ P θ_S θ_K
  have hA : A.PosDef := Matrix.PosDef.one
  have hK := isSymmetricDensityKernel_multivariateGaussianPDFReal hA
  have hK2 := hasPosFiniteSecondMoment_multivariateGaussianPDFReal hA
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hX_meas : Measurable X_tilde := measurable_of_countable X_tilde
  have hP_prob := (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr hμ_prob
  have hnt1 : Nontrivial (EuclideanSpace ℝ (Fin 1)) := exists_mem_and_notMem_lassoBall_fin_one.1
  have hnt2 : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num at h0⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := zero_mem_lassoBall_of_nonneg zero_le_one
  have he1_mem : x_obs ∈ U := exists_mem_and_notMem_lassoBall_fin_one.2.1
  have hU_nt : U.Nontrivial := ⟨0, h0_mem, x_obs, he1_mem, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h; simp [x_obs] at h0⟩
  have hinner_x : ∀ β : EuclideanSpace ℝ (Fin 1), ⟪β, x_obs⟫ = β.ofLp 0 :=
    fun β ↦ by simp [x_obs, PiLp.inner_apply]
  have hnorm_β : ∀ β : EuclideanSpace ℝ (Fin 1), ‖β‖ ^ 2 = (β.ofLp 0) ^ 2 := fun β ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hexp_eq : ∀ β : EuclideanSpace ℝ (Fin 1),
      expectedObjective P lassoLoss β = 1 + (β.ofLp 0) ^ 2 := fun β ↦ by
    rw [expectedObjective_apply, integral_map hX_meas.aemeasurable
      (continuous_lassoLoss_right β).measurable.aestronglyMeasurable, integral_bool_coin]
    dsimp only [X_tilde, y_obs]; rw [lassoLoss_lassoAugObs, lassoLoss_lassoAugObs, hinner_x]
    norm_num; ring
  have hstoch_set : stochOptSet P U lassoLoss = {0} := by
    ext β; rw [mem_stochOptSet_iff, mem_singleton_iff]; constructor
    · rintro ⟨_, hmin⟩
      have hle := isMinOn_iff.mp hmin 0 h0_mem
      rw [hexp_eq β, hexp_eq 0] at hle
      ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [PiLp.zero_apply] at hle ⊢; nlinarith [sq_nonneg (β.ofLp 0)]
    · rintro rfl; refine ⟨h0_mem, isMinOn_iff.mpr fun β' _ ↦ ?_⟩
      rw [hexp_eq 0, hexp_eq β']; simp [sq_nonneg]
  have hstoch_val : stochOptVal P U lassoLoss = 1 := by
    have hmem0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ stochOptSet P U lassoLoss := by
      rw [hstoch_set]; rfl
    rw [← expectedObjective_eq_stochOptVal_of_mem_stochOptSet hmem0, hexp_eq 0]; simp
  have hsaa_val : ∀ b : Bool, θ_S b = 0 := fun b ↦ by
    let β_b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (y_obs b)
    have hβb_U : β_b ∈ U := by cases b <;> simp [U, mem_lassoBall_iff, β_b, y_obs]
    have hobj : ∀ β : EuclideanSpace ℝ (Fin 1),
        saaObjective (ξ b) lassoLoss β = (y_obs b - β.ofLp 0) ^ 2 := fun β ↦ by
      rw [saaObjective_apply]
      simp only [ξ, X_tilde, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      rw [lassoLoss_lassoAugObs, hinner_x]
    exact le_antisymm
      ((saaOptVal_le_saaObjective
        ⟨0, forall_mem_image.mpr fun β _ ↦ by rw [hobj]; exact sq_nonneg _⟩ hβb_U).trans_eq
        (by rw [hobj]; simp [β_b]))
      (le_saaOptVal ⟨β_b, hβb_U⟩ fun β _ ↦ by rw [hobj]; exact sq_nonneg _)
  have hsaa_mean : ∫ ω, θ_S ω ∂μ = 0 := by
    rw [integral_bool_coin, hsaa_val false, hsaa_val true]; norm_num
  have hkern_val : ∀ (h : ℝ) (b : Bool),
      θ_K h b = h ^ 2 * (2 + h ^ 2) / (1 + h ^ 2) := fun h b ↦ by
    let q : ℝ := h ^ 2 * (2 + h ^ 2) / (1 + h ^ 2)
    have hden_pos : 0 < 1 + h ^ 2 := by positivity
    have hy_sq : (y_obs b) ^ 2 = 1 := by cases b <;> norm_num [y_obs]
    have hy_abs : |y_obs b| = 1 := by cases b <;> norm_num [y_obs]
    have hk_obj : ∀ β : EuclideanSpace ℝ (Fin 1),
        kernelSampleObjective K h (ξ b) lassoLoss β =
          ((1 + h ^ 2) * β.ofLp 0 - y_obs b) ^ 2 / (1 + h ^ 2) + q := fun β ↦ by
      have h1 := kernelSampleObjective_lassoLoss_multivariateGaussianPDFReal zero_lt_one hA h
        (fun _ ↦ y_obs b) (fun _ ↦ x_obs) β
      have hinnerA : ⟪lassoAugParam β, A.toEuclideanLin (lassoAugParam β)⟫ =
          1 + (β.ofLp 0) ^ 2 := by simp [A, norm_sq_lassoAugParam, hnorm_β]
      dsimp only [K, ξ, X_tilde, q]; rw [h1, hinnerA, hinner_x]
      simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      rw [← add_div, eq_div_iff hden_pos.ne']; linear_combination h ^ 2 * hy_sq
    let β_opt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (y_obs b / (1 + h ^ 2))
    have hβ_opt_0 : β_opt.ofLp 0 = y_obs b / (1 + h ^ 2) := by simp [β_opt]
    have hβ_opt_U : β_opt ∈ U := by
      rw [mem_lassoBall_iff]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hβ_opt_0,
        abs_div, hy_abs, abs_of_pos hden_pos]
      exact div_le_one_of_le₀ (by linarith [sq_nonneg h]) hden_pos.le
    have hge : ∀ β ∈ U, q ≤ kernelSampleObjective K h (ξ b) lassoLoss β := fun β _ ↦ by
      rw [hk_obj β]; exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hden_pos.le)
    have hat_opt : kernelSampleObjective K h (ξ b) lassoLoss β_opt = q := by
      rw [hk_obj β_opt, hβ_opt_0, mul_div_cancel₀ _ hden_pos.ne']; simp
    exact le_antisymm
      ((kernelOptVal_le_kernelSampleObjective ⟨q, forall_mem_image.mpr hge⟩ hβ_opt_U).trans_eq
        hat_opt)
      (le_kernelOptVal ⟨β_opt, hβ_opt_U⟩ hge)
  refine ⟨inferInstance, hnt1, hnt2, hA, hK, hK2, hμ_prob, hP_prob, isCompact_lassoBall 1 1,
    hU_nt, hstoch_val, hstoch_set, hsaa_mean, by rw [hsaa_mean, hstoch_val]; norm_num,
    fun h hh ↦ ?_⟩
  have hk_mean : ∫ ω, θ_K h ω ∂μ = h ^ 2 * (2 + h ^ 2) / (1 + h ^ 2) := by
    rw [integral_bool_coin, hkern_val h false, hkern_val h true]; ring
  refine ⟨hk_mean, ?_⟩
  rw [hk_mean, hsaa_mean, hstoch_val]
  have hden_pos : 0 < 1 + h ^ 2 := by positivity
  have hq_pos : 0 < h ^ 2 * (2 + h ^ 2) / (1 + h ^ 2) :=
    div_pos (mul_pos (sq_pos_of_pos hh.1) (by positivity)) hden_pos
  have hq_lt_two : h ^ 2 * (2 + h ^ 2) / (1 + h ^ 2) < 2 := by
    rw [div_lt_iff₀ hden_pos]
    have hh4 : h ^ 4 < 1 := by simpa using pow_lt_pow_left₀ hh.2 hh.1.le (by norm_num : 4 ≠ 0)
    nlinarith
  rw [abs_lt]; constructor <;> norm_num <;> linarith
end LassoWitness
end Papers.arxiv_2103_07553
end

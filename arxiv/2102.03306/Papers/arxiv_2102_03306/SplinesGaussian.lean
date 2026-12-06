module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Lau Raket, "Differential equations,
   splines and Gaussian processes", arXiv:2102.03306, https://arxiv.org/abs/2102.03306. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2102_03306.Defs
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Smoothing Splines, Calculus of Variations, and Gaussian Processes

This module formalizes the smoothing spline theory, calculus-of-variations derivations, and
Gaussian process / Brownian motion connections from Sections 1, 3, and 4 and Exercises 7–13 of
Lars Lau Raket, *Differential equations, splines and Gaussian processes* (`arXiv:2102.03306`).

## Main results

* `Papers.arxiv_2102_03306.pointwise_loss_eq_of_interpolates`,
  `dataFidelity_eq_of_interpolates`, `classicalSplineObjective_le_of_interpolates`,
  `penalizedLogLikelihood_le_of_interpolates`: Section 1 interpolation reduction argument
  (Eq. (1), Eq. (2), `1note.tex:105-115`).
* `Papers.arxiv_2102_03306.negLogLikelihood_penalizedLogLikelihood_rel`,
  `roughnessPenalty_add_smul`, `hasDerivAt_roughnessPenalty`, `roughness_gateaux_ibp`,
  `hasDerivAt_dataFidelity`, `hasDerivAt_penalizedLogLikelihood_of_dirichlet`: Section 3 and
  Section 3.1 calculus of variations for the roughness penalty and penalized log-likelihood
  (Eq. (21)–Eq. (24), Example 3.1, `1note.tex:615-670`).
* `Papers.arxiv_2102_03306.coef_stationarity_iff_system`, `coef_system_iff_matrix_eq`,
  `greenMatrix_add_smul_one_posDef`, `smoothingSplineCoeffs_unique_sol`,
  `smoothingSplineEstimator_fittedVec`, `smoothingSplineEstimator_eulerLagrange_stationary`,
  `greenMatrix_mixedGreen_posSemidef`, `greenMatrix_dirichletGreen_posSemidef`,
  `greenMatrix_polyMotionGreen_posSemidef`, `greenMatrix_polyBridgeGreen_posSemidef`,
  `dirichletGreen_add_smul_one_posDef`, `mixedGreen_add_smul_one_posDef`: the linear system for
  smoothing spline coefficients, Euler–Lagrange stationarity, positive semidefiniteness of concrete
  Green's matrices, and Green's matrix representation (Eq. (25), Eq. (26), `1note.tex:675-720`).
* `Papers.arxiv_2102_03306.brownian_zero_ae`, `brownian_hasIndepIncrements`,
  `brownian_hasLaw_sub`, `brownian_mean_zero`, `brownian_cov_increment_zero`,
  `brownian_cov_self`, `brownian_cov_of_le`, `brownian_cov_eq_mixedGreen`: Section 4.1 Brownian
  motion properties on `ProbabilityTheory.IsPreBrownianReal`.
* `Papers.arxiv_2102_03306.brownian_threePoint_greenMatrix`, `brownianBridge_schurCondMean`,
  `brownianBridge_schurCondCov`, `exercise7_tiedDownBrownian_mean`,
  `exercise7_tiedDownBrownian_cov`: Example 4.1 and Exercise 7 (Brownian bridge).
* `Papers.arxiv_2102_03306.schurCondMean_eq_mapEstimator`,
  `mapEstimator_eq_smoothingSplineEstimator`, `exercise11_posteriorQuadratic_nonneg`,
  `exercise11_posteriorDensity_le_at_mean`: Section 4.2 Bayesian MAP estimation and Exercise 11
  (Eq. (27), `1note.tex:813-822, 915`).
* `Papers.arxiv_2102_03306.example4_2_schurCondCov_eq_neumannCondCovMatrix`,
  `example4_3_finiteDiffDerivKernel_mixedGreen`, `example4_3_neumannCondCovMatrix_mixedGreen`,
  `exercise12_brownian_cov_future_increment_zero`, `exercise12_brownian_indepFun_future_increments`,
  `example4_4_neumannCondCovMatrix_dirichletGreen`, `example4_4_neumannCondCovMatrix_tendsto`,
  `exercise8_backwardBrownian_cov`, `exercise9_indepForwardBackward_boundary_deriv`,
  `exercise9_indepForwardBackward_cov`, `exercise10_coupledForwardBackward_cov_symm`,
  `exercise10_coupledForwardBackward_cov`, `exercise13_mixedGreen_decomp`,
  `exercise13_polyMotionGreen_cov`: Section 4.3 conditional Gaussian processes and Exercises 8, 9,
  10, 12, and 13 (Example 4.2–Example 4.4, `1note.tex:824-874, 911-917`).
-/

public section

namespace Papers.arxiv_2102_03306

open MeasureTheory ProbabilityTheory Set Real Matrix Filter
open scoped NNReal Topology

/-! ### 1. Section 1: Smoothing Spline Interpolation Dominance -/

/-- If $\hat\theta$ interpolates $\tilde\theta$ at the observation points $t_1, \dots, t_m$, any
pointwise data loss depending only on the vector $(\theta(t_1), \dots, \theta(t_m))$ takes the
same value at $\hat\theta$ and $\tilde\theta$ (`1note.tex:108-109`). -/
theorem pointwise_loss_eq_of_interpolates {m : ℕ} (t : Fin m → ℝ) (loss : (Fin m → ℝ) → ℝ)
    (thetaHat thetaTilde : ℝ → ℝ) (hInterp : ∀ i : Fin m, thetaHat (t i) = thetaTilde (t i)) :
    loss (fun i ↦ thetaHat (t i)) = loss (fun i ↦ thetaTilde (t i)) := by
  congr 1
  ext i
  exact hInterp i

/-- If $\hat\theta$ interpolates $\tilde\theta$ at the observation points $t_1, \dots, t_m$, their
sum-of-squared-errors data fidelity terms are equal (`1note.tex:108-109`). -/
theorem dataFidelity_eq_of_interpolates {m : ℕ} (t y : Fin m → ℝ)
    (thetaHat thetaTilde : ℝ → ℝ) (hInterp : ∀ i : Fin m, thetaHat (t i) = thetaTilde (t i)) :
    dataFidelity t y thetaHat = dataFidelity t y thetaTilde := by
  simp only [dataFidelity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hInterp i]

/-- Pointwise-interpolation dominance for the classical second-order smoothing spline problem
Eq. (1) (`1note.tex:106-109`): if $\hat\theta$ interpolates
$\tilde\theta$ at $t_1, \dots, t_m$ and has smaller or equal integrated squared second derivative,
then $\hat\theta$ achieves smaller or equal classical smoothing spline objective for
$\lambda \ge 0$. -/
theorem classicalSplineObjective_le_of_interpolates {m : ℕ} (t y : Fin m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (thetaHat thetaTilde : ℝ → ℝ)
    (hInterp : ∀ i : Fin m, thetaHat (t i) = thetaTilde (t i))
    (hRough :
      (∫ s in (0 : ℝ)..1, (deriv (deriv thetaHat) s) ^ 2) ≤
        ∫ s in (0 : ℝ)..1, (deriv (deriv thetaTilde) s) ^ 2) :
    classicalSplineObjective t y lam thetaHat ≤ classicalSplineObjective t y lam thetaTilde := by
  simp only [classicalSplineObjective_apply]
  have hData :
      (∑ i : Fin m, (y i - thetaHat (t i)) ^ 2) = ∑ i : Fin m, (y i - thetaTilde (t i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hInterp i]
  rw [hData]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hRough hlam) _

/-- Pointwise-interpolation dominance for the first-order penalized log-likelihood problem
Eq. (2) (`1note.tex:112`): if $\hat\theta$ interpolates $\tilde\theta$
at $t_1, \dots, t_m$ and has smaller or equal first-derivative roughness penalty, then $\hat\theta$
achieves smaller or equal penalized log-likelihood for $\lambda \ge 0$. -/
theorem penalizedLogLikelihood_le_of_interpolates {m : ℕ} (t y : Fin m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (thetaHat thetaTilde : ℝ → ℝ)
    (hInterp : ∀ i : Fin m, thetaHat (t i) = thetaTilde (t i))
    (hRough : roughnessPenalty thetaHat ≤ roughnessPenalty thetaTilde) :
    penalizedLogLikelihood t y lam thetaHat ≤ penalizedLogLikelihood t y lam thetaTilde := by
  simp only [penalizedLogLikelihood_apply]
  rw [dataFidelity_eq_of_interpolates t y thetaHat thetaTilde hInterp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hRough hlam) _

/-! ### 2. Section 3 & Section 3.1: Smoothing Splines and Calculus of Variations -/

/-- Algebraic relationship between the negative log-likelihood Eq. (21) and the penalized
log-likelihood Eq. (22) (`1note.tex:622-630`). -/
theorem negLogLikelihood_penalizedLogLikelihood_rel {m : ℕ} (t y : Fin m → ℝ)
    (theta : ℝ → ℝ) {sigmaSq : ℝ} (hSigma : sigmaSq ≠ 0) (lam : ℝ) :
    2 * sigmaSq * (negLogLikelihood t y theta sigmaSq - ((m : ℝ) / 2) * Real.log sigmaSq) +
        lam * roughnessPenalty theta =
      penalizedLogLikelihood t y lam theta := by
  simp only [negLogLikelihood_apply, penalizedLogLikelihood_apply]
  have h1 :
      2 * sigmaSq *
          (((m : ℝ) / 2) * Real.log sigmaSq + (1 / (2 * sigmaSq)) * dataFidelity t y theta -
            ((m : ℝ) / 2) * Real.log sigmaSq) =
        dataFidelity t y theta := by
    field_simp [hSigma]
    ring
  rw [h1]

/-- The first-derivative roughness penalty $P(\theta) = \int_0^1 (\theta'(s))^2\,\mathrm{d}s$ is
nonnegative (`1note.tex:626, 655`). -/
theorem roughnessPenalty_nonneg (theta : ℝ → ℝ) : 0 ≤ roughnessPenalty theta := by
  rw [roughnessPenalty_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg (deriv theta s)

/-- The zero function has zero roughness penalty (`1note.tex:655`). -/
theorem roughnessPenalty_zero : roughnessPenalty (fun _ ↦ 0) = 0 := by
  simp [roughnessPenalty_apply]

/-- Thus $\theta = 0$ minimizes `roughnessPenalty` over all functions (`1note.tex:655`). -/
theorem roughnessPenalty_zero_le (theta : ℝ → ℝ) :
    roughnessPenalty (fun _ ↦ 0) ≤ roughnessPenalty theta := by
  rw [roughnessPenalty_zero]
  exact roughnessPenalty_nonneg theta

/-- Exact quadratic expansion of `roughnessPenalty (fun s ↦ theta s + eps * h s)` in $\epsilon$
for $\mathcal{C}^1$ functions $\theta$ and $h$ (`1note.tex:647-649`). -/
theorem roughnessPenalty_add_smul {theta h : ℝ → ℝ} (hTheta : ContDiff ℝ 1 theta)
    (hH : ContDiff ℝ 1 h) (eps : ℝ) :
    roughnessPenalty (fun s ↦ theta s + eps * h s) =
      roughnessPenalty theta + eps * (2 * ∫ s in (0 : ℝ)..1, deriv theta s * deriv h s) +
        eps ^ 2 * roughnessPenalty h := by
  have hDiffTheta : Differentiable ℝ theta := hTheta.differentiable one_ne_zero
  have hDiffH : Differentiable ℝ h := hH.differentiable one_ne_zero
  have hContTheta' : Continuous (deriv theta) := hTheta.continuous_deriv le_rfl
  have hContH' : Continuous (deriv h) := hH.continuous_deriv le_rfl
  have hDeriv :
      ∀ s : ℝ,
        (deriv (fun u ↦ theta u + eps * h u) s) ^ 2 =
          (deriv theta s) ^ 2 + (2 * eps) * (deriv theta s * deriv h s) +
            eps ^ 2 * (deriv h s) ^ 2 := by
    intro s
    have hd1 : HasDerivAt theta (deriv theta s) s := (hDiffTheta s).hasDerivAt
    have hd2 : HasDerivAt (fun u ↦ eps * h u) (eps * deriv h s) s :=
      (hDiffH s).hasDerivAt.const_mul eps
    have hd : deriv (fun u ↦ theta u + eps * h u) s = deriv theta s + eps * deriv h s :=
      (hd1.add hd2).deriv
    rw [hd]
    ring
  simp only [roughnessPenalty_apply]
  simp_rw [hDeriv]
  have hInt1 : IntervalIntegrable (fun s ↦ (deriv theta s) ^ 2) volume 0 1 :=
    (hContTheta'.pow 2).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun s ↦ (2 * eps) * (deriv theta s * deriv h s)) volume 0 1 :=
    (continuous_const.mul (hContTheta'.mul hContH')).intervalIntegrable 0 1
  have hInt3 : IntervalIntegrable (fun s ↦ eps ^ 2 * (deriv h s) ^ 2) volume 0 1 :=
    (continuous_const.mul (hContH'.pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hInt1.add hInt2) hInt3,
    intervalIntegral.integral_add hInt1 hInt2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Gâteaux directional derivative of `roughnessPenalty` at $\epsilon = 0$ from Example 3.1
(`1note.tex:645-657`). -/
theorem hasDerivAt_roughnessPenalty {theta h : ℝ → ℝ} (hTheta : ContDiff ℝ 1 theta)
    (hH : ContDiff ℝ 1 h) :
    HasDerivAt (fun eps : ℝ ↦ roughnessPenalty (fun s ↦ theta s + eps * h s))
      (2 * ∫ s in (0 : ℝ)..1, deriv theta s * deriv h s) 0 := by
  have hEq :
      (fun eps : ℝ ↦ roughnessPenalty (fun s ↦ theta s + eps * h s)) =
        fun eps : ℝ ↦
          roughnessPenalty theta + eps * (2 * ∫ s in (0 : ℝ)..1, deriv theta s * deriv h s) +
            eps ^ 2 * roughnessPenalty h := by
    ext eps
    exact roughnessPenalty_add_smul hTheta hH eps
  rw [hEq]
  have hd1 :
      HasDerivAt
        (fun eps : ℝ ↦
          roughnessPenalty theta + eps * (2 * ∫ s in (0 : ℝ)..1, deriv theta s * deriv h s))
        (0 + 1 * (2 * ∫ s in (0 : ℝ)..1, deriv theta s * deriv h s)) 0 :=
    (hasDerivAt_const (0 : ℝ) (roughnessPenalty theta)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (2 * ∫ s in (0 : ℝ)..1, deriv theta s * deriv h s))
  have hd2 :
      HasDerivAt (fun eps : ℝ ↦ eps ^ 2 * roughnessPenalty h)
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * roughnessPenalty h) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (roughnessPenalty h))
  convert hd1.add hd2 using 1
  ring

/-- Integration-by-parts identity Eq. (24) (`1note.tex:653`) for
the directional derivative of the roughness penalty. -/
theorem roughness_gateaux_ibp {theta h : ℝ → ℝ} (hTheta : ContDiff ℝ 2 theta)
    (hH : ContDiff ℝ 1 h) :
    2 * (∫ s in (0 : ℝ)..1, deriv theta s * deriv h s) =
      2 * (deriv theta 1 * h 1 - deriv theta 0 * h 0) -
        2 * ∫ s in (0 : ℝ)..1, deriv (deriv theta) s * h s := by
  have hTheta1 : ContDiff ℝ 1 (deriv theta) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hTheta
    exact (contDiff_succ_iff_deriv.mp hTheta).2.2
  have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (deriv theta) (deriv (deriv theta) x) x :=
    fun x _ ↦ ((hTheta1.differentiable one_ne_zero) x).hasDerivAt
  have hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt h (deriv h x) x :=
    fun x _ ↦ ((hH.differentiable one_ne_zero) x).hasDerivAt
  have hu' : IntervalIntegrable (deriv (deriv theta)) volume 0 1 :=
    (hTheta1.continuous_deriv le_rfl).intervalIntegrable 0 1
  have hv' : IntervalIntegrable (deriv h) volume 0 1 :=
    (hH.continuous_deriv le_rfl).intervalIntegrable 0 1
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  linarith

/-- Integration-by-parts identity Eq. (24) expressed in terms of `laplaceOp`
(`-\partial_t^2 \theta`, `1note.tex:653-655`). -/
theorem roughness_gateaux_ibp_laplaceOp {theta h : ℝ → ℝ} (hTheta : ContDiff ℝ 2 theta)
    (hH : ContDiff ℝ 1 h) :
    2 * (∫ s in (0 : ℝ)..1, deriv theta s * deriv h s) =
      2 * (deriv theta 1 * h 1 - deriv theta 0 * h 0) +
        2 * ∫ s in (0 : ℝ)..1, laplaceOp theta s * h s := by
  rw [roughness_gateaux_ibp hTheta hH]
  have hInt :
      (∫ s in (0 : ℝ)..1, laplaceOp theta s * h s) =
        -∫ s in (0 : ℝ)..1, deriv (deriv theta) s * h s := by
    simp only [laplaceOp_apply, neg_mul]
    exact intervalIntegral.integral_neg
  linarith

/-- Under homogeneous Dirichlet boundary conditions $h(0) = h(1) = 0$, the boundary term in Eq. (24)
vanishes (`1note.tex:655`). -/
theorem roughness_gateaux_of_dirichlet {theta h : ℝ → ℝ} (hTheta : ContDiff ℝ 2 theta)
    (hH : ContDiff ℝ 1 h) (hDir : SatisfiesHomogeneousDirichlet h) :
    2 * (∫ s in (0 : ℝ)..1, deriv theta s * deriv h s) =
      2 * ∫ s in (0 : ℝ)..1, laplaceOp theta s * h s := by
  rw [satisfiesHomogeneousDirichlet_iff] at hDir
  rw [roughness_gateaux_ibp_laplaceOp hTheta hH, hDir.1, hDir.2]
  ring

/-- Under mixed boundary conditions $\theta(0) = \theta'(1) = 0$ and $h(0) = h'(1) = 0$, the
boundary term in Eq. (24) also vanishes (`1note.tex:653-667`). -/
theorem roughness_gateaux_of_mixed {theta h : ℝ → ℝ} (hTheta : ContDiff ℝ 2 theta)
    (hH : ContDiff ℝ 1 h) (hMixTheta : SatisfiesMixedBoundary theta)
    (hMixH : SatisfiesMixedBoundary h) :
    2 * (∫ s in (0 : ℝ)..1, deriv theta s * deriv h s) =
      2 * ∫ s in (0 : ℝ)..1, laplaceOp theta s * h s := by
  rw [satisfiesMixedBoundary_iff] at hMixTheta hMixH
  rw [roughness_gateaux_ibp_laplaceOp hTheta hH, hMixTheta.2, hMixH.1]
  ring

/-- Exact quadratic expansion of `dataFidelity t y (fun s ↦ theta s + eps * h s)` in $\epsilon$
(`1note.tex:660-661`). -/
theorem dataFidelity_add_smul {m : ℕ} (t y : Fin m → ℝ) (theta h : ℝ → ℝ) (eps : ℝ) :
    dataFidelity t y (fun s ↦ theta s + eps * h s) =
      dataFidelity t y theta + eps * (-2 * ∑ i : Fin m, (y i - theta (t i)) * h (t i)) +
        eps ^ 2 * ∑ i : Fin m, h (t i) ^ 2 := by
  simp only [dataFidelity_apply]
  have hTerm :
      ∀ i : Fin m,
        (y i - (theta (t i) + eps * h (t i))) ^ 2 =
          (y i - theta (t i)) ^ 2 + (-2 * eps) * ((y i - theta (t i)) * h (t i)) +
            eps ^ 2 * h (t i) ^ 2 := by
    intro i
    ring
  simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Gâteaux directional derivative of the data fidelity term at $\epsilon = 0$
(`1note.tex:660-661`). -/
theorem hasDerivAt_dataFidelity {m : ℕ} (t y : Fin m → ℝ) (theta h : ℝ → ℝ) :
    HasDerivAt (fun eps : ℝ ↦ dataFidelity t y (fun s ↦ theta s + eps * h s))
      (-2 * ∑ i : Fin m, (y i - theta (t i)) * h (t i)) 0 := by
  have hEq :
      (fun eps : ℝ ↦ dataFidelity t y (fun s ↦ theta s + eps * h s)) =
        fun eps : ℝ ↦
          dataFidelity t y theta + eps * (-2 * ∑ i : Fin m, (y i - theta (t i)) * h (t i)) +
            eps ^ 2 * ∑ i : Fin m, h (t i) ^ 2 := by
    ext eps
    exact dataFidelity_add_smul t y theta h eps
  rw [hEq]
  have hd1 :
      HasDerivAt
        (fun eps : ℝ ↦
          dataFidelity t y theta + eps * (-2 * ∑ i : Fin m, (y i - theta (t i)) * h (t i)))
        (0 + 1 * (-2 * ∑ i : Fin m, (y i - theta (t i)) * h (t i))) 0 :=
    (hasDerivAt_const (0 : ℝ) (dataFidelity t y theta)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (-2 * ∑ i : Fin m, (y i - theta (t i)) * h (t i)))
  have hd2 :
      HasDerivAt (fun eps : ℝ ↦ eps ^ 2 * ∑ i : Fin m, h (t i) ^ 2)
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * ∑ i : Fin m, h (t i) ^ 2) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∑ i : Fin m, h (t i) ^ 2))
  convert hd1.add hd2 using 1
  ring

/-- Gâteaux directional derivative of the penalized log-likelihood functional Eq. (22)
under homogeneous Dirichlet boundary conditions on $h$ (`1note.tex:667-670`). -/
theorem hasDerivAt_penalizedLogLikelihood_of_dirichlet {m : ℕ} (t y : Fin m → ℝ) (lam : ℝ)
    {theta h : ℝ → ℝ} (hTheta : ContDiff ℝ 2 theta) (hH : ContDiff ℝ 1 h)
    (hDir : SatisfiesHomogeneousDirichlet h) :
    HasDerivAt (fun eps : ℝ ↦ penalizedLogLikelihood t y lam (fun s ↦ theta s + eps * h s))
      (-2 * (∑ i : Fin m, (y i - theta (t i)) * h (t i)) +
        2 * lam * ∫ s in (0 : ℝ)..1, laplaceOp theta s * h s) 0 := by
  have hTheta1 : ContDiff ℝ 1 theta := hTheta.of_le one_le_two
  simp only [penalizedLogLikelihood_apply]
  have hdData := hasDerivAt_dataFidelity t y theta h
  have hdRough := (hasDerivAt_roughnessPenalty hTheta1 hH).const_mul lam
  rw [roughness_gateaux_of_dirichlet hTheta hH hDir] at hdRough
  convert hdData.add hdRough using 1
  ring

/-- Equivalence between the stationarity equation at observation point $t_i$ (`1note.tex:681`) and
the $i$-th equation of the linear system Eq. (25) (`1note.tex:685`). -/
theorem coef_stationarity_iff_system {m : ℕ} (G : ℝ → ℝ → ℝ) (t y c : Fin m → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (i : Fin m) :
    (1 / lam) * (y i - ∑ j : Fin m, c j * G (t j) (t i)) = c i ↔
      (∑ j : Fin m, c j * (G (t j) (t i) + lam * if j = i then 1 else 0)) = y i := by
  have hSum :
      (∑ j : Fin m, c j * (G (t j) (t i) + lam * if j = i then 1 else 0)) =
        (∑ j : Fin m, c j * G (t j) (t i)) + lam * c i := by
    simp [mul_add, Finset.sum_add_distrib, mul_ite, mul_comm]
  rw [hSum, div_mul_eq_mul_div, one_mul, div_eq_iff hlam]
  constructor <;> intro h <;> linarith

/-- For a symmetric Green's function kernel $\mathcal{G}$, the linear system Eq. (25)
(`1note.tex:685`) is equivalent to the matrix equation
$(G + \lambda I_m)\boldsymbol{c} = \boldsymbol{y}$ (`1note.tex:697-701`). -/
theorem coef_system_iff_matrix_eq {m : ℕ} {G : ℝ → ℝ → ℝ} (hSymm : ∀ u v, G u v = G v u)
    (t y c : Fin m → ℝ) (lam : ℝ) :
    (∀ i : Fin m,
        (∑ j : Fin m, c j * (G (t j) (t i) + lam * if j = i then 1 else 0)) = y i) ↔
      (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ c = y := by
  rw [funext_iff (f := (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ c) (g := y)]
  refine forall_congr' fun i ↦ ?_
  simp only [mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, greenMatrix_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hRow :
      (∑ j : Fin m, c j * (G (t j) (t i) + if j = i then lam else 0)) =
        ∑ j : Fin m, (G (t i) (t j) + if i = j then lam else 0) * c j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp [mul_comm]
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij, hSymm (t j) (t i), mul_comm]
  rw [hRow]

/-- If the Green's matrix $G$ is positive semidefinite and $\lambda > 0$, then $G + \lambda I_m$ is
positive definite (`1note.tex:701-703`). -/
theorem greenMatrix_add_smul_one_posDef {m : ℕ} {G : ℝ → ℝ → ℝ} {t : Fin m → ℝ}
    (hG : (greenMatrix G t).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
  ((Matrix.PosDef.one (n := Fin m) (R := ℝ)).smul hlam).posSemidef_add hG

/-- If the Green's matrix $G$ is positive semidefinite and $\lambda > 0$, then $G + \lambda I_m$
has positive determinant and is nonsingular (`1note.tex:701`). -/
theorem isUnit_det_greenMatrix_add_smul_one {m : ℕ} {G : ℝ → ℝ → ℝ} {t : Fin m → ℝ}
    (hG : (greenMatrix G t).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
  isUnit_iff_ne_zero.mpr (greenMatrix_add_smul_one_posDef hG hlam).det_pos.ne'

/-- When $G$ is positive semidefinite and $\lambda > 0$, $\boldsymbol{c} = (G + \lambda I_m)^{-1}
\boldsymbol{y}$ (`smoothingSplineCoeffs`) is the unique solution to
$(G + \lambda I_m)\boldsymbol{c} = \boldsymbol{y}$ (`1note.tex:701`). -/
theorem smoothingSplineCoeffs_unique_sol {m : ℕ} {G : ℝ → ℝ → ℝ} {t : Fin m → ℝ}
    (hG : (greenMatrix G t).PosSemidef) (y c : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ c = y ↔
      c = smoothingSplineCoeffs G t y lam := by
  have hDet : IsUnit (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
    isUnit_det_greenMatrix_add_smul_one hG hlam
  rw [smoothingSplineCoeffs_def]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, one_mulVec]

/-- Expansion of `smoothingSplineEstimator` as $\sum_{i=1}^m c_i \mathcal{G}(t_i, u)$
(`1note.tex:677, 714`). -/
theorem smoothingSplineEstimator_sum_eq {m : ℕ} (G : ℝ → ℝ → ℝ) (t y : Fin m → ℝ) (lam : ℝ)
    (u : ℝ) :
    smoothingSplineEstimator G t y lam u =
      ∑ i : Fin m, smoothingSplineCoeffs G t y lam i * G (t i) u := by
  simp only [smoothingSplineEstimator_apply, dotProduct, greenEvalVec_apply, mul_comm]

/-- Evaluation of the smoothing spline estimator at all observation points yields the fitted vector
$G (G + \lambda I_m)^{-1}\boldsymbol{y}$ (`1note.tex:718-722`). -/
theorem smoothingSplineEstimator_fittedVec {m : ℕ} {G : ℝ → ℝ → ℝ} (hSymm : ∀ u v, G u v = G v u)
    (t y : Fin m → ℝ) (lam : ℝ) :
    (fun i : Fin m ↦ smoothingSplineEstimator G t y lam (t i)) =
      greenMatrix G t *ᵥ
        ((greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ y) := by
  ext i
  simp only [smoothingSplineEstimator_apply, smoothingSplineCoeffs_def, mulVec, dotProduct,
    greenEvalVec_apply, greenMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hSymm (t j) (t i)]

/-- Euler–Lagrange stationarity of `smoothingSplineEstimator` (`1note.tex:667-723`): if
$\mathcal{G}$ is an integral Green's function for $-\partial_t^2$ on $\mathscr{H}$ over $[0, 1]$,
the Green's matrix $G$ is positive semidefinite, and $\lambda > 0$, then the smoothing spline
estimator $\hat\theta(s) = \sum_{i=1}^m c_i \mathcal{G}(t_i, s)$ satisfies the stationarity
condition $-2\sum_{i=1}^m (y_i - \hat\theta(t_i)) h(t_i) + 2\lambda\int_0^1 \hat\theta(s)
(-\partial_s^2 h(s))\,\mathrm{d}s = 0$ for every test function $h \in \mathscr{H}$. -/
theorem smoothingSplineEstimator_eulerLagrange_stationary {m : ℕ} {G : ℝ → ℝ → ℝ}
    {H : Set (ℝ → ℝ)} (hGreen : IsGreenFunctionOn G H) {t : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (hG : (greenMatrix G t).PosSemidef) (y : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {h : ℝ → ℝ} (hh : h ∈ H)
    (hInt : ∀ i : Fin m,
      IntervalIntegrable (fun s ↦ G (t i) s * laplaceOp h s) volume 0 1) :
    -2 * (∑ i : Fin m, (y i - smoothingSplineEstimator G t y lam (t i)) * h (t i)) +
      2 * lam * (∫ s in (0 : ℝ)..1, smoothingSplineEstimator G t y lam s * laplaceOp h s) = 0 := by
  rw [isGreenFunctionOn_def] at hGreen
  rcases hGreen with ⟨hSymm, hRepro⟩
  set c : Fin m → ℝ := smoothingSplineCoeffs G t y lam
  have hSys : (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ c = y :=
    (smoothingSplineCoeffs_unique_sol hG y c hlam).mpr rfl
  have hResid : ∀ i : Fin m, y i - smoothingSplineEstimator G t y lam (t i) = lam * c i := by
    intro i
    have hi : ((greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ c) i = y i :=
      congr_fun hSys i
    simp only [mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, greenMatrix_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    have hFit :
        smoothingSplineEstimator G t y lam (t i) = ∑ j : Fin m, G (t i) (t j) * c j := by
      rw [smoothingSplineEstimator_sum_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSymm (t j) (ht j) (t i) (ht i), mul_comm]
    linarith
  have hIntegrand :
      (fun s ↦ smoothingSplineEstimator G t y lam s * laplaceOp h s) =
        fun s ↦ ∑ i : Fin m, c i * (G (t i) s * laplaceOp h s) := by
    ext s
    rw [smoothingSplineEstimator_sum_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hIntegral :
      (∫ s in (0 : ℝ)..1, smoothingSplineEstimator G t y lam s * laplaceOp h s) =
        ∑ i : Fin m, c i * h (t i) := by
    rw [hIntegrand, intervalIntegral.integral_finsetSum fun i _ ↦ (hInt i).const_mul (c i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hRepro h hh (t i) (ht i)]
  have hDataSum :
      (∑ i : Fin m, (y i - smoothingSplineEstimator G t y lam (t i)) * h (t i)) =
        lam * ∑ i : Fin m, c i * h (t i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hResid i, mul_assoc]
  rw [hDataSum, hIntegral]
  ring

private theorem intervalIntegrable_ite_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ ↦ if x ≤ c then (1 : ℝ) else 0) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ c then (1 : ℝ) else 0) volume 0 c := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
    rw [uIoc_of_le hc.1] at hx
    simp [hx.2]
  have h2 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ c then (1 : ℝ) else 0) volume c 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
    rw [uIoc_of_le hc.2] at hx
    simp [not_le_of_gt hx.1]
  exact h1.trans h2

private theorem integral_ite_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, if x ≤ c then (1 : ℝ) else 0) = c := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ c then (1 : ℝ) else 0) volume 0 c :=
    (intervalIntegrable_ite_le hc).mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hc.1 hc.2))
  have h2 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ c then (1 : ℝ) else 0) volume c 1 :=
    (intervalIntegrable_ite_le hc).mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hc.1 hc.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hInt1 : (∫ x in (0 : ℝ)..c, if x ≤ c then (1 : ℝ) else 0) = c := by
    have hEq :
        (∫ x in (0 : ℝ)..c, if x ≤ c then (1 : ℝ) else 0) = ∫ _ in (0 : ℝ)..c, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le hc.1] at hx
      simp [hx.2]
    rw [hEq]
    simp
  have hInt2 : (∫ x in c..1, if x ≤ c then (1 : ℝ) else 0) = 0 := by
    have hEq :
        (∫ x in c..1, if x ≤ c then (1 : ℝ) else 0) = ∫ _ in c..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le hc.2] at hx
      simp [not_le_of_gt hx.1]
    rw [hEq]
    simp
  rw [hInt1, hInt2, add_zero]

private theorem posSemidef_of_integral_gram {m : ℕ} {G : ℝ → ℝ → ℝ} {t : Fin m → ℝ}
    (f : Fin m → ℝ → ℝ) (hSymm : ∀ i j : Fin m, G (t i) (t j) = G (t j) (t i))
    (hInt : ∀ i j : Fin m, IntervalIntegrable (fun x ↦ f i x * f j x) volume 0 1)
    (hRep : ∀ i j : Fin m, G (t i) (t j) = ∫ x in (0 : ℝ)..1, f i x * f j x) :
    (greenMatrix G t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, greenMatrix_apply]
    exact hSymm j i
  · simp only [star_trivial, dotProduct, mulVec, greenMatrix_apply]
    have hQuad :
        (∑ i : Fin m, v i * ∑ j : Fin m, G (t i) (t j) * v j) =
          ∫ x in (0 : ℝ)..1, (∑ i : Fin m, v i * f i x) ^ 2 := by
      have hSq :
          ∀ x : ℝ,
            (∑ i : Fin m, v i * f i x) ^ 2 =
              ∑ i : Fin m, ∑ j : Fin m, (v i * v j) * (f i x * f j x) := by
        intro x
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hSq]
      have hIntRow :
          ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun x ↦ ∑ j : Fin m, (v i * v j) * (f i x * f j x))
              volume 0 1 := fun i _ ↦ by
        have hFun :
            (fun x ↦ ∑ j : Fin m, (v i * v j) * (f i x * f j x)) =
              ∑ j : Fin m, fun x ↦ (v i * v j) * (f i x * f j x) := by
          ext x
          simp
        rw [hFun]
        exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hInt i j).const_mul (v i * v j)
      rw [intervalIntegral.integral_finsetSum hIntRow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hInt i j).const_mul (v i * v j),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← hRep i j]
      ring
    rw [hQuad]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _

private theorem posSemidef_of_rank_one {m : ℕ} {G : ℝ → ℝ → ℝ} {t : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (phi : ℝ → ℝ)
    (hRep : ∀ i j : Fin m, G (t i) (t j) = c * (phi (t i) * phi (t j))) :
    (greenMatrix G t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, greenMatrix_apply, hRep]
    ring
  · simp only [star_trivial, dotProduct, mulVec, greenMatrix_apply]
    have hQuad :
        (∑ i : Fin m, v i * ∑ j : Fin m, G (t i) (t j) * v j) =
          c * (∑ i : Fin m, v i * phi (t i)) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hRep i j]
      ring
    rw [hQuad]
    exact mul_nonneg hc (sq_nonneg _)

/-- For evaluation points $t_1, \dots, t_m \in [0, 1]$, the Green's matrix of the mixed-boundary
Green's function $\mathcal{G}(s, t) = \min(s, t)$ is positive semidefinite (`1note.tex:701-703`). -/
theorem greenMatrix_mixedGreen_posSemidef {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) :
    (greenMatrix mixedGreen t).PosSemidef := by
  have hProd (a b x : ℝ) :
      (if x ≤ a then (1 : ℝ) else 0) * (if x ≤ b then (1 : ℝ) else 0) =
        if x ≤ min a b then (1 : ℝ) else 0 := by
    by_cases ha : x ≤ a <;> by_cases hb : x ≤ b <;> simp [ha, hb, le_min_iff]
  have hMinMem (i j : Fin m) : min (t i) (t j) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (ht i).1 (ht j).1, min_le_of_left_le (ht i).2⟩
  refine posSemidef_of_integral_gram (fun i x ↦ if x ≤ t i then (1 : ℝ) else 0)
    (fun i j ↦ mixedGreen_comm (t i) (t j)) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp_rw [hProd]
    exact intervalIntegrable_ite_le (hMinMem i j)
  · simp_rw [hProd, mixedGreen_apply]
    exact (integral_ite_le (hMinMem i j)).symm

/-- For evaluation points $t_1, \dots, t_m \in [0, 1]$, the Green's matrix of the homogeneous
Dirichlet Green's function $\mathcal{G}(s, t) = \min(s, t) - s t$ is positive semidefinite
(`1note.tex:701-703`). -/
theorem greenMatrix_dirichletGreen_posSemidef {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) :
    (greenMatrix dirichletGreen t).PosSemidef := by
  have hExpand (a b x : ℝ) :
      ((if x ≤ a then (1 : ℝ) else 0) - a) * ((if x ≤ b then (1 : ℝ) else 0) - b) =
        (if x ≤ min a b then (1 : ℝ) else 0) - b * (if x ≤ a then (1 : ℝ) else 0) -
          a * (if x ≤ b then (1 : ℝ) else 0) + a * b := by
    by_cases ha : x ≤ a <;> by_cases hb : x ≤ b <;> simp [ha, hb, le_min_iff] <;> ring
  have hMinMem (i j : Fin m) : min (t i) (t j) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (ht i).1 (ht j).1, min_le_of_left_le (ht i).2⟩
  refine posSemidef_of_integral_gram (fun i x ↦ (if x ≤ t i then (1 : ℝ) else 0) - t i)
    (fun i j ↦ dirichletGreen_comm (t i) (t j)) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp_rw [hExpand]
    exact (((intervalIntegrable_ite_le (hMinMem i j)).sub
      ((intervalIntegrable_ite_le (ht i)).const_mul (t j))).sub
      ((intervalIntegrable_ite_le (ht j)).const_mul (t i))).add intervalIntegrable_const
  · simp_rw [hExpand]
    have h1 := intervalIntegrable_ite_le (hMinMem i j)
    have h2 := (intervalIntegrable_ite_le (ht i)).const_mul (t j)
    have h3 := (intervalIntegrable_ite_le (ht j)).const_mul (t i)
    have h4 : IntervalIntegrable (fun _ : ℝ ↦ t i * t j) volume 0 1 := intervalIntegrable_const
    rw [intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
      intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_ite_le (hMinMem i j), integral_ite_le (ht i), integral_ite_le (ht j),
      intervalIntegral.integral_const, smul_eq_mul, dirichletGreen_apply]
    ring

/-- The Green's matrix of the rank-one polynomial motion Green's function
$\mathcal{G}(s, t) = \frac{3}{4}(s - 2)s(t - 2)t$ is positive semidefinite for any evaluation
points (`1note.tex:579, 701-703`). -/
theorem greenMatrix_polyMotionGreen_posSemidef {m : ℕ} (t : Fin m → ℝ) :
    (greenMatrix polyMotionGreen t).PosSemidef := by
  refine posSemidef_of_rank_one (c := (3 / 4 : ℝ)) (by norm_num) (fun u ↦ (u - 2) * u) ?_
  intro i j
  rw [polyMotionGreen_apply]
  ring

/-- The Green's matrix of the rank-one polynomial bridge Green's function
$\mathcal{G}(s, t) = 3 s(1 - s)t(1 - t)$ is positive semidefinite for any evaluation points
(`1note.tex:607, 701-703`). -/
theorem greenMatrix_polyBridgeGreen_posSemidef {m : ℕ} (t : Fin m → ℝ) :
    (greenMatrix polyBridgeGreen t).PosSemidef := by
  refine posSemidef_of_rank_one (c := (3 : ℝ)) (by norm_num) (fun u ↦ u * (1 - u)) ?_
  intro i j
  rw [polyBridgeGreen_apply]
  ring

/-- For evaluation points $t_1, \dots, t_m \in [0, 1]$ and $\lambda > 0$, the regularized
Dirichlet Green's matrix $G + \lambda I_m$ is positive definite (`1note.tex:701-703`). -/
theorem dirichletGreen_add_smul_one_posDef {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam) :
    (greenMatrix dirichletGreen t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
  greenMatrix_add_smul_one_posDef (greenMatrix_dirichletGreen_posSemidef ht) hlam

/-- For evaluation points $t_1, \dots, t_m \in [0, 1]$ and $\lambda > 0$, the regularized
mixed-boundary Green's matrix $G + \lambda I_m$ is positive definite (`1note.tex:701-703`). -/
theorem mixedGreen_add_smul_one_posDef {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam) :
    (greenMatrix mixedGreen t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
  greenMatrix_add_smul_one_posDef (greenMatrix_mixedGreen_posSemidef ht) hlam

/-- Uniqueness of smoothing spline coefficients for the homogeneous Dirichlet Green's function on
$[0, 1]$ with $\lambda > 0$ (`1note.tex:701`). -/
theorem dirichletGreen_smoothingSplineCoeffs_unique_sol {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (y c : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (greenMatrix dirichletGreen t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ c = y ↔
      c = smoothingSplineCoeffs dirichletGreen t y lam :=
  smoothingSplineCoeffs_unique_sol (greenMatrix_dirichletGreen_posSemidef ht) y c hlam

/-- Uniqueness of smoothing spline coefficients for the mixed-boundary Green's function on $[0, 1]$
with $\lambda > 0$ (`1note.tex:701`). -/
theorem mixedGreen_smoothingSplineCoeffs_unique_sol {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (y c : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (greenMatrix mixedGreen t + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ c = y ↔
      c = smoothingSplineCoeffs mixedGreen t y lam :=
  smoothingSplineCoeffs_unique_sol (greenMatrix_mixedGreen_posSemidef ht) y c hlam

/-! ### 3. Section 4.1: Brownian Motion on `ProbabilityTheory.IsPreBrownianReal` -/

/-- A pre-Brownian motion satisfies $B_0 = 0$ almost surely (`1note.tex:729`). -/
theorem brownian_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, B 0 ω = 0 :=
  hB.eval_zero_ae_eq_zero

/-- A pre-Brownian motion has independent increments (`1note.tex:730-733`). -/
theorem brownian_hasIndepIncrements {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) :
    HasIndepIncrements B P :=
  hB.hasIndepIncrements

/-- Increments $B_s - B_t$ of a pre-Brownian motion follow $\mathcal{N}(0, |s - t|)$
(`1note.tex:730-733`). -/
theorem brownian_hasLaw_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    HasLaw (B s - B t) (gaussianReal 0 (nndist s.1 t.1)) P :=
  hB.hasLaw_sub s t

/-- A pre-Brownian motion is a zero-mean process: $\mathbb{E}[B_t] = 0$ for all $t \ge 0$
(`1note.tex:737`). -/
theorem brownian_mean_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    P[B t] = 0 :=
  hB.integral_eval t

/-- For $s \le t$, the increment $B_t - B_s$ has zero covariance with $B_s$ (`1note.tex:745`). -/
theorem brownian_cov_increment_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    cov[B s, B t - B s; P] = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [covariance_sub_right ((hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two)
      ((hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two)
      ((hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two),
    hB.covariance_eval, hB.covariance_eval, min_eq_left hst, min_self, sub_self]

/-- The variance/self-covariance of $B_s$ is $\mathrm{Cov}[B_s, B_s] = s$ (`1note.tex:745`). -/
theorem brownian_cov_self {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (s : ℝ≥0) :
    cov[B s, B s; P] = (s : ℝ) := by
  rw [hB.covariance_eval, min_self]

/-- Increment decomposition of the Brownian motion covariance for $s \le t$:
$\mathrm{Cov}[B_s, B_t] = \mathrm{Cov}[B_s, B_t - B_s] + \mathrm{Cov}[B_s, B_s] = s$
(`1note.tex:743-746`). -/
theorem brownian_cov_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    cov[B s, B t; P] = cov[B s, B t - B s; P] + cov[B s, B s; P] ∧
      cov[B s, B t; P] = (s : ℝ) := by
  rw [brownian_cov_increment_zero hB hst, brownian_cov_self hB s, zero_add, hB.covariance_eval,
    min_eq_left hst]
  exact ⟨rfl, rfl⟩

/-- The covariance function of Brownian motion equals the mixed-boundary Green's function
$\mathcal{G}(s, t) = \min(s, t)$ for the Laplace operator (Example 2.7, Eq. (9),
`1note.tex:749-751`). -/
theorem brownian_cov_eq_mixedGreen {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    cov[B s, B t; P] = mixedGreen (s : ℝ) (t : ℝ) := by
  rw [hB.covariance_eval, mixedGreen_apply]
  rfl

/-! ### 4. Example 4.1 & Exercise 7: The Brownian Bridge -/

/-- For $0 \le s \le t \le 1$, the $3 \times 3$ covariance matrix of $(x(s), x(t), x(1))$ for
Brownian motion is $\begin{pmatrix} s & s & s \\ s & t & t \\ s & t & 1 \end{pmatrix}$
(Example 4.1, `1note.tex:756-760`). -/
theorem brownian_threePoint_greenMatrix {s t : ℝ} (hst : s ≤ t) (ht1 : t ≤ 1) :
    greenMatrix mixedGreen ![s, t, 1] =
      Matrix.of ![![s, s, s], ![s, t, t], ![s, t, 1]] := by
  have hs1 : s ≤ 1 := hst.trans ht1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [greenMatrix_apply, mixedGreen_apply, hst, ht1, hs1]

/-- Conditioning $(x(s), x(t))$ on $x(1) = 0$ via `schurCondMean` yields zero conditional mean
(Example 4.1, `1note.tex:777`). -/
theorem brownianBridge_schurCondMean (s t : ℝ) :
    schurCondMean (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ)
      (Matrix.of ![![s], ![t]]) (Matrix.of ![![(1 : ℝ)]]) (0 : Fin 1 → ℝ) = 0 := by
  simp [schurCondMean_apply]

/-- Conditioning $(x(s), x(t))$ on $x(1) = 0$ via `schurCondCov` yields the Brownian bridge
covariance matrix $\begin{pmatrix} s - s^2 & s - s t \\ s - s t & t - t^2 \end{pmatrix}$, which
equals `greenMatrix dirichletGreen ![s, t]` for $s \le t$ (Example 4.1, `1note.tex:778-784`). -/
theorem brownianBridge_schurCondCov {s t : ℝ} (hst : s ≤ t) :
    schurCondCov (Matrix.of ![![s, s], ![s, t]]) (Matrix.of ![![s], ![t]])
        (Matrix.of ![![s, t]]) (Matrix.of ![![(1 : ℝ)]]) =
      Matrix.of ![![s - s ^ 2, s - s * t], ![s - s * t, t - t ^ 2]] ∧
    Matrix.of ![![s - s ^ 2, s - s * t], ![s - s * t, t - t ^ 2]] =
      greenMatrix dirichletGreen ![s, t] := by
  have hOne : Matrix.of ![![(1 : ℝ)]] = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  constructor
  · rw [schurCondCov_apply, hOne, inv_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, mul_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [greenMatrix_apply, dirichletGreen_apply, hst, sq, mul_comm]

/-- Exercise 7 (`1note.tex:910`): The tied-down Brownian bridge process
$\tilde{x}(t) = B_t - t B_1$ has mean zero. -/
theorem exercise7_tiedDownBrownian_mean {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    P[fun ω ↦ B t ω - (t : ℝ) * B 1 ω] = 0 := by
  rw [integral_sub (hB.integrable_eval t) ((hB.integrable_eval 1).const_mul (t : ℝ)),
    integral_const_mul, hB.integral_eval t, hB.integral_eval 1, mul_zero, sub_zero]

/-- Exercise 7 (`1note.tex:910`): For $s, t \in [0, 1]$, the tied-down process
$\tilde{x}(t) = B_t - t B_1$ has covariance function $\min(s, t) - s t = \text{dirichletGreen } s t$
(hence $\tilde{x}$ is a Brownian bridge). -/
theorem exercise7_tiedDownBrownian_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1) :
    cov[fun ω ↦ B s ω - (s : ℝ) * B 1 ω, fun ω ↦ B t ω - (t : ℝ) * B 1 ω; P] =
      dirichletGreen (s : ℝ) (t : ℝ) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hLp (u : ℝ≥0) : MemLp (B u) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  rw [covariance_fun_sub_fun_sub (hLp s) ((hLp 1).const_mul (s : ℝ))
      (hLp t) ((hLp 1).const_mul (t : ℝ)),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, hB.covariance_eval s t, hB.covariance_eval s 1,
    hB.covariance_eval 1 t, hB.covariance_eval 1 1, min_eq_left hs, min_eq_right ht, min_self,
    NNReal.coe_min, NNReal.coe_one, dirichletGreen_apply]
  ring

/-! ### 5. Section 4.2 & Exercise 11: Gaussian Priors and MAP Estimation -/

private theorem matrix_inv_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hA : IsUnit A.det
    · have h := Matrix.inv_smul' A (Units.mk0 c hc) hA
      simpa only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] using h
    · have hAdet : A.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hA
      have hcA : ¬IsUnit (c • A).det := by
        rw [Matrix.det_smul, hAdet, mul_zero]
        exact not_isUnit_zero
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hA,
        Matrix.nonsing_inv_apply_not_isUnit _ hcA, smul_zero]

/-- From the joint covariance blocks $\Sigma_{yy} = \sigma^2\tau^2 G(\boldsymbol{t}, \boldsymbol{t})
+ \sigma^2 I_m$ and $\Sigma_{\theta y} = \sigma^2\tau^2 G(\boldsymbol{s}, \boldsymbol{t})$, the
conditional expectation `schurCondMean` equals `mapEstimator G s t y tau`
(Eq. (27), `1note.tex:813-820`). -/
theorem schurCondMean_eq_mapEstimator {l m : ℕ} (G : ℝ → ℝ → ℝ) (s : Fin l → ℝ)
    (t y : Fin m → ℝ) {sigma tau : ℝ} (hSigma : sigma ≠ 0) (hTau : tau ≠ 0) :
    schurCondMean (0 : Fin l → ℝ) (0 : Fin m → ℝ)
        ((sigma ^ 2 * tau ^ 2) • greenCrossMatrix G s t)
        ((sigma ^ 2 * tau ^ 2) • greenMatrix G t +
          (sigma ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) y =
      mapEstimator G s t y tau := by
  have hc : sigma ^ 2 * tau ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hSigma) (pow_ne_zero 2 hTau)
  have hFactor :
      (sigma ^ 2 * tau ^ 2) • greenMatrix G t + (sigma ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) =
        (sigma ^ 2 * tau ^ 2) •
          (greenMatrix G t + (tau ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [smul_add, smul_smul, mul_inv_cancel_right₀ (pow_ne_zero 2 hTau)]
  rw [schurCondMean_apply, mapEstimator_apply, zero_add, sub_zero, hFactor,
    matrix_inv_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hc, one_smul, mulVec_mulVec]

/-- Bayesian-spline equivalence (`1note.tex:822`): for symmetric $\mathcal{G}$ and
$\lambda = \tau^{-2}$, the MAP estimator evaluated at $s_i$ coincides with the smoothing spline
estimator `smoothingSplineEstimator G t y (tau ^ 2)⁻¹ (s i)`. -/
theorem mapEstimator_eq_smoothingSplineEstimator {l m : ℕ} {G : ℝ → ℝ → ℝ}
    (hSymm : ∀ u v, G u v = G v u) (s : Fin l → ℝ) (t y : Fin m → ℝ) (tau : ℝ) (i : Fin l) :
    mapEstimator G s t y tau i = smoothingSplineEstimator G t y (tau ^ 2)⁻¹ (s i) := by
  simp only [mapEstimator_apply, smoothingSplineEstimator_apply, smoothingSplineCoeffs_def,
    mulVec, dotProduct, greenCrossMatrix_apply, greenEvalVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hSymm (s i) (t j)]

/-- Exercise 11 (`1note.tex:915`): For a positive-definite precision matrix $Q$, the posterior
quadratic form $(x - \mu_{\mathrm{post}})^\top Q (x - \mu_{\mathrm{post}})$ is nonnegative and
vanishes if and only if $x = \mu_{\mathrm{post}}$. -/
theorem exercise11_posteriorQuadratic_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (muPost x : Fin n → ℝ) :
    0 ≤ (x - muPost) ⬝ᵥ (Q *ᵥ (x - muPost)) ∧
      ((x - muPost) ⬝ᵥ (Q *ᵥ (x - muPost)) = 0 ↔ x = muPost) := by
  refine ⟨hQ.posSemidef.dotProduct_mulVec_nonneg (x - muPost), ?_⟩
  constructor
  · intro hZero
    by_contra hNe
    have hPos : 0 < (x - muPost) ⬝ᵥ (Q *ᵥ (x - muPost)) :=
      hQ.dotProduct_mulVec_pos (sub_ne_zero.mpr hNe)
    linarith
  · rintro rfl
    simp

/-- Exercise 11 (`1note.tex:915`): The unnormalized Gaussian posterior density
$\exp(-\frac{1}{2}(x - \mu_{\mathrm{post}})^\top Q (x - \mu_{\mathrm{post}}))$ is uniquely
maximized at the conditional expectation $x = \mu_{\mathrm{post}}$. -/
theorem exercise11_posteriorDensity_le_at_mean {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (muPost x : Fin n → ℝ) :
    Real.exp (-(1 / 2 : ℝ) * ((x - muPost) ⬝ᵥ (Q *ᵥ (x - muPost)))) ≤ 1 ∧
      (Real.exp (-(1 / 2 : ℝ) * ((x - muPost) ⬝ᵥ (Q *ᵥ (x - muPost)))) = 1 ↔ x = muPost) := by
  have hQuad := exercise11_posteriorQuadratic_nonneg hQ muPost x
  have hArgNonpos : -(1 / 2 : ℝ) * ((x - muPost) ⬝ᵥ (Q *ᵥ (x - muPost))) ≤ 0 := by
    linarith [hQuad.1]
  refine ⟨Real.exp_le_one_iff.mpr hArgNonpos, ?_⟩
  rw [Real.exp_eq_one_iff, mul_eq_zero, hQuad.2]
  constructor
  · rintro (h | h)
    · norm_num at h
    · exact h
  · exact Or.inr

/-! ### 6. Section 4.3 & Exercises 8–10, 12, 13: Conditional Gaussian Processes -/

/-- Example 4.2 (`1note.tex:827-852`): Applying `schurCondCov` to the
partitioned covariance matrix of $(x(s), x(t), (x(1) - x(1 - \epsilon)) / \epsilon)$ yields
`neumannCondCovMatrix G eps s t`, provided $\epsilon \neq 0$ and the variance denominator
$\mathcal{G}(1, 1) + \mathcal{G}(1 - \epsilon, 1 - \epsilon) - 2\mathcal{G}(1, 1 - \epsilon)$
is nonzero. -/
theorem example4_2_schurCondCov_eq_neumannCondCovMatrix (G : ℝ → ℝ → ℝ) {eps : ℝ}
    (heps : eps ≠ 0) (hdenom : G 1 1 + G (1 - eps) (1 - eps) - 2 * G 1 (1 - eps) ≠ 0)
    (s t : ℝ) :
    schurCondCov (greenMatrix G ![s, t])
        (Matrix.of ![![finiteDiffDerivKernel G eps s], ![finiteDiffDerivKernel G eps t]])
        (Matrix.of ![![finiteDiffDerivKernel G eps s, finiteDiffDerivKernel G eps t]])
        (Matrix.of
          ![![(G 1 1 + G (1 - eps) (1 - eps) - 2 * G 1 (1 - eps)) / eps ^ 2]]) =
      neumannCondCovMatrix G eps s t := by
  let d : ℝ := G 1 1 + G (1 - eps) (1 - eps) - 2 * G 1 (1 - eps)
  have hUnit : IsUnit (Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ).det := by
    rw [isUnit_iff_ne_zero]
    simpa [d] using div_ne_zero hdenom (pow_ne_zero 2 heps)
  have hInv :
      (Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
        Matrix.of ![![eps ^ 2 / d]] := by
    have hMul :
        (Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ) *
          Matrix.of ![![eps ^ 2 / d]] = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Fin.zero_eta,
        Matrix.cons_val_zero, Matrix.one_apply_eq]
      have hd : d ≠ 0 := hdenom
      field_simp [hd, heps]
    calc
      (Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
          = (Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1 :=
            (Matrix.mul_one _).symm
      _ = (Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
            ((Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ) *
              Matrix.of ![![eps ^ 2 / d]]) := by rw [hMul]
      _ = ((Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
            Matrix.of ![![d / eps ^ 2]]) * Matrix.of ![![eps ^ 2 / d]] := by
            rw [Matrix.mul_assoc]
      _ = Matrix.of ![![eps ^ 2 / d]] := by rw [Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mul]
  rw [schurCondCov_apply, neumannCondCovMatrix_def]
  change greenMatrix G ![s, t] -
      Matrix.of ![![finiteDiffDerivKernel G eps s], ![finiteDiffDerivKernel G eps t]] *
        (Matrix.of ![![d / eps ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        Matrix.of ![![finiteDiffDerivKernel G eps s, finiteDiffDerivKernel G eps t]] = _
  rw [hInv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [greenMatrix_apply] <;> ring

/-- Example 4.3 (`1note.tex:854-857`): For Brownian motion
($\mathcal{G} = \text{mixedGreen}$) and $s \le 1 - \epsilon$ with $\epsilon > 0$, the
finite-difference derivative covariance term vanishes: $\mathcal{G}_\epsilon'(s, 1) = 0$. -/
theorem example4_3_finiteDiffDerivKernel_mixedGreen {eps s : ℝ} (heps : 0 < eps)
    (hs : s ≤ 1 - eps) :
    finiteDiffDerivKernel mixedGreen eps s = 0 := by
  have hs1 : s ≤ 1 := by linarith
  simp [finiteDiffDerivKernel_apply, mixedGreen_apply, min_eq_left hs, min_eq_left hs1]

/-- Example 4.3 (`1note.tex:854-857`): Conditioning Brownian motion
on $(x(1) - x(1 - \epsilon)) / \epsilon = 0$ leaves the covariance of $(x(s), x(t))$ unchanged
for $s, t \le 1 - \epsilon$. -/
theorem example4_3_neumannCondCovMatrix_mixedGreen {eps s t : ℝ} (heps : 0 < eps)
    (hs : s ≤ 1 - eps) (ht : t ≤ 1 - eps) :
    neumannCondCovMatrix mixedGreen eps s t = greenMatrix mixedGreen ![s, t] := by
  have hpt : ∀ i : Fin 2, finiteDiffDerivKernel mixedGreen eps (![s, t] i) = 0 := by
    intro i
    fin_cases i
    · exact example4_3_finiteDiffDerivKernel_mixedGreen heps hs
    · exact example4_3_finiteDiffDerivKernel_mixedGreen heps ht
  rw [neumannCondCovMatrix_def, greenMatrix_def]
  simp only [hpt, mul_zero, sub_zero]

/-- Exercise 12 (`1note.tex:916`): For any pre-Brownian motion $B$ and $s \le u \le v$, the
future increment $B_v - B_u$ has zero covariance with $B_s$. -/
theorem exercise12_brownian_cov_future_increment_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) {s u v : ℝ≥0}
    (hsu : s ≤ u) (huv : u ≤ v) :
    cov[B s, B v - B u; P] = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hsv : s ≤ v := hsu.trans huv
  rw [covariance_sub_right ((hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two)
      ((hB.isGaussianProcess.hasGaussianLaw_eval v).memLp_two)
      ((hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two),
    hB.covariance_eval, hB.covariance_eval, min_eq_left hsv, min_eq_left hsu, sub_self]

/-- Exercise 12 (`1note.tex:916`): For any pre-Brownian motion $B$ and $u \ge 0$, the future
increment process $t \mapsto B_{u + t} - B_u$ is independent of the past process
$(B_s)_{s \le u}$. -/
theorem exercise12_brownian_indepFun_future_increments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (u : ℝ≥0) :
    IndepFun (fun ω t ↦ B (u + t) ω - B u ω) (fun ω (s : Set.Iic u) ↦ B s ω) P :=
  hB.indepFun_shift u

/-- Example 4.4 (`1note.tex:860-874`): For the Brownian bridge kernel `dirichletGreen`,
$\epsilon \neq 0$, and $s \le 1 - \epsilon$ with $\epsilon > 0$,
$\mathcal{G}_\epsilon'(s, 1) = -s$. -/
theorem example4_4_finiteDiffDerivKernel_dirichletGreen {eps s : ℝ} (heps : 0 < eps)
    (hs : s ≤ 1 - eps) :
    finiteDiffDerivKernel dirichletGreen eps s = -s := by
  have hs1 : s ≤ 1 := by linarith
  rw [finiteDiffDerivKernel_apply, dirichletGreen_one_right hs1, dirichletGreen_apply,
    min_eq_left hs]
  have h1 : (0 - (s - s * (1 - eps))) / eps = -(s * eps) / eps := by ring
  rw [h1, neg_div, mul_div_cancel_right₀ s heps.ne']

/-- Example 4.4 (`1note.tex:860-874`): For `dirichletGreen` and $0 < \epsilon$, the denominator
$\mathcal{G}(1, 1) + \mathcal{G}(1 - \epsilon, 1 - \epsilon) - 2\mathcal{G}(1, 1 - \epsilon)$
simplifies to $\epsilon(1 - \epsilon)$. -/
theorem example4_4_dirichletGreen_denom {eps : ℝ} (heps0 : 0 < eps) :
    dirichletGreen 1 1 + dirichletGreen (1 - eps) (1 - eps) -
        2 * dirichletGreen 1 (1 - eps) =
      eps * (1 - eps) := by
  have hle : 1 - eps ≤ 1 := by linarith
  rw [dirichletGreen_one_right le_rfl, dirichletGreen_one_left hle, dirichletGreen_apply,
    min_self]
  ring

/-- Example 4.4 (`1note.tex:860-874`): Conditional covariance matrix of the Brownian bridge given
$(x(1) - x(1 - \epsilon)) / \epsilon = 0$ for $0 < \epsilon < 1$ and $s, t \le 1 - \epsilon$. -/
theorem example4_4_neumannCondCovMatrix_dirichletGreen {eps s t : ℝ} (heps0 : 0 < eps)
    (heps1 : eps < 1) (hs : s ≤ 1 - eps) (ht : t ≤ 1 - eps) :
    neumannCondCovMatrix dirichletGreen eps s t =
      greenMatrix dirichletGreen ![s, t] -
        (eps / (1 - eps)) • Matrix.of ![![s ^ 2, s * t], ![s * t, t ^ 2]] := by
  have hne : eps ≠ 0 := heps0.ne'
  have h1meps : 1 - eps ≠ 0 := (sub_pos.mpr heps1).ne'
  have hRatio : eps ^ 2 / (eps * (1 - eps)) = eps / (1 - eps) := by
    field_simp [hne, h1meps]
  have hpt : ∀ i : Fin 2, finiteDiffDerivKernel dirichletGreen eps (![s, t] i) = -(![s, t] i) := by
    intro i
    fin_cases i
    · exact example4_4_finiteDiffDerivKernel_dirichletGreen heps0 hs
    · exact example4_4_finiteDiffDerivKernel_dirichletGreen heps0 ht
  rw [neumannCondCovMatrix_def, example4_4_dirichletGreen_denom heps0, hRatio]
  simp only [hpt, neg_mul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [greenMatrix_apply, sq, mul_comm]

/-- Example 4.4 (`1note.tex:872`): As $\epsilon \to 0^+$, the finite-difference Neumann-conditioned
Brownian bridge covariance matrix converges back to the unmodified Brownian bridge covariance
matrix `greenMatrix dirichletGreen ![s, t]`. -/
theorem example4_4_neumannCondCovMatrix_tendsto {s t : ℝ} (hst : s ≤ t)
    (ht1 : t < 1) (i j : Fin 2) :
    Tendsto (fun eps ↦ neumannCondCovMatrix dirichletGreen eps s t i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (greenMatrix dirichletGreen ![s, t] i j)) := by
  have hEvent :
      (fun eps ↦ neumannCondCovMatrix dirichletGreen eps s t i j) =ᶠ[𝓝[>] (0 : ℝ)]
        fun eps ↦
          greenMatrix dirichletGreen ![s, t] i j -
            (eps / (1 - eps)) * (Matrix.of ![![s ^ 2, s * t], ![s * t, t ^ 2]] i j) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds (lt_min (sub_pos.mpr ht1) one_pos)] with eps heps heps0
    have hPos : 0 < eps := Set.mem_Ioi.mp heps0
    have heps1 : eps < 1 := (lt_min_iff.mp heps).2
    have htEps : t ≤ 1 - eps := by linarith [(lt_min_iff.mp heps).1]
    have hsEps : s ≤ 1 - eps := hst.trans htEps
    have hMat := example4_4_neumannCondCovMatrix_dirichletGreen hPos heps1 hsEps htEps
    exact congr_fun (congr_fun hMat i) j
  refine Tendsto.congr' hEvent.symm ?_
  have hNe : (1 : ℝ) - 0 ≠ 0 := by norm_num
  have hCont :
      ContinuousAt
        (fun eps : ℝ ↦
          greenMatrix dirichletGreen ![s, t] i j -
            (eps / (1 - eps)) * (Matrix.of ![![s ^ 2, s * t], ![s * t, t ^ 2]] i j)) 0 :=
    continuousAt_const.sub
      ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) hNe).mul continuousAt_const)
  have hLim :
      Tendsto
        (fun eps : ℝ ↦
          greenMatrix dirichletGreen ![s, t] i j -
            (eps / (1 - eps)) * (Matrix.of ![![s ^ 2, s * t], ![s * t, t ^ 2]] i j))
        (𝓝[>] (0 : ℝ))
        (𝓝
          (greenMatrix dirichletGreen ![s, t] i j -
            ((0 : ℝ) / (1 - 0)) * (Matrix.of ![![s ^ 2, s * t], ![s * t, t ^ 2]] i j))) :=
    hCont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hLim

/-- Exercise 8 (`1note.tex:911`): The backward Brownian motion kernel
$\mathcal{G}(1 - s, 1 - t) = \min(1 - s, 1 - t)$ equals $1 - \max(s, t)$. -/
theorem exercise8_backwardBrownian_cov_kernel (s t : ℝ) :
    mixedGreen (1 - s) (1 - t) = 1 - max s t := by
  simp only [mixedGreen_apply]
  rcases le_total s t with hst | hts
  · have h1 : 1 - t ≤ 1 - s := sub_le_sub_left hst 1
    rw [min_eq_right h1, max_eq_right hst]
  · have h1 : 1 - s ≤ 1 - t := sub_le_sub_left hts 1
    rw [min_eq_left h1, max_eq_left hts]

/-- Exercise 8 (`1note.tex:911`): For a pre-Brownian motion $B$ and $s, t \in [0, 1]$, the backward
Brownian motion $\tilde{x}(t) = B_{1 - t}$ has covariance $1 - \max(s, t)$. -/
theorem exercise8_backwardBrownian_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1) :
    cov[B (1 - s), B (1 - t); P] = 1 - max (s : ℝ) (t : ℝ) := by
  rw [brownian_cov_eq_mixedGreen hB (1 - s) (1 - t), NNReal.coe_sub hs, NNReal.coe_sub ht,
    NNReal.coe_one, exercise8_backwardBrownian_cov_kernel]

/-- Exercise 9 (`1note.tex:912`): The sum of the forward and backward Brownian motion covariance
kernels equals $\min(s, t) + \min(1 - s, 1 - t) = 1 - |s - t|$. -/
theorem exercise9_indepForwardBackward_cov_kernel (s t : ℝ) :
    mixedGreen s t + mixedGreen (1 - s) (1 - t) = 1 - |s - t| := by
  rw [exercise8_backwardBrownian_cov_kernel, mixedGreen_apply]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst, abs_of_nonpos (sub_nonpos.mpr hst)]
    ring
  · rw [min_eq_right hts, max_eq_left hts, abs_of_nonneg (sub_nonneg.mpr hts)]
    ring

/-- Exercise 9 (`1note.tex:912`): The covariance kernel $K(s, t) = 1 - |s - t|$ of the sum of
independent forward and backward Brownian motions satisfies the boundary identity
$K(s, 0) + K(s, 1) = 1$ for all $s \in [0, 1]$ (as well as $\partial_t K(s, 0) = 1$ and
$\partial_t K(s, 1) = -1$). -/
theorem exercise9_indepForwardBackward_boundary {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mixedGreen s 0 + mixedGreen (1 - s) (1 - 0)) +
        (mixedGreen s 1 + mixedGreen (1 - s) (1 - 1)) = 1 ∧
      mixedGreen s 0 + mixedGreen (1 - s) (1 - 0) = 1 - s ∧
      mixedGreen s 1 + mixedGreen (1 - s) (1 - 1) = s := by
  rcases hs with ⟨hs0, hs1⟩
  rw [exercise9_indepForwardBackward_cov_kernel s 0,
    exercise9_indepForwardBackward_cov_kernel s 1, sub_zero, abs_of_nonneg hs0,
    abs_of_nonpos (sub_nonpos.mpr hs1)]
  refine ⟨by ring, rfl, by ring⟩

/-- Exercise 9 (`1note.tex:912`): For $s \in (0, 1)$, the covariance kernel
$K(s, t) = 1 - |s - t|$ satisfies the boundary derivative identities $\partial_t K(s, 0) = 1$ and
$\partial_t K(s, 1) = -1$, confirming the Robin boundary conditions
$\partial_t K(s, 0) + \partial_t K(s, 1) = 0$ and $K(s, 0) + K(s, 1) = \partial_t K(s, 0)$. -/
theorem exercise9_indepForwardBackward_boundary_deriv {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ 1 - |s - t|) 1 0 ∧ HasDerivAt (fun t ↦ 1 - |s - t|) (-1) 1 := by
  constructor
  · have hEq0 : (fun t ↦ 1 - |s - t|) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (1 - s) + t := by
      filter_upwards [eventually_lt_nhds hs.1] with t ht
      rw [abs_of_pos (sub_pos.mpr ht)]
      ring
    have hd0 : HasDerivAt (fun t : ℝ ↦ (1 - s) + t) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 - s)).add (hasDerivAt_id (0 : ℝ))
    rw [zero_add] at hd0
    exact hd0.congr_of_eventuallyEq hEq0
  · have hEq1 : (fun t ↦ 1 - |s - t|) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ (1 + s) - t := by
      filter_upwards [eventually_gt_nhds hs.2] with t ht
      rw [abs_of_neg (sub_neg.mpr ht)]
      ring
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + s) - t) (0 - 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (1 + s)).sub (hasDerivAt_id (1 : ℝ))
    rw [zero_sub] at hd1
    exact hd1.congr_of_eventuallyEq hEq1

/-- Exercise 9 (`1note.tex:912`): For two pre-Brownian motions $B_1, B_2$ with independent cross
evaluations, the sum $x(t) = B_1(t) + B_2(1 - t)$ of forward and backward Brownian motions has
covariance $1 - |s - t|$ on $[0, 1]$. -/
theorem exercise9_indepForwardBackward_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1)
    (hInd₁ : IndepFun (B₁ s) (B₂ (1 - t)) P) (hInd₂ : IndepFun (B₂ (1 - s)) (B₁ t) P) :
    cov[fun ω ↦ B₁ s ω + B₂ (1 - s) ω, fun ω ↦ B₁ t ω + B₂ (1 - t) ω; P] =
      1 - |(s : ℝ) - (t : ℝ)| := by
  have : IsProbabilityMeasure P := hB₁.isGaussianProcess.isProbabilityMeasure
  have hLp₁ (u : ℝ≥0) : MemLp (B₁ u) 2 P :=
    (hB₁.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hLp₂ (u : ℝ≥0) : MemLp (B₂ u) 2 P :=
    (hB₂.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  change cov[B₁ s + B₂ (1 - s), B₁ t + B₂ (1 - t); P] = 1 - |(s : ℝ) - (t : ℝ)|
  rw [covariance_add_left (hLp₁ s) (hLp₂ (1 - s)) ((hLp₁ t).add (hLp₂ (1 - t))),
    covariance_add_right (hLp₁ s) (hLp₁ t) (hLp₂ (1 - t)),
    covariance_add_right (hLp₂ (1 - s)) (hLp₁ t) (hLp₂ (1 - t)),
    hInd₁.covariance_eq_zero (hLp₁ s) (hLp₂ (1 - t)),
    hInd₂.covariance_eq_zero (hLp₂ (1 - s)) (hLp₁ t),
    add_zero, zero_add, brownian_cov_eq_mixedGreen hB₁ s t,
    brownian_cov_eq_mixedGreen hB₂ (1 - s) (1 - t),
    NNReal.coe_sub hs, NNReal.coe_sub ht, NNReal.coe_one,
    exercise9_indepForwardBackward_cov_kernel]

/-- Exercise 10 (`1note.tex:913`): Any coupled forward-plus-backward path
$\tilde{x}(t) = x(t) + x(1 - t)$ obeys reflection-even symmetry `IsSymmetricAboutHalf`
($\tilde{x}(t) = \tilde{x}(1 - t)$ and $\tilde{x}(0) = \tilde{x}(1)$). -/
theorem exercise10_coupledForwardBackward_symm (x : ℝ → ℝ) :
    IsSymmetricAboutHalf (fun t ↦ x t + x (1 - t)) ∧
      HasPeriodicEndpoints (fun t ↦ x t + x (1 - t)) := by
  rw [isSymmetricAboutHalf_iff, hasPeriodicEndpoints_iff]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · rw [sub_sub_cancel, add_comm]
  · rw [sub_zero, sub_self, add_comm]

/-- Exercise 10 (`1note.tex:913`): The coupled forward-plus-backward covariance kernel
$t \mapsto 2 - |s - t| - |s + t - 1|$ itself obeys reflection-even symmetry about $1/2$ and
periodic endpoint values. -/
theorem exercise10_coupledForwardBackward_cov_symm (s : ℝ) :
    IsSymmetricAboutHalf (fun t ↦ 2 - |s - t| - |s + t - 1|) ∧
      HasPeriodicEndpoints (fun t ↦ 2 - |s - t| - |s + t - 1|) := by
  rw [isSymmetricAboutHalf_iff, hasPeriodicEndpoints_iff]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · have h1 : s - (1 - t) = s + t - 1 := by ring
    have h2 : s + (1 - t) - 1 = s - t := by ring
    rw [h1, h2]
    ring
  · simp only [sub_zero, add_zero]
    ring

/-- Exercise 10 (`1note.tex:913`): For a single pre-Brownian motion $B$, the coupled sum
$\tilde{x}(t) = B_t + B_{1 - t}$ on $[0, 1]$ has covariance
$\mathcal{G}(s, t) + \mathcal{G}(s, 1 - t) + \mathcal{G}(1 - s, t) + \mathcal{G}(1 - s, 1 - t)
= 1 - |s - t| + 1 - |s + t - 1|$. -/
theorem exercise10_coupledForwardBackward_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hs : s ≤ 1) (ht : t ≤ 1) :
    cov[fun ω ↦ B s ω + B (1 - s) ω, fun ω ↦ B t ω + B (1 - t) ω; P] =
      mixedGreen (s : ℝ) (t : ℝ) + mixedGreen (s : ℝ) (1 - (t : ℝ)) +
        mixedGreen (1 - (s : ℝ)) (t : ℝ) + mixedGreen (1 - (s : ℝ)) (1 - (t : ℝ)) ∧
    mixedGreen (s : ℝ) (t : ℝ) + mixedGreen (s : ℝ) (1 - (t : ℝ)) +
        mixedGreen (1 - (s : ℝ)) (t : ℝ) + mixedGreen (1 - (s : ℝ)) (1 - (t : ℝ)) =
      2 - |(s : ℝ) - (t : ℝ)| - |(s : ℝ) + (t : ℝ) - 1| := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hLp (u : ℝ≥0) : MemLp (B u) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  constructor
  · change cov[B s + B (1 - s), B t + B (1 - t); P] = _
    rw [covariance_add_left (hLp s) (hLp (1 - s)) ((hLp t).add (hLp (1 - t))),
      covariance_add_right (hLp s) (hLp t) (hLp (1 - t)),
      covariance_add_right (hLp (1 - s)) (hLp t) (hLp (1 - t)),
      brownian_cov_eq_mixedGreen hB s t, brownian_cov_eq_mixedGreen hB s (1 - t),
      brownian_cov_eq_mixedGreen hB (1 - s) t, brownian_cov_eq_mixedGreen hB (1 - s) (1 - t),
      NNReal.coe_sub hs, NNReal.coe_sub ht, NNReal.coe_one]
    ring
  · have h1 := exercise9_indepForwardBackward_cov_kernel (s : ℝ) (t : ℝ)
    have h2 := exercise9_indepForwardBackward_cov_kernel (s : ℝ) (1 - (t : ℝ))
    rw [sub_sub_cancel] at h2
    have h3 : (s : ℝ) - (1 - (t : ℝ)) = (s : ℝ) + (t : ℝ) - 1 := by ring
    rw [h3] at h2
    linarith

/-- Exercise 13 (`1note.tex:917`): Orthogonal covariance decomposition of standard Brownian motion
(`mixedGreen`) into its zero-mean mixed-boundary component (`mixedZeroMeanGreen`, Example 2.15) and
its second-order polynomial motion projection (`polyMotionGreen`, Example 2.17). -/
theorem exercise13_mixedGreen_decomp (s t : ℝ) :
    mixedGreen s t = mixedZeroMeanGreen s t + polyMotionGreen s t := by
  simp only [mixedGreen_apply, mixedZeroMeanGreen_apply, polyMotionGreen_apply]
  ring

/-- Exercise 13 (`1note.tex:917`): The second-order polynomial motion Green's function
$\mathcal{G}(s, t) = \frac{3}{4}(s - 2)s(t - 2)t$ from Example 2.17 (`1note.tex:560-582`) is
the covariance of the degenerate random quadratic process
$X(t, \omega) = \frac{\sqrt{3}}{2}(t - 2)t Z(\omega)$ driven by a single unit-variance random
variable $Z$ (the projection of Brownian motion onto the space of quadratic polynomials with
$f(0) = f'(1) = 0$). -/
theorem exercise13_polyMotionGreen_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (hVar : variance Z P = 1) (s t : ℝ) :
    cov[fun ω ↦ (Real.sqrt 3 / 2) * (s - 2) * s * Z ω,
        fun ω ↦ (Real.sqrt 3 / 2) * (t - 2) * t * Z ω; P] =
      polyMotionGreen s t := by
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self hZ, hVar, mul_one,
    polyMotionGreen_apply]
  have hSq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    (Real.sqrt 3 / 2) * (s - 2) * s * ((Real.sqrt 3 / 2) * (t - 2) * t)
      = ((Real.sqrt 3 * Real.sqrt 3) / 4) * (s - 2) * s * (t - 2) * t := by ring
    _ = (3 / 4 : ℝ) * (s - 2) * s * (t - 2) * t := by rw [hSq]

end Papers.arxiv_2102_03306

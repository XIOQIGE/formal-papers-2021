module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Shen, Yan Zhang, Scott Nivison, Zachary
   I. Bell, Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with
   Residual Feedback", arXiv:2109.13866, https://arxiv.org/abs/2109.13866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.NonsmoothOptimization.SubspaceGaussianSmoothing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2109_13866.ProblemSetup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Simulation Model and Asynchronous Two-Point Estimator Comparison

Distributed logistic regression feature-learning objective, exact smoothness and Lipschitz
regularity constants, asynchronous two-point zeroth-order gradient estimator trajectory with
`L²` integrability and smoothed-gradient unbiasedness, and the concrete `5`-agent, `20`-sample,
`10`-dimensional simulation benchmark instantiation.

## Main declarations

* `Papers.arxiv_2109_13866.logisticLinkProb`,
  `Papers.arxiv_2109_13866.distributedFeatureLoss`,
  `Papers.arxiv_2109_13866.distributedFeatureLossGrad`,
  `Papers.arxiv_2109_13866.featureLossLip₀`,
  `Papers.arxiv_2109_13866.featureLossLip₁`,
  `Papers.arxiv_2109_13866.isSmoothLipschitzBoundedBelow_distributedFeatureLoss`:
  distributed biomarker logistic regression empirical risk objective (defined via canonical
  `Real.sigmoid` and `Real.softplus`), exact gradient field, and explicit proof of
  `IsSmoothLipschitzBoundedBelow`.
* `Papers.arxiv_2109_13866.twoPointAsyncState`,
  `Papers.arxiv_2109_13866.twoPointAsyncIterate`,
  `Papers.arxiv_2109_13866.twoPointAsyncPrevIterate`,
  `Papers.arxiv_2109_13866.twoPointAsyncGradEst`,
  `Papers.arxiv_2109_13866.twoPointAsyncIterate_succ`,
  `Papers.arxiv_2109_13866.memLp_two_twoPointAsyncIterate_and_prevIterate`,
  `Papers.arxiv_2109_13866.integrable_twoPointAsyncGradEst`,
  `Papers.arxiv_2109_13866.integral_twoPointAsyncGradEst_eq`:
  asynchronous two-point zeroth-order trajectory, prefix factorization, `L²` integrability, and
  unbiasedness for the local Gaussian-smoothed block gradient.
* `Papers.arxiv_2109_13866.section4UniformPMF`,
  `Papers.arxiv_2109_13866.section4_benchmark_witness`:
  concrete `5`-agent, `20`-sample, `10`-dimensional distributed feature learning benchmark
  satisfying non-constancy, all standing regularity conditions, and trajectory integrability.

## Source correspondence

Formalizes Section 4 (`root.tex`, lines 753–794) of Yi Shen, Yan Zhang, Scott Nivison, Zachary
I. Bell, and Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with
Residual Feedback" (`arXiv:2109.13866v1`, `root.tex`):

* Logistic regression predictor and empirical risk (Eq. (35),
  Eq. (36)): `logisticLinkProb`, `distributedFeatureLoss`,
  `distributedFeatureLossGrad`, `isSmoothLipschitzBoundedBelow_distributedFeatureLoss`.
* Asynchronous two-point estimator comparison (Eq. (37)): `twoPointAsyncState`,
  `twoPointAsyncIterate`, `twoPointAsyncPrevIterate`, `twoPointAsyncGradEst`,
  `twoPointAsyncIterate_succ`, `memLp_two_twoPointAsyncIterate_and_prevIterate`,
  `integrable_twoPointAsyncGradEst`, `integral_twoPointAsyncGradEst_eq`.
* Simulation setup (`N = 5`, `J = 20`, `d = 10`, `μ = 0.1`, `α = 0.5`, uniform `p_i = 1 / 5`):
  `section4UniformPMF`, `section4_benchmark_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_13866

/-! ### Section 1: Logistic Feature Loss via Canonical `Real.sigmoid` and `Real.softplus` -/

section LogisticFeatureLoss

private lemma abs_realSigmoid_le_one (t : ℝ) : |Real.sigmoid t| ≤ 1 :=
  abs_le.2 ⟨by linarith [Real.sigmoid_pos t], (Real.sigmoid_lt_one t).le⟩

private lemma abs_realSigmoid_deriv_le (t : ℝ) :
    |Real.sigmoid t * (1 - Real.sigmoid t)| ≤ 1 / 4 := by
  have hnonneg : 0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) :=
    mul_nonneg (Real.sigmoid_pos t).le (sub_nonneg.2 (Real.sigmoid_lt_one t).le)
  rw [abs_of_nonneg hnonneg]
  nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]

private lemma abs_realSigmoid_sub_le (s t : ℝ) :
    |Real.sigmoid s - Real.sigmoid t| ≤ (1 / 4) * |s - t| := by
  have hlip : LipschitzWith (1 / 4) Real.sigmoid := by
    refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
    rw [(Real.hasDerivAt_sigmoid x).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
    simpa [Real.norm_eq_abs] using abs_realSigmoid_deriv_le x
  simpa [Real.dist_eq] using hlip.dist_le_mul s t

private lemma abs_realSigmoid_deriv_sub_le (s t : ℝ) :
    |Real.sigmoid s * (1 - Real.sigmoid s) - Real.sigmoid t * (1 - Real.sigmoid t)| ≤ |s - t| := by
  have hfac : Real.sigmoid s * (1 - Real.sigmoid s) - Real.sigmoid t * (1 - Real.sigmoid t) =
      (Real.sigmoid s - Real.sigmoid t) * (1 - (Real.sigmoid s + Real.sigmoid t)) := by ring
  have hs0 : 0 < Real.sigmoid s := Real.sigmoid_pos s
  have hs1 : Real.sigmoid s < 1 := Real.sigmoid_lt_one s
  have ht0 : 0 < Real.sigmoid t := Real.sigmoid_pos t
  have ht1 : Real.sigmoid t < 1 := Real.sigmoid_lt_one t
  have hbound : |1 - (Real.sigmoid s + Real.sigmoid t)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [hfac, abs_mul]
  calc |Real.sigmoid s - Real.sigmoid t| * |1 - (Real.sigmoid s + Real.sigmoid t)|
      ≤ ((1 / 4) * |s - t|) * 1 :=
        mul_le_mul (abs_realSigmoid_sub_le s t) hbound (abs_nonneg _) (by positivity)
    _ ≤ |s - t| := by linarith [abs_nonneg (s - t)]

private lemma hasDerivAt_realSoftplus_sigmoid (t : ℝ) :
    HasDerivAt Real.softplus (Real.sigmoid t) t := by
  have heq : Real.exp t / (1 + Real.exp t) = Real.sigmoid t := by
    rw [Real.sigmoid_def]
    have h1 : 1 + Real.exp t ≠ 0 := by positivity
    have h2 : 1 + Real.exp (-t) ≠ 0 := by positivity
    field_simp
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  simpa [heq] using Real.hasDerivAt_softplus t

/-- Logistic regression predictive probability
`P(y; d) = 1 / (1 + exp (-y * ∑ i, w_i * Real.sigmoid ⟪D_i, x_i⟫))` for label `y`, local raw
input vectors `D_i`, classifier weights `w_i`, and feature-extraction weights `x`. -/
@[expose]
def logisticLinkProb {N d : ℕ} (D : Fin N → EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : Fin N → ℝ) (x : UniformBlockEuclidean N d) : ℝ :=
  1 / (1 + Real.exp (-y * ∑ i : Fin N, w i * Real.sigmoid ⟪D i, x i⟫))

/-- Defining formula for `logisticLinkProb`. -/
theorem logisticLinkProb_def {N d : ℕ} (D : Fin N → EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : Fin N → ℝ) (x : UniformBlockEuclidean N d) :
    logisticLinkProb D y w x =
      1 / (1 + Real.exp (-y * ∑ i : Fin N, w i * Real.sigmoid ⟪D i, x i⟫)) := rfl

/-- Negative log-likelihood identity
`-log P(y; d) = Real.softplus (-y * ∑ i, w_i * Real.sigmoid ⟪D_i, x_i⟫)`. -/
theorem neg_log_logisticLinkProb_eq_softplus {N d : ℕ}
    (D : Fin N → EuclideanSpace ℝ (Fin d)) (y : ℝ) (w : Fin N → ℝ)
    (x : UniformBlockEuclidean N d) :
    -Real.log (logisticLinkProb D y w x) =
      Real.softplus (-y * ∑ i : Fin N, w i * Real.sigmoid ⟪D i, x i⟫) := by
  rw [logisticLinkProb_def, Real.softplus_def, one_div, Real.log_inv, neg_neg]

/-- Distributed logistic regression empirical risk objective across `N` agents and `J` data
samples: `f(x) = -(1 / J) * ∑ j, log P(y_j; d_j(x))`. -/
@[expose]
def distributedFeatureLoss {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ) (x : UniformBlockEuclidean N d) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, -Real.log (logisticLinkProb (fun i ↦ D i j) (y j) w x)

/-- Defining formula for `distributedFeatureLoss`. -/
theorem distributedFeatureLoss_def {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ) (x : UniformBlockEuclidean N d) :
    distributedFeatureLoss D y w x =
      (1 / (J : ℝ)) * ∑ j : Fin J,
        -Real.log (logisticLinkProb (fun i ↦ D i j) (y j) w x) := rfl

/-- Softplus representation of `distributedFeatureLoss`. -/
theorem distributedFeatureLoss_eq_softplus {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ) (x : UniformBlockEuclidean N d) :
    distributedFeatureLoss D y w x =
      (1 / (J : ℝ)) * ∑ j : Fin J,
        Real.softplus (-y j * ∑ i : Fin N, w i * Real.sigmoid ⟪D i j, x i⟫) := by
  rw [distributedFeatureLoss_def]
  simp_rw [neg_log_logisticLinkProb_eq_softplus]

private def featureLossCoeff {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ) (x : UniformBlockEuclidean N d)
    (i : Fin N) (j : Fin J) : ℝ :=
  Real.sigmoid (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) *
    (-y j * w i * (Real.sigmoid ⟪D i j, x i⟫ * (1 - Real.sigmoid ⟪D i j, x i⟫)))

/-- Exact Fréchet gradient `∇f(x) ∈ UniformBlockEuclidean N d` of `distributedFeatureLoss D y w`.
-/
@[expose]
def distributedFeatureLossGrad {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ)
    (x : UniformBlockEuclidean N d) : UniformBlockEuclidean N d :=
  ∑ i : Fin N, blockEmbed (n := fun _ ↦ d) i
    ((1 / (J : ℝ)) • ∑ j : Fin J,
      (Real.sigmoid (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) *
        (-y j * w i * (Real.sigmoid ⟪D i j, x i⟫ * (1 - Real.sigmoid ⟪D i j, x i⟫)))) •
      D i j)

/-- Defining formula for `distributedFeatureLossGrad`. -/
theorem distributedFeatureLossGrad_def {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ)
    (x : UniformBlockEuclidean N d) :
    distributedFeatureLossGrad D y w x =
      ∑ i : Fin N, blockEmbed (n := fun _ ↦ d) i
        ((1 / (J : ℝ)) • ∑ j : Fin J,
          (Real.sigmoid (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) *
            (-y j * w i * (Real.sigmoid ⟪D i j, x i⟫ * (1 - Real.sigmoid ⟪D i j, x i⟫)))) •
          D i j) := rfl

private lemma distributedFeatureLossGrad_eq_coeff {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ)
    (x : UniformBlockEuclidean N d) :
    distributedFeatureLossGrad D y w x =
      ∑ i : Fin N, blockEmbed (n := fun _ ↦ d) i
        ((1 / (J : ℝ)) • ∑ j : Fin J, featureLossCoeff D y w x i j • D i j) := rfl

/-- Block coordinate `i` of `distributedFeatureLossGrad D y w x`. -/
@[simp]
theorem distributedFeatureLossGrad_apply {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ)
    (x : UniformBlockEuclidean N d) (i : Fin N) :
    distributedFeatureLossGrad D y w x i =
      (1 / (J : ℝ)) • ∑ j : Fin J,
        (Real.sigmoid (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) *
          (-y j * w i * (Real.sigmoid ⟪D i j, x i⟫ * (1 - Real.sigmoid ⟪D i j, x i⟫)))) •
        D i j := by
  rw [distributedFeatureLossGrad_def]
  let pᵢ : UniformBlockEuclidean N d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  change pᵢ (∑ m : Fin N, blockEmbed (n := fun _ ↦ d) m _) = _
  rw [map_sum]
  refine (Finset.sum_eq_single i (fun m _ hm ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · exact blockEmbed_apply_ne hm.symm _
  · exact blockEmbed_apply_same i _

/-- Explicit global Lipschitz constant `L₀ > 0` for `distributedFeatureLoss D y w`. -/
def featureLossLip₀ {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) : ℝ :=
  (1 / (4 * (J : ℝ))) * (∑ j : Fin J, ∑ m : Fin N, |w m| * ‖D m j‖) + 1

private lemma featureLossLip₀_def {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    featureLossLip₀ D w =
      (1 / (4 * (J : ℝ))) * (∑ j : Fin J, ∑ m : Fin N, |w m| * ‖D m j‖) + 1 := rfl

/-- Strict positivity `0 < featureLossLip₀ D w`. -/
theorem featureLossLip₀_pos {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    0 < featureLossLip₀ D w := by
  rw [featureLossLip₀_def]
  positivity

/-- Explicit gradient Lipschitz constant `L₁ > 0` for `distributedFeatureLoss D y w`. -/
def featureLossLip₁ {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) : ℝ :=
  (1 / (J : ℝ)) * (∑ i : Fin N, ∑ j : Fin J,
    |w i| * ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖D i j‖) + 1

private lemma featureLossLip₁_def {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    featureLossLip₁ D w =
      (1 / (J : ℝ)) * (∑ i : Fin N, ∑ j : Fin J,
        |w i| * ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖D i j‖) + 1 := rfl

/-- Strict positivity `0 < featureLossLip₁ D w`. -/
theorem featureLossLip₁_pos {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    0 < featureLossLip₁ D w := by
  rw [featureLossLip₁_def]
  positivity

/-- Global nonnegativity `0 ≤ distributedFeatureLoss D y w x`. -/
theorem distributedFeatureLoss_nonneg {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ) (x : UniformBlockEuclidean N d) :
    0 ≤ distributedFeatureLoss D y w x := by
  rw [distributedFeatureLoss_eq_softplus]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact Real.softplus_nonneg _

/-- Exact Fréchet differentiability of `distributedFeatureLoss D y w` with gradient
`distributedFeatureLossGrad D y w`. -/
theorem hasFDerivAt_distributedFeatureLoss {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    (y : Fin J → ℝ) (w : Fin N → ℝ) (x : UniformBlockEuclidean N d) :
    HasFDerivAt (distributedFeatureLoss D y w)
      (innerSL ℝ (distributedFeatureLossGrad D y w x)) x := by
  rw [show distributedFeatureLoss D y w = fun z ↦
      (1 / (J : ℝ)) * ∑ j : Fin J,
        Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫)
      from funext (distributedFeatureLoss_eq_softplus D y w)]
  let proj : Fin N → UniformBlockEuclidean N d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun m ↦ PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) m
  let lin : Fin N → Fin J → UniformBlockEuclidean N d →L[ℝ] ℝ :=
    fun m j ↦ (innerSL ℝ (D m j)).comp (proj m)
  have hlin : ∀ m j, HasFDerivAt (fun z : UniformBlockEuclidean N d ↦ ⟪D m j, z m⟫)
      (lin m j) x := fun m j ↦ (lin m j).hasFDerivAt
  have hsig : ∀ m j, HasFDerivAt (fun z : UniformBlockEuclidean N d ↦ Real.sigmoid ⟪D m j, z m⟫)
      ((Real.sigmoid ⟪D m j, x m⟫ * (1 - Real.sigmoid ⟪D m j, x m⟫)) • lin m j) x :=
    fun m j ↦ by
      change HasFDerivAt (Real.sigmoid ∘ fun z : UniformBlockEuclidean N d ↦ ⟪D m j, z m⟫) _ x
      exact (Real.hasDerivAt_sigmoid ⟪D m j, x m⟫).comp_hasFDerivAt x (hlin m j)
  have hinner_sum : ∀ j, HasFDerivAt
      (fun z : UniformBlockEuclidean N d ↦ ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫)
      (∑ m : Fin N,
        w m • ((Real.sigmoid ⟪D m j, x m⟫ * (1 - Real.sigmoid ⟪D m j, x m⟫)) • lin m j)) x :=
    fun j ↦ by
      rw [show (fun z : UniformBlockEuclidean N d ↦
            ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫) =
          ∑ m : Fin N, fun z : UniformBlockEuclidean N d ↦ w m * Real.sigmoid ⟪D m j, z m⟫ from
        by ext z; simp]
      exact HasFDerivAt.sum fun m _ ↦ (hsig m j).const_mul (w m)
  have hz : ∀ j, HasFDerivAt
      (fun z : UniformBlockEuclidean N d ↦ -y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫)
      ((-y j) • ∑ m : Fin N,
        w m • ((Real.sigmoid ⟪D m j, x m⟫ * (1 - Real.sigmoid ⟪D m j, x m⟫)) • lin m j)) x :=
    fun j ↦ (hinner_sum j).const_mul (-y j)
  have hsoft : ∀ j, HasFDerivAt
      (fun z : UniformBlockEuclidean N d ↦
        Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫))
      (Real.sigmoid (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) •
        ((-y j) • ∑ m : Fin N,
          w m • ((Real.sigmoid ⟪D m j, x m⟫ * (1 - Real.sigmoid ⟪D m j, x m⟫)) • lin m j))) x :=
    fun j ↦ by
      change HasFDerivAt
        (Real.softplus ∘ fun z : UniformBlockEuclidean N d ↦
          -y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫) _ x
      exact (hasDerivAt_realSoftplus_sigmoid _).comp_hasFDerivAt x (hz j)
  have hsum_soft : HasFDerivAt
      (fun z : UniformBlockEuclidean N d ↦
        ∑ j : Fin J, Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫))
      (∑ j : Fin J, Real.sigmoid (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) •
        ((-y j) • ∑ m : Fin N,
          w m • ((Real.sigmoid ⟪D m j, x m⟫ * (1 - Real.sigmoid ⟪D m j, x m⟫)) • lin m j))) x := by
    rw [show (fun z : UniformBlockEuclidean N d ↦
          ∑ j : Fin J, Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫)) =
        ∑ j : Fin J, fun z : UniformBlockEuclidean N d ↦
          Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, z m⟫) from by
      ext z
      simp]
    exact HasFDerivAt.sum fun j _ ↦ hsoft j
  refine (hsum_soft.const_mul (1 / (J : ℝ))).congr_fderiv ?_
  ext h
  change _ = ⟪distributedFeatureLossGrad D y w x, h⟫
  rw [distributedFeatureLossGrad_eq_coeff]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  have hlin_h : ∀ m j, (lin m j) h = ⟪D m j, h m⟫ := fun _ _ ↦ rfl
  simp_rw [hlin_h]
  have hleft : ⟪∑ i : Fin N, blockEmbed (n := fun _ ↦ d) i
      ((1 / (J : ℝ)) • ∑ j : Fin J, featureLossCoeff D y w x i j • D i j), h⟫ =
      (1 / (J : ℝ)) * ∑ j : Fin J, ∑ i : Fin N, featureLossCoeff D y w x i j * ⟪D i j, h i⟫ := by
    rw [sum_inner]
    simp_rw [inner_blockEmbed_left, real_inner_smul_left, sum_inner, real_inner_smul_left]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hleft, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsig_eq : Real.sigmoid (∑ m : Fin N, -y j * (w m * Real.sigmoid ⟪D m j, x m⟫)) =
      Real.sigmoid (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) := by
    rw [← Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [featureLossCoeff]
  rw [hsig_eq]
  ring

private lemma abs_logit_sub_le {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    {y : Fin J → ℝ} (hy : ∀ j, |y j| ≤ 1) (w : Fin N → ℝ)
    (x x' : UniformBlockEuclidean N d) (j : Fin J) :
    |(-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) -
      (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x' m⟫)| ≤
      ((1 / 4) * ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖ := by
  have hfac : (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) -
      (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x' m⟫) =
      (-y j) * ∑ m : Fin N, w m * (Real.sigmoid ⟪D m j, x m⟫ - Real.sigmoid ⟪D m j, x' m⟫) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hfac, abs_mul, abs_neg]
  calc |y j| * |∑ m : Fin N, w m * (Real.sigmoid ⟪D m j, x m⟫ - Real.sigmoid ⟪D m j, x' m⟫)|
      ≤ 1 * ∑ m : Fin N, |w m * (Real.sigmoid ⟪D m j, x m⟫ - Real.sigmoid ⟪D m j, x' m⟫)| := by
        refine mul_le_mul (hy j) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
    _ = ∑ m : Fin N, |w m| * |Real.sigmoid ⟪D m j, x m⟫ - Real.sigmoid ⟪D m j, x' m⟫| := by
        rw [one_mul]
        refine Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
    _ ≤ ∑ m : Fin N, |w m| * ((1 / 4) * (‖D m j‖ * ‖x - x'‖)) := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_realSigmoid_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc |⟪D m j, x m⟫ - ⟪D m j, x' m⟫|
            = |⟪D m j, x m - x' m⟫| := by rw [inner_sub_right]
          _ ≤ ‖D m j‖ * ‖x m - x' m‖ := abs_real_inner_le_norm (D m j) (x m - x' m)
          _ ≤ ‖D m j‖ * ‖x - x'‖ := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact PiLp.norm_apply_le (x - x') m
    _ = ((1 / 4) * ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring

private lemma abs_featureLossCoeff_sub_le {N J d : ℕ}
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    {y : Fin J → ℝ} (hy : ∀ j, |y j| ≤ 1) (w : Fin N → ℝ)
    (x x' : UniformBlockEuclidean N d) (i : Fin N) (j : Fin J) :
    |featureLossCoeff D y w x i j - featureLossCoeff D y w x' i j| ≤
      |w i| * ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖x - x'‖ := by
  let z : UniformBlockEuclidean N d → ℝ :=
    fun v ↦ -y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, v m⟫
  let A : UniformBlockEuclidean N d → ℝ := fun v ↦ Real.sigmoid (z v)
  let B : UniformBlockEuclidean N d → ℝ :=
    fun v ↦ Real.sigmoid ⟪D i j, v i⟫ * (1 - Real.sigmoid ⟪D i j, v i⟫)
  have hdiff : featureLossCoeff D y w x i j - featureLossCoeff D y w x' i j =
      (-y j * w i) * ((A x - A x') * B x' + A x * (B x - B x')) := by
    dsimp only [featureLossCoeff, A, B, z]
    ring
  have hA_lip : |A x - A x'| ≤ ((1 / 16) * ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖ := by
    calc |Real.sigmoid (z x) - Real.sigmoid (z x')|
        ≤ (1 / 4) * |z x - z x'| := abs_realSigmoid_sub_le _ _
      _ ≤ (1 / 4) * (((1 / 4) * ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖) :=
          mul_le_mul_of_nonneg_left (abs_logit_sub_le D hy w x x' j) (by positivity)
      _ = ((1 / 16) * ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖ := by ring
  have hB_lip : |B x - B x'| ≤ ‖D i j‖ * ‖x - x'‖ := by
    calc |B x - B x'|
        ≤ |⟪D i j, x i⟫ - ⟪D i j, x' i⟫| := abs_realSigmoid_deriv_sub_le _ _
      _ = |⟪D i j, x i - x' i⟫| := by rw [inner_sub_right]
      _ ≤ ‖D i j‖ * ‖x i - x' i‖ := abs_real_inner_le_norm (D i j) (x i - x' i)
      _ ≤ ‖D i j‖ * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - x') i) (norm_nonneg _)
  have hAB : |(A x - A x') * B x' + A x * (B x - B x')| ≤
      ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖x - x'‖ := by
    calc |(A x - A x') * B x' + A x * (B x - B x')|
        ≤ |(A x - A x') * B x'| + |A x * (B x - B x')| := abs_add_le _ _
      _ = |A x - A x'| * |B x'| + |A x| * |B x - B x'| := by
          rw [abs_mul (A x - A x') (B x'), abs_mul (A x) (B x - B x')]
      _ ≤ |A x - A x'| * (1 / 4) + 1 * |B x - B x'| := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (abs_realSigmoid_deriv_le _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_realSigmoid_le_one _) (abs_nonneg _))
      _ ≤ (((1 / 16) * ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖) * (1 / 4) +
            1 * (‖D i j‖ * ‖x - x'‖) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right hA_lip (by positivity))
            (mul_le_mul_of_nonneg_left hB_lip zero_le_one)
      _ = ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖x - x'‖ := by ring
  rw [hdiff, abs_mul, abs_mul, abs_neg]
  calc |y j| * |w i| * |(A x - A x') * B x' + A x * (B x - B x')|
      ≤ 1 * |w i| * (((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖x - x'‖) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _))
          hAB (abs_nonneg _) (by positivity)
    _ = |w i| * ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖x - x'‖ := by ring

/-- Global `featureLossLip₀ D w`-Lipschitz continuity of `distributedFeatureLoss D y w` when
`0 < J` and `∀ j, |y j| ≤ 1`. -/
theorem abs_distributedFeatureLoss_sub_le {N J d : ℕ} (hJ : 0 < J)
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    {y : Fin J → ℝ} (hy : ∀ j, |y j| ≤ 1) (w : Fin N → ℝ)
    (x x' : UniformBlockEuclidean N d) :
    |distributedFeatureLoss D y w x - distributedFeatureLoss D y w x'| ≤
      featureLossLip₀ D w * ‖x - x'‖ := by
  rw [distributedFeatureLoss_eq_softplus, distributedFeatureLoss_eq_softplus, ← mul_sub, abs_mul]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.2 hJ
  have hinv_nonneg : 0 ≤ (1 / (J : ℝ)) := by positivity
  rw [abs_of_nonneg hinv_nonneg, ← Finset.sum_sub_distrib]
  calc (1 / (J : ℝ)) * |∑ j : Fin J,
        (Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) -
          Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x' m⟫))|
      ≤ (1 / (J : ℝ)) * ∑ j : Fin J,
          |Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x m⟫) -
            Real.softplus (-y j * ∑ m : Fin N, w m * Real.sigmoid ⟪D m j, x' m⟫)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nonneg
    _ ≤ (1 / (J : ℝ)) * ∑ j : Fin J,
          ((1 / 4) * ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hinv_nonneg
        exact (Real.abs_softplus_sub_le _ _).trans (abs_logit_sub_le D hy w x x' j)
    _ = ((1 / (4 * (J : ℝ))) * ∑ j : Fin J, ∑ m : Fin N, |w m| * ‖D m j‖) * ‖x - x'‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ featureLossLip₀ D w * ‖x - x'‖ := by
        rw [featureLossLip₀_def]
        nlinarith [norm_nonneg (x - x')]

/-- Global `featureLossLip₁ D w`-Lipschitz continuity of `distributedFeatureLossGrad D y w` when
`0 < J` and `∀ j, |y j| ≤ 1`. -/
theorem norm_distributedFeatureLossGrad_sub_le {N J d : ℕ} (hJ : 0 < J)
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    {y : Fin J → ℝ} (hy : ∀ j, |y j| ≤ 1) (w : Fin N → ℝ)
    (x x' : UniformBlockEuclidean N d) :
    ‖distributedFeatureLossGrad D y w x - distributedFeatureLossGrad D y w x'‖ ≤
      featureLossLip₁ D w * ‖x - x'‖ := by
  rw [distributedFeatureLossGrad_eq_coeff, distributedFeatureLossGrad_eq_coeff,
    ← Finset.sum_sub_distrib]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.2 hJ
  have hinv_nonneg : 0 ≤ (1 / (J : ℝ)) := by positivity
  calc ‖∑ i : Fin N,
        (blockEmbed (n := fun _ ↦ d) i
            ((1 / (J : ℝ)) • ∑ j : Fin J, featureLossCoeff D y w x i j • D i j) -
          blockEmbed (n := fun _ ↦ d) i
            ((1 / (J : ℝ)) • ∑ j : Fin J, featureLossCoeff D y w x' i j • D i j))‖
      ≤ ∑ i : Fin N, ‖blockEmbed (n := fun _ ↦ d) i
          ((1 / (J : ℝ)) • ∑ j : Fin J,
            (featureLossCoeff D y w x i j - featureLossCoeff D y w x' i j) • D i j)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_sub, ← smul_sub, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ (D i j)]
    _ = ∑ i : Fin N, ‖(1 / (J : ℝ)) • ∑ j : Fin J,
          (featureLossCoeff D y w x i j - featureLossCoeff D y w x' i j) • D i j‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ (blockEmbed (n := fun _ ↦ d) i).norm_map _
    _ ≤ ∑ i : Fin N, (1 / (J : ℝ)) * ∑ j : Fin J,
          |featureLossCoeff D y w x i j - featureLossCoeff D y w x' i j| * ‖D i j‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg hinv_nonneg]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) hinv_nonneg
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin N, (1 / (J : ℝ)) * ∑ j : Fin J,
          (|w i| * ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) *
            ‖x - x'‖) * ‖D i j‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (abs_featureLossCoeff_sub_le D hy w x x' i j) (norm_nonneg _)) hinv_nonneg
    _ = (1 / (J : ℝ)) * ∑ i : Fin N, (∑ j : Fin J,
          |w i| * ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖D i j‖) *
          ‖x - x'‖ := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ((1 / (J : ℝ)) * (∑ i : Fin N, ∑ j : Fin J,
          |w i| * ((1 / 64) * (∑ m : Fin N, |w m| * ‖D m j‖) + ‖D i j‖) * ‖D i j‖)) *
          ‖x - x'‖ := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ featureLossLip₁ D w * ‖x - x'‖ := by
        rw [featureLossLip₁_def]
        nlinarith [norm_nonneg (x - x')]

/-- Standing regularity bundle `IsSmoothLipschitzBoundedBelow` for `distributedFeatureLoss D y w`
with explicit positive Lipschitz constants `featureLossLip₀ D w` and `featureLossLip₁ D w` and
lower bound `0`. -/
theorem isSmoothLipschitzBoundedBelow_distributedFeatureLoss {N J d : ℕ} (hJ : 0 < J)
    (D : Fin N → Fin J → EuclideanSpace ℝ (Fin d))
    {y : Fin J → ℝ} (hy : ∀ j, |y j| ≤ 1) (w : Fin N → ℝ) :
    0 < featureLossLip₀ D w ∧ 0 < featureLossLip₁ D w ∧
      IsSmoothLipschitzBoundedBelow (featureLossLip₀ D w) (featureLossLip₁ D w) 0
        (distributedFeatureLoss D y w) (distributedFeatureLossGrad D y w) := by
  have h0 : 0 < featureLossLip₀ D w := featureLossLip₀_pos D w
  have h1 : 0 < featureLossLip₁ D w := featureLossLip₁_pos D w
  refine ⟨h0, h1, h0.le, abs_distributedFeatureLoss_sub_le hJ D hy w,
    ⟨h1.le, hasFDerivAt_distributedFeatureLoss D y w,
      norm_distributedFeatureLossGrad_sub_le hJ D hy w⟩,
    distributedFeatureLoss_nonneg D y w⟩

end LogisticFeatureLoss

/-! ### Section 2: Asynchronous Two-Point Estimator Trajectory and Unbiasedness -/

section TwoPointComparison

/-- Joint state `(x_t, z_t)` of the asynchronous two-point zeroth-order algorithm at step `t`,
where `x_t` is the joint decision iterate and `z_t i = x_{t - M}` is the most recent decision
point at which agent `i` queried (initialized to `x₀` at `t = 0`). -/
@[expose]
def twoPointAsyncState {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) :
    ℕ → AsyncSampleSpace N (fun _ ↦ d) →
      UniformBlockEuclidean N d × (Fin N → UniformBlockEuclidean N d)
  | 0, _ => (x₀, fun _ ↦ x₀)
  | t + 1, ω =>
    let st := twoPointAsyncState f μ α x₀ t ω
    let i := selectedAgent t ω
    let u := samplePerturb t ω i
    let q := st.1 + μ i • blockEmbed i u
    let g := ((f q - f (st.2 i)) / μ i) • blockEmbed i u
    (st.1 - α i • g, Function.update st.2 i st.1)

/-- Joint decision iterate `x_t` produced by the asynchronous two-point method at time `t`. -/
@[expose]
def twoPointAsyncIterate {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) : UniformBlockEuclidean N d :=
  (twoPointAsyncState f μ α x₀ t ω).1

/-- Defining formula for `twoPointAsyncIterate`. -/
theorem twoPointAsyncIterate_def {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncIterate f μ α x₀ t ω = (twoPointAsyncState f μ α x₀ t ω).1 := rfl

/-- Stored most recent decision point `x_{t - M}` queried by agent `i` at time `t`. -/
@[expose]
def twoPointAsyncPrevIterate {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) : Fin N → UniformBlockEuclidean N d :=
  (twoPointAsyncState f μ α x₀ t ω).2

/-- Defining formula for `twoPointAsyncPrevIterate`. -/
theorem twoPointAsyncPrevIterate_def {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncPrevIterate f μ α x₀ t ω = (twoPointAsyncState f μ α x₀ t ω).2 := rfl

/-- Asynchronous two-point zeroth-order gradient estimator
`G_{\mu_i}(x_t) = ((f(x_t + \mu_i u_t) - f(x_{t - M})) / \mu_i) u_t` for agent `i` at step `t`. -/
@[expose]
def twoPointAsyncGradEst {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) : UniformBlockEuclidean N d :=
  ((f (twoPointAsyncIterate f μ α x₀ t ω + μ i • blockEmbed i (samplePerturb t ω i)) -
    f (twoPointAsyncPrevIterate f μ α x₀ t ω i)) / μ i) • blockEmbed i (samplePerturb t ω i)

/-- Defining formula for `twoPointAsyncGradEst`. -/
theorem twoPointAsyncGradEst_def {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncGradEst f μ α x₀ i t ω =
      ((f (twoPointAsyncIterate f μ α x₀ t ω + μ i • blockEmbed i (samplePerturb t ω i)) -
        f (twoPointAsyncPrevIterate f μ α x₀ t ω i)) / μ i) •
        blockEmbed i (samplePerturb t ω i) := rfl

/-- Initial iterate `twoPointAsyncIterate f μ α x₀ 0 ω = x₀`. -/
@[simp]
theorem twoPointAsyncIterate_zero {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncIterate f μ α x₀ 0 ω = x₀ := rfl

/-- Initial stored decision points `twoPointAsyncPrevIterate f μ α x₀ 0 ω = fun _ ↦ x₀`. -/
@[simp]
theorem twoPointAsyncPrevIterate_zero {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncPrevIterate f μ α x₀ 0 ω = fun _ ↦ x₀ := rfl

/-- One-step update rule for `twoPointAsyncIterate`:
`x_{t + 1} = x_t - α_{i_t} • G_{\mu_{i_t}}(x_t)`. -/
theorem twoPointAsyncIterate_succ {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncIterate f μ α x₀ (t + 1) ω =
      twoPointAsyncIterate f μ α x₀ t ω -
        α (selectedAgent t ω) •
          twoPointAsyncGradEst f μ α x₀ (selectedAgent t ω) t ω := rfl

/-- One-step update rule for `twoPointAsyncPrevIterate`. -/
theorem twoPointAsyncPrevIterate_succ {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncPrevIterate f μ α x₀ (t + 1) ω =
      Function.update (twoPointAsyncPrevIterate f μ α x₀ t ω) (selectedAgent t ω)
        (twoPointAsyncIterate f μ α x₀ t ω) := rfl

/-- For the active agent `selectedAgent t ω`, `twoPointAsyncPrevIterate` updates to `x_t`. -/
@[simp]
theorem twoPointAsyncPrevIterate_succ_self {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncPrevIterate f μ α x₀ (t + 1) ω (selectedAgent t ω) =
      twoPointAsyncIterate f μ α x₀ t ω := by
  rw [twoPointAsyncPrevIterate_succ, Function.update_self]

/-- For every inactive agent `j ≠ selectedAgent t ω`, `twoPointAsyncPrevIterate` stays unchanged.
-/
@[simp]
theorem twoPointAsyncPrevIterate_succ_ne {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) {j : Fin N} (hj : j ≠ selectedAgent t ω) :
    twoPointAsyncPrevIterate f μ α x₀ (t + 1) ω j =
      twoPointAsyncPrevIterate f μ α x₀ t ω j := by
  rw [twoPointAsyncPrevIterate_succ, Function.update_of_ne hj]

private def twoPointAsyncStatePrefix {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) :
    (k : ℕ) → (Finset.range k → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))) →
      UniformBlockEuclidean N d × (Fin N → UniformBlockEuclidean N d)
  | 0, _ => (x₀, fun _ ↦ x₀)
  | k + 1, η =>
    let ηPrev : Finset.range k → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d)) :=
      fun s ↦ η ⟨s.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 s.2))⟩
    let st := twoPointAsyncStatePrefix f μ α x₀ k ηPrev
    let step := η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩
    let i := step.1
    let u := step.2 i
    let q := st.1 + μ i • blockEmbed i u
    let g := ((f q - f (st.2 i)) / μ i) • blockEmbed i u
    (st.1 - α i • g, Function.update st.2 i st.1)

private lemma twoPointAsyncState_eq_prefix {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (k : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncState f μ α x₀ k ω =
      twoPointAsyncStatePrefix f μ α x₀ k ((Finset.range k).restrict ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [twoPointAsyncState, twoPointAsyncStatePrefix]
    have hprev :
        (fun s : Finset.range k ↦
          (Finset.range (k + 1)).restrict ω
            ⟨s.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 s.2))⟩) =
          (Finset.range k).restrict ω := rfl
    have hstep :
        (Finset.range (k + 1)).restrict ω ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩ =
          ω k := rfl
    rw [hprev, hstep, ← ih]
    rfl

private lemma measurable_select_twoPoint {Ω E : Type*} {N : ℕ} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {idx : Ω → Fin N} (hidx : Measurable idx) {g : Fin N → Ω → E}
    (hg : ∀ i : Fin N, Measurable (g i)) :
    Measurable (fun ω ↦ g (idx ω) ω) := by
  have hsum : (fun ω ↦ g (idx ω) ω) =
      fun ω ↦ ∑ i : Fin N, if i = idx ω then g i ω else 0 := by
    ext ω
    simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hset : MeasurableSet {ω : Ω | i = idx ω} := by
    convert hidx (measurableSet_singleton i) using 1
    ext ω
    simp [eq_comm]
  exact Measurable.ite hset (hg i) measurable_const

private lemma measurable_twoPointAsyncStatePrefix {N d : ℕ}
    {f : UniformBlockEuclidean N d → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    Measurable (twoPointAsyncStatePrefix f μ α x₀ k) := by
  induction k with
  | zero =>
    simpa [twoPointAsyncStatePrefix] using
      (measurable_const : Measurable
        (fun _ : Finset.range 0 →
          Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d)) ↦
          (x₀, fun _ : Fin N ↦ x₀)))
  | succ k ih =>
    let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
    let prevMap : (Finset.range (k + 1) → Step) → (Finset.range k → Step) :=
      fun η s ↦ η ⟨s.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 s.2))⟩
    have hprev : Measurable prevMap := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hst : Measurable (fun η ↦ twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)) :=
      ih.comp hprev
    have hst1 : Measurable (fun η ↦ (twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).1) :=
      measurable_fst.comp hst
    have hst2 : Measurable (fun η ↦ (twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).2) :=
      measurable_snd.comp hst
    have hstep : Measurable (fun η : Finset.range (k + 1) → Step ↦
        η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩) := measurable_pi_apply _
    have hi : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) := measurable_fst.comp hstep
    have huAll : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2) := measurable_snd.comp hstep
    let emb : Fin N → (Finset.range (k + 1) → Step) → UniformBlockEuclidean N d :=
      fun i η ↦ blockEmbed (n := fun _ ↦ d) i
        ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2 i)
    have hemb : Measurable (fun η : Finset.range (k + 1) → Step ↦
        blockEmbed (n := fun _ ↦ d) (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
          ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
            (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) :=
      measurable_select_twoPoint (g := emb) hi fun i ↦
        (blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
          ((measurable_pi_apply i).comp huAll)
    have hμi : Measurable (fun η : Finset.range (k + 1) → Step ↦
        μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) :=
      (Measurable.of_discrete (f := μ)).comp hi
    have hαi : Measurable (fun η : Finset.range (k + 1) → Step ↦
        α (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) :=
      (Measurable.of_discrete (f := α)).comp hi
    have hq : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).1 +
          μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1 •
            blockEmbed (n := fun _ ↦ d) (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
              ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
                (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) :=
      hst1.add (hμi.smul hemb)
    have hprev_i : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).2
          (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) :=
      measurable_select_twoPoint hi fun i ↦ (measurable_pi_apply i).comp hst2
    have hg : Measurable (fun η : Finset.range (k + 1) → Step ↦
        ((f ((twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).1 +
          μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1 •
            blockEmbed (n := fun _ ↦ d) (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
              ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
                (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) -
          f ((twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).2
            (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) /
          μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) •
          blockEmbed (n := fun _ ↦ d) (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
            ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
              (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) :=
      (((hf.comp hq).sub (hf.comp hprev_i)).div hμi).smul hemb
    have hupd : Measurable (fun η : Finset.range (k + 1) → Step ↦
        Function.update (twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).2
          (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
          (twoPointAsyncStatePrefix f μ α x₀ k (prevMap η)).1) := by
      refine Measurable.of_eval fun j ↦ ?_
      simp only [Function.update_apply]
      have hset : MeasurableSet {η : Finset.range (k + 1) → Step |
          j = (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1} := by
        convert hi (measurableSet_singleton j) using 1
        ext η
        simp [eq_comm]
      exact Measurable.ite hset hst1 ((measurable_pi_apply j).comp hst2)
    exact (hst1.sub (hαi.smul hg)).prodMk hupd

/-- Measurability of `twoPointAsyncState f μ α x₀ k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_twoPointAsyncState {N d : ℕ} {f : UniformBlockEuclidean N d → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    Measurable (twoPointAsyncState f μ α x₀ k) := by
  have heq : twoPointAsyncState f μ α x₀ k =
      twoPointAsyncStatePrefix f μ α x₀ k ∘ (Finset.range k).restrict :=
    funext (twoPointAsyncState_eq_prefix f μ α x₀ k)
  rw [heq]
  exact (measurable_twoPointAsyncStatePrefix hf μ α x₀ k).comp (Finset.measurable_restrict _)

/-- Measurability of `twoPointAsyncIterate f μ α x₀ k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_twoPointAsyncIterate {N d : ℕ} {f : UniformBlockEuclidean N d → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    Measurable (twoPointAsyncIterate f μ α x₀ k) :=
  measurable_fst.comp (measurable_twoPointAsyncState hf μ α x₀ k)

/-- Measurability of `twoPointAsyncPrevIterate f μ α x₀ k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_twoPointAsyncPrevIterate {N d : ℕ} {f : UniformBlockEuclidean N d → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    Measurable (twoPointAsyncPrevIterate f μ α x₀ k) :=
  measurable_snd.comp (measurable_twoPointAsyncState hf μ α x₀ k)

/-- Measurability of `twoPointAsyncGradEst f μ α x₀ i k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_twoPointAsyncGradEst {N d : ℕ} {f : UniformBlockEuclidean N d → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N)
    (k : ℕ) :
    Measurable (twoPointAsyncGradEst f μ α x₀ i k) := by
  have hemb : Measurable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      blockEmbed (n := fun _ ↦ d) i (samplePerturb k ω i)) :=
    (blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
      (measurable_samplePerturb (N := N) (n := fun _ ↦ d) k i)
  have hq : Measurable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      twoPointAsyncIterate f μ α x₀ k ω +
        μ i • blockEmbed (n := fun _ ↦ d) i (samplePerturb k ω i)) :=
    (measurable_twoPointAsyncIterate hf μ α x₀ k).add (hemb.const_smul (μ i))
  have hy : Measurable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      twoPointAsyncPrevIterate f μ α x₀ k ω i) :=
    (measurable_pi_apply i).comp (measurable_twoPointAsyncPrevIterate hf μ α x₀ k)
  exact (((hf.comp hq).sub (hf.comp hy)).div_const (μ i)).smul hemb

private lemma indepFun_twoPointAsyncState_samplePerturb {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) (i : Fin N) :
    ProbabilityTheory.IndepFun (twoPointAsyncState f μ α x₀ k)
      (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ samplePerturb k ω i)
      (asyncMeasure p (fun _ ↦ d)) := by
  have heq : twoPointAsyncState f μ α x₀ k =
      twoPointAsyncStatePrefix f μ α x₀ k ∘ (Finset.range k).restrict :=
    funext (twoPointAsyncState_eq_prefix f μ α x₀ k)
  rw [heq]
  exact (indepFun_restrict_range_step p k).comp
    (measurable_twoPointAsyncStatePrefix hf μ α x₀ k)
    ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_of_lipschitz_twoPoint {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : E, |f x - f y| ≤ L₀ * dist x y) : Measurable f := by
  have hlip : LipschitzWith (Real.toNNReal (max L₀ 0)) f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal (max L₀ 0) (le_max_right L₀ 0), Real.dist_eq]
      exact (hf x y).trans (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) dist_nonneg)
  exact hlip.continuous.measurable

private lemma memLp_finset_sum_twoPoint {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι)
    {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_smul_div_le_twoPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L₀ : ℝ} (hf : ∀ x y : E, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : ℝ} (hμ : μ ≠ 0) (x y v : E) (u : ℝ) (hv : ‖v‖ = u) :
    ‖((f (x + μ • v) - f y) / μ) • v‖ ≤
      (max L₀ 0 / |μ|) * (‖x - y‖ * u) + max L₀ 0 * (u ^ 2) := by
  set L₀' : ℝ := max L₀ 0
  have hL₀' : 0 ≤ L₀' := le_max_right L₀ 0
  have hμ_pos : 0 < |μ| := abs_pos.2 hμ
  rw [norm_smul, Real.norm_eq_abs, abs_div, hv]
  have hdiff : |f (x + μ • v) - f y| ≤ L₀' * (‖x - y‖ + |μ| * u) := by
    calc |f (x + μ • v) - f y|
        ≤ L₀ * ‖(x + μ • v) - y‖ := hf _ _
      _ ≤ L₀' * ‖(x - y) + μ • v‖ := by
          rw [show (x + μ • v) - y = (x - y) + μ • v by abel]
          exact mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (norm_nonneg _)
      _ ≤ L₀' * (‖x - y‖ + |μ| * u) := by
          refine mul_le_mul_of_nonneg_left ?_ hL₀'
          calc ‖(x - y) + μ • v‖
              ≤ ‖x - y‖ + ‖μ • v‖ := norm_add_le _ _
            _ = ‖x - y‖ + |μ| * u := by rw [norm_smul, Real.norm_eq_abs, hv]
  have hdiv : |f (x + μ • v) - f y| / |μ| ≤ (L₀' / |μ|) * (‖x - y‖ + |μ| * u) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hdiff hμ_pos.le
  calc (|f (x + μ • v) - f y| / |μ|) * u
      ≤ (L₀' / |μ|) * (‖x - y‖ + |μ| * u) * u :=
        mul_le_mul_of_nonneg_right hdiv (hv ▸ norm_nonneg v)
    _ = (L₀' / |μ|) * (‖x - y‖ * u) + L₀' * (u ^ 2) := by
        have hμ_ne : |μ| ≠ 0 := hμ_pos.ne'
        field_simp

private lemma memLp_two_twoPointAsyncGradEst_step {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ)
    (hxk : MemLp (twoPointAsyncIterate f μ α x₀ k) 2 (asyncMeasure p (fun _ ↦ d)))
    (hyk : ∀ j : Fin N,
      MemLp (fun ω ↦ twoPointAsyncPrevIterate f μ α x₀ k ω j) 2 (asyncMeasure p (fun _ ↦ d)))
    (i : Fin N) :
    MemLp (twoPointAsyncGradEst f μ α x₀ i k) 2 (asyncMeasure p (fun _ ↦ d)) := by
  have hf_meas : Measurable f :=
    measurable_of_lipschitz_twoPoint (fun x y ↦ by simpa only [dist_eq_norm] using hf x y)
  let X : AsyncSampleSpace N (fun _ ↦ d) → ℝ :=
    fun ω ↦ ‖twoPointAsyncIterate f μ α x₀ k ω - twoPointAsyncPrevIterate f μ α x₀ k ω i‖
  let U : AsyncSampleSpace N (fun _ ↦ d) → ℝ := fun ω ↦ ‖samplePerturb k ω i‖
  have hX_mem : MemLp X 2 (asyncMeasure p (fun _ ↦ d)) := (hxk.sub (hyk i)).norm
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) (asyncMeasure p (fun _ ↦ d)) := hX_mem.integrable_sq
  have hU_mem : MemLp U 2 (asyncMeasure p (fun _ ↦ d)) := memLp_two_norm_samplePerturb p k i
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) (asyncMeasure p (fun _ ↦ d)) := hU_mem.integrable_sq
  have hU2_mem : MemLp (fun ω ↦ U ω ^ 2) 2 (asyncMeasure p (fun _ ↦ d)) :=
    memLp_two_norm_sq_samplePerturb p k i
  have hindep : ProbabilityTheory.IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ U ω ^ 2)
      (asyncMeasure p (fun _ ↦ d)) := by
    have hφ : Measurable (fun st : UniformBlockEuclidean N d ×
        (Fin N → UniformBlockEuclidean N d) ↦ ‖st.1 - st.2 i‖ ^ 2) := by fun_prop
    have hψ : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) := by fun_prop
    exact (indepFun_twoPointAsyncState_samplePerturb p hf_meas μ α x₀ k i).comp hφ hψ
  have hXU2_int : Integrable (fun ω ↦ (X ω * U ω) ^ 2) (asyncMeasure p (fun _ ↦ d)) := by
    have heq : (fun ω ↦ (X ω * U ω) ^ 2) = fun ω ↦ X ω ^ 2 * U ω ^ 2 :=
      funext fun ω ↦ mul_pow (X ω) (U ω) 2
    rw [heq]
    exact hindep.integrable_mul hX2_int hU2_int
  have hXU_meas : AEStronglyMeasurable (fun ω ↦ X ω * U ω) (asyncMeasure p (fun _ ↦ d)) :=
    ((measurable_twoPointAsyncIterate hf_meas μ α x₀ k).sub
      ((measurable_pi_apply i).comp
        (measurable_twoPointAsyncPrevIterate hf_meas μ α x₀ k))).norm.mul
      (measurable_samplePerturb k i).norm |>.aestronglyMeasurable
  have hXU_mem : MemLp (fun ω ↦ X ω * U ω) 2 (asyncMeasure p (fun _ ↦ d)) :=
    (memLp_two_iff_integrable_sq hXU_meas).2 hXU2_int
  have hdom_mem : MemLp (fun ω ↦ (max L₀ 0 / |μ i|) * (X ω * U ω) + max L₀ 0 * (U ω ^ 2))
      2 (asyncMeasure p (fun _ ↦ d)) :=
    (hXU_mem.const_mul (max L₀ 0 / |μ i|)).add (hU2_mem.const_mul (max L₀ 0))
  refine hdom_mem.mono'
    (measurable_twoPointAsyncGradEst hf_meas μ α x₀ i k).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  exact norm_smul_div_le_twoPoint hf (hμ i) _ _ _ _ ((blockEmbed (n := fun _ ↦ d) i).norm_map _)

/-- Inductive `L²` integrability (`MemLp ... 2`) of both `twoPointAsyncIterate f μ α x₀ k` and
every coordinate `twoPointAsyncPrevIterate f μ α x₀ k · i` for all `k : ℕ`, under global
`L₀`-Lipschitzness of `f` and nonzero smoothing parameters `μ i ≠ 0`. -/
theorem memLp_two_twoPointAsyncIterate_and_prevIterate {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    MemLp (twoPointAsyncIterate f μ α x₀ k) 2 (asyncMeasure p (fun _ ↦ d)) ∧
      ∀ i : Fin N,
        MemLp (fun ω ↦ twoPointAsyncPrevIterate f μ α x₀ k ω i) 2
          (asyncMeasure p (fun _ ↦ d)) := by
  have hf_meas : Measurable f :=
    measurable_of_lipschitz_twoPoint (fun x y ↦ by simpa only [dist_eq_norm] using hf x y)
  induction k with
  | zero =>
    exact ⟨memLp_const x₀, fun _ ↦ memLp_const x₀⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hyk⟩
    have hgrad : ∀ i : Fin N,
        MemLp (twoPointAsyncGradEst f μ α x₀ i k) 2 (asyncMeasure p (fun _ ↦ d)) :=
      memLp_two_twoPointAsyncGradEst_step p hf hμ α x₀ k hxk hyk
    have hstep_mem : MemLp
        (fun ω ↦ α (selectedAgent k ω) •
          twoPointAsyncGradEst f μ α x₀ (selectedAgent k ω) k ω)
        2 (asyncMeasure p (fun _ ↦ d)) := by
      have hmeas : Measurable
          (fun ω ↦ α (selectedAgent k ω) •
            twoPointAsyncGradEst f μ α x₀ (selectedAgent k ω) k ω) :=
        measurable_select_twoPoint (measurable_selectedAgent k) fun i ↦
          (measurable_twoPointAsyncGradEst hf_meas μ α x₀ i k).const_smul (α i)
      have hterm : ∀ i : Fin N, MemLp (fun ω ↦ |α i| * ‖twoPointAsyncGradEst f μ α x₀ i k ω‖)
          2 (asyncMeasure p (fun _ ↦ d)) := fun i ↦ by
        simpa only [smul_eq_mul] using (hgrad i).norm.const_mul |α i|
      have hsum_mem : MemLp
          (fun ω ↦ ∑ i : Fin N, |α i| * ‖twoPointAsyncGradEst f μ α x₀ i k ω‖)
          2 (asyncMeasure p (fun _ ↦ d)) :=
        memLp_finset_sum_twoPoint Finset.univ fun i _ ↦ hterm i
      refine hsum_mem.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (abs_nonneg _)
          (norm_nonneg (twoPointAsyncGradEst f μ α x₀ i k ω)))
        (Finset.mem_univ (selectedAgent k ω))
    have hx_succ : MemLp (twoPointAsyncIterate f μ α x₀ (k + 1)) 2
        (asyncMeasure p (fun _ ↦ d)) := by
      have heq : twoPointAsyncIterate f μ α x₀ (k + 1) =
          twoPointAsyncIterate f μ α x₀ k -
            fun ω ↦ α (selectedAgent k ω) •
              twoPointAsyncGradEst f μ α x₀ (selectedAgent k ω) k ω :=
        funext (twoPointAsyncIterate_succ f μ α x₀ k)
      rw [heq]
      exact hxk.sub hstep_mem
    refine ⟨hx_succ, fun j ↦ ?_⟩
    have hy_meas : Measurable (fun ω ↦ twoPointAsyncPrevIterate f μ α x₀ (k + 1) ω j) :=
      (measurable_pi_apply j).comp (measurable_twoPointAsyncPrevIterate hf_meas μ α x₀ (k + 1))
    have hdom_j : MemLp (fun ω ↦
        ‖twoPointAsyncIterate f μ α x₀ k ω‖ +
          ‖twoPointAsyncPrevIterate f μ α x₀ k ω j‖) 2 (asyncMeasure p (fun _ ↦ d)) :=
      hxk.norm.add (hyk j).norm
    refine hdom_j.mono' hy_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    by_cases hij : j = selectedAgent k ω
    · subst hij
      rw [twoPointAsyncPrevIterate_succ_self]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [twoPointAsyncPrevIterate_succ_ne f μ α x₀ k ω hij]
      exact le_add_of_nonneg_left (norm_nonneg _)

/-- `MemLp ... 2` membership for `twoPointAsyncIterate f μ α x₀ k`. -/
theorem memLp_two_twoPointAsyncIterate {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    MemLp (twoPointAsyncIterate f μ α x₀ k) 2 (asyncMeasure p (fun _ ↦ d)) :=
  (memLp_two_twoPointAsyncIterate_and_prevIterate p hf hμ α x₀ k).1

/-- `MemLp ... 2` membership for `twoPointAsyncPrevIterate f μ α x₀ k · i`. -/
theorem memLp_two_twoPointAsyncPrevIterate {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) (i : Fin N) :
    MemLp (fun ω ↦ twoPointAsyncPrevIterate f μ α x₀ k ω i) 2 (asyncMeasure p (fun _ ↦ d)) :=
  (memLp_two_twoPointAsyncIterate_and_prevIterate p hf hμ α x₀ k).2 i

/-- `MemLp ... 2` membership for `twoPointAsyncGradEst f μ α x₀ i k`. -/
theorem memLp_two_twoPointAsyncGradEst {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (i : Fin N) (k : ℕ) :
    MemLp (twoPointAsyncGradEst f μ α x₀ i k) 2 (asyncMeasure p (fun _ ↦ d)) :=
  memLp_two_twoPointAsyncGradEst_step p hf hμ α x₀ k
    (memLp_two_twoPointAsyncIterate p hf hμ α x₀ k)
    (memLp_two_twoPointAsyncPrevIterate p hf hμ α x₀ k) i

/-- Bochner integrability of `twoPointAsyncGradEst f μ α x₀ i k` under
`asyncMeasure p (fun _ ↦ d)`. -/
theorem integrable_twoPointAsyncGradEst {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (i : Fin N) (k : ℕ) :
    Integrable (twoPointAsyncGradEst f μ α x₀ i k) (asyncMeasure p (fun _ ↦ d)) :=
  (memLp_two_twoPointAsyncGradEst p hf hμ α x₀ i k).integrable one_le_two

/-- Bochner integrability of `twoPointAsyncIterate f μ α x₀ k` under
`asyncMeasure p (fun _ ↦ d)`. -/
theorem integrable_twoPointAsyncIterate {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    Integrable (twoPointAsyncIterate f μ α x₀ k) (asyncMeasure p (fun _ ↦ d)) :=
  (memLp_two_twoPointAsyncIterate p hf hμ α x₀ k).integrable one_le_two

/-- Bochner integrability of `twoPointAsyncPrevIterate f μ α x₀ k · i` under
`asyncMeasure p (fun _ ↦ d)`. -/
theorem integrable_twoPointAsyncPrevIterate {N d : ℕ} (p : PMF (Fin N))
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ twoPointAsyncPrevIterate f μ α x₀ k ω i)
      (asyncMeasure p (fun _ ↦ d)) :=
  (memLp_two_twoPointAsyncPrevIterate p hf hμ α x₀ k i).integrable one_le_two

/-- Every two-point block gradient estimator `twoPointAsyncGradEst f μ α x₀ i t ω` lies in the
range of the `i`-th block embedding `blockEmbed (n := fun _ ↦ d) i`. -/
theorem twoPointAsyncGradEst_mem_range {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) (t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    twoPointAsyncGradEst f μ α x₀ i t ω ∈ Set.range (blockEmbed (n := fun _ ↦ d) i) := by
  rw [twoPointAsyncGradEst_def, ← (blockEmbed (n := fun _ ↦ d) i).map_smul]
  exact Set.mem_range_self _

private lemma blockGradProj_eq_continuousAdjoint {N d : ℕ} (i : Fin N)
    (v : UniformBlockEuclidean N d) :
    blockGradProj (n := fun _ ↦ d) i v =
      blockEmbed (n := fun _ ↦ d) i
        ((blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap.adjoint v) := rfl

/-- Unbiasedness of the asynchronous two-point gradient estimator `twoPointAsyncGradEst`:
`∫ ω, twoPointAsyncGradEst f μ α x₀ i k ω ∂(asyncMeasure p (fun _ ↦ d))` equals the expected
local Gaussian-smoothed block gradient at `twoPointAsyncIterate f μ α x₀ k`. -/
theorem integral_twoPointAsyncGradEst_eq {N d : ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (hreg : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : Fin N → ℝ} (hμ : ∀ j : Fin N, μ j ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (i : Fin N) (k : ℕ) :
    ∫ ω, twoPointAsyncGradEst f μ α x₀ i k ω ∂(asyncMeasure p (fun _ ↦ d)) =
      ∫ ω, blockGradProj (n := fun _ ↦ d) i
        (Optimization.subspaceGaussianSmoothGrad (blockEmbed (n := fun _ ↦ d) i)
          gradf (μ i) (twoPointAsyncIterate f μ α x₀ k ω)) ∂(asyncMeasure p (fun _ ↦ d)) := by
  let P : Measure (AsyncSampleSpace N (fun _ ↦ d)) := asyncMeasure p (fun _ ↦ d)
  let ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] UniformBlockEuclidean N d :=
    blockEmbed (n := fun _ ↦ d) i
  let W : AsyncSampleSpace N (fun _ ↦ d) →
      UniformBlockEuclidean N d × UniformBlockEuclidean N d :=
    fun ω ↦ (twoPointAsyncIterate f μ α x₀ k ω, twoPointAsyncPrevIterate f μ α x₀ k ω i)
  let U : AsyncSampleSpace N (fun _ ↦ d) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ samplePerturb k ω i
  have hf_meas : Measurable f := hreg.measurable
  have hW_meas : Measurable W :=
    (measurable_twoPointAsyncIterate hf_meas μ α x₀ k).prodMk
      ((measurable_pi_apply i).comp (measurable_twoPointAsyncPrevIterate hf_meas μ α x₀ k))
  have hU_meas : Measurable U := measurable_samplePerturb k i
  have hWU_indep : ProbabilityTheory.IndepFun W U P := by
    let g : (Finset.range k → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))) →
        UniformBlockEuclidean N d × UniformBlockEuclidean N d :=
      fun η ↦ ((twoPointAsyncStatePrefix f μ α x₀ k η).1,
        (twoPointAsyncStatePrefix f μ α x₀ k η).2 i)
    have hg : Measurable g :=
      (measurable_fst.comp (measurable_twoPointAsyncStatePrefix hf_meas μ α x₀ k)).prodMk
        ((measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_twoPointAsyncStatePrefix hf_meas μ α x₀ k)))
    have hW_eq : W = g ∘ (Finset.range k).restrict := by
      ext ω
      · simp [W, g, twoPointAsyncIterate_def, twoPointAsyncState_eq_prefix]
      · simp [W, g, twoPointAsyncPrevIterate_def, twoPointAsyncState_eq_prefix]
    rw [hW_eq]
    exact (indepFun_restrict_range_step p k).comp hg ((measurable_pi_apply i).comp measurable_snd)
  have hmap_prod : P.map (fun ω ↦ (W ω, U ω)) =
      (P.map W).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [hWU_indep.map_prod_eq_prod_map_map hW_meas.aemeasurable hU_meas.aemeasurable,
      (samplePerturb_hasLaw (N := N) (n := fun _ ↦ d) p k i).map_eq]
  let Φ : (UniformBlockEuclidean N d × UniformBlockEuclidean N d) ×
      EuclideanSpace ℝ (Fin d) → UniformBlockEuclidean N d :=
    fun z ↦ ((f (z.1.1 + μ i • ι z.2) - f z.1.2) / μ i) • ι z.2
  have hΦ_cont : Continuous Φ := by
    have hcont_f : Continuous f := hreg.continuous
    refine Continuous.smul (Continuous.div_const (Continuous.sub ?_ ?_) (μ i)) ?_
    · exact hcont_f.comp (continuous_fst.fst.add
        ((continuous_const (y := μ i)).smul (ι.continuous.comp continuous_snd)))
    · exact hcont_f.comp continuous_fst.snd
    · exact ι.continuous.comp continuous_snd
  have hΦ_int : Integrable Φ
      ((P.map W).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    rw [← hmap_prod]
    refine (integrable_map_measure hΦ_cont.aestronglyMeasurable
      (hW_meas.prodMk hU_meas).aemeasurable).2 ?_
    exact integrable_twoPointAsyncGradEst p hreg.lipschitz_bound hμ α x₀ i k
  have h_inner : ∀ xy : UniformBlockEuclidean N d × UniformBlockEuclidean N d,
      ∫ u : EuclideanSpace ℝ (Fin d), Φ (xy, u)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) =
        blockGradProj (n := fun _ ↦ d) i
          (Optimization.subspaceGaussianSmoothGrad ι gradf (μ i) xy.1) := by
    intro xy
    have hU_id : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin d) → _)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hZ_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ f xy.2)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integrable_const (f xy.2)
    have hZU_indep : ProbabilityTheory.IndepFun (fun _ : EuclideanSpace ℝ (Fin d) ↦ f xy.2)
        id (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ProbabilityTheory.indepFun_const_left (f xy.2) id
    have hres := Optimization.integral_residualFeedbackEst_eq hreg.hasLipschitzGrad ι
      (hμ i) xy.1 hU_id hZ_int hZU_indep
    dsimp only [Φ, id_eq] at hres ⊢
    rw [hres, blockGradProj_eq_continuousAdjoint]
  let Ψ : UniformBlockEuclidean N d × UniformBlockEuclidean N d → UniformBlockEuclidean N d :=
    fun xy ↦ blockGradProj (n := fun _ ↦ d) i
      (Optimization.subspaceGaussianSmoothGrad ι gradf (μ i) xy.1)
  have hΨ_cont : Continuous Ψ := by
    have hsmooth_lip : LipschitzWith (Real.toNNReal (max L₁ 0))
        (Optimization.subspaceGaussianSmoothGrad ι gradf (μ i)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.coe_toNNReal (max L₁ 0) (le_max_right L₁ 0), dist_eq_norm, dist_eq_norm]
        exact ((Optimization.hasLipschitzGrad_subspaceGaussianSmooth
          hreg.hasLipschitzGrad ι (μ i)).lipschitz a b).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (norm_nonneg _))
    have hproj_cont : Continuous (blockGradProj (n := fun _ ↦ d) i) :=
      ι.continuous.comp (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap.adjoint.continuous
    exact hproj_cont.comp (hsmooth_lip.continuous.comp continuous_fst)
  calc ∫ ω, twoPointAsyncGradEst f μ α x₀ i k ω ∂P
      = ∫ ω, Φ (W ω, U ω) ∂P := rfl
    _ = ∫ z, Φ z ∂(P.map (fun ω ↦ (W ω, U ω))) :=
        (integral_map (hW_meas.prodMk hU_meas).aemeasurable
          hΦ_cont.aestronglyMeasurable).symm
    _ = ∫ z, Φ z ∂((P.map W).prod
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
        rw [hmap_prod]
    _ = ∫ xy : UniformBlockEuclidean N d × UniformBlockEuclidean N d,
          (∫ u : EuclideanSpace ℝ (Fin d), Φ (xy, u)
            ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) ∂(P.map W) :=
        integral_prod Φ hΦ_int
    _ = ∫ xy : UniformBlockEuclidean N d × UniformBlockEuclidean N d, Ψ xy ∂(P.map W) :=
        integral_congr_ae (Eventually.of_forall h_inner)
    _ = ∫ ω, Ψ (W ω) ∂P :=
        integral_map hW_meas.aemeasurable hΨ_cont.aestronglyMeasurable
    _ = ∫ ω, blockGradProj (n := fun _ ↦ d) i
          (Optimization.subspaceGaussianSmoothGrad (blockEmbed (n := fun _ ↦ d) i)
            gradf (μ i) (twoPointAsyncIterate f μ α x₀ k ω)) ∂P := rfl

end TwoPointComparison

/-! ### Section 3: Concrete Section 4 Benchmark Instantiation -/

section BenchmarkWitness

/-- Uniform agent activation probability distribution `p_i = 1 / 5` over `N = 5` agents. -/
@[expose]
def section4UniformPMF : PMF (Fin 5) :=
  PMF.ofFintype (fun _ : Fin 5 ↦ (1 / 5 : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])

/-- Defining formula for `section4UniformPMF`. -/
theorem section4UniformPMF_def :
    section4UniformPMF =
      PMF.ofFintype (fun _ : Fin 5 ↦ (1 / 5 : ℝ≥0∞))
        (by simp [ENNReal.mul_inv_cancel]) := rfl

/-- Each of the `5` agents has mass `(1 / 5 : ℝ≥0∞)` under `section4UniformPMF`. -/
@[simp]
theorem section4UniformPMF_apply (i : Fin 5) :
    section4UniformPMF i = 1 / 5 := rfl

/-- Each of the `5` agents has real activation probability `1 / 5` under `section4UniformPMF`. -/
theorem toReal_section4UniformPMF_apply (i : Fin 5) :
    (section4UniformPMF i).toReal = 1 / 5 := by
  rw [section4UniformPMF_apply, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Concrete benchmark instantiation of the Section 4 distributed logistic regression feature
learning problem (`N = 5` agents, `J = 20` data points, local dimension `d = 10`, binary labels
`y_j ∈ {-1, 1}`, smoothing radius `μ = 0.1`, stepsize `α = 0.5`, uniform activation
`p_i = 1 / 5`): verifies non-constancy, positive Lipschitz/smoothness constants `L₀, L₁ > 0`,
`IsSmoothLipschitzBoundedBelow L₀ L₁ 0`, and `L²` integrability of both the residual-feedback
and two-point asynchronous trajectories for all `k : ℕ`. -/
theorem section4_benchmark_witness :
    ∃ (D : Fin 5 → Fin 20 → EuclideanSpace ℝ (Fin 10))
      (y : Fin 20 → ℝ) (w : Fin 5 → ℝ) (L₀ L₁ : ℝ),
      (∀ j : Fin 20, y j ∈ ({-1, 1} : Set ℝ)) ∧
      0 < L₀ ∧ 0 < L₁ ∧
      (∃ x x' : UniformBlockEuclidean 5 10,
        distributedFeatureLoss D y w x ≠ distributedFeatureLoss D y w x') ∧
      IsSmoothLipschitzBoundedBelow L₀ L₁ 0
        (distributedFeatureLoss D y w) (distributedFeatureLossGrad D y w) ∧
      (∀ i : Fin 5, (section4UniformPMF i).toReal = 1 / 5) ∧
      (∀ k : ℕ, MemLp (asyncIterate (distributedFeatureLoss D y w)
        (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 2) 0 k) 2
          (asyncMeasure section4UniformPMF (fun _ ↦ 10))) ∧
      (∀ k : ℕ, MemLp (twoPointAsyncIterate (distributedFeatureLoss D y w)
        (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 2) 0 k) 2
          (asyncMeasure section4UniformPMF (fun _ ↦ 10))) := by
  let D : Fin 5 → Fin 20 → EuclideanSpace ℝ (Fin 10) := fun i j ↦
    EuclideanSpace.single ⟨(i.1 + j.1) % 10, Nat.mod_lt _ (by decide)⟩ (1 : ℝ)
  let y : Fin 20 → ℝ := fun j ↦ if j.1 % 2 = 0 then 1 else -1
  let w : Fin 5 → ℝ := fun i ↦ ((i.1 : ℝ) + 1) / 5
  have hy_mem : ∀ j : Fin 20, y j ∈ ({-1, 1} : Set ℝ) := fun j ↦ by
    dsimp only [y]
    split_ifs <;> simp
  have hy_abs : ∀ j : Fin 20, |y j| ≤ 1 := fun j ↦ by
    rcases hy_mem j with hj | hj <;> rw [hj] <;> norm_num
  obtain ⟨hL₀, hL₁, hreg⟩ :=
    isSmoothLipschitzBoundedBelow_distributedFeatureLoss (by decide : 0 < 20) D hy_abs w
  have hne : ∃ x x' : UniformBlockEuclidean 5 10,
      distributedFeatureLoss D y w x ≠ distributedFeatureLoss D y w x' := by
    let e0 : EuclideanSpace ℝ (Fin 10) := EuclideanSpace.single 0 (1 : ℝ)
    let x' : UniformBlockEuclidean 5 10 := blockEmbed (n := fun _ ↦ 10) 0 ((10 : ℝ) • e0)
    have hx'0 : x' 0 = (10 : ℝ) • e0 := blockEmbed_apply_same (n := fun _ ↦ 10) 0 ((10 : ℝ) • e0)
    have hx'm : ∀ m : Fin 5, m ≠ 0 → x' m = 0 := fun m hm ↦
      blockEmbed_apply_ne (n := fun _ ↦ 10) hm ((10 : ℝ) • e0)
    have hd_dot : ∀ j : Fin 20, ⟪D 0 j, e0⟫ = if j.1 % 10 = 0 then 1 else 0 := fun j ↦ by
      dsimp only [D, e0]
      rw [EuclideanSpace.inner_single_left]
      simp only [Fin.val_zero, Nat.zero_add, RCLike.conj_to_real, one_mul, PiLp.single_apply]
      by_cases hj : j.1 % 10 = 0
      · have hfin : (⟨j.1 % 10, Nat.mod_lt j.1 (by decide)⟩ : Fin 10) = 0 := Fin.ext hj
        rw [ite_eq_left hfin, ite_eq_left hj]
      · have hfin : (⟨j.1 % 10, Nat.mod_lt j.1 (by decide)⟩ : Fin 10) ≠ 0 := by
          intro heq
          exact hj (congrArg Fin.val heq)
        rw [ite_eq_right hfin, ite_eq_right hj]
    have hlt_j : ∀ j : Fin 20,
        Real.softplus (-y j * ∑ m : Fin 5, w m * Real.sigmoid ⟪D m j, x' m⟫) ≤
          Real.softplus (-y j * ∑ m : Fin 5,
            w m * Real.sigmoid ⟪D m j, (0 : UniformBlockEuclidean 5 10) m⟫) := by
      intro j
      have hm_eq : ∀ m : Fin 5, m ≠ 0 →
          w m * Real.sigmoid ⟪D m j, x' m⟫ =
            w m * Real.sigmoid ⟪D m j, (0 : UniformBlockEuclidean 5 10) m⟫ := fun m hm ↦ by
        rw [hx'm m hm, PiLp.zero_apply]
      have hsum_cmp :
          ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0, w m * Real.sigmoid ⟪D m j, x' m⟫ =
            ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0,
              w m * Real.sigmoid ⟪D m j, (0 : UniformBlockEuclidean 5 10) m⟫ :=
        Finset.sum_congr rfl fun m hm ↦ hm_eq m (Finset.ne_of_mem_erase hm)
      have hsplit1 : ∑ m : Fin 5, w m * Real.sigmoid ⟪D m j, x' m⟫ =
          w 0 * Real.sigmoid ⟪D 0 j, x' 0⟫ +
            ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0, w m * Real.sigmoid ⟪D m j, x' m⟫ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
      have hsplit0 :
          ∑ m : Fin 5, w m * Real.sigmoid ⟪D m j, (0 : UniformBlockEuclidean 5 10) m⟫ =
            w 0 * Real.sigmoid ⟪D 0 j, (0 : UniformBlockEuclidean 5 10) 0⟫ +
              ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0,
                w m * Real.sigmoid ⟪D m j, (0 : UniformBlockEuclidean 5 10) m⟫ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
      by_cases hj : j.1 % 10 = 0
      · have hj2 : j.1 % 2 = 0 := by omega
        have hy1 : y j = 1 := by dsimp [y]; simp [hj2]
        have hdot1 : ⟪D 0 j, x' 0⟫ = 10 := by
          rw [hx'0, real_inner_smul_right, hd_dot j, ite_eq_left hj, mul_one]
        have hdot0 : ⟪D 0 j, (0 : UniformBlockEuclidean 5 10) 0⟫ = 0 := by simp
        have hsig_lt : Real.sigmoid (0 : ℝ) < Real.sigmoid (10 : ℝ) :=
          Real.sigmoid_strictMono (by norm_num)
        have hw0 : (0 : ℝ) < w 0 := by dsimp [w]; norm_num
        have hlogit :
            -y j * ∑ m : Fin 5, w m * Real.sigmoid ⟪D m j, x' m⟫ <
              -y j * ∑ m : Fin 5,
                w m * Real.sigmoid ⟪D m j, (0 : UniformBlockEuclidean 5 10) m⟫ := by
          rw [hy1, hsplit1, hsplit0, hsum_cmp, hdot1, hdot0]
          nlinarith
        exact (Real.strictMono_softplus hlogit).le
      · have hdot0 : ⟪D 0 j, x' 0⟫ = 0 := by
          rw [hx'0, real_inner_smul_right, hd_dot j, ite_eq_right hj, mul_zero]
        have hzero0 : ⟪D 0 j, (0 : UniformBlockEuclidean 5 10) 0⟫ = 0 := by simp
        rw [hsplit1, hsplit0, hsum_cmp, hdot0, hzero0]
    have hlt0 :
        Real.softplus (-y 0 * ∑ m : Fin 5, w m * Real.sigmoid ⟪D m 0, x' m⟫) <
          Real.softplus (-y 0 * ∑ m : Fin 5,
            w m * Real.sigmoid ⟪D m 0, (0 : UniformBlockEuclidean 5 10) m⟫) := by
      have hm_eq : ∀ m : Fin 5, m ≠ 0 →
          w m * Real.sigmoid ⟪D m 0, x' m⟫ =
            w m * Real.sigmoid ⟪D m 0, (0 : UniformBlockEuclidean 5 10) m⟫ := fun m hm ↦ by
        rw [hx'm m hm, PiLp.zero_apply]
      have hsum_cmp :
          ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0, w m * Real.sigmoid ⟪D m 0, x' m⟫ =
            ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0,
              w m * Real.sigmoid ⟪D m 0, (0 : UniformBlockEuclidean 5 10) m⟫ :=
        Finset.sum_congr rfl fun m hm ↦ hm_eq m (Finset.ne_of_mem_erase hm)
      have hsplit1 : ∑ m : Fin 5, w m * Real.sigmoid ⟪D m 0, x' m⟫ =
          w 0 * Real.sigmoid ⟪D 0 0, x' 0⟫ +
            ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0, w m * Real.sigmoid ⟪D m 0, x' m⟫ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
      have hsplit0 :
          ∑ m : Fin 5, w m * Real.sigmoid ⟪D m 0, (0 : UniformBlockEuclidean 5 10) m⟫ =
            w 0 * Real.sigmoid ⟪D 0 0, (0 : UniformBlockEuclidean 5 10) 0⟫ +
              ∑ m ∈ (Finset.univ : Finset (Fin 5)).erase 0,
                w m * Real.sigmoid ⟪D m 0, (0 : UniformBlockEuclidean 5 10) m⟫ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
      have hy0 : y 0 = 1 := rfl
      have hdot1 : ⟪D 0 0, x' 0⟫ = 10 := by
        rw [hx'0, real_inner_smul_right, hd_dot 0]
        norm_num
      have hdot0 : ⟪D 0 0, (0 : UniformBlockEuclidean 5 10) 0⟫ = 0 := by simp
      have hsig_lt : Real.sigmoid (0 : ℝ) < Real.sigmoid (10 : ℝ) :=
        Real.sigmoid_strictMono (by norm_num)
      have hw0 : (0 : ℝ) < w 0 := by dsimp [w]; norm_num
      refine Real.strictMono_softplus ?_
      rw [hy0, hsplit1, hsplit0, hsum_cmp, hdot1, hdot0]
      nlinarith
    have hsum_lt :
        ∑ j : Fin 20, Real.softplus (-y j * ∑ m : Fin 5, w m * Real.sigmoid ⟪D m j, x' m⟫) <
          ∑ j : Fin 20, Real.softplus (-y j * ∑ m : Fin 5,
            w m * Real.sigmoid ⟪D m j, (0 : UniformBlockEuclidean 5 10) m⟫) :=
      Finset.sum_lt_sum (fun j _ ↦ hlt_j j) ⟨0, Finset.mem_univ 0, hlt0⟩
    refine ⟨x', 0, ne_of_lt ?_⟩
    rw [distributedFeatureLoss_eq_softplus, distributedFeatureLoss_eq_softplus]
    exact mul_lt_mul_of_pos_left hsum_lt (by norm_num)
  have hμ : ∀ _i : Fin 5, (1 / 10 : ℝ) ≠ 0 := fun _ ↦ by norm_num
  refine ⟨D, y, w, featureLossLip₀ D w, featureLossLip₁ D w, hy_mem, hL₀, hL₁, hne, hreg,
    toReal_section4UniformPMF_apply, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact memLp_two_asyncIterate section4UniformPMF hreg.lipschitz_bound hμ _ 0 k
  · exact memLp_two_twoPointAsyncIterate section4UniformPMF hreg.lipschitz_bound hμ _ 0 k

end BenchmarkWitness

end Papers.arxiv_2109_13866

end

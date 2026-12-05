module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy C. Y. Chan, Douglas S. Fearing,
   Craig Fernandes, Stephanie Kovalchik, "A Markov process approach to untangling intention
   versus execution in tennis", arXiv:2110.01527 (v1), https://arxiv.org/abs/2110.01527. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bivariate Gaussian Execution Error, Empirical Intention PMFs, and Serve-Fault Bayes Rule

This module formalizes the probabilistic shot-landing, intention-estimation, and serve-fault
components for the tennis Markov decision model under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_01527.CourtPoint` and `Papers.arxiv_2110_01527.CovMatrix2`:
  two-dimensional Euclidean court coordinates $\mathbb{R}^2$ and $2 \times 2$ real covariance
  matrices.
* `Papers.arxiv_2110_01527.executionGaussian`: scaled bivariate Gaussian landing distribution
  $\mathcal{N}(\boldsymbol{\mu}_{s,a}, \varepsilon \boldsymbol{\Sigma}_{s,a})$ on `CourtPoint`,
  together with `executionGaussian_one` (perfect execution at $\varepsilon = 1$),
  `executionGaussian_zero`, `integral_executionGaussian`, `covMatrix_executionGaussian`, Loewner
  monotonicity `smul_cov_mono`, and Markov-kernel packaging `executionKernel` /
  `executionKernelOfMeasurable`.
* `Papers.arxiv_2110_01527.IsPerfectExecutionCalibrated`: calibration predicate requiring
  $90\%$ probability mass inside the intended region $R(a)$ at $\varepsilon = 1$.
* `Papers.arxiv_2110_01527.executionGaussian_eq_map_stdGaussian`,
  `Papers.arxiv_2110_01527.executionGaussian_anti_of_starConvex`,
  `Papers.arxiv_2110_01527.executionGaussian_compl_mono_of_starConvex`,
  `Papers.arxiv_2110_01527.tendsto_toReal_executionGaussian_zero_of_isBounded`, and
  `Papers.arxiv_2110_01527.tendsto_toReal_executionGaussian_compl_one_of_isBounded`:
  radial standard-Gaussian representation, monotonicity of out-of-intention execution error as
  $\varepsilon$ increases on `StarConvex ℝ` / `Convex ℝ` court regions, and high-error asymptotic
  limits as $\varepsilon \to \infty$, accompanied by calibrated 2D rectangular court cells
  `courtRectangle` (`exists_calibrated_courtRectangle`).
* `Papers.arxiv_2110_01527.actionHitCount`, `Papers.arxiv_2110_01527.inboundHitCount`, and
  `Papers.arxiv_2110_01527.empiricalIntentionPMF`: empirical action-region counts and normalized
  inbound intention distribution $f_s(a)$ on permissible actions $A_s$.
* `Papers.arxiv_2110_01527.condProb_firstServe_given_fault`,
  `Papers.arxiv_2110_01527.condProb_secondServe_given_fault`, and
  `Papers.arxiv_2110_01527.sackmann_serve_fault_bayes_approx`: conditional-probability Bayes'
  formula for distinguishing first versus second serves given a serve fault, together with the
  numerical calibration $0.379 \cdot 0.725 / 0.302 \approx 0.91$.

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Section 4.1.2 (Actions) and Section 4.1.3 (Transition
probabilities — serve fault Bayes rule, fitting the intention distribution, fitting the execution
distribution, and scaling the execution error $\varepsilon$).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal Real Topology MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2110_01527

/-! ### 1. Bivariate Gaussian Execution Distribution and Covariance Scaling -/

/-- A ball landing location on the two-dimensional tennis court plane $\mathbb{R}^2$. -/
abbrev CourtPoint : Type := EuclideanSpace ℝ (Fin 2)

/-- A $2 \times 2$ real covariance matrix parameterizing bivariate shot dispersion. -/
abbrev CovMatrix2 : Type := Matrix (Fin 2) (Fin 2) ℝ

section ExecutionGaussian

variable {S A : Type*}

/-- Bivariate Gaussian execution distribution $\mathcal{N}(\boldsymbol{\mu}_{s,a},
\varepsilon \boldsymbol{\Sigma}_{s,a})$ of ball landing locations on `CourtPoint` for state `s`,
intended action `a`, and covariance-scaling execution-error parameter `ε`. -/
def executionGaussian (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (ε : ℝ) (s : S) (a : A) : Measure CourtPoint :=
  ProbabilityTheory.multivariateGaussian (μ s a) (ε • cov s a)

lemma executionGaussian_def (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (ε : ℝ) (s : S) (a : A) :
    executionGaussian μ cov ε s a =
      ProbabilityTheory.multivariateGaussian (μ s a) (ε • cov s a) := by
  rfl

/-- Every execution distribution `executionGaussian μ cov ε s a` is a Gaussian measure on
`CourtPoint`. -/
instance instIsGaussianExecutionGaussian (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (ε : ℝ) (s : S) (a : A) :
    ProbabilityTheory.IsGaussian (executionGaussian μ cov ε s a) := by
  rw [executionGaussian_def]
  infer_instance

/-- Every execution distribution `executionGaussian μ cov ε s a` is a probability measure on
`CourtPoint`. -/
instance instIsProbabilityMeasureExecutionGaussian (μ : S → A → CourtPoint)
    (cov : S → A → CovMatrix2) (ε : ℝ) (s : S) (a : A) :
    IsProbabilityMeasure (executionGaussian μ cov ε s a) := by
  rw [executionGaussian_def]
  infer_instance

/-- At unit error scale `ε = 1`, `executionGaussian` recovers the fitted perfect-execution
bivariate Gaussian distribution $\mathcal{N}(\boldsymbol{\mu}_{s,a}, \boldsymbol{\Sigma}_{s,a})$. -/
@[simp, grind =]
lemma executionGaussian_one (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2) (s : S) (a : A) :
    executionGaussian μ cov 1 s a = ProbabilityTheory.multivariateGaussian (μ s a) (cov s a) := by
  simp [executionGaussian_def]

/-- At zero covariance scale `ε = 0`, `executionGaussian` collapses to the point mass at the mean
landing location `μ s a`. -/
@[simp, grind =]
lemma executionGaussian_zero (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2) (s : S) (a : A) :
    executionGaussian μ cov 0 s a = Measure.dirac (μ s a) := by
  simp [executionGaussian_def]

/-- For nonpositive `ε ≤ 0` and positive-semidefinite base covariance `cov s a`,
`executionGaussian` equals the Dirac measure at `μ s a`. -/
lemma executionGaussian_of_nonpos (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    {ε : ℝ} {s : S} {a : A} (hcov : (cov s a).PosSemidef) (hε : ε ≤ 0) :
    executionGaussian μ cov ε s a = Measure.dirac (μ s a) := by
  rcases hε.eq_or_lt with rfl | hlt
  · exact executionGaussian_zero μ cov s a
  · by_cases hzero : cov s a = 0
    · simp [executionGaussian_def, hzero]
    · rw [executionGaussian_def, ProbabilityTheory.multivariateGaussian_of_not_posSemidef]
      intro hneg
      have htr_nonneg : 0 ≤ (ε • cov s a).trace := hneg.trace_nonneg
      rw [Matrix.trace_smul, smul_eq_mul] at htr_nonneg
      have htr_pos : 0 < (cov s a).trace :=
        lt_of_le_of_ne hcov.trace_nonneg (Ne.symm (hcov.trace_eq_zero_iff.not.mpr hzero))
      linarith [mul_neg_of_neg_of_pos hlt htr_pos]

/-- The Bochner expectation of `executionGaussian μ cov ε s a` equals the intended target center
`μ s a` for every scaling parameter `ε`. -/
@[simp, grind =]
lemma integral_executionGaussian (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (ε : ℝ) (s : S) (a : A) :
    ∫ x, x ∂executionGaussian μ cov ε s a = μ s a := by
  rw [executionGaussian_def]
  exact ProbabilityTheory.integral_id_multivariateGaussian

lemma integral_eval_executionGaussian (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (ε : ℝ) (s : S) (a : A) (i : Fin 2) :
    ∫ x, x i ∂executionGaussian μ cov ε s a = μ s a i := by
  rw [executionGaussian_def]
  exact TauCeti.Probability.integral_eval_multivariateGaussian (μ s a) (ε • cov s a) i

/-- Under nonnegative scaling `0 ≤ ε` and positive-semidefinite base covariance `cov s a`, the
covariance bilinear form of `executionGaussian μ cov ε s a` scales linearly by `ε`. -/
lemma covarianceBilin_executionGaussian (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    {ε : ℝ} {s : S} {a : A} (hε : 0 ≤ ε) (hcov : (cov s a).PosSemidef) (x y : CourtPoint) :
    ProbabilityTheory.covarianceBilin (executionGaussian μ cov ε s a) x y =
      ε * (x.ofLp ⬝ᵥ (cov s a) *ᵥ y.ofLp) := by
  rw [executionGaussian_def,
    ProbabilityTheory.covarianceBilin_multivariateGaussian (hcov.smul hε),
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Under nonnegative scaling `0 ≤ ε` and positive-semidefinite base covariance `cov s a`, the
covariance matrix of `executionGaussian μ cov ε s a` is `ε • cov s a`. -/
theorem covMatrix_executionGaussian (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    {ε : ℝ} {s : S} {a : A} (hε : 0 ≤ ε) (hcov : (cov s a).PosSemidef) :
    TauCeti.covMatrix (executionGaussian μ cov ε s a) = ε • cov s a := by
  rw [executionGaussian_def,
    TauCeti.Probability.covMatrix_multivariateGaussian (μ s a) (hcov.smul hε)]

/-- Positive semidefiniteness of the covariance increment `(ε₂ - ε₁) • cov s a` when `ε₁ ≤ ε₂`. -/
lemma posSemidef_sub_smul_cov (cov : S → A → CovMatrix2) {ε₁ ε₂ : ℝ} {s : S} {a : A}
    (hcov : (cov s a).PosSemidef) (hε : ε₁ ≤ ε₂) :
    ((ε₂ - ε₁) • cov s a).PosSemidef :=
  hcov.smul (sub_nonneg.mpr hε)

/-- Loewner-order monotonicity of the scaled covariance matrix `ε • cov s a` with respect to the
execution-error parameter `ε`. -/
theorem smul_cov_mono (cov : S → A → CovMatrix2) {ε₁ ε₂ : ℝ} {s : S} {a : A}
    (hcov : (cov s a).PosSemidef) (hε : ε₁ ≤ ε₂) :
    ε₁ • cov s a ≤ ε₂ • cov s a := by
  rw [Matrix.le_iff, ← sub_smul]
  exact posSemidef_sub_smul_cov cov hcov hε

/-- Loewner-order monotonicity of the realized covariance matrix of `executionGaussian` for
`0 ≤ ε₁ ≤ ε₂`. -/
theorem covMatrix_executionGaussian_mono (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    {ε₁ ε₂ : ℝ} {s : S} {a : A} (hcov : (cov s a).PosSemidef) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    TauCeti.covMatrix (executionGaussian μ cov ε₁ s a) ≤
      TauCeti.covMatrix (executionGaussian μ cov ε₂ s a) := by
  rw [covMatrix_executionGaussian μ cov hε₁ hcov,
    covMatrix_executionGaussian μ cov (hε₁.trans hε) hcov]
  exact smul_cov_mono cov hcov hε

/-- Perfect-execution calibration condition: at unit error scale `ε = 1`, each state-action
execution Gaussian places $90\%$ ($9 / 10$) of its probability mass inside the intended court
region `R a`. -/
def IsPerfectExecutionCalibrated (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (R : A → Set CourtPoint) : Prop :=
  ∀ s a, (executionGaussian μ cov 1 s a (R a)).toReal = 9 / 10

lemma isPerfectExecutionCalibrated_def (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (R : A → Set CourtPoint) :
    IsPerfectExecutionCalibrated μ cov R =
      (∀ s a, (executionGaussian μ cov 1 s a (R a)).toReal = 9 / 10) := by
  rfl

@[simp, grind =]
lemma isPerfectExecutionCalibrated_iff (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (R : A → Set CourtPoint) :
    IsPerfectExecutionCalibrated μ cov R ↔
      ∀ s a, (executionGaussian μ cov 1 s a (R a)).toReal = 9 / 10 :=
  Iff.rfl

/-- Under `IsPerfectExecutionCalibrated`, the complementary out-of-intention probability at `ε = 1`
is $1 / 10$ whenever `R a` is measurable. -/
lemma IsPerfectExecutionCalibrated.toReal_compl {μ : S → A → CourtPoint}
    {cov : S → A → CovMatrix2} {R : A → Set CourtPoint}
    (hcal : IsPerfectExecutionCalibrated μ cov R) (s : S) {a : A} (hR : MeasurableSet (R a)) :
    (executionGaussian μ cov 1 s a (R a)ᶜ).toReal = 1 / 10 := by
  have hsum := measureReal_add_measureReal_compl (μ := executionGaussian μ cov 1 s a) hR
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hsum
  linarith [ (isPerfectExecutionCalibrated_iff μ cov R).mp hcal s a ]

end ExecutionGaussian

section ExecutionKernel

variable {S A : Type*}

/-- Joint measurability of `executionGaussian` in `(ε, s, a)` when `μ` and `cov` are measurable on
`S × A`. -/
lemma measurable_executionGaussian_triple [MeasurableSpace S] [MeasurableSpace A]
    {μ : S → A → CourtPoint} {cov : S → A → CovMatrix2}
    (hμ : Measurable (Function.uncurry μ)) (hcov : Measurable (Function.uncurry cov)) :
    Measurable (fun q : ℝ × S × A ↦ executionGaussian μ cov q.1 q.2.1 q.2.2) := by
  have hparam : Measurable (fun q : ℝ × S × A ↦ (μ q.2.1 q.2.2, q.1 • cov q.2.1 q.2.2)) :=
    (hμ.comp measurable_snd).prodMk (measurable_fst.smul (hcov.comp measurable_snd))
  exact ProbabilityTheory.measurable_multivariateGaussian.comp hparam

/-- Measurability of `p ↦ executionGaussian μ cov ε p.1 p.2` on arbitrary measurable state-action
spaces when `μ` and `cov` are measurable in `(s, a)`. -/
lemma measurable_executionGaussian_uncurry [MeasurableSpace S] [MeasurableSpace A]
    {μ : S → A → CourtPoint} {cov : S → A → CovMatrix2}
    (hμ : Measurable (Function.uncurry μ)) (hcov : Measurable (Function.uncurry cov)) (ε : ℝ) :
    Measurable (fun p : S × A ↦ executionGaussian μ cov ε p.1 p.2) :=
  (measurable_executionGaussian_triple hμ hcov).comp (measurable_const.prodMk measurable_id)

/-- Markov kernel from `S × A` to `CourtPoint` sending `(s, a)` to `executionGaussian μ cov ε s a`
for general measurable spaces equipped with measurable parameter maps `μ` and `cov`. -/
def executionKernelOfMeasurable [MeasurableSpace S] [MeasurableSpace A]
    (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (hμ : Measurable (Function.uncurry μ)) (hcov : Measurable (Function.uncurry cov)) (ε : ℝ) :
    ProbabilityTheory.Kernel (S × A) CourtPoint where
  toFun p := executionGaussian μ cov ε p.1 p.2
  measurable' := measurable_executionGaussian_uncurry hμ hcov ε

lemma executionKernelOfMeasurable_def [MeasurableSpace S] [MeasurableSpace A]
    (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (hμ : Measurable (Function.uncurry μ)) (hcov : Measurable (Function.uncurry cov)) (ε : ℝ) :
    executionKernelOfMeasurable μ cov hμ hcov ε =
      ⟨fun p ↦ executionGaussian μ cov ε p.1 p.2,
        measurable_executionGaussian_uncurry hμ hcov ε⟩ := by
  rfl

@[simp, grind =]
lemma executionKernelOfMeasurable_apply [MeasurableSpace S] [MeasurableSpace A]
    (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (hμ : Measurable (Function.uncurry μ)) (hcov : Measurable (Function.uncurry cov))
    (ε : ℝ) (p : S × A) :
    executionKernelOfMeasurable μ cov hμ hcov ε p = executionGaussian μ cov ε p.1 p.2 := by
  rfl

/-- `executionKernelOfMeasurable` is a Markov kernel on `S × A`. -/
instance instIsMarkovKernelExecutionKernelOfMeasurable [MeasurableSpace S] [MeasurableSpace A]
    (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (hμ : Measurable (Function.uncurry μ)) (hcov : Measurable (Function.uncurry cov)) (ε : ℝ) :
    ProbabilityTheory.IsMarkovKernel (executionKernelOfMeasurable μ cov hμ hcov ε) :=
  ⟨fun p ↦ by rw [executionKernelOfMeasurable_apply]; infer_instance⟩

/-- Markov kernel from a discrete state-action product space `S × A` to `CourtPoint` sending
`(s, a)` to `executionGaussian μ cov ε s a`. -/
def executionKernel [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace (S × A)]
    (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2) (ε : ℝ) :
    ProbabilityTheory.Kernel (S × A) CourtPoint :=
  executionKernelOfMeasurable μ cov Measurable.of_discrete Measurable.of_discrete ε

lemma executionKernel_def [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace (S × A)]
    (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2) (ε : ℝ) :
    executionKernel μ cov ε =
      executionKernelOfMeasurable μ cov Measurable.of_discrete Measurable.of_discrete ε := by
  rfl

@[simp, grind =]
lemma executionKernel_apply [MeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace (S × A)] (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (ε : ℝ) (p : S × A) :
    executionKernel μ cov ε p = executionGaussian μ cov ε p.1 p.2 := by
  rfl

/-- `executionKernel μ cov ε` is a Markov kernel on discrete state-action spaces. -/
instance instIsMarkovKernelExecutionKernel [MeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace (S × A)] (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    (ε : ℝ) :
    ProbabilityTheory.IsMarkovKernel (executionKernel μ cov ε) := by
  rw [executionKernel_def]
  infer_instance

end ExecutionKernel

/-! ### 2. Gaussian Spread, Star-Shaped Regions, Monotonicity, and High-Error Asymptotics -/

section GaussianSpread

variable {S A : Type*}

/-- Continuous functional calculus square root scales by `√ε` on positive-semidefinite $2 \times 2$
covariance matrices for `0 ≤ ε`. -/
lemma cfc_sqrt_smul_of_posSemidef {M : CovMatrix2} {ε : ℝ} (hε : 0 ≤ ε) (hM : M.PosSemidef) :
    CFC.sqrt (ε • M) = Real.sqrt ε • CFC.sqrt M := by
  have ha : 0 ≤ ε • M := Matrix.nonneg_iff_posSemidef.mpr (hM.smul hε)
  have hsqrt_psd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hb : 0 ≤ Real.sqrt ε • CFC.sqrt M :=
    Matrix.nonneg_iff_posSemidef.mpr (hsqrt_psd.smul (Real.sqrt_nonneg ε))
  rw [CFC.sqrt_eq_iff (ε • M) (Real.sqrt ε • CFC.sqrt M) ha hb, smul_mul_smul_comm,
    Real.mul_self_sqrt hε, CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM)]

/-- Radial scaling representation of `executionGaussian`: for `0 ≤ ε` and positive-semidefinite
`cov s a`, `executionGaussian μ cov ε s a` is the pushforward of `stdGaussian CourtPoint` under
$z \mapsto \boldsymbol{\mu}_{s,a} + \sqrt{\varepsilon}\,\boldsymbol{\Sigma}_{s,a}^{1/2} z$. -/
theorem executionGaussian_eq_map_stdGaussian (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    {ε : ℝ} {s : S} {a : A} (hε : 0 ≤ ε) (hcov : (cov s a).PosSemidef) :
    executionGaussian μ cov ε s a =
      (ProbabilityTheory.stdGaussian CourtPoint).map
        (fun z ↦ μ s a + Real.sqrt ε • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (cov s a)) z) := by
  rw [executionGaussian_def, ProbabilityTheory.multivariateGaussian,
    cfc_sqrt_smul_of_posSemidef hε hcov]
  simp [map_smul]

/-- Increasing the execution-error covariance scale from `ε₁` to `ε₂` (`0 ≤ ε₁ ≤ ε₂`) decreases
(antitone) the probability that a shot lands inside any measurable region `R` star-convex at the
intended target `μ s a` (`StarConvex ℝ (μ s a) R`). -/
theorem executionGaussian_anti_of_starConvex (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    {ε₁ ε₂ : ℝ} {s : S} {a : A} {R : Set CourtPoint}
    (hcov : (cov s a).PosSemidef) (hR_meas : MeasurableSet R)
    (hR_star : _root_.StarConvex ℝ (μ s a) R) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    executionGaussian μ cov ε₂ s a R ≤ executionGaussian μ cov ε₁ s a R := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (cov s a))
  have hε₂ : 0 ≤ ε₂ := hε₁.trans hε
  rw [executionGaussian_eq_map_stdGaussian μ cov hε₁ hcov,
    executionGaussian_eq_map_stdGaussian μ cov hε₂ hcov,
    Measure.map_apply (by fun_prop) hR_meas, Measure.map_apply (by fun_prop) hR_meas]
  refine measure_mono fun z hz ↦ ?_
  change μ s a + Real.sqrt ε₂ • L z ∈ R at hz
  change μ s a + Real.sqrt ε₁ • L z ∈ R
  rcases hε₂.eq_or_lt with hzero | hpos
  · have hε₁_zero : ε₁ = 0 := le_antisymm (hε.trans hzero.symm.le) hε₁
    simpa [← hzero, hε₁_zero] using hz
  · have hsqrt₂_pos : 0 < Real.sqrt ε₂ := Real.sqrt_pos.mpr hpos
    let t : ℝ := Real.sqrt ε₁ / Real.sqrt ε₂
    have hmem := hR_star.add_smul_sub_mem hz (div_nonneg (Real.sqrt_nonneg ε₁) hsqrt₂_pos.le)
      (div_le_one_of_le₀ (Real.sqrt_le_sqrt hε) hsqrt₂_pos.le)
    have hscale :
        μ s a + t • ((μ s a + Real.sqrt ε₂ • L z) - μ s a) = μ s a + Real.sqrt ε₁ • L z := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hsqrt₂_pos.ne']
    rwa [hscale] at hmem

/-- Real-valued version of `executionGaussian_anti_of_starConvex`: intended-region hit probability
is antitone in the execution-error parameter `ε`. -/
theorem toReal_executionGaussian_anti_of_starConvex (μ : S → A → CourtPoint)
    (cov : S → A → CovMatrix2) {ε₁ ε₂ : ℝ} {s : S} {a : A} {R : Set CourtPoint}
    (hcov : (cov s a).PosSemidef) (hR_meas : MeasurableSet R)
    (hR_star : _root_.StarConvex ℝ (μ s a) R) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    (executionGaussian μ cov ε₂ s a R).toReal ≤ (executionGaussian μ cov ε₁ s a R).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (executionGaussian_anti_of_starConvex μ cov hcov hR_meas hR_star hε₁ hε)

/-- Increasing the execution-error covariance scale from `ε₁` to `ε₂` (`0 ≤ ε₁ ≤ ε₂`) increases
(monotone) the probability `executionGaussian μ cov ε s a Rᶜ` that a shot lands outside the
intended star-convex region `R` (`StarConvex ℝ (μ s a) R`). -/
theorem executionGaussian_compl_mono_of_starConvex (μ : S → A → CourtPoint)
    (cov : S → A → CovMatrix2) {ε₁ ε₂ : ℝ} {s : S} {a : A} {R : Set CourtPoint}
    (hcov : (cov s a).PosSemidef) (hR_meas : MeasurableSet R)
    (hR_star : _root_.StarConvex ℝ (μ s a) R) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    executionGaussian μ cov ε₁ s a Rᶜ ≤ executionGaussian μ cov ε₂ s a Rᶜ := by
  rw [prob_compl_eq_one_sub hR_meas, prob_compl_eq_one_sub hR_meas]
  exact tsub_le_tsub_left (executionGaussian_anti_of_starConvex μ cov hcov hR_meas hR_star hε₁ hε) 1

/-- Real-valued version of `executionGaussian_compl_mono_of_starConvex`: out-of-intention execution
error probability is monotone in `ε`. -/
theorem toReal_executionGaussian_compl_mono_of_starConvex (μ : S → A → CourtPoint)
    (cov : S → A → CovMatrix2) {ε₁ ε₂ : ℝ} {s : S} {a : A} {R : Set CourtPoint}
    (hcov : (cov s a).PosSemidef) (hR_meas : MeasurableSet R)
    (hR_star : _root_.StarConvex ℝ (μ s a) R) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    (executionGaussian μ cov ε₁ s a Rᶜ).toReal ≤ (executionGaussian μ cov ε₂ s a Rᶜ).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (executionGaussian_compl_mono_of_starConvex μ cov hcov hR_meas hR_star hε₁ hε)

private lemma toEuclideanCLM_cfc_sqrt_eq_zero_iff {M : CovMatrix2} (hM : M.PosDef)
    {z : CourtPoint} :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M) z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  have hMz : Matrix.toEuclideanCLM (𝕜 := ℝ) M z = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef), map_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hz, map_zero]
  have hvec : M *ᵥ z.ofLp = 0 := by
    simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congr_arg WithLp.ofLp hMz
  by_contra hz0
  have hlp : z.ofLp ≠ 0 := fun h ↦ hz0 (WithLp.ofLp_injective 2 h)
  have hpos := hM.re_dotProduct_pos hlp
  rw [hvec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma stdGaussian_courtPoint_singleton_zero :
    ProbabilityTheory.stdGaussian CourtPoint ({0} : Set CourtPoint) = 0 := by
  rw [← ProbabilityTheory.multivariateGaussian_zero_one]
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : CourtPoint)) (S := (1 : CovMatrix2)) Matrix.PosSemidef.one (i := (0 : Fin 2))
  have hsub : ({0} : Set CourtPoint) ⊆ (fun x : CourtPoint ↦ x 0) ⁻¹' ({0} : Set ℝ) := by
    intro x hx
    simp [Set.mem_singleton_iff.mp hx]
  refine measure_mono_null hsub ?_
  rw [hmp.measure_preimage (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet]
  have hmean : (0 : CourtPoint) 0 = 0 := rfl
  have hvar : ((1 : CovMatrix2) 0 0).toNNReal = 1 := by simp
  rw [hmean, hvar]
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  exact measure_singleton (0 : ℝ)

/-- High-error asymptotic limit: for any positive-definite base covariance `cov s a` and any
bounded region `R ⊆ CourtPoint`, the outer-measure probability `(executionGaussian μ cov ε s a R)`
converges in `ℝ` to `0` as the execution-error scale `ε → ∞`. -/
theorem tendsto_toReal_executionGaussian_zero_of_isBounded (μ : S → A → CourtPoint)
    (cov : S → A → CovMatrix2) {s : S} {a : A} {R : Set CourtPoint}
    (hcov : (cov s a).PosDef) (hR_bdd : Bornology.IsBounded R) :
    Tendsto (fun ε : ℝ ↦ (executionGaussian μ cov ε s a R).toReal) atTop (𝓝 0) := by
  obtain ⟨r, hr_sub⟩ := hR_bdd.subset_closedBall (μ s a)
  let M : ℝ := max r 0 + 1
  have hM_pos : 0 < M := by positivity
  have hR_sub : R ⊆ Metric.closedBall (μ s a) M :=
    hr_sub.trans (Metric.closedBall_subset_closedBall (by linarith [le_max_left r 0]))
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (cov s a))
  let E : ℕ → Set CourtPoint := fun n ↦ {z : CourtPoint | (n : ℝ) * ‖L z‖ ≤ M}
  have hE_meas : ∀ n, NullMeasurableSet (E n) (ProbabilityTheory.stdGaussian CourtPoint) := fun n ↦
    (isClosed_le (continuous_const.mul (continuous_norm.comp L.continuous))
      continuous_const).measurableSet.nullMeasurableSet
  have hE_anti : Antitone E := fun m n hmn z hz ↦ by
    change (m : ℝ) * ‖L z‖ ≤ M
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (norm_nonneg _)) hz
  have hE_inter : (⋂ n : ℕ, E n) ⊆ ({0} : Set CourtPoint) := by
    intro z hz
    rw [Set.mem_iInter] at hz
    rw [Set.mem_singleton_iff, ← toEuclideanCLM_cfc_sqrt_eq_zero_iff hcov]
    change L z = 0
    rw [← norm_eq_zero]
    by_contra hLz
    have hLz_pos : 0 < ‖L z‖ := lt_of_le_of_ne (norm_nonneg (L z)) (Ne.symm hLz)
    obtain ⟨n, hn⟩ := exists_nat_gt (M / ‖L z‖)
    have hgt : M < (n : ℝ) * ‖L z‖ := (div_lt_iff₀ hLz_pos).mp hn
    have hzn : (n : ℝ) * ‖L z‖ ≤ M := hz n
    linarith
  have hE_lim : Tendsto (fun n : ℕ ↦ ProbabilityTheory.stdGaussian CourtPoint (E n))
      atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top _ _⟩
    have hzero : ProbabilityTheory.stdGaussian CourtPoint (⋂ n : ℕ, E n) = 0 :=
      measure_mono_null hE_inter stdGaussian_courtPoint_singleton_zero
    rwa [hzero] at ht
  have hE_real : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.stdGaussian CourtPoint (E n)).toReal)
      atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE_lim
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  have hfloor : Tendsto (fun ε : ℝ ↦ ⌊Real.sqrt ε⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ) ^ 2, fun ε hε ↦
      Nat.le_floor ((Real.sqrt_sq (Nat.cast_nonneg n)).symm.le.trans (Real.sqrt_le_sqrt hε))⟩
  have hupper : Tendsto
      (fun ε : ℝ ↦ (ProbabilityTheory.stdGaussian CourtPoint (E ⌊Real.sqrt ε⌋₊)).toReal)
      atTop (𝓝 0) :=
    hE_real.comp hfloor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ε hε
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc
    executionGaussian μ cov ε s a R
      ≤ executionGaussian μ cov ε s a (Metric.closedBall (μ s a) M) := measure_mono hR_sub
    _ = ProbabilityTheory.stdGaussian CourtPoint
          ((fun z ↦ μ s a + Real.sqrt ε • L z) ⁻¹' Metric.closedBall (μ s a) M) := by
        rw [executionGaussian_eq_map_stdGaussian μ cov hε hcov.posSemidef,
          Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet]
    _ ≤ ProbabilityTheory.stdGaussian CourtPoint (E ⌊Real.sqrt ε⌋₊) := by
        refine measure_mono fun z hz ↦ ?_
        have hdist : Real.sqrt ε * ‖L z‖ ≤ M := by
          simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε)] using hz
        exact le_trans
          (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg ε)) (norm_nonneg _)) hdist

/-- High-error asymptotic limit for the out-of-intention complement `Rᶜ`: for any positive-definite
base covariance `cov s a` and bounded measurable `R`, the probability of missing `R` converges to
`1` as `ε → ∞`. -/
theorem tendsto_toReal_executionGaussian_compl_one_of_isBounded (μ : S → A → CourtPoint)
    (cov : S → A → CovMatrix2) {s : S} {a : A} {R : Set CourtPoint}
    (hcov : (cov s a).PosDef) (hR_bdd : Bornology.IsBounded R) (hR_meas : MeasurableSet R) :
    Tendsto (fun ε : ℝ ↦ (executionGaussian μ cov ε s a Rᶜ).toReal) atTop (𝓝 1) := by
  have heq : (fun ε : ℝ ↦ (executionGaussian μ cov ε s a Rᶜ).toReal) =
      fun ε : ℝ ↦ 1 - (executionGaussian μ cov ε s a R).toReal := by
    ext ε
    have hsum := measureReal_add_measureReal_compl (μ := executionGaussian μ cov ε s a) hR_meas
    simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hsum
    linarith
  rw [heq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_toReal_executionGaussian_zero_of_isBounded μ cov hcov hR_bdd)

/-! ### Concrete 2D Rectangular Court Regions and Calibration Witness -/

/-- Axis-aligned closed square court cell of half-width `r` centered at `c : CourtPoint`. -/
def courtRectangle (c : CourtPoint) (r : ℝ) : Set CourtPoint :=
  {x : CourtPoint | ∀ i : Fin 2, x i ∈ Set.Icc (c i - r) (c i + r)}

lemma courtRectangle_def (c : CourtPoint) (r : ℝ) :
    courtRectangle c r = {x : CourtPoint | ∀ i : Fin 2, x i ∈ Set.Icc (c i - r) (c i + r)} := by
  rfl

@[simp, grind =]
lemma mem_courtRectangle_iff {c x : CourtPoint} {r : ℝ} :
    x ∈ courtRectangle c r ↔ ∀ i : Fin 2, x i ∈ Set.Icc (c i - r) (c i + r) :=
  Iff.rfl

/-- `courtRectangle c r` is compact in `CourtPoint`. -/
lemma isCompact_courtRectangle (c : CourtPoint) (r : ℝ) :
    IsCompact (courtRectangle c r) := by
  have himg : (WithLp.toLp 2 '' Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (c i - r) (c i + r)) =
      courtRectangle c r := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, mem_courtRectangle_iff]
    refine ⟨?_, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

lemma measurableSet_courtRectangle (c : CourtPoint) (r : ℝ) :
    MeasurableSet (courtRectangle c r) :=
  (isCompact_courtRectangle c r).isClosed.measurableSet

lemma isBounded_courtRectangle (c : CourtPoint) (r : ℝ) :
    Bornology.IsBounded (courtRectangle c r) :=
  (isCompact_courtRectangle c r).isBounded

/-- `courtRectangle c r` is convex in `CourtPoint`. -/
lemma convex_courtRectangle (c : CourtPoint) (r : ℝ) :
    _root_.Convex ℝ (courtRectangle c r) := by
  intro x hx y hy a b ha hb hab i
  rw [mem_courtRectangle_iff] at hx hy
  exact convex_Icc (c i - r) (c i + r) (hx i) (hy i) ha hb hab

/-- For `0 ≤ r`, `courtRectangle c r` is star-convex at its center `c` (`StarConvex ℝ`). -/
lemma starConvex_courtRectangle (c : CourtPoint) {r : ℝ} (hr : 0 ≤ r) :
    _root_.StarConvex ℝ c (courtRectangle c r) := by
  refine (convex_courtRectangle c r).starConvex ?_
  rw [mem_courtRectangle_iff]
  intro i
  exact ⟨by linarith, by linarith⟩

/-- Product-Gaussian formula for the probability mass of `courtRectangle c r` under the isotropic
bivariate Gaussian $\mathcal{N}(c, I_2)$. -/
theorem toReal_multivariateGaussian_one_courtRectangle (c : CourtPoint) (r : ℝ) :
    (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2) (courtRectangle c r)).toReal =
      ((ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-r) r)).toReal) ^ 2 := by
  have hmap : ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2) =
      (ProbabilityTheory.stdGaussian CourtPoint).map (fun z ↦ c + z) := by
    simp [ProbabilityTheory.multivariateGaussian]
  rw [hmap, Measure.map_apply (measurable_const_add c) (measurableSet_courtRectangle c r),
    ← ProbabilityTheory.map_pi_eq_stdGaussian]
  have hpre1 : (fun z : CourtPoint ↦ c + z) ⁻¹' courtRectangle c r = courtRectangle 0 r := by
    ext z
    simp only [Set.mem_preimage, mem_courtRectangle_iff, PiLp.add_apply, PiLp.zero_apply,
      zero_sub, zero_add, Set.mem_Icc]
    exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre1, Measure.map_apply (by fun_prop) (measurableSet_courtRectangle 0 r)]
  have hpre2 : WithLp.toLp 2 ⁻¹' courtRectangle 0 r =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-r) r) := by
    ext z
    simp only [Set.mem_preimage, mem_courtRectangle_iff, Set.mem_univ_pi,
      PiLp.zero_apply, zero_sub, zero_add]
  rw [hpre2, Measure.pi_pi]
  simp [sq, ENNReal.toReal_mul]

private lemma continuous_gaussianPDFReal_std :
    Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  fun_prop

private lemma continuousOn_toReal_gaussianReal_Icc :
    ContinuousOn (fun r : ℝ ↦ (ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-r) r)).toReal)
      (Set.Ici 0) := by
  let f := ProbabilityTheory.gaussianPDFReal 0 1
  have hf_cont : Continuous f := continuous_gaussianPDFReal_std
  let F : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..u, f x
  have hF_diff : Differentiable ℝ F :=
    intervalIntegral.differentiable_integral_of_continuous hf_cont
  have hG_cont : Continuous (fun r : ℝ ↦ F r - F (-r)) :=
    hF_diff.continuous.sub (hF_diff.continuous.comp continuous_neg)
  refine hG_cont.continuousOn.congr fun r hr ↦ ?_
  have hr0 : 0 ≤ r := hr
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-r) r),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
    MeasureTheory.integral_Icc_eq_integral_Ioc' Real.volume_singleton,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-r) 0)
    (hf_cont.intervalIntegrable (μ := volume) 0 r)).symm
  rw [hadj, intervalIntegral.integral_symm 0 (-r)]
  dsimp [F]
  ring

private lemma tendsto_nat_toReal_gaussianReal_Icc :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-(n : ℝ)) n)).toReal)
      atTop (𝓝 1) := by
  let S : ℕ → Set ℝ := fun n ↦ Set.Icc (-(n : ℝ)) n
  have hmono : Monotone S := fun m n hmn x hx ↦
    ⟨by linarith [hx.1, (Nat.cast_le (α := ℝ)).mpr hmn],
     by linarith [hx.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
  have hunion : (⋃ n : ℕ, S n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Icc]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, (abs_le.mp hn).1, (abs_le.mp hn).2⟩
  have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := ProbabilityTheory.gaussianReal 0 1)
    hmono
  rw [hunion, measure_univ] at ht
  have hreal : Tendsto (ENNReal.toReal ∘ fun n : ℕ ↦ ProbabilityTheory.gaussianReal 0 1 (S n))
      atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  simpa only [Function.comp_def, ENNReal.toReal_one] using hreal

/-- Existence of a strictly positive half-width `r > 0` such that the bounded, convex, measurable
2D court cell `courtRectangle c r` carries exact probability $9 / 10$ under
$\mathcal{N}(c, I_2)$ for every center `c : CourtPoint`, witnessing non-vacuous satisfiability of
`IsPerfectExecutionCalibrated` on `CourtPoint`. -/
theorem exists_calibrated_courtRectangle :
    ∃ r > 0, (∀ c : CourtPoint,
      (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2)
        (courtRectangle c r)).toReal = 9 / 10) ∧
      ∀ (S A : Type*) (μ₀ : A → CourtPoint),
        IsPerfectExecutionCalibrated (fun (_ : S) a ↦ μ₀ a)
          (fun _ _ ↦ (1 : CovMatrix2)) (fun a ↦ courtRectangle (μ₀ a) r) := by
  let g : ℝ → ℝ := fun r ↦ (ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-r) r)).toReal
  have hg0 : g 0 = 0 := by
    have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    simp [g]
  let p : ℝ := Real.sqrt (9 / 10)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by norm_num)
  have hp_lt_one : p < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦ g n) atTop (𝓝 1) := tendsto_nat_toReal_gaussianReal_Icc
  obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds hp_lt_one)).exists
  have hN_gt : p < g N := hN
  have hcont : ContinuousOn g (Set.Icc 0 (N : ℝ)) :=
    continuousOn_toReal_gaussianReal_Icc.mono (fun x hx ↦ hx.1)
  have hivt : p ∈ g '' Set.Icc 0 (N : ℝ) :=
    intermediate_value_Icc (Nat.cast_nonneg N) hcont ⟨by rw [hg0]; exact hp_pos.le, hN_gt.le⟩
  rcases hivt with ⟨r, ⟨hr0, _⟩, hgr⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h ↦ by subst h; linarith)
  have hrect : ∀ c : CourtPoint,
      (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2)
        (courtRectangle c r)).toReal = 9 / 10 := by
    intro c
    rw [toReal_multivariateGaussian_one_courtRectangle, show (ProbabilityTheory.gaussianReal 0 1
      (Set.Icc (-r) r)).toReal = g r from rfl, hgr, Real.sq_sqrt (by norm_num)]
  refine ⟨r, hr_pos, hrect, fun S A μ₀ ↦ ?_⟩
  rw [isPerfectExecutionCalibrated_iff]
  intro s a
  simpa using hrect (μ₀ a)

/-- Every closed ball `Metric.closedBall c r` of positive radius `r > 0` in `CourtPoint` has
strictly positive and strictly sub-unit isotropic Gaussian mass
`0 < (multivariateGaussian c 1 (Metric.closedBall c r)).toReal < 1`. -/
theorem multivariateGaussian_one_closedBall_pos_and_lt_one (c : CourtPoint) {r : ℝ} (hr : 0 < r) :
    0 < (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2) (Metric.closedBall c r)).toReal ∧
      (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2)
        (Metric.closedBall c r)).toReal < 1 := by
  have hsub_in : courtRectangle c (r / 2) ⊆ Metric.closedBall c r := by
    intro x hx
    rw [mem_courtRectangle_iff] at hx
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    have hcoord : ∀ i : Fin 2, dist (x i) (c i) ^ 2 ≤ (r / 2) ^ 2 := fun i ↦ by
      rw [Real.dist_eq, sq_le_sq, abs_abs, abs_of_pos (half_pos hr)]
      exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    have hsum : ∑ i : Fin 2, dist (x i) (c i) ^ 2 ≤ r ^ 2 := by
      calc
        ∑ i : Fin 2, dist (x i) (c i) ^ 2 ≤ (r / 2) ^ 2 + (r / 2) ^ 2 := by
          rw [Fin.sum_univ_two]
          exact add_le_add (hcoord 0) (hcoord 1)
        _ ≤ r ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨hr.le, hsum⟩
  have h1d_pos :
      ∀ a b : ℝ, a < b → 0 < (ProbabilityTheory.gaussianReal 0 1 (Set.Icc a b)).toReal :=
    fun a b hab ↦ by
      rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b),
        ENNReal.toReal_ofReal
          (integral_nonneg fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
        MeasureTheory.integral_Icc_eq_integral_Ioc' Real.volume_singleton,
        ← intervalIntegral.integral_of_le hab.le]
      exact intervalIntegral.integral_pos hab
        continuous_gaussianPDFReal_std.continuousOn
        (fun x _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
        ⟨a, Set.left_mem_Icc.mpr hab.le, ProbabilityTheory.gaussianPDFReal_pos 0 1 a one_ne_zero⟩
  constructor
  · have hrect_pos : 0 < (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2)
        (courtRectangle c (r / 2))).toReal := by
      rw [toReal_multivariateGaussian_one_courtRectangle]
      exact sq_pos_of_pos (h1d_pos (-(r / 2)) (r / 2) (by linarith))
    exact lt_of_lt_of_le hrect_pos
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_in))
  · have hcompl_pos : 0 < (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2)
        (Metric.closedBall c r)ᶜ).toReal := by
      have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := c) (S := (1 : CovMatrix2)) Matrix.PosSemidef.one (i := (0 : Fin 2))
      let slab : Set CourtPoint :=
        (fun x : CourtPoint ↦ x 0) ⁻¹' Set.Icc (c 0 + r + 1) (c 0 + r + 2)
      have hslab_sub : slab ⊆ (Metric.closedBall c r)ᶜ := by
        intro x hx hball
        simp only [slab, Set.mem_preimage, Set.mem_Icc] at hx
        rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two] at hball
        have hle : dist (x 0) (c 0) ≤ √(dist (x 0) (c 0) ^ 2 + dist (x 1) (c 1) ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg (dist (x 1) (c 1))))
        rw [Real.dist_eq] at hle
        linarith [le_abs_self (x 0 - c 0), le_trans hle hball, hx.1]
      have hslab_eq : (ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2) slab).toReal =
          (ProbabilityTheory.gaussianReal 0 1 (Set.Icc (r + 1) (r + 2))).toReal := by
        rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
        have hvar : ((1 : CovMatrix2) 0 0).toNNReal = 1 := by simp
        rw [hvar, ← zero_add (c 0),
          ← ProbabilityTheory.gaussianReal_map_add_const (μ := 0) (v := 1) (c 0), zero_add,
          Measure.map_apply (measurable_add_const (c 0)) measurableSet_Icc]
        have hpre : (· + c 0) ⁻¹' Set.Icc (c 0 + r + 1) (c 0 + r + 2) =
            Set.Icc (r + 1) (r + 2) := by
          ext u
          simp only [Set.mem_preimage, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        rw [hpre]
      exact lt_of_lt_of_le (hslab_eq ▸ h1d_pos (r + 1) (r + 2) (by linarith))
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hslab_sub))
    have hsum := measureReal_add_measureReal_compl
      (μ := ProbabilityTheory.multivariateGaussian c (1 : CovMatrix2))
      (s := Metric.closedBall c r) Metric.isClosed_closedBall.measurableSet
    simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hsum
    linarith

end GaussianSpread

/-! ### 3. Empirical Inbound Intention Distribution -/

section EmpiricalIntentionIndicator

private lemma sum_indicator_eq_indicator_biUnion {A : Type*} {A_s : Finset A}
    {R : A → Set CourtPoint} (hR : Set.PairwiseDisjoint (A_s : Set A) R) (x : CourtPoint) :
    (∑ a ∈ A_s, (R a).indicator (fun _ ↦ (1 : ℕ)) x) =
      (⋃ a ∈ A_s, R a).indicator (fun _ ↦ (1 : ℕ)) x := by
  by_cases hx : x ∈ ⋃ a ∈ A_s, R a
  · rw [Set.indicator_of_mem hx]
    rcases Set.mem_iUnion₂.mp hx with ⟨a₀, ha₀, hxa₀⟩
    rw [Finset.sum_eq_single a₀]
    · exact Set.indicator_of_mem hxa₀ _
    · intro b hb hba
      have hdisj : Disjoint (R a₀) (R b) := hR ha₀ hb hba.symm
      exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxa₀) _
    · intro ha₀'
      exact absurd ha₀ ha₀'
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun a ha ↦ Set.indicator_of_notMem ?_ _
    exact fun hxa ↦ hx (Set.mem_iUnion₂.mpr ⟨a, ha, hxa⟩)

end EmpiricalIntentionIndicator

section EmpiricalIntention

variable {A : Type*} [DecidableEq A] {N : ℕ}

/-- Empirical count of simulated shot landing locations `w : Fin N → CourtPoint` falling in the
intended court region `R a` for a permissible action `a ∈ A_s` (and `0` for `a ∉ A_s`). -/
def actionHitCount (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint)
    (a : A) : ℕ :=
  if a ∈ A_s then ∑ i : Fin N, (R a).indicator (fun _ ↦ 1) (w i) else 0

lemma actionHitCount_def (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint)
    (a : A) :
    actionHitCount A_s R w a =
      if a ∈ A_s then ∑ i : Fin N, (R a).indicator (fun _ ↦ 1) (w i) else 0 := by
  rfl

@[simp, grind =]
lemma actionHitCount_of_notMem (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint)
    {a : A} (ha : a ∉ A_s) :
    actionHitCount A_s R w a = 0 := by
  simp [actionHitCount_def, ha]

lemma actionHitCount_of_mem (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint)
    {a : A} (ha : a ∈ A_s) :
    actionHitCount A_s R w a = ∑ i : Fin N, (R a).indicator (fun _ ↦ 1) (w i) := by
  simp [actionHitCount_def, ha]

/-- `actionHitCount` equals the cardinality of indices `i : Fin N` with `a ∈ A_s ∧ w i ∈ R a`. -/
lemma actionHitCount_eq_card_filter (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (a : A)
    [DecidablePred fun i : Fin N ↦ a ∈ A_s ∧ w i ∈ R a] :
    actionHitCount A_s R w a =
      (Finset.univ.filter fun i : Fin N ↦ a ∈ A_s ∧ w i ∈ R a).card := by
  classical
  by_cases ha : a ∈ A_s
  · rw [actionHitCount_of_mem A_s R w ha, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hw : w i ∈ R a <;> simp [ha, hw]
  · rw [actionHitCount_of_notMem A_s R w ha]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    exact ha h.1

/-- `actionHitCount` equals `Set.ncard {i : Fin N | a ∈ A_s ∧ w i ∈ R a}`. -/
lemma actionHitCount_eq_ncard (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (a : A) :
    actionHitCount A_s R w a = {i : Fin N | a ∈ A_s ∧ w i ∈ R a}.ncard := by
  classical
  rw [actionHitCount_eq_card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- Total count of simulated shots landing across the permissible action regions `a ∈ A_s`. -/
def inboundHitCount (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint) : ℕ :=
  ∑ a ∈ A_s, actionHitCount A_s R w a

lemma inboundHitCount_def (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint) :
    inboundHitCount A_s R w = ∑ a ∈ A_s, actionHitCount A_s R w a := by
  rfl

/-- When the permissible court regions `R` are pairwise disjoint on `A_s`, `inboundHitCount`
equals the indicator sum of shots landing in the inbound union `⋃ a ∈ A_s, R a`. -/
theorem inboundHitCount_eq_sum_indicator_biUnion (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (hR : Set.PairwiseDisjoint (A_s : Set A) R) :
    inboundHitCount A_s R w =
      ∑ i : Fin N, (⋃ a ∈ A_s, R a).indicator (fun _ ↦ 1) (w i) := by
  rw [inboundHitCount_def]
  have hmem : ∑ a ∈ A_s, actionHitCount A_s R w a =
      ∑ a ∈ A_s, ∑ i : Fin N, (R a).indicator (fun _ ↦ 1) (w i) :=
    Finset.sum_congr rfl fun a ha ↦ actionHitCount_of_mem A_s R w ha
  rw [hmem, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_indicator_eq_indicator_biUnion hR (w i)

/-- When `R` is pairwise disjoint on `A_s`, `inboundHitCount` equals the number of sample indices
`i : Fin N` landing in the inbound union `⋃ a ∈ A_s, R a`. -/
theorem inboundHitCount_eq_card_filter_biUnion (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (hR : Set.PairwiseDisjoint (A_s : Set A) R)
    [DecidablePred fun i : Fin N ↦ w i ∈ ⋃ a ∈ A_s, R a] :
    inboundHitCount A_s R w =
      (Finset.univ.filter fun i : Fin N ↦ w i ∈ ⋃ a ∈ A_s, R a).card := by
  rw [inboundHitCount_eq_sum_indicator_biUnion A_s R w hR, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hw : w i ∈ ⋃ a ∈ A_s, R a <;> simp [hw]

/-- Cardinality version of `inboundHitCount_eq_card_filter_biUnion` via `Set.ncard`. -/
theorem inboundHitCount_eq_ncard_biUnion (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (hR : Set.PairwiseDisjoint (A_s : Set A) R) :
    inboundHitCount A_s R w = {i : Fin N | w i ∈ ⋃ a ∈ A_s, R a}.ncard := by
  classical
  rw [inboundHitCount_eq_card_filter_biUnion A_s R w hR, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- For pairwise-disjoint regions on `A_s`, the inbound hit count is bounded by the total sample
count `N`. -/
lemma inboundHitCount_le (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint)
    (hR : Set.PairwiseDisjoint (A_s : Set A) R) :
    inboundHitCount A_s R w ≤ N := by
  classical
  rw [inboundHitCount_eq_card_filter_biUnion A_s R w hR]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- The normalized empirical action weights sum to `1` in `ℝ≥0∞` over `A_s`. -/
lemma sum_empiricalIntention_weights_eq_one (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (h_pos : 0 < inboundHitCount A_s R w) :
    ∑ a ∈ A_s, (actionHitCount A_s R w a : ℝ≥0∞) / (inboundHitCount A_s R w : ℝ≥0∞) = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ← inboundHitCount_def]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h_pos.ne') (ENNReal.natCast_ne_top _)

/-- The normalized empirical action weight vanishes outside `A_s`. -/
lemma empiricalIntention_weight_of_notMem (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (a : A) (ha : a ∉ A_s) :
    (actionHitCount A_s R w a : ℝ≥0∞) / (inboundHitCount A_s R w : ℝ≥0∞) = 0 := by
  simp [actionHitCount_of_notMem A_s R w ha]

/-- Empirical inbound intention distribution $f_s$ on `A` constructed as a `PMF A` by normalizing
each permissible action's landing count `actionHitCount A_s R w a` by the positive total inbound
count `inboundHitCount A_s R w`. -/
def empiricalIntentionPMF (A_s : Finset A) (R : A → Set CourtPoint) (w : Fin N → CourtPoint)
    (h_pos : 0 < inboundHitCount A_s R w) : PMF A :=
  PMF.ofFinset
    (fun a ↦ (actionHitCount A_s R w a : ℝ≥0∞) / (inboundHitCount A_s R w : ℝ≥0∞))
    A_s
    (sum_empiricalIntention_weights_eq_one A_s R w h_pos)
    (empiricalIntention_weight_of_notMem A_s R w)

lemma empiricalIntentionPMF_def (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (h_pos : 0 < inboundHitCount A_s R w) :
    empiricalIntentionPMF A_s R w h_pos =
      PMF.ofFinset
        (fun a ↦ (actionHitCount A_s R w a : ℝ≥0∞) / (inboundHitCount A_s R w : ℝ≥0∞))
        A_s
        (sum_empiricalIntention_weights_eq_one A_s R w h_pos)
        (empiricalIntention_weight_of_notMem A_s R w) := by
  rfl

@[simp, grind =]
lemma empiricalIntentionPMF_apply (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (h_pos : 0 < inboundHitCount A_s R w) (a : A) :
    empiricalIntentionPMF A_s R w h_pos a =
      (actionHitCount A_s R w a : ℝ≥0∞) / (inboundHitCount A_s R w : ℝ≥0∞) := by
  rfl

/-- Real-valued probability mass of `empiricalIntentionPMF` at action `a` equals the empirical
inbound proportion `(actionHitCount A_s R w a : ℝ) / (inboundHitCount A_s R w : ℝ)`. -/
@[grind =]
lemma toReal_empiricalIntentionPMF_apply (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (h_pos : 0 < inboundHitCount A_s R w) (a : A) :
    (empiricalIntentionPMF A_s R w h_pos a).toReal =
      (actionHitCount A_s R w a : ℝ) / (inboundHitCount A_s R w : ℝ) := by
  rw [empiricalIntentionPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- `empiricalIntentionPMF` assigns zero mass to every action outside the permissible set `A_s`. -/
lemma empiricalIntentionPMF_apply_of_notMem (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (h_pos : 0 < inboundHitCount A_s R w) {a : A} (ha : a ∉ A_s) :
    empiricalIntentionPMF A_s R w h_pos a = 0 :=
  empiricalIntention_weight_of_notMem A_s R w a ha

/-- The support of `empiricalIntentionPMF` is contained in the permissible action set `A_s`. -/
lemma support_empiricalIntentionPMF_subset (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (h_pos : 0 < inboundHitCount A_s R w) :
    (empiricalIntentionPMF A_s R w h_pos).support ⊆ (A_s : Set A) := by
  intro a ha
  rw [PMF.mem_support_iff] at ha
  by_contra hnot
  exact ha (empiricalIntentionPMF_apply_of_notMem A_s R w h_pos hnot)

/-- The real probabilities `(empiricalIntentionPMF A_s R w h_pos a).toReal` sum to `1` over `A_s`.
-/
lemma sum_toReal_empiricalIntentionPMF (A_s : Finset A) (R : A → Set CourtPoint)
    (w : Fin N → CourtPoint) (h_pos : 0 < inboundHitCount A_s R w) :
    ∑ a ∈ A_s, (empiricalIntentionPMF A_s R w h_pos a).toReal = 1 := by
  simp_rw [toReal_empiricalIntentionPMF_apply, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    ← inboundHitCount_def]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h_pos.ne')

end EmpiricalIntention

/-! ### 4. First/Second Serve Fault Rule via Bayes' Theorem -/

section ServeFaultBayes

/-- Conditional-probability Bayes' rule for inferring whether a serve fault occurred on a first
serve: $\mathbb{P}(\text{firstServe} \mid \text{fault}) =
\mathbb{P}(\text{fault} \mid \text{firstServe}) \, \mathbb{P}(\text{firstServe}) /
\mathbb{P}(\text{fault})$. -/
theorem condProb_firstServe_given_fault {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {firstServe fault : Set Ω}
    (h_first : MeasurableSet firstServe) (h_fault : MeasurableSet fault)
    (h_fault_ne : P fault ≠ 0) (h_first_ne : P firstServe ≠ 0) :
    (ProbabilityTheory.cond P fault).real firstServe =
      (ProbabilityTheory.cond P firstServe).real fault * P.real firstServe / P.real fault := by
  have h_fault_real : P.real fault ≠ 0 := (measureReal_ne_zero_iff (μ := P)).mpr h_fault_ne
  have h_first_real : P.real firstServe ≠ 0 := (measureReal_ne_zero_iff (μ := P)).mpr h_first_ne
  have h_lhs : (ProbabilityTheory.cond P fault).real firstServe * P.real fault =
      P.real (firstServe ∩ fault) := by
    rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
      measureReal_restrict_apply' h_fault, ENNReal.toReal_inv, ← measureReal_def,
      inv_mul_eq_div, div_mul_cancel₀ _ h_fault_real]
  have h_rhs : (ProbabilityTheory.cond P firstServe).real fault * P.real firstServe =
      P.real (firstServe ∩ fault) := by
    rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
      measureReal_restrict_apply' h_first, Set.inter_comm fault firstServe,
      ENNReal.toReal_inv, ← measureReal_def, inv_mul_eq_div, div_mul_cancel₀ _ h_first_real]
  rw [eq_div_iff h_fault_real, h_lhs, h_rhs]

/-- Complementary conditional probability of a second-serve fault (double fault transitioning to
the point-loss state) given a serve fault: $\mathbb{P}(\text{firstServe}^c \mid \text{fault}) =
1 - \mathbb{P}(\text{fault} \mid \text{firstServe}) \, \mathbb{P}(\text{firstServe}) /
\mathbb{P}(\text{fault})$. -/
theorem condProb_secondServe_given_fault {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {firstServe fault : Set Ω}
    (h_first : MeasurableSet firstServe) (h_fault : MeasurableSet fault)
    (h_fault_ne : P fault ≠ 0) (h_first_ne : P firstServe ≠ 0) :
    (ProbabilityTheory.cond P fault).real firstServeᶜ =
      1 - (ProbabilityTheory.cond P firstServe).real fault * P.real firstServe / P.real fault := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond P fault) :=
    ProbabilityTheory.cond_isProbabilityMeasure h_fault_ne
  have hsum := measureReal_add_measureReal_compl (μ := ProbabilityTheory.cond P fault) h_first
  have huniv : (ProbabilityTheory.cond P fault).real Set.univ = 1 := by
    simp [Measure.real]
  rw [huniv] at hsum
  have hbayes := condProb_firstServe_given_fault P h_first h_fault h_fault_ne h_first_ne
  linarith

/-- Numerical verification of the Sackmann serve-fault Bayes calibration
$0.379 \cdot 0.725 / 0.302 \approx 0.91$ (within $2 \times 10^{-4}$) and complementary point-loss
transition probability $0.09$ ($0.91 + 0.09 = 1$). -/
theorem sackmann_serve_fault_bayes_approx :
    |(0.379 : ℝ) * 0.725 / 0.302 - 0.91| < 2 / 10000 ∧ (0.91 : ℝ) + 0.09 = 1 := by
  norm_num

end ServeFaultBayes

end Papers.arxiv_2110_01527

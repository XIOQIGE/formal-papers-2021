module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Raj, Francis Bach, "Convergence of
   Uncertainty Sampling for Active Learning", arXiv:2110.15784 (v1),
   https://arxiv.org/abs/2110.15784. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15784.MultiClassLossAndSampling
public import Papers.arxiv_2110_15784.StochasticProcess

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Multi-Class Active Learning Updates, Query Complexity, and Drift Machinery

This module formalizes the multi-class uncertainty-sampling active learning update (`Algorithm 2`
and projected SGD recursion `Eq. (11)` using `Optimization.metricProj`), expected query count
`#_n` (`main_arxiv.tex` `L446`), Borel measurability, and one-step expected Lyapunov drift and
telescoping lemmas for Raj and Bach (2021), *Convergence of Uncertainty Sampling for Active
Learning* (`arXiv:2110.15784v1`), Sections 3.2–3.3 and Appendix D, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_15784.multiClassActiveStep`,
  `Papers.arxiv_2110_15784.multiClassActiveStep_apply`,
  `Papers.arxiv_2110_15784.multiClassActiveStep_eq_sub_grad_of_strict`: unprojected active step,
  its blockwise `Algorithm 2` coordinate formula, and equality with a negative squared-hinge
  gradient step on strict-competitor regions.
- `Papers.arxiv_2110_15784.multiClassProjectedActiveStep`,
  `Papers.arxiv_2110_15784.multiClassProjectedActiveIterate`,
  `Papers.arxiv_2110_15784.norm_multiClassProjectedActiveIterate_le`: closed-ball projected step
  via `Optimization.metricProj` and projected iterate sequence.
- `Papers.arxiv_2110_15784.multiClassExpectedQueryCount`,
  `Papers.arxiv_2110_15784.integral_multiClassExpectedQueryCount_eq`,
  `Papers.arxiv_2110_15784.sum_integral_z_eq_integral_multiClassExpectedQueryCount`: expected
  query count `#_n` (`main_arxiv.tex` `L446`) and conditional-Bernoulli expectation identity.
- `Papers.arxiv_2110_15784.multiClassStepDriftFn`,
  `Papers.arxiv_2110_15784.multiClass_one_step_drift_lt`,
  `Papers.arxiv_2110_15784.multiClass_telescoping_of_drift`,
  `identDistrib_measureReal_eq_mc`: shared one-step Lyapunov drift, distributional invariance,
  and telescoping convergence machinery.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section MultiClassUpdates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*}

/-- Single active-learning stochastic gradient step for multi-class squared hinge loss. -/
noncomputable def multiClassActiveStep {k : ℕ} (hk : 2 ≤ k) (γ : ℝ)
    (θ : MultiClassWeight k E) (x : E) (y : Fin k) (z : ℝ) : MultiClassWeight k E :=
  θ + (γ * z * multiClassHingeLoss hk x y θ) •
    multiClassDelta x y (multiClassCompetitor hk θ x y)

/-- Definitional formula for `multiClassActiveStep`. -/
theorem multiClassActiveStep_def {k : ℕ} (hk : 2 ≤ k) (γ : ℝ)
    (θ : MultiClassWeight k E) (x : E) (y : Fin k) (z : ℝ) :
    multiClassActiveStep hk γ θ x y z =
      θ + (γ * z * multiClassHingeLoss hk x y θ) •
        multiClassDelta x y (multiClassCompetitor hk θ x y) := by
  unfold multiClassActiveStep
  rfl

/-- Blockwise coordinate formula for `multiClassActiveStep`. -/
@[simp]
theorem multiClassActiveStep_apply {k : ℕ} (hk : 2 ≤ k) (γ : ℝ)
    (θ : MultiClassWeight k E) (x : E) (y : Fin k) (z : ℝ) (j : Fin k) :
    multiClassActiveStep hk γ θ x y z j =
      if j = y then θ y + (γ * z * multiClassHingeLoss hk x y θ) • x
      else if j = multiClassCompetitor hk θ x y then
        θ j - (γ * z * multiClassHingeLoss hk x y θ) • x
      else θ j := by
  rw [multiClassActiveStep_def, PiLp.add_apply, PiLp.smul_apply, multiClassDelta_apply]
  have hne : multiClassCompetitor hk θ x y ≠ y := multiClassCompetitor_ne hk θ x y
  by_cases hjy : j = y
  · subst hjy
    simp [hne.symm]
  · by_cases hjc : j = multiClassCompetitor hk θ x y
    · subst hjc
      simp [hne, smul_neg, sub_eq_add_neg]
    · simp [hjy, hjc]

/-- Any sequence pointwise bounded by `B` has Cesàro average bounded by `B`. -/
theorem norm_averagedIterate_multiClass_le {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (θ : ℕ → Ω → MultiClassWeight k E) (hθ : ∀ t ω, ‖θ t ω‖ ≤ B) (n : ℕ) (ω : Ω) :
    ‖averagedIterate θ n ω‖ ≤ B :=
  norm_averagedIterate_le hB θ hθ n ω

section ProjectedUpdates

variable [CompleteSpace E]

/-- On strict-competitor regions, `multiClassActiveStep` equals a negative squared-hinge gradient
step `θ - (γ * z) • gradient (multiClassSqHingeLoss hk x y) θ`. -/
theorem multiClassActiveStep_eq_sub_grad_of_strict {k : ℕ} (hk : 2 ≤ k) (γ : ℝ)
    (θ : MultiClassWeight k E) (x : E) (y : Fin k) (z : ℝ)
    (hstrict : ∀ j : Fin k, j ≠ y → j ≠ multiClassCompetitor hk θ x y →
      ⟪θ j, x⟫_ℝ < ⟪θ (multiClassCompetitor hk θ x y), x⟫_ℝ) :
    multiClassActiveStep hk γ θ x y z =
      θ - (γ * z) • gradient (multiClassSqHingeLoss hk x y) θ := by
  have hgrad := (hasGradientAt_multiClassSqHingeLoss_of_strict hk x y θ hstrict).gradient
  rw [multiClassActiveStep_def, hgrad, neg_smul, smul_neg, sub_neg_eq_add, smul_smul]

/-- Projected active-learning stochastic gradient step onto the closed ball of radius `B`. -/
noncomputable def multiClassProjectedActiveStep {k : ℕ} (hk : 2 ≤ k) (B γ : ℝ)
    (θ : MultiClassWeight k E) (x : E) (y : Fin k) (z : ℝ) : MultiClassWeight k E :=
  Optimization.metricProj (Metric.closedBall (0 : MultiClassWeight k E) B)
    (multiClassActiveStep hk γ θ x y z)

/-- Definitional formula for `multiClassProjectedActiveStep`. -/
theorem multiClassProjectedActiveStep_def {k : ℕ} (hk : 2 ≤ k) (B γ : ℝ)
    (θ : MultiClassWeight k E) (x : E) (y : Fin k) (z : ℝ) :
    multiClassProjectedActiveStep hk B γ θ x y z =
      Optimization.metricProj (Metric.closedBall (0 : MultiClassWeight k E) B)
        (multiClassActiveStep hk γ θ x y z) := by
  unfold multiClassProjectedActiveStep
  rfl

/-- Every output of `multiClassProjectedActiveStep` has norm at most `B` when `0 ≤ B`. -/
theorem norm_multiClassProjectedActiveStep_le {k : ℕ} (hk : 2 ≤ k) {B : ℝ} (hB : 0 ≤ B)
    (γ : ℝ) (θ : MultiClassWeight k E) (x : E) (y : Fin k) (z : ℝ) :
    ‖multiClassProjectedActiveStep hk B γ θ x y z‖ ≤ B := by
  rw [multiClassProjectedActiveStep_def]
  exact norm_metricProj_closedBall_le hB _

/-- Projected multi-class active-learning iterate sequence starting at `θ₁`. -/
noncomputable def multiClassProjectedActiveIterate {k : ℕ} (hk : 2 ≤ k) (B γ : ℝ)
    (θ₁ : MultiClassWeight k E) (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ) :
    ℕ → Ω → MultiClassWeight k E
  | 0, _ => θ₁
  | t + 1, ω =>
      multiClassProjectedActiveStep hk B γ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω) (y t ω) (z t ω)

/-- Base case `t = 0` for `multiClassProjectedActiveIterate`. -/
@[simp]
theorem multiClassProjectedActiveIterate_zero {k : ℕ} (hk : 2 ≤ k) (B γ : ℝ)
    (θ₁ : MultiClassWeight k E) (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (ω : Ω) :
    multiClassProjectedActiveIterate hk B γ θ₁ x y z 0 ω = θ₁ := by
  unfold multiClassProjectedActiveIterate
  rfl

/-- Recursive step `t + 1` for `multiClassProjectedActiveIterate`. -/
@[simp]
theorem multiClassProjectedActiveIterate_succ {k : ℕ} (hk : 2 ≤ k) (B γ : ℝ)
    (θ₁ : MultiClassWeight k E) (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    multiClassProjectedActiveIterate hk B γ θ₁ x y z (t + 1) ω =
      multiClassProjectedActiveStep hk B γ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω) (y t ω) (z t ω) := by
  conv_lhs => unfold multiClassProjectedActiveIterate

/-- Every iterate of `multiClassProjectedActiveIterate` lies in the closed ball of radius `B`. -/
theorem norm_multiClassProjectedActiveIterate_le {k : ℕ} (hk : 2 ≤ k) {B : ℝ} (γ : ℝ)
    {θ₁ : MultiClassWeight k E} (hθ₁ : ‖θ₁‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω‖ ≤ B := by
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  induction t with
  | zero => simpa using hθ₁
  | succ t _ =>
      rw [multiClassProjectedActiveIterate_succ]
      exact norm_multiClassProjectedActiveStep_le hk hB γ _ _ _ _

end ProjectedUpdates

end MultiClassUpdates

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Joint Borel measurability of `multiClassActiveStep`. -/
theorem measurable_multiClassActiveStep {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) :
    Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassActiveStep hk γ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hθ : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ => q.1) := measurable_fst
  have hx : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ => q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hz : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ => q.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hloss : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassHingeLoss hk q.2.1 q.2.2.1 q.1) :=
    (measurable_multiClassHingeLoss hk).comp (hx.prodMk (hy.prodMk hθ))
  have hdelta : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassDelta q.2.1 q.2.2.1 (multiClassCompetitor hk q.1 q.2.1 q.2.2.1)) :=
    (measurable_multiClassDelta_competitor hk).comp (hx.prodMk (hy.prodMk hθ))
  have hcoeff : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
      γ * q.2.2.2 * multiClassHingeLoss hk q.2.1 q.2.2.1 q.1) :=
    (measurable_const.mul hz).mul hloss
  simp_rw [multiClassActiveStep_def]
  exact hθ.add (hcoeff.smul hdelta)

/-- Joint Borel measurability of `multiClassProjectedActiveStep`. -/
theorem measurable_multiClassProjectedActiveStep [CompleteSpace E] {k : ℕ} (hk : 2 ≤ k)
    (B γ : ℝ) :
    Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassProjectedActiveStep hk B γ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hproj : Measurable (Optimization.metricProj
      (Metric.closedBall (0 : MultiClassWeight k E) B)) :=
    measurable_metricProj_closedBall B
  simp_rw [multiClassProjectedActiveStep_def]
  exact hproj.comp (measurable_multiClassActiveStep hk γ)

/-- Borel measurability of each iterate `multiClassProjectedActiveIterate hk B γ θ₁ x y z t`. -/
theorem measurable_multiClassProjectedActiveIterate [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k) (B γ : ℝ)
    (θ₁ : MultiClassWeight k E) (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) :
    ∀ t, Measurable (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) := by
  intro t
  induction t with
  | zero =>
      have heq : multiClassProjectedActiveIterate hk B γ θ₁ x y z 0 = fun _ => θ₁ :=
        funext fun ω => multiClassProjectedActiveIterate_zero hk B γ θ₁ x y z ω
      rw [heq]
      exact measurable_const
  | succ t ih =>
      have heq : multiClassProjectedActiveIterate hk B γ θ₁ x y z (t + 1) = fun ω =>
          multiClassProjectedActiveStep hk B γ
            (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω) (y t ω) (z t ω) :=
        funext fun ω => multiClassProjectedActiveIterate_succ hk B γ θ₁ x y z t ω
      rw [heq]
      simp_rw [multiClassProjectedActiveStep_def]
      exact (measurable_metricProj_closedBall B).comp
        ((measurable_multiClassActiveStep hk γ).comp
          (ih.prodMk ((hx t).prodMk ((hy t).prodMk (hz t)))))

/-- Borel measurability of the strict top-class misclassification event. -/
theorem measurableSet_multiClassMisclassify {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} [NeZero k] (x : Ω → E) (y : Ω → Fin k) (θ : Ω → MultiClassWeight k E)
    (hx : Measurable x) (hy : Measurable y) (hθ : Measurable θ) :
    MeasurableSet
      {ω | ⟪θ ω (y ω), x ω⟫_ℝ - ⟪θ ω (multiClassTopClass (θ ω) (x ω)), x ω⟫_ℝ < 0} := by
  have h1 : Measurable (fun ω => ⟪θ ω (y ω), x ω⟫_ℝ) :=
    measurable_multiClassTrueScore.comp (hx.prodMk (hy.prodMk hθ))
  have h2 : Measurable (fun ω => ⟪θ ω (multiClassTopClass (θ ω) (x ω)), x ω⟫_ℝ) :=
    measurable_multiClassTopScore.comp (hx.prodMk hθ)
  exact measurableSet_lt (h1.sub h2) measurable_const

/-- Borel measurability of the competitor-margin violation event. -/
theorem measurableSet_multiClassCompetitorMisclassify {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (hk : 2 ≤ k) (x : Ω → E) (y : Ω → Fin k) (θ : Ω → MultiClassWeight k E)
    (hx : Measurable x) (hy : Measurable y) (hθ : Measurable θ) :
    MeasurableSet {ω |
      ⟪θ ω, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk (θ ω) (x ω) (y ω))⟫_ℝ ≤ 0} := by
  have hδ : Measurable (fun ω =>
      multiClassDelta (x ω) (y ω) (multiClassCompetitor hk (θ ω) (x ω) (y ω))) :=
    (measurable_multiClassDelta_competitor hk).comp (hx.prodMk (hy.prodMk hθ))
  have hin : Measurable (fun ω =>
      ⟪θ ω, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk (θ ω) (x ω) (y ω))⟫_ℝ) :=
    continuous_inner.measurable.comp (hθ.prodMk hδ)
  exact measurableSet_le hin measurable_const

end Measurability

section QueryCount

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cumulative conditional query probability over `n` multi-class uncertainty-sampling steps. -/
noncomputable def multiClassExpectedQueryCount {Ω : Type*} {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (μ : ℝ) (θ : ℕ → Ω → MultiClassWeight k E) (x : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.range n, multiClassSamplingProb hk μ (θ t ω) (x t ω)

/-- Pointwise evaluation of `multiClassExpectedQueryCount`. -/
@[simp]
theorem multiClassExpectedQueryCount_apply {Ω : Type*} {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (μ : ℝ) (θ : ℕ → Ω → MultiClassWeight k E) (x : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    multiClassExpectedQueryCount hk μ θ x n ω =
      ∑ t ∈ Finset.range n, multiClassSamplingProb hk μ (θ t ω) (x t ω) := by
  unfold multiClassExpectedQueryCount
  rfl

/-- For `0 ≤ μ`, `multiClassExpectedQueryCount` is pointwise nonnegative. -/
theorem multiClassExpectedQueryCount_nonneg {Ω : Type*} {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ : ℝ} (hμ : 0 ≤ μ) (θ : ℕ → Ω → MultiClassWeight k E) (x : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    0 ≤ multiClassExpectedQueryCount hk μ θ x n ω := by
  rw [multiClassExpectedQueryCount_apply]
  exact Finset.sum_nonneg fun t _ => (multiClassSamplingProb_pos hk hμ (θ t ω) (x t ω)).le

/-- For `0 ≤ μ`, `multiClassExpectedQueryCount` over `n` steps is at most `n`. -/
theorem multiClassExpectedQueryCount_le {Ω : Type*} {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ : ℝ} (hμ : 0 ≤ μ) (θ : ℕ → Ω → MultiClassWeight k E) (x : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    multiClassExpectedQueryCount hk μ θ x n ω ≤ n := by
  rw [multiClassExpectedQueryCount_apply]
  calc ∑ t ∈ Finset.range n, multiClassSamplingProb hk μ (θ t ω) (x t ω)
      ≤ ∑ _t ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => multiClassSamplingProb_le_one hk hμ (θ t ω) (x t ω)
    _ = n := by simp

/-- Measurability of `multiClassExpectedQueryCount hk μ θ x n` for `0 ≤ μ`. -/
theorem measurable_multiClassExpectedQueryCount {Ω : Type*} [MeasurableSpace Ω]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ)
    (θ : ℕ → Ω → MultiClassWeight k E) (x : ℕ → Ω → E)
    (hθ : ∀ t, Measurable (θ t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (multiClassExpectedQueryCount hk μ θ x n) := by
  have heq : multiClassExpectedQueryCount hk μ θ x n =
      fun ω => ∑ t ∈ Finset.range n, multiClassSamplingProb hk μ (θ t ω) (x t ω) :=
    funext fun ω => multiClassExpectedQueryCount_apply hk μ θ x n ω
  rw [heq]
  refine Finset.measurable_sum (Finset.range n) fun t _ => ?_
  exact (measurable_multiClassSamplingProb hk hμ).comp ((hx t).prodMk (hθ t))

/-- Expectation identity for `multiClassExpectedQueryCount`. -/
theorem integral_multiClassExpectedQueryCount_eq {Ω : Type*} [MeasurableSpace Ω]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ)
    (θ : ℕ → Ω → MultiClassWeight k E) (x : ℕ → Ω → E)
    (hθ : ∀ t, Measurable (θ t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    ∫ ω, multiClassExpectedQueryCount hk μ θ x n ω ∂P =
      ∑ t ∈ Finset.range n, ∫ ω, multiClassSamplingProb hk μ (θ t ω) (x t ω) ∂P := by
  simp_rw [multiClassExpectedQueryCount_apply]
  refine integral_finsetSum (Finset.range n) fun t _ => ?_
  have hmeas : Measurable (fun ω => multiClassSamplingProb hk μ (θ t ω) (x t ω)) :=
    (measurable_multiClassSamplingProb hk hμ).comp ((hx t).prodMk (hθ t))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all P fun ω => ?_)
  rw [Real.norm_of_nonneg (multiClassSamplingProb_pos hk hμ (θ t ω) (x t ω)).le]
  exact multiClassSamplingProb_le_one hk hμ (θ t ω) (x t ω)

/-- Expected realized query count `∑ t < n, z t` equals the expectation of
`multiClassExpectedQueryCount` under conditional Bernoulli sampling. -/
theorem sum_integral_z_eq_integral_multiClassExpectedQueryCount
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ)
    (θ : ℕ → Ω → MultiClassWeight k E) (x : ℕ → Ω → E)
    (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (hθ : ∀ t, Measurable (θ t)) (hx : ∀ t, Measurable (x t))
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1) (n : ℕ)
    (hz_cond : ∀ t < n,
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, θ t ω)) inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ (θ t ω) (x t ω)) :
    ∫ ω, (∑ t ∈ Finset.range n, z t ω) ∂P =
      ∫ ω, multiClassExpectedQueryCount hk μ θ x n ω ∂P := by
  have hz_int : ∀ t ∈ Finset.range n, Integrable (z t) P := by
    intro t _
    refine Integrable.of_bound (hz t).aestronglyMeasurable 1 ?_
    filter_upwards [hz_bin t] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  rw [integral_finsetSum (Finset.range n) hz_int,
    integral_multiClassExpectedQueryCount_eq P hk hμ θ x hθ hx n]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hg_meas : Measurable (fun ω => (x t ω, y t ω, θ t ω)) :=
    (hx t).prodMk ((hy t).prodMk (hθ t))
  have hm_le : MeasurableSpace.comap (fun ω => (x t ω, y t ω, θ t ω)) inferInstance ≤ mΩ :=
    @Measurable.comap_le Ω (E × Fin k × MultiClassWeight k E) mΩ inferInstance _ hg_meas
  rw [← integral_condExp hm_le]
  exact integral_congr_ae (hz_cond t (Finset.mem_range.mp ht))

end QueryCount

section DriftHelpers

private lemma identDistrib_ae_forall_mc {Ω Sample : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Sample] (P : Measure Ω)
    (W : ℕ → Ω → Sample) (WTest : Ω → Sample)
    (hW : ∀ t, Measurable (W t)) (hWTest : Measurable WTest)
    (hIdent : ∀ t, IdentDistrib (W t) WTest P P)
    (S : Set Sample) (hS : MeasurableSet S)
    (hTest : ∀ᵐ ω ∂P, WTest ω ∈ S) :
    ∀ t, ∀ᵐ ω ∂P, W t ω ∈ S := by
  intro t
  rw [ae_iff]
  have hsc : MeasurableSet Sᶜ := hS.compl
  calc P {ω | ¬W t ω ∈ S}
      = P (W t ⁻¹' Sᶜ) := rfl
    _ = (P.map (W t)) Sᶜ := (Measure.map_apply (hW t) hsc).symm
    _ = (P.map WTest) Sᶜ := by rw [(hIdent t).map_eq]
    _ = P (WTest ⁻¹' Sᶜ) := Measure.map_apply hWTest hsc
    _ = P {ω | ¬WTest ω ∈ S} := rfl
    _ = 0 := ae_iff.mp hTest

/-- Identically distributed maps assign equal `P.real` measure to preimages of measurable sets. -/
theorem identDistrib_measureReal_eq_mc {Ω Sample : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Sample] (P : Measure Ω)
    (W WTest : Ω → Sample) (hW : Measurable W) (hWTest : Measurable WTest)
    (hIdent : IdentDistrib W WTest P P) (S : Set Sample) (hS : MeasurableSet S) :
    P.real (W ⁻¹' S) = P.real (WTest ⁻¹' S) := by
  rw [← map_measureReal_apply hW hS, hIdent.map_eq, map_measureReal_apply hWTest hS]

private lemma measurableSet_deltaNormLe {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (R : ℝ) :
    MeasurableSet
      {q : E × Fin k | ∀ i j : Fin k, i ≠ j → ‖multiClassDelta q.1 i j‖ ≤ R} := by
  have heq :
      {q : E × Fin k | ∀ i j : Fin k, i ≠ j → ‖multiClassDelta q.1 i j‖ ≤ R} =
        ⋂ i : Fin k, ⋂ j : Fin k,
          {q : E × Fin k | i ≠ j → ‖multiClassDelta q.1 i j‖ ≤ R} := by
    ext q
    simp
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · subst hij
    simp
  · have hset :
        {q : E × Fin k | i ≠ j → ‖multiClassDelta q.1 i j‖ ≤ R} =
          {q : E × Fin k | ‖multiClassDelta q.1 i j‖ ≤ R} := by
      ext q
      simp [hij]
    rw [hset]
    have hcont : Continuous (fun q : E × Fin k => ‖multiClassDelta q.1 i j‖) :=
      ((continuous_multiClassDelta i j).comp continuous_fst).norm
    exact measurableSet_le hcont.measurable measurable_const

/-- Transfer the almost-sure bound `‖multiClassDelta x i j‖ ≤ R` across identically distributed
step pairs `(x t, y t)`. -/
theorem ae_delta_norm_le_of_identDistrib {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ} {R : ℝ}
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R) :
    ∀ t, ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (x t ω) i j‖ ≤ R := by
  have hS := measurableSet_deltaNormLe (E := E) k R
  exact identDistrib_ae_forall_mc P (fun t ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω))
    (fun t => (hx t).prodMk (hy t)) (hxTest.prodMk hyTest) hIdent _ hS hR

private lemma measurable_competitorMargin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 2 ≤ k) (θStar : MultiClassWeight k E) :
    Measurable (fun q : E × Fin k =>
      ⟪θStar, multiClassDelta q.1 q.2 (multiClassCompetitor hk θStar q.1 q.2)⟫_ℝ) := by
  have hδ : Measurable (fun q : E × Fin k =>
      multiClassDelta q.1 q.2 (multiClassCompetitor hk θStar q.1 q.2)) :=
    (measurable_multiClassDelta_competitor hk).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact continuous_inner.measurable.comp (measurable_const.prodMk hδ)

/-- Nonnegativity of `R` from an almost-sure `multiClassDelta` norm bound when `2 ≤ k`. -/
theorem nonneg_R_of_ae_delta {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (xTest : Ω → E)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R) :
    0 ≤ R := by
  obtain ⟨ω₀, hω₀⟩ := hR.exists
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  exact le_trans (norm_nonneg _) (hω₀ ⟨0, by omega⟩ ⟨1, by omega⟩ hne)

private lemma pos_R_of_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 2 ≤ k) (θStar : MultiClassWeight k E) {ρStar R : ℝ}
    (hρ : 1 < ρStar) (x₀ : E) (y₀ : Fin k)
    (hSep₀ : ρStar ≤ ⟪θStar, multiClassDelta x₀ y₀ (multiClassCompetitor hk θStar x₀ y₀)⟫_ℝ)
    (hR₀ : ∀ i j : Fin k, i ≠ j → ‖multiClassDelta x₀ i j‖ ≤ R) :
    0 < R := by
  have hne : y₀ ≠ multiClassCompetitor hk θStar x₀ y₀ :=
    (multiClassCompetitor_ne hk θStar x₀ y₀).symm
  have hδ : ‖multiClassDelta x₀ y₀ (multiClassCompetitor hk θStar x₀ y₀)‖ ≤ R := hR₀ y₀ _ hne
  have hcs : ⟪θStar, multiClassDelta x₀ y₀ (multiClassCompetitor hk θStar x₀ y₀)⟫_ℝ ≤
      ‖θStar‖ * R :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hδ (norm_nonneg θStar))
  exact pos_of_mul_pos_right (by linarith) (norm_nonneg θStar)

/-- Strict positivity of `R` in the multi-class noisy regime when `η < 1`. -/
theorem pos_R_of_multiClass_noise_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) (θStar : MultiClassWeight k E) {ρStar R η : ℝ}
    (hρ : 1 < ρStar) (hη : η < 1) (xTest : Ω → E) (yTest : Ω → Fin k)
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoise : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η) :
    0 < R := by
  let N : Set Ω := {ω |
    ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar}
  let G : Set Ω := {ω | ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R}
  have hN_meas : MeasurableSet N :=
    measurableSet_le ((measurable_competitorMargin hk θStar).comp (hxTest.prodMk hyTest))
      measurable_const
  have hNonempty : (Nᶜ ∩ G).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hsub : Nᶜ ⊆ Gᶜ := by
      intro ω hN hG
      have hmem : ω ∈ Nᶜ ∩ G := ⟨hN, hG⟩
      rw [hEmpty] at hmem
      exact hmem
    have hNc : P.real Nᶜ = 0 := by
      have h0 : P Nᶜ = 0 := measure_mono_null hsub (ae_iff.mp hR)
      simp [measureReal_def, h0]
    have huniv : P.real N + P.real Nᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hN_meas]
      simp [measureReal_def, measure_univ]
    linarith
  obtain ⟨ω₀, hN₀, hG₀⟩ := hNonempty
  exact pos_R_of_witness hk θStar hρ (xTest ω₀) (yTest ω₀) (le_of_not_ge hN₀) hG₀

/-- Strict positivity of `R` in the multi-class separable regime (`1 < ρStar`). -/
theorem pos_R_of_multiClass_sep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) (θStar : MultiClassWeight k E) {ρStar R : ℝ}
    (hρ : 1 < ρStar) (xTest : Ω → E) (yTest : Ω → Fin k)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hSep : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ) :
    0 < R := by
  obtain ⟨ω₀, hSep₀, hR₀⟩ := (hSep.and hR).exists
  exact pos_R_of_witness hk θStar hρ (xTest ω₀) (yTest ω₀) hSep₀ hR₀

/-- Borel measurability of `ω ↦ multiClassHingeLoss hk (x ω) (y ω) (θ ω)`. -/
theorem measurable_multiClassHingeLoss_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k)
    {x : Ω → E} {y : Ω → Fin k} {θ : Ω → MultiClassWeight k E}
    (hx : Measurable x) (hy : Measurable y) (hθ : Measurable θ) :
    Measurable (fun ω => multiClassHingeLoss hk (x ω) (y ω) (θ ω)) := by
  have hm : Measurable (fun p : E × Fin k × MultiClassWeight k E =>
      multiClassHingeLoss hk p.1 p.2.1 p.2.2) :=
    measurable_multiClassHingeLoss (E := E) hk
  exact hm.comp (hx.prodMk (hy.prodMk hθ))

/-- Integrability of `ω ↦ multiClassHingeLoss hk (x ω) (y ω) (θ ω)` under norm and `R` bounds. -/
theorem integrable_multiClassHingeLoss_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {k : ℕ} (hk : 2 ≤ k) {B R : ℝ}
    {x : Ω → E} {y : Ω → Fin k} {θ : Ω → MultiClassWeight k E}
    (hx : Measurable x) (hy : Measurable y) (hθ : Measurable θ)
    (hθ_norm : ∀ ω, ‖θ ω‖ ≤ B)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (x ω) i j‖ ≤ R) :
    Integrable (fun ω => multiClassHingeLoss hk (x ω) (y ω) (θ ω)) P := by
  refine Integrable.of_bound
    (measurable_multiClassHingeLoss_comp hk hx hy hθ).aestronglyMeasurable (1 + B * R) ?_
  filter_upwards [hR] with ω hδ
  rw [Real.norm_of_nonneg (multiClassHingeLoss_nonneg hk _ _ _)]
  exact multiClassHingeLoss_le_one_add_mul hk (y ω) (hθ_norm ω) hδ

/-- Integrability of `ω ↦ ‖θ ω - θStar‖ ^ 2` when `‖θ ω‖ ≤ B` and `‖θStar‖ ≤ B`. -/
theorem integrable_sq_norm_sub {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {k : ℕ} {B : ℝ} (θStar : MultiClassWeight k E) (hθStar : ‖θStar‖ ≤ B)
    {θ : Ω → MultiClassWeight k E} (hθ : Measurable θ) (hθ_norm : ∀ ω, ‖θ ω‖ ≤ B) :
    Integrable (fun ω => ‖θ ω - θStar‖ ^ 2) P := by
  have hm : Measurable (fun ω => ‖θ ω - θStar‖ ^ 2) :=
    (continuous_norm.measurable.comp (hθ.sub measurable_const)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 * B) ^ 2) (ae_of_all P fun ω => ?_)
  have hdiff : ‖θ ω - θStar‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hθ_norm ω])
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [norm_nonneg (θ ω - θStar)]) hdiff

/-- One-step expected Lyapunov drift integrand for multi-class projected active learning. -/
noncomputable def multiClassStepDriftFn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (μ R γ : ℝ) (θStar : MultiClassWeight k E)
    (u : MultiClassWeight k E) (q : E × Fin k) : ℝ :=
  2 * γ * multiClassSamplingProb hk μ u q.1 * multiClassHingeLoss hk q.1 q.2 u *
    ⟪u - θStar, multiClassDelta q.1 q.2 (multiClassCompetitor hk u q.1 q.2)⟫_ℝ +
  γ ^ 2 * R ^ 2 *
    (multiClassSamplingProb hk μ u q.1 * (multiClassHingeLoss hk q.1 q.2 u) ^ 2)

/-- Definitional formula for `multiClassStepDriftFn`. -/
theorem multiClassStepDriftFn_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (μ R γ : ℝ) (θStar : MultiClassWeight k E)
    (u : MultiClassWeight k E) (q : E × Fin k) :
    multiClassStepDriftFn hk μ R γ θStar u q =
      2 * γ * multiClassSamplingProb hk μ u q.1 * multiClassHingeLoss hk q.1 q.2 u *
        ⟪u - θStar, multiClassDelta q.1 q.2 (multiClassCompetitor hk u q.1 q.2)⟫_ℝ +
      γ ^ 2 * R ^ 2 *
        (multiClassSamplingProb hk μ u q.1 * (multiClassHingeLoss hk q.1 q.2 u) ^ 2) := by
  unfold multiClassStepDriftFn
  rfl

/-- Joint Borel measurability of `multiClassStepDriftFn`. -/
theorem measurable_multiClassStepDriftFn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ) (R γ : ℝ)
    (θStar : MultiClassWeight k E) :
    Measurable (fun q : MultiClassWeight k E × (E × Fin k) =>
      multiClassStepDriftFn hk μ R γ θStar q.1 q.2) := by
  have hθ : Measurable (fun q : MultiClassWeight k E × (E × Fin k) => q.1) := measurable_fst
  have hx : Measurable (fun q : MultiClassWeight k E × (E × Fin k) => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : MultiClassWeight k E × (E × Fin k) => q.2.2) :=
    measurable_snd.comp measurable_snd
  have hprob : Measurable (fun q : MultiClassWeight k E × (E × Fin k) =>
      multiClassSamplingProb hk μ q.1 q.2.1) :=
    (measurable_multiClassSamplingProb (E := E) hk hμ).comp (hx.prodMk hθ)
  have hloss : Measurable (fun q : MultiClassWeight k E × (E × Fin k) =>
      multiClassHingeLoss hk q.2.1 q.2.2 q.1) :=
    (measurable_multiClassHingeLoss (E := E) hk).comp (hx.prodMk (hy.prodMk hθ))
  have hdelta : Measurable (fun q : MultiClassWeight k E × (E × Fin k) =>
      multiClassDelta q.2.1 q.2.2 (multiClassCompetitor hk q.1 q.2.1 q.2.2)) :=
    (measurable_multiClassDelta_competitor (E := E) hk).comp (hx.prodMk (hy.prodMk hθ))
  have hdiff : Measurable (fun q : MultiClassWeight k E × (E × Fin k) => q.1 - θStar) :=
    hθ.sub measurable_const
  have hin : Measurable (fun q : MultiClassWeight k E × (E × Fin k) =>
      ⟪q.1 - θStar, multiClassDelta q.2.1 q.2.2 (multiClassCompetitor hk q.1 q.2.1 q.2.2)⟫_ℝ) :=
    continuous_inner.measurable.comp (hdiff.prodMk hdelta)
  simp_rw [multiClassStepDriftFn_def]
  exact (((measurable_const.mul hprob).mul hloss).mul hin).add
    (measurable_const.mul (hprob.mul (hloss.pow_const 2)))

/-- Integrability of `multiClassStepDriftFn` under ball norm bounds and `R`-bounded margins. -/
theorem integrable_multiClassStepDriftFn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ B R γ : ℝ} (hμ : 0 ≤ μ) (hγ : 0 ≤ γ)
    (θStar : MultiClassWeight k E) (hθStar : ‖θStar‖ ≤ B)
    {xt : Ω → E} {yt : Ω → Fin k} {θ : Ω → MultiClassWeight k E}
    (hxt : Measurable xt) (hyt : Measurable yt) (hθ : Measurable θ)
    (hθ_norm : ∀ ω, ‖θ ω‖ ≤ B)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xt ω) i j‖ ≤ R) :
    Integrable (fun ω => multiClassStepDriftFn hk μ R γ θStar (θ ω) (xt ω, yt ω)) P := by
  have hB : 0 ≤ B := le_trans (norm_nonneg θStar) hθStar
  have hm := (measurable_multiClassStepDriftFn (E := E) hk hμ R γ θStar).comp
    (hθ.prodMk (hxt.prodMk hyt))
  refine Integrable.of_bound hm.aestronglyMeasurable
    (2 * γ * (1 + B * R) * (2 * B * R) + γ ^ 2 * R ^ 2 * (1 + B * R) ^ 2) ?_
  filter_upwards [hR] with ω hδ
  rw [multiClassStepDriftFn_def]
  dsimp only
  have hloss_nn := multiClassHingeLoss_nonneg hk (xt ω) (yt ω) (θ ω)
  have hloss_le := multiClassHingeLoss_le_one_add_mul hk (yt ω) (hθ_norm ω) hδ
  have hp_nn := (multiClassSamplingProb_pos hk hμ (θ ω) (xt ω)).le
  have hp_le := multiClassSamplingProb_le_one hk hμ (θ ω) (xt ω)
  have hdiff : ‖θ ω - θStar‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hθ_norm ω])
  have hδ_le := hδ (yt ω) _ (multiClassCompetitor_ne hk (θ ω) (xt ω) (yt ω)).symm
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) hδ_le
  have hin_abs : |⟪θ ω - θStar, multiClassDelta (xt ω) (yt ω)
      (multiClassCompetitor hk (θ ω) (xt ω) (yt ω))⟫_ℝ| ≤ 2 * B * R :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hdiff hδ_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht1 : |2 * γ * multiClassSamplingProb hk μ (θ ω) (xt ω) *
      multiClassHingeLoss hk (xt ω) (yt ω) (θ ω) *
      ⟪θ ω - θStar, multiClassDelta (xt ω) (yt ω)
        (multiClassCompetitor hk (θ ω) (xt ω) (yt ω))⟫_ℝ| ≤
      2 * γ * (1 + B * R) * (2 * B * R) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hp_nn,
      abs_of_nonneg hloss_nn]
    have h1 : 2 * γ * multiClassSamplingProb hk μ (θ ω) (xt ω) *
        multiClassHingeLoss hk (xt ω) (yt ω) (θ ω) ≤ 2 * γ * (1 + B * R) := by
      have := mul_le_mul_of_nonneg_left
        (multiClassSamplingProb_mul_hinge_le hk hμ (yt ω) (hθ_norm ω) hδ)
        (by positivity : 0 ≤ 2 * γ)
      linarith
    exact mul_le_mul h1 hin_abs (abs_nonneg _) (by positivity)
  have ht2 : |γ ^ 2 * R ^ 2 * (multiClassSamplingProb hk μ (θ ω) (xt ω) *
      (multiClassHingeLoss hk (xt ω) (yt ω) (θ ω)) ^ 2)| ≤
      γ ^ 2 * R ^ 2 * (1 + B * R) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hpl2 : multiClassSamplingProb hk μ (θ ω) (xt ω) *
        (multiClassHingeLoss hk (xt ω) (yt ω) (θ ω)) ^ 2 ≤ (1 + B * R) ^ 2 :=
      calc multiClassSamplingProb hk μ (θ ω) (xt ω) *
            (multiClassHingeLoss hk (xt ω) (yt ω) (θ ω)) ^ 2
          ≤ 1 * (multiClassHingeLoss hk (xt ω) (yt ω) (θ ω)) ^ 2 :=
            mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)
        _ = (multiClassHingeLoss hk (xt ω) (yt ω) (θ ω)) ^ 2 := one_mul _
        _ ≤ (1 + B * R) ^ 2 := sq_le_sq' (by linarith) hloss_le
    exact mul_le_mul_of_nonneg_left hpl2 (by positivity)
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- Conditional expectation step bounding the squared distance after one projected active-learning
step by `‖θt - θStar‖ ^ 2 + multiClassStepDriftFn`. -/
theorem multiClass_condExp_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ B R : ℝ} (γ : ℝ) (hμ : 0 < μ) (hB : 0 ≤ B)
    (θStar : MultiClassWeight k E) (hθStar : ‖θStar‖ ≤ B)
    (θt : Ω → MultiClassWeight k E) (xt : Ω → E) (yt : Ω → Fin k) (zt : Ω → ℝ)
    (hθt_meas : Measurable θt) (hxt_meas : Measurable xt)
    (hyt_meas : Measurable yt) (hzt_meas : Measurable zt)
    (hθt_norm : ∀ ω, ‖θt ω‖ ≤ B)
    (hR_step : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xt ω) i j‖ ≤ R)
    (hzt_ae : ∀ᵐ ω ∂P, zt ω = 0 ∨ zt ω = 1)
    (hzt_cond :
      P[zt | MeasurableSpace.comap (fun ω => (xt ω, yt ω, θt ω)) inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ (θt ω) (xt ω)) :
    ∫ ω, ‖multiClassProjectedActiveStep hk B γ (θt ω) (xt ω) (yt ω) (zt ω) - θStar‖ ^ 2 ∂P ≤
      ∫ ω, (‖θt ω - θStar‖ ^ 2 +
        multiClassStepDriftFn hk μ R γ θStar (θt ω) (xt ω, yt ω)) ∂P := by
  have hR_nn : 0 ≤ R := nonneg_R_of_ae_delta P hk xt hR_step
  let g : Ω → E × Fin k × MultiClassWeight k E := fun ω => (xt ω, yt ω, θt ω)
  have hg_meas : Measurable g := hxt_meas.prodMk (hyt_meas.prodMk hθt_meas)
  have hm_le : MeasurableSpace.comap g inferInstance ≤ mΩ :=
    @Measurable.comap_le Ω (E × Fin k × MultiClassWeight k E) mΩ inferInstance g hg_meas
  let fa : E × Fin k × MultiClassWeight k E → ℝ := fun q => ‖q.2.2 - θStar‖ ^ 2
  have hfa_meas : Measurable fa :=
    ((continuous_norm.comp (continuous_snd.comp continuous_snd |>.sub continuous_const)).pow
      2).measurable
  let fb : E × Fin k × MultiClassWeight k E → ℝ := fun q =>
    2 * γ * multiClassHingeLoss hk q.1 q.2.1 q.2.2 *
      ⟪q.2.2 - θStar, multiClassDelta q.1 q.2.1 (multiClassCompetitor hk q.2.2 q.1 q.2.1)⟫_ℝ +
    γ ^ 2 * R ^ 2 * (multiClassHingeLoss hk q.1 q.2.1 q.2.2) ^ 2
  have hfb_meas : Measurable fb := by
    have hloss := measurable_multiClassHingeLoss (E := E) hk
    have hdelta := measurable_multiClassDelta_competitor (E := E) hk
    have hdiff : Measurable (fun q : E × Fin k × MultiClassWeight k E => q.2.2 - θStar) :=
      (continuous_snd.comp continuous_snd |>.sub continuous_const).measurable
    have hin : Measurable (fun q : E × Fin k × MultiClassWeight k E =>
        ⟪q.2.2 - θStar,
          multiClassDelta q.1 q.2.1 (multiClassCompetitor hk q.2.2 q.1 q.2.1)⟫_ℝ) :=
      continuous_inner.measurable.comp (hdiff.prodMk hdelta)
    exact ((measurable_const.mul hloss).mul hin).add (measurable_const.mul (hloss.pow_const 2))
  let fp : E × Fin k × MultiClassWeight k E → ℝ :=
    fun q => multiClassSamplingProb hk μ q.2.2 q.1
  have hfp_meas : Measurable fp :=
    (measurable_multiClassSamplingProb (E := E) hk hμ.le).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hg_comap : @Measurable Ω (E × Fin k × MultiClassWeight k E)
      (MeasurableSpace.comap g inferInstance) inferInstance g :=
    (@measurable_iff_comap_le Ω (E × Fin k × MultiClassWeight k E)
      (MeasurableSpace.comap g inferInstance) inferInstance g).mpr le_rfl
  let a : Ω → ℝ := fa ∘ g
  let b : Ω → ℝ := fb ∘ g
  let p : Ω → ℝ := fp ∘ g
  have ha_sm : StronglyMeasurable[MeasurableSpace.comap g inferInstance] a :=
    (hfa_meas.comp hg_comap).stronglyMeasurable
  have hb_sm : StronglyMeasurable[MeasurableSpace.comap g inferInstance] b :=
    (hfb_meas.comp hg_comap).stronglyMeasurable
  have hp_sm : StronglyMeasurable[MeasurableSpace.comap g inferInstance] p :=
    (hfp_meas.comp hg_comap).stronglyMeasurable
  have ha_int : Integrable a P := integrable_sq_norm_sub P θStar hθStar hθt_meas hθt_norm
  have hb_int : Integrable (fun ω => |b ω|) P := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp (hfb_meas.comp hg_meas)).aestronglyMeasurable
      (2 * |γ| * (1 + B * R) * (2 * B * R) + γ ^ 2 * R ^ 2 * (1 + B * R) ^ 2) ?_
    filter_upwards [hR_step] with ω hδ
    have hloss_nn := multiClassHingeLoss_nonneg hk (xt ω) (yt ω) (θt ω)
    have hloss_le := multiClassHingeLoss_le_one_add_mul hk (yt ω) (hθt_norm ω) hδ
    have hdiff : ‖θt ω - θStar‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hθt_norm ω])
    have hδ_le := hδ (yt ω) _ (multiClassCompetitor_ne hk (θt ω) (xt ω) (yt ω)).symm
    have hin_abs : |⟪θt ω - θStar, multiClassDelta (xt ω) (yt ω)
        (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))⟫_ℝ| ≤ 2 * B * R :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hdiff hδ_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht1 : |2 * γ * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω) *
        ⟪θt ω - θStar, multiClassDelta (xt ω) (yt ω)
          (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))⟫_ℝ| ≤
        2 * |γ| * (1 + B * R) * (2 * B * R) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hloss_nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hloss_le (by positivity)) hin_abs
        (abs_nonneg _) (by positivity)
    have ht2 : |γ ^ 2 * R ^ 2 * (multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) ^ 2| ≤
        γ ^ 2 * R ^ 2 * (1 + B * R) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hloss_le) (by positivity)
    rw [Real.norm_of_nonneg (abs_nonneg (b ω))]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hnext_le : ∀ᵐ ω ∂P,
      ‖multiClassProjectedActiveStep hk B γ (θt ω) (xt ω) (yt ω) (zt ω) - θStar‖ ^ 2 ≤
        a ω + b ω * zt ω := by
    filter_upwards [hzt_ae, hR_step] with ω hz01 hδ
    have hproj :
        ‖multiClassProjectedActiveStep hk B γ (θt ω) (xt ω) (yt ω) (zt ω) - θStar‖ ^ 2 ≤
        ‖(θt ω - θStar) + (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) •
          multiClassDelta (xt ω) (yt ω)
            (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))‖ ^ 2 := by
      rw [multiClassProjectedActiveStep_def, multiClassActiveStep_def]
      have hre : θt ω + (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) •
          multiClassDelta (xt ω) (yt ω)
            (multiClassCompetitor hk (θt ω) (xt ω) (yt ω)) - θStar =
          (θt ω - θStar) + (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) •
            multiClassDelta (xt ω) (yt ω)
              (multiClassCompetitor hk (θt ω) (xt ω) (yt ω)) := by
        abel
      calc ‖Optimization.metricProj (Metric.closedBall (0 : MultiClassWeight k E) B)
              (θt ω + (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) •
                multiClassDelta (xt ω) (yt ω)
                  (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))) - θStar‖ ^ 2
          ≤ ‖θt ω + (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) •
                multiClassDelta (xt ω) (yt ω)
                  (multiClassCompetitor hk (θt ω) (xt ω) (yt ω)) - θStar‖ ^ 2 :=
            norm_metricProj_closedBall_sub_sq_le _ hθStar
        _ = ‖(θt ω - θStar) + (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) •
                multiClassDelta (xt ω) (yt ω)
                  (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))‖ ^ 2 := by
            rw [hre]
    rw [norm_add_sq_real, norm_smul, mul_pow, inner_smul_right, Real.norm_eq_abs, sq_abs] at hproj
    have hz_sq : (zt ω) ^ 2 = zt ω := by
      rcases hz01 with h0 | h1 <;> simp [*]
    have hδ_le : ‖multiClassDelta (xt ω) (yt ω)
        (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))‖ ^ 2 ≤ R ^ 2 := by
      have h1 := hδ (yt ω) _ (multiClassCompetitor_ne hk (θt ω) (xt ω) (yt ω)).symm
      exact sq_le_sq' (by linarith [norm_nonneg (multiClassDelta (xt ω) (yt ω)
        (multiClassCompetitor hk (θt ω) (xt ω) (yt ω)))]) h1
    have hquad :
        (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) ^ 2 *
          ‖multiClassDelta (xt ω) (yt ω)
            (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))‖ ^ 2 ≤
        γ ^ 2 * R ^ 2 * (multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) ^ 2 * zt ω := by
      have hle := mul_le_mul_of_nonneg_left hδ_le
        (sq_nonneg (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)))
      have heq : (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) ^ 2 * R ^ 2 =
          γ ^ 2 * R ^ 2 * (multiClassHingeLoss hk (xt ω) (yt ω) (θt ω)) ^ 2 * (zt ω) ^ 2 := by
        ring
      rw [heq, hz_sq] at hle
      exact hle
    have hlin_eq :
        2 * (γ * zt ω * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω) *
          ⟪θt ω - θStar, multiClassDelta (xt ω) (yt ω)
            (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))⟫_ℝ) =
        2 * γ * multiClassHingeLoss hk (xt ω) (yt ω) (θt ω) *
          ⟪θt ω - θStar, multiClassDelta (xt ω) (yt ω)
            (multiClassCompetitor hk (θt ω) (xt ω) (yt ω))⟫_ℝ * zt ω := by
      ring
    dsimp [a, b, fa, fb, g]
    linarith
  have hnext_meas : Measurable
      (fun ω => multiClassProjectedActiveStep hk B γ (θt ω) (xt ω) (yt ω) (zt ω)) := by
    simp_rw [multiClassProjectedActiveStep_def]
    exact (measurable_metricProj_closedBall B).comp
      ((measurable_multiClassActiveStep hk γ).comp
        (hθt_meas.prodMk (hxt_meas.prodMk (hyt_meas.prodMk hzt_meas))))
  have hnext_int := integrable_sq_norm_sub P θStar hθStar hnext_meas fun ω =>
    norm_multiClassProjectedActiveStep_le hk hB γ _ _ _ _
  have hbz_int : Integrable (fun ω => b ω * zt ω) P := by
    refine hb_int.mono' ((hfb_meas.comp hg_meas).mul hzt_meas).aestronglyMeasurable ?_
    filter_upwards [hzt_ae] with ω hz01
    rcases hz01 with h0 | h1 <;> simp [*]
  have hcond_eq := condExp_bernoulli_affine_integral P hm_le a b p zt ha_sm hb_sm hp_sm
    ha_int hb_int hzt_meas hzt_ae hzt_cond
  have hId : (fun ω => a ω + b ω * p ω) = fun ω =>
      ‖θt ω - θStar‖ ^ 2 + multiClassStepDriftFn hk μ R γ θStar (θt ω) (xt ω, yt ω) := by
    ext ω
    dsimp [a, b, p, fa, fb, fp, g]
    rw [multiClassStepDriftFn_def]
    ring
  rw [← hId]
  exact (integral_mono_ae hnext_int (ha_int.add hbz_int) hnext_le).trans_eq hcond_eq

private lemma real_step_drift_clean
    {γ c₂ B R p_u ℓ d_sub d_u d_star : ℝ}
    (hγ : 0 ≤ γ) (hℓ_nn : 0 ≤ ℓ) (hp_nn : 0 ≤ p_u) (hpl : p_u * ℓ ≤ 1 + B * R)
    (hsub : d_sub ≤ d_u - d_star)
    (hclean : p_u * ℓ * (d_u - d_star) ≤ -c₂ * ℓ) :
    2 * γ * p_u * ℓ * d_sub + γ ^ 2 * R ^ 2 * (p_u * ℓ ^ 2) ≤
      -(2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) * ℓ := by
  have h1 : p_u * ℓ * d_sub ≤ -c₂ * ℓ :=
    le_trans (mul_le_mul_of_nonneg_left hsub (mul_nonneg hp_nn hℓ_nn)) hclean
  have h2 : 2 * γ * p_u * ℓ * d_sub ≤ -(2 * γ * c₂) * ℓ := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * γ)
    linarith
  have h3 : γ ^ 2 * R ^ 2 * (p_u * ℓ ^ 2) ≤ γ ^ 2 * R ^ 2 * (1 + B * R) * ℓ := by
    have hp2 : p_u * ℓ ^ 2 ≤ (1 + B * R) * ℓ :=
      calc p_u * ℓ ^ 2 = (p_u * ℓ) * ℓ := by ring
        _ ≤ (1 + B * R) * ℓ := mul_le_mul_of_nonneg_right hpl hℓ_nn
    calc γ ^ 2 * R ^ 2 * (p_u * ℓ ^ 2)
        ≤ γ ^ 2 * R ^ 2 * ((1 + B * R) * ℓ) := mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ = γ ^ 2 * R ^ 2 * (1 + B * R) * ℓ := by ring
  linarith

private lemma real_step_drift_noisy
    {γ c₂ M B R p_u ℓ d_sub d_u d_star : ℝ}
    (hγ : 0 ≤ γ) (hc₂M : 0 ≤ c₂ + M) (hℓ_nn : 0 ≤ ℓ) (hℓ_le : ℓ ≤ 1 + B * R)
    (hp_nn : 0 ≤ p_u) (hpl : p_u * ℓ ≤ 1 + B * R)
    (hsub : d_sub ≤ d_u - d_star)
    (hnoisy : p_u * ℓ * (d_u - d_star) ≤ M * ℓ) :
    2 * γ * p_u * ℓ * d_sub + γ ^ 2 * R ^ 2 * (p_u * ℓ ^ 2) ≤
      -(2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)) * ℓ + 2 * γ * (c₂ + M) * (1 + B * R) := by
  have h1 : p_u * ℓ * d_sub ≤ -c₂ * ℓ + (c₂ + M) * (1 + B * R) := by
    have ha := mul_le_mul_of_nonneg_left hsub (mul_nonneg hp_nn hℓ_nn)
    have hb := mul_le_mul_of_nonneg_left hℓ_le hc₂M
    linarith
  have h2 : 2 * γ * p_u * ℓ * d_sub ≤ -(2 * γ * c₂) * ℓ + 2 * γ * (c₂ + M) * (1 + B * R) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * γ)
    linarith
  have h3 : γ ^ 2 * R ^ 2 * (p_u * ℓ ^ 2) ≤ γ ^ 2 * R ^ 2 * (1 + B * R) * ℓ := by
    have hp2 : p_u * ℓ ^ 2 ≤ (1 + B * R) * ℓ :=
      calc p_u * ℓ ^ 2 = (p_u * ℓ) * ℓ := by ring
        _ ≤ (1 + B * R) * ℓ := mul_le_mul_of_nonneg_right hpl hℓ_nn
    calc γ ^ 2 * R ^ 2 * (p_u * ℓ ^ 2)
        ≤ γ ^ 2 * R ^ 2 * ((1 + B * R) * ℓ) := mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ = γ ^ 2 * R ^ 2 * (1 + B * R) * ℓ := by ring
  linarith

/-- Expected one-step drift bound at a fixed weight `u` with `‖u‖ ≤ B`. -/
theorem multiClass_fixed_u_drift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R γ η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar) (hγ : 0 ≤ γ)
    (θStar : MultiClassWeight k E) (hθStar : ‖θStar‖ ≤ B)
    (xt : Ω → E) (yt : Ω → Fin k) (hxt_meas : Measurable xt) (hyt_meas : Measurable yt)
    (hR_step : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xt ω) i j‖ ≤ R)
    (hNoise_step : P.real {ω |
      ⟪θStar, multiClassDelta (xt ω) (yt ω)
        (multiClassCompetitor hk θStar (xt ω) (yt ω))⟫_ℝ < ρStar} ≤ η)
    (u : MultiClassWeight k E) (hu : ‖u‖ ≤ B) :
    (Integrable (fun ω => multiClassStepDriftFn hk μ R γ θStar u (xt ω, yt ω)) P ∧
      Integrable (fun ω => multiClassHingeLoss hk (xt ω) (yt ω) u) P) ∧
    ∫ ω, multiClassStepDriftFn hk μ R γ θStar u (xt ω, yt ω) ∂P ≤
      0 - (2 * γ * min (1 / μ) ((ρStar - 1) / (1 + μ)) - γ ^ 2 * R ^ 2 * (1 + B * R)) *
        (∫ ω, multiClassHingeLoss hk (xt ω) (yt ω) u ∂P) +
      2 * γ * (min (1 / μ) ((ρStar - 1) / (1 + μ)) + (1 + R * ‖θStar‖)) * (1 + B * R) * η := by
  have hB : 0 ≤ B := le_trans (norm_nonneg θStar) hθStar
  have hR_nn : 0 ≤ R := nonneg_R_of_ae_delta P hk xt hR_step
  set c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hLu_int := integrable_multiClassHingeLoss_comp P hk hxt_meas hyt_meas measurable_const
    (fun _ => hu) hR_step
  have hΦu_int := integrable_multiClassStepDriftFn P hk hμ.le hγ θStar hθStar
    hxt_meas hyt_meas measurable_const (fun _ => hu) hR_step
  refine ⟨⟨hΦu_int, hLu_int⟩, ?_⟩
  let A : ℝ := 2 * γ * c₂ - γ ^ 2 * R ^ 2 * (1 + B * R)
  let err : ℝ := 2 * γ * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) * η
  let N_t : Set Ω := {ω |
    ⟪θStar, multiClassDelta (xt ω) (yt ω)
      (multiClassCompetitor hk θStar (xt ω) (yt ω))⟫_ℝ < ρStar}
  have hNt_meas : MeasurableSet N_t :=
    measurableSet_lt ((measurable_competitorMargin hk θStar).comp (hxt_meas.prodMk hyt_meas))
      measurable_const
  let C_err : ℝ := 2 * γ * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R)
  have hC_err_nn : 0 ≤ C_err := by positivity
  have hpt : ∀ᵐ ω ∂P,
      multiClassStepDriftFn hk μ R γ θStar u (xt ω, yt ω) ≤
        -A * multiClassHingeLoss hk (xt ω) (yt ω) u + Set.indicator N_t (fun _ => C_err) ω := by
    filter_upwards [hR_step] with ω hδ
    rw [multiClassStepDriftFn_def]
    dsimp only
    have hℓ_nn := multiClassHingeLoss_nonneg hk (xt ω) (yt ω) u
    have hℓ_le := multiClassHingeLoss_le_one_add_mul hk (yt ω) hu hδ
    have hp_nn := (multiClassSamplingProb_pos hk hμ.le u (xt ω)).le
    have hpl := multiClassSamplingProb_mul_hinge_le hk hμ.le (yt ω) hu hδ
    have hinner_sub :
        ⟪u - θStar, multiClassDelta (xt ω) (yt ω) (multiClassCompetitor hk u (xt ω) (yt ω))⟫_ℝ ≤
          ⟪u, multiClassDelta (xt ω) (yt ω) (multiClassCompetitor hk u (xt ω) (yt ω))⟫_ℝ -
            ⟪θStar, multiClassDelta (xt ω) (yt ω)
              (multiClassCompetitor hk u (xt ω) (yt ω))⟫_ℝ :=
      (inner_sub_left u θStar _).le
    by_cases hN : ω ∈ N_t
    · rw [Set.indicator_of_mem hN]
      exact real_step_drift_noisy hγ (by positivity) hℓ_nn hℓ_le hp_nn hpl hinner_sub
        (multiClassSamplingProb_noisy_drift_le hk hμ hδ u θStar)
    · rw [Set.indicator_of_notMem hN]
      have hStar : ρStar ≤
          ⟪θStar, multiClassDelta (xt ω) (yt ω)
            (multiClassCompetitor hk θStar (xt ω) (yt ω))⟫_ℝ :=
        le_of_not_gt hN
      have hclean := real_step_drift_clean hγ hℓ_nn hp_nn hpl hinner_sub
        (multiClassSamplingProb_clean_drift_le hk hμ hρ u θStar hStar)
      simpa [A, c₂] using hclean
  have hRHS_int :
      Integrable (fun ω =>
        -A * multiClassHingeLoss hk (xt ω) (yt ω) u + Set.indicator N_t (fun _ => C_err) ω) P :=
    (hLu_int.const_mul (-A)).add ((integrable_const C_err).indicator hNt_meas)
  have hint_eq :
      ∫ ω, (-A * multiClassHingeLoss hk (xt ω) (yt ω) u +
        Set.indicator N_t (fun _ => C_err) ω) ∂P =
        -A * (∫ ω, multiClassHingeLoss hk (xt ω) (yt ω) u ∂P) + C_err * P.real N_t := by
    rw [integral_add (hLu_int.const_mul (-A)) ((integrable_const C_err).indicator hNt_meas),
      integral_const_mul, integral_indicator_const C_err hNt_meas, smul_eq_mul, mul_comm C_err]
  have hint_le := (integral_mono_ae hΦu_int hRHS_int hpt).trans_eq hint_eq
  have herr_le : C_err * P.real N_t ≤ err := mul_le_mul_of_nonneg_left hNoise_step hC_err_nn
  linarith

/-- One-step expected Lyapunov drift inequality for `multiClassProjectedActiveIterate` under
strict noise probability bound `P.real {... < ρStar} ≤ η`. -/
theorem multiClass_one_step_drift_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar B R γ η : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar) (hγ : 0 ≤ γ)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B) (hθStar : ‖θStar‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hz_ae : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1)
    (hz_cond : ∀ t,
      P[z t | MeasurableSpace.comap
        (fun ω => (x t ω, y t ω, multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω))
        inferInstance] =ᵐ[P]
      fun ω => multiClassSamplingProb hk μ
        (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (x t ω))
    (hInd_step : ∀ t,
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (hNoiseLt : P.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ < ρStar} ≤ η)
    (t : ℕ) :
    ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z (t + 1) ω - θStar‖ ^ 2 ∂P ≤
      ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω - θStar‖ ^ 2 ∂P -
        (2 * γ * min (1 / μ) ((ρStar - 1) / (1 + μ)) - γ ^ 2 * R ^ 2 * (1 + B * R)) *
          ∫ ω, multiClassHingeLoss hk (x t ω) (y t ω)
            (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) ∂P +
        2 * γ * (min (1 / μ) ((ρStar - 1) / (1 + μ)) + (1 + R * ‖θStar‖)) * (1 + B * R) * η := by
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  set θ : ℕ → Ω → MultiClassWeight k E := multiClassProjectedActiveIterate hk B γ θ₁ x y z
  have hθ_meas := measurable_multiClassProjectedActiveIterate hk B γ θ₁ x y z hx hy hz
  have hθ_norm := norm_multiClassProjectedActiveIterate_le hk γ hθ₁ x y z
  have hR_step :=
    ae_delta_norm_le_of_identDistrib P x y xTest yTest hx hy hxTest hyTest hIdent hR t
  have hNoise_step : P.real {ω |
      ⟪θStar, multiClassDelta (x t ω) (y t ω)
        (multiClassCompetitor hk θStar (x t ω) (y t ω))⟫_ℝ < ρStar} ≤ η := by
    have hlt_meas : MeasurableSet {q : E × Fin k |
        ⟪θStar, multiClassDelta q.1 q.2 (multiClassCompetitor hk θStar q.1 q.2)⟫_ℝ < ρStar} :=
      measurableSet_lt (measurable_competitorMargin hk θStar) measurable_const
    exact (identDistrib_measureReal_eq_mc P (fun ω => (x t ω, y t ω))
      (fun ω => (xTest ω, yTest ω)) ((hx t).prodMk (hy t)) (hxTest.prodMk hyTest)
      (hIdent t) _ hlt_meas).trans_le hNoiseLt
  have hcond := multiClass_condExp_step P hk γ hμ hB θStar hθStar (θ t) (x t) (y t) (z t)
    (hθ_meas t) (hx t) (hy t) (hz t) (hθ_norm t) hR_step (hz_ae t) (hz_cond t)
  let W : Ω → E × Fin k := fun ω => (x t ω, y t ω)
  have hW_meas : Measurable W := (hx t).prodMk (hy t)
  let Φ := multiClassStepDriftFn hk μ R γ θStar
  let L : MultiClassWeight k E → E × Fin k → ℝ := fun u q => multiClassHingeLoss hk q.1 q.2 u
  have hΦ_meas := measurable_multiClassStepDriftFn (E := E) hk hμ.le R γ θStar
  have hL_meas : Measurable (fun q : MultiClassWeight k E × (E × Fin k) => L q.1 q.2) :=
    (measurable_multiClassHingeLoss (E := E) hk).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  let S : Set (MultiClassWeight k E) := {u | ‖u‖ ≤ B}
  have hS_meas : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hfixed := fun u (hu : u ∈ S) =>
    multiClass_fixed_u_drift P hk hμ hρ hγ θStar hθStar (x t) (y t) (hx t) (hy t)
      hR_step hNoise_step u hu
  have hΦ_int := integrable_multiClassStepDriftFn P hk hμ.le hγ θStar hθStar
    (hx t) (hy t) (hθ_meas t) (hθ_norm t) hR_step
  have hL_int := integrable_multiClassHingeLoss_comp P hk (hx t) (hy t) (hθ_meas t)
    (hθ_norm t) hR_step
  have ha_int := integrable_sq_norm_sub P θStar hθStar (hθ_meas t) (hθ_norm t)
  have hind := integral_indep_le P (θ t) W (hθ_meas t) hW_meas (hInd_step t) S hS_meas
    (ae_of_all P (hθ_norm t)) Φ L hΦ_meas hL_meas hΦ_int hL_int
    (fun u hu => (hfixed u hu).1) (fun u hu => (hfixed u hu).2)
  have hadd := integral_add ha_int hΦ_int
  have hstep_pt : ∀ ω,
      multiClassProjectedActiveStep hk B γ (θ t ω) (x t ω) (y t ω) (z t ω) = θ (t + 1) ω :=
    fun ω => (multiClassProjectedActiveIterate_succ hk B γ θ₁ x y z t ω).symm
  simp_rw [hstep_pt] at hcond
  linarith

/-- Telescoping convergence bound on the Cesàro averaged iterate from a one-step multi-class
expected drift inequality. -/
theorem multiClass_telescoping_of_drift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 2 ≤ k) {B R : ℝ} (γ : ℝ)
    (θ₁ θStar : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hInd_step : ∀ t,
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (x t ω, y t ω)))
    (hInd_test : ∀ t,
      (multiClassProjectedActiveIterate hk B γ θ₁ x y z t) ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)))
    (hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (n : ℕ) (hn : 0 < n) {A err : ℝ} (hA : 0 < A)
    (hRec : ∀ t < n,
      ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω - θStar‖ ^ 2 ∂P -
          A * ∫ ω, multiClassHingeLoss hk (x t ω) (y t ω)
            (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) ∂P + err) :
    ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω)
        (averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n ω) ∂P ≤
      ‖θ₁ - θStar‖ ^ 2 / (A * n) + err / A := by
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hθ_meas := measurable_multiClassProjectedActiveIterate hk B γ θ₁ x y z hx hy hz
  have hθ_norm := norm_multiClassProjectedActiveIterate_le hk γ hθ₁ x y z
  let W : ℕ → Ω → E × Fin k := fun t ω => (x t ω, y t ω)
  let WTest : Ω → E × Fin k := fun ω => (xTest ω, yTest ω)
  have hW_meas : ∀ t, Measurable (W t) := fun t => (hx t).prodMk (hy t)
  have hWTest_meas : Measurable WTest := hxTest.prodMk hyTest
  let loss : MultiClassWeight k E → E × Fin k → ℝ := fun u q => multiClassHingeLoss hk q.1 q.2 u
  have hLoss_meas : Measurable (fun q : MultiClassWeight k E × (E × Fin k) => loss q.1 q.2) :=
    (measurable_multiClassHingeLoss (E := E) hk).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hLoss_conv : ∀ q : E × Fin k, ConvexOn ℝ Set.univ (fun u => loss u q) :=
    fun q => convexOn_multiClassHingeLoss hk q.1 q.2
  have hInt_avg := integrable_multiClassHingeLoss_comp P hk hxTest hyTest
    (measurable_averagedIterate _ n hθ_meas)
    (norm_averagedIterate_multiClass_le hB _ hθ_norm n) hR
  have hR_step := ae_delta_norm_le_of_identDistrib P x y xTest yTest hx hy hxTest hyTest hIdent hR
  have hInt_step : ∀ t < n, Integrable
      (fun ω => loss (multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω) (W t ω)) P :=
    fun t _ => integrable_multiClassHingeLoss_comp P hk (hx t) (hy t) (hθ_meas t) (hθ_norm t)
      (hR_step t)
  let D : ℕ → ℝ := fun t =>
    ∫ ω, ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z t ω - θStar‖ ^ 2 ∂P
  have hD_nonneg : 0 ≤ D n := integral_nonneg fun ω => sq_nonneg _
  have hTel := telescoping_averaged_loss_bound P
    (multiClassProjectedActiveIterate hk B γ θ₁ x y z) W WTest hθ_meas hW_meas hWTest_meas
    hInd_step hInd_test hIdent loss hLoss_meas hLoss_conv n hn hInt_avg hInt_step D
    hD_nonneg hA hRec
  have hD0 : D 0 = ‖θ₁ - θStar‖ ^ 2 := by
    have h0 :
        (fun ω => ‖multiClassProjectedActiveIterate hk B γ θ₁ x y z 0 ω - θStar‖ ^ 2) =
          fun _ => ‖θ₁ - θStar‖ ^ 2 := by
      ext ω
      simp
    dsimp [D]
    rw [h0, integral_const]
    simp [measureReal_def, measure_univ]
  simpa [D, hD0, loss, WTest] using hTel

/-- Strict top-class misclassification probability of the Cesàro averaged iterate is bounded by
its expected multi-class hinge loss. -/
theorem measureReal_multiClass_misclassify_iterate_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] {B R : ℝ} (γ : ℝ)
    (θ₁ : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (n : ℕ) :
    let θBar := averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n
    P.real {ω | ⟪θBar ω (yTest ω), xTest ω⟫_ℝ -
        ⟪θBar ω (multiClassTopClass (θBar ω) (xTest ω)), xTest ω⟫_ℝ < 0} ≤
      ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P := by
  dsimp only
  set θBar := averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hθ_meas := measurable_multiClassProjectedActiveIterate hk B γ θ₁ x y z hx hy hz
  have hθ_norm := norm_multiClassProjectedActiveIterate_le hk γ hθ₁ x y z
  have hθBar : Measurable θBar := measurable_averagedIterate _ n hθ_meas
  have hMeas := measurableSet_multiClassMisclassify xTest yTest θBar hxTest hyTest hθBar
  have hInt := integrable_multiClassHingeLoss_comp P hk hxTest hyTest hθBar
    (norm_averagedIterate_multiClass_le hB _ hθ_norm n) hR
  rw [← integral_indicator_one hMeas]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (fun ω => indicator_multiClassMisclassify_le_hinge hk xTest yTest (θBar ω) ω)

/-- Competitor-margin violation probability of the Cesàro averaged iterate is bounded by its
expected multi-class hinge loss. -/
theorem measureReal_multiClass_competitorMisclassify_iterate_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {k : ℕ} (hk : 2 ≤ k) {B R : ℝ} (γ : ℝ)
    (θ₁ : MultiClassWeight k E) (hθ₁ : ‖θ₁‖ ≤ B)
    (x : ℕ → Ω → E) (y : ℕ → Ω → Fin k) (z : ℕ → Ω → ℝ)
    (xTest : Ω → E) (yTest : Ω → Fin k)
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hxTest : Measurable xTest) (hyTest : Measurable yTest)
    (hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R)
    (n : ℕ) :
    let θBar := averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n
    P.real {ω | ⟪θBar ω, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk (θBar ω) (xTest ω) (yTest ω))⟫_ℝ ≤ 0} ≤
      ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P := by
  dsimp only
  set θBar := averagedIterate (multiClassProjectedActiveIterate hk B γ θ₁ x y z) n
  have hB : 0 ≤ B := le_trans (norm_nonneg θ₁) hθ₁
  have hθ_meas := measurable_multiClassProjectedActiveIterate hk B γ θ₁ x y z hx hy hz
  have hθ_norm := norm_multiClassProjectedActiveIterate_le hk γ hθ₁ x y z
  have hθBar : Measurable θBar := measurable_averagedIterate _ n hθ_meas
  have hMeas :=
    measurableSet_multiClassCompetitorMisclassify hk xTest yTest θBar hxTest hyTest hθBar
  have hInt := integrable_multiClassHingeLoss_comp P hk hxTest hyTest hθBar
    (norm_averagedIterate_multiClass_le hB _ hθ_norm n) hR
  rw [← integral_indicator_one hMeas]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (fun ω => indicator_multiClassCompetitorMisclassify_le_hinge hk xTest yTest (θBar ω) ω)

end DriftHelpers

end Papers.arxiv_2110_15784

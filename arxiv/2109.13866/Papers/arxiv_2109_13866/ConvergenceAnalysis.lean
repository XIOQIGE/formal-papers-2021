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

public import Papers.arxiv_2109_13866.EstimatorUnbiasedness
public import Papers.arxiv_2109_13866.LocalSmoothing
public import Papers.arxiv_2109_13866.ProblemSetup
public import Papers.arxiv_2109_13866.SecondMomentBound

import PaperLib.Optimization.FirstOrder.ConvolutionalRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Cumulative Second-Moment Bound and Convergence Rate of Algorithm 1

Cumulative finite-horizon gradient-estimator second-moment bounds (Section 3 Lemma 5, retaining the
exact finite-horizon damping factor `1 - (γ + β) ^ (T - 1)`), uniform random iterate selection `x̃`,
and the non-asymptotic `O(d³ T^{-1/3})` convergence rate of asynchronous zeroth-order optimization
with residual feedback (Section 3 Theorem 1).

## Main declarations

* `Papers.arxiv_2109_13866.lemma_5_recursive_G`,
  `Papers.arxiv_2109_13866.lemma_5_recursive_G_nonneg`:
  exact finite-horizon cumulative second-moment bound and simplified nonnegative cumulative bound
  for `∑ k < T, 𝔼[‖G_{μ̃}(x_k)‖²]` (Section 3 Lemma 5, repaired for finite horizons `T ≥ 1`).
* `Papers.arxiv_2109_13866.uniformFinPMF`,
  `Papers.arxiv_2109_13866.uniformFinPMF_def`,
  `Papers.arxiv_2109_13866.toReal_uniformFinPMF_apply`,
  `Papers.arxiv_2109_13866.asyncUniformMeasure`,
  `Papers.arxiv_2109_13866.uniformIterate`,
  `Papers.arxiv_2109_13866.integral_norm_sq_grad_uniformIterate_eq`:
  canonical product probability space
  `(Fin T × AsyncSampleSpace N (fun _ ↦ d), Unif ⊗ asyncMeasure p (fun _ ↦ d))`
  for the uniformly randomly selected iterate `x̃` and its expectation identity
  `𝔼[‖∇ f(x̃)‖²] = (1 / T) ∑ k < T, 𝔼[‖∇ f(x_k)‖²]`.
* `Papers.arxiv_2109_13866.theorem_1_general_bound`,
  `Papers.arxiv_2109_13866.theorem_1_schedule_bound`,
  `Papers.arxiv_2109_13866.theorem_1`,
  `Papers.arxiv_2109_13866.theorem_1_uniform_dim`,
  `Papers.arxiv_2109_13866.theorem_1_proof_schedule`,
  `Papers.arxiv_2109_13866.exists_uniformBlock_convergence_witness`:
  non-asymptotic and `O(d³ T^{-1/3})` convergence bounds for Algorithm 1 (Section 3 Theorem 1) and
  non-vacuity witness on `UniformBlockEuclidean 2 2`.

## Source correspondence

Formalizes Section 3 Lemma 5 (`root.tex`, lines 590–614) and Theorem 1 (`root.tex`, lines 619–621)
of Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, and Michael M. Zavlanos, "Asynchronous
Zeroth-Order Distributed Optimization with Residual Feedback" (`arXiv:2109.13866v1`,
`root.tex`, lines 590–749):

* Lemma 5 (`root.tex`, lines 590–614): `lemma_5_recursive_G`, `lemma_5_recursive_G_nonneg`.
* Theorem 1 (`root.tex`, lines 619–621): `asyncUniformMeasure`, `uniformIterate`,
  `integral_norm_sq_grad_uniformIterate_eq`, `theorem_1_general_bound`,
  `theorem_1_schedule_bound`, `theorem_1`, `theorem_1_uniform_dim`, `theorem_1_proof_schedule`.

## Formalization Notes

* Section 3 Lemma 5 (`root.tex`, lines 607–614) omits the finite-horizon
  damping factor `1 - (γ + β) ^ (T - 1)` from the subtracted `M`-term; `lemma_5_recursive_G`
  proves the repaired bound, while `Errata.lean` (`lemma_5_counterexample`,
  `not_forall_lemma_5_unrepaired`) proves that the unrepaired inequality fails for `T ≥ 2`.
* In the proof of Theorem 1 (`root.tex` lines 663 and 709), the text sums `𝔼[f_{μ_{i_k}}(x_{k+1})]`
  as if `f_{μ_{i_k}}` matched `f_{μ_{i_{k+1}}}` across distinct random agent draws `i_k ≠ i_{k+1}`;
  the proof here telescopes directly on `f(x_k)` via `L₁`-smoothness of `f` and
  `lemma_3_inner_grad_eq`, establishing Theorem 1 cleanly for all `N ≥ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_13866

/-! ### Section 1: Cumulative Second-Moment Bounds (Section 3 Lemma 5) -/

section CumulativeSecondMoments

/-- Repaired finite-horizon cumulative second-moment bound for Algorithm 1 (Section 3 Lemma 5):
for `1 ≤ T` and `γ + β < 1` where `γ = 2 d L₀² α² (T - 1) / μ²`, `β = 1 - pMin p`, and
`M = 4 L₀² ((4 + d)² + d²)`,
`∑ k < T, 𝔼[‖G_{μ̃}(x_k)‖²] ≤ (1 - β - γ (γ + β)^(T - 1)) / (1 - (γ + β)) * 𝔼[‖G_{μ̃}(x_0)‖²]`
`+ (T - 1) ((1 - β) / (1 - (γ + β))) M - γ (1 - (γ + β)^(T - 1)) / (1 - (γ + β))² * M`. -/
theorem lemma_5_recursive_G {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d)
    {T : ℕ} (hT : 1 ≤ T)
    (hγβ : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2 +
      (1 - pMin p) < 1) :
    let γ : ℝ := 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2
    let β : ℝ := 1 - pMin p
    let M : ℝ := 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)
    ∑ k ∈ Finset.range T,
        expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p k ≤
      (1 - β - γ * (γ + β) ^ (T - 1)) / (1 - (γ + β)) *
        expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 +
      ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
      γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M := by
  intro γ β M
  let V : ℕ → ℝ := expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hβ : 0 ≤ β := sub_nonneg.2 (pMin_le_one p)
  have hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M := by
    intro k _ hkT
    have hk_le : (k : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_pred_of_lt hkT)
    have hL4 := lemma_4_second_moments p h hμ α x₀ k
    have hidx : ∑ m ∈ Finset.range k, β ^ m * V (k - m - 1) =
        ∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show k - m - 1 = k - 1 - m by omega]
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m) :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (pow_nonneg hβ m) (expectedSqNormGradEst_nonneg _ _ _ _ _ _)
    have hcoeff : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * (k : ℝ) / μ ^ 2 ≤ γ := by
      dsimp only [γ]
      gcongr
    have hmul : (2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * (k : ℝ) / μ ^ 2) *
        ∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m) ≤
        γ * ∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m) :=
      mul_le_mul_of_nonneg_right hcoeff hsum_nn
    change V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M
    dsimp only [V, β] at hL4 ⊢
    rw [hidx] at hL4
    linarith
  exact Optimization.sum_convolutionalRecurrence_le hγ hβ hγβ hrec hT

/-- Simplified nonnegative cumulative second-moment bound for Algorithm 1 (Section 3 Lemma 5):
dropping the nonnegative `γ * (γ + β) ^ (T - 1)` damping terms gives
`∑ k < T, 𝔼[‖G_{μ̃}(x_k)‖²] ≤ ((1 - β) / (1 - (γ + β))) * 𝔼[‖G_{μ̃}(x_0)‖²]`
`+ (T - 1) ((1 - β) / (1 - (γ + β))) M`. -/
theorem lemma_5_recursive_G_nonneg {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d)
    {T : ℕ} (hT : 1 ≤ T)
    (hγβ : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2 +
      (1 - pMin p) < 1) :
    let γ : ℝ := 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2
    let β : ℝ := 1 - pMin p
    let M : ℝ := 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)
    ∑ k ∈ Finset.range T,
        expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p k ≤
      ((1 - β) / (1 - (γ + β))) *
        expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 +
      ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M := by
  intro γ β M
  have hbase := lemma_5_recursive_G p h hμ α x₀ hT hγβ
  dsimp only at hbase
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hβ : 0 ≤ β := sub_nonneg.2 (pMin_le_one p)
  have hr_nn : 0 ≤ γ + β := add_nonneg hγ hβ
  have h1r_pos : 0 < 1 - (γ + β) := sub_pos.2 hγβ
  have hpow_nn : 0 ≤ (γ + β) ^ (T - 1) := pow_nonneg hr_nn (T - 1)
  have hpow_le : (γ + β) ^ (T - 1) ≤ 1 := pow_le_one₀ hr_nn hγβ.le
  have hV0_nn : 0 ≤ expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 :=
    expectedSqNormGradEst_nonneg _ _ _ _ _ _
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hnum_le : 1 - β - γ * (γ + β) ^ (T - 1) ≤ 1 - β := by nlinarith
  have hv0_le : (1 - β - γ * (γ + β) ^ (T - 1)) / (1 - (γ + β)) *
      expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 ≤
      ((1 - β) / (1 - (γ + β))) *
        expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le h1r_pos.le) hV0_nn
  have hcorr_nn : 0 ≤ γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M := by
    have h1pow : 0 ≤ 1 - (γ + β) ^ (T - 1) := sub_nonneg.2 hpow_le
    positivity
  linarith

private lemma sum_expectedSqNormGradEst_le_two_mul {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (hpMin : 0 < pMin p) {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d)
    {T : ℕ} (hT : 1 ≤ T)
    (hγ_half : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2 ≤ pMin p / 2) :
    ∑ k ∈ Finset.range T,
        expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p k ≤
      2 * (T : ℝ) * (4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)) := by
  set γ : ℝ := 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2
  set β : ℝ := 1 - pMin p
  set M : ℝ := 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)
  have hγβ : γ + β < 1 := by
    dsimp only [γ, β]
    linarith
  have hbase := lemma_5_recursive_G_nonneg p h hμ α x₀ hT hγβ
  dsimp only at hbase
  change ∑ k ∈ Finset.range T, expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p k ≤
    ((1 - β) / (1 - (γ + β))) *
      expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 +
    ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M at hbase
  have h1r_ge : pMin p / 2 ≤ 1 - (γ + β) := by
    dsimp only [γ, β]
    linarith
  have hratio_le : (1 - β) / (1 - (γ + β)) ≤ 2 := by
    have h1b : 1 - β = pMin p := by dsimp only [β]; ring
    rw [h1b, div_le_iff₀ (by linarith)]
    linarith
  have hV0_le : expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 ≤ M :=
    expectedSqNormGradEst_zero_le p h hμ α x₀
  have hV0_nn : 0 ≤ expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 :=
    expectedSqNormGradEst_nonneg _ _ _ _ _ _
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hT_sub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub hT, Nat.cast_one]
  calc ∑ k ∈ Finset.range T,
          expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p k
      ≤ 2 * expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 +
          ((T - 1 : ℕ) : ℝ) * 2 * M := by
        have h1 : ((1 - β) / (1 - (γ + β))) *
            expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 ≤
            2 * expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 :=
          mul_le_mul_of_nonneg_right hratio_le hV0_nn
        have h2 : ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M ≤
            ((T - 1 : ℕ) : ℝ) * 2 * M := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio_le (Nat.cast_nonneg _)) hM_nn
        linarith
    _ ≤ 2 * M + ((T - 1 : ℕ) : ℝ) * 2 * M := by linarith
    _ = 2 * (T : ℝ) * M := by rw [hT_sub]; ring

end CumulativeSecondMoments

/-! ### Section 2: Uniform Random Iterate and Convergence Analysis (Section 3 Theorem 1) -/

section ConvergenceAnalysis

/-- Uniform probability mass function on `Fin T` for `0 < T`. -/
@[expose]
noncomputable def uniformFinPMF (T : ℕ) (hT : 0 < T) : PMF (Fin T) :=
  PMF.ofFintype (fun _ : Fin T ↦ (1 : ℝ≥0∞) / (T : ℝ≥0∞)) (by
    have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
    have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
    simp [one_div, ENNReal.mul_inv_cancel hT0 hTtop])

/-- Defining formula for `uniformFinPMF`. -/
theorem uniformFinPMF_def (T : ℕ) (hT : 0 < T) :
    uniformFinPMF T hT =
      PMF.ofFintype (fun _ : Fin T ↦ (1 : ℝ≥0∞) / (T : ℝ≥0∞)) (by
        have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
        have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
        simp [one_div, ENNReal.mul_inv_cancel hT0 hTtop]) := rfl

/-- Each index `k : Fin T` has real probability `1 / T` under `uniformFinPMF T hT`. -/
theorem toReal_uniformFinPMF_apply (T : ℕ) (hT : 0 < T) (k : Fin T) :
    (uniformFinPMF T hT k).toReal = 1 / (T : ℝ) := by
  have hk : uniformFinPMF T hT k = (1 : ℝ≥0∞) / (T : ℝ≥0∞) := rfl
  rw [hk, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Joint probability measure `(uniformFinPMF T hT).toMeasure ⊗ asyncMeasure p (fun _ ↦ d)`
sampling an iteration index `k : Fin T` uniformly at random independently of the algorithm
trajectory `ω : AsyncSampleSpace N (fun _ ↦ d)`. -/
@[expose]
noncomputable def asyncUniformMeasure {N : ℕ} (p : PMF (Fin N)) (d T : ℕ) (hT : 0 < T) :
    Measure (Fin T × AsyncSampleSpace N (fun _ ↦ d)) :=
  (uniformFinPMF T hT).toMeasure.prod (asyncMeasure p (fun _ ↦ d))

/-- Defining formula for `asyncUniformMeasure`. -/
theorem asyncUniformMeasure_def {N : ℕ} (p : PMF (Fin N)) (d T : ℕ) (hT : 0 < T) :
    asyncUniformMeasure p d T hT =
      (uniformFinPMF T hT).toMeasure.prod (asyncMeasure p (fun _ ↦ d)) := rfl

instance instIsProbabilityMeasureAsyncUniformMeasure {N : ℕ} (p : PMF (Fin N))
    (d T : ℕ) (hT : 0 < T) :
    IsProbabilityMeasure (asyncUniformMeasure p d T hT) := by
  rw [asyncUniformMeasure_def]
  infer_instance

/-- Uniformly randomly selected iterate `x̃ = x_k` where `k` is drawn uniformly from
`{0, ..., T - 1}`. -/
@[expose]
noncomputable def uniformIterate {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (T : ℕ)
    (z : Fin T × AsyncSampleSpace N (fun _ ↦ d)) : UniformBlockEuclidean N d :=
  asyncIterate f μ α x₀ z.1.1 z.2

/-- Defining formula for `uniformIterate`. -/
theorem uniformIterate_def {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (T : ℕ)
    (z : Fin T × AsyncSampleSpace N (fun _ ↦ d)) :
    uniformIterate f μ α x₀ T z = asyncIterate f μ α x₀ z.1.1 z.2 := rfl

private lemma memLp_two_grad_asyncIterate {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    MemLp (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ gradf (asyncIterate f μ α x₀ k ω))
      2 (asyncMeasure p (fun _ ↦ d)) := by
  have hx := memLp_two_asyncIterate p h.lipschitz_bound hμ α x₀ k
  have hmeas : Measurable
      (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ gradf (asyncIterate f μ α x₀ k ω)) :=
    h.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_asyncIterate h.measurable μ α x₀ k)
  refine ((memLp_const ‖gradf 0‖).add (hx.norm.const_mul L₁)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  calc ‖gradf (asyncIterate f μ α x₀ k ω)‖
      ≤ ‖gradf 0‖ + ‖gradf (asyncIterate f μ α x₀ k ω) - gradf 0‖ := norm_le_insert' _ _
    _ ≤ ‖gradf 0‖ + L₁ * ‖asyncIterate f μ α x₀ k ω - 0‖ :=
        add_le_add_right (h.hasLipschitzGrad.lipschitz _ _) _
    _ = ‖gradf 0‖ + L₁ * ‖asyncIterate f μ α x₀ k ω‖ := by rw [sub_zero]

private lemma integrable_obj_asyncIterate {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ f (asyncIterate f μ α x₀ k ω))
      (asyncMeasure p (fun _ ↦ d)) := by
  have hx := (memLp_two_asyncIterate p h.lipschitz_bound hμ α x₀ k).integrable one_le_two
  have hmeas : Measurable
      (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ f (asyncIterate f μ α x₀ k ω)) :=
    h.measurable.comp (measurable_asyncIterate h.measurable μ α x₀ k)
  refine ((integrable_const |f 0|).add (hx.norm.const_mul L₀)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip := h.lipschitz_bound (asyncIterate f μ α x₀ k ω) 0
  rw [sub_zero] at hlip
  have htri := abs_add_le (f (asyncIterate f μ α x₀ k ω) - f 0) (f 0)
  rw [sub_add_cancel] at htri
  dsimp only [Pi.add_apply]
  linarith

/-- Expectation of `‖∇ f(x̃)‖²` for the uniformly randomly selected iterate `x̃` equals
`(1 / T) ∑ k < T, 𝔼[‖∇ f(x_k)‖²]`. -/
theorem integral_norm_sq_grad_uniformIterate_eq {N d T : ℕ} (hT : 0 < T)
    (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) :
    ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
        ‖gradf (uniformIterate f μ α x₀ T z)‖ ^ 2 ∂(asyncUniformMeasure p d T hT) =
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        ∫ ω : AsyncSampleSpace N (fun _ ↦ d), ‖gradf (asyncIterate f μ α x₀ k ω)‖ ^ 2
          ∂(asyncMeasure p (fun _ ↦ d)) := by
  let Q := uniformFinPMF T hT
  let P := asyncMeasure p (fun _ ↦ d)
  have hpt : (fun z : Fin T × AsyncSampleSpace N (fun _ ↦ d) ↦
      ‖gradf (uniformIterate f μ α x₀ T z)‖ ^ 2) =
      fun z ↦ ∑ k : Fin T, (if z.1 = k then (1 : ℝ) else 0) *
        ‖gradf (asyncIterate f μ α x₀ k.1 z.2)‖ ^ 2 := by
    ext z; simp [uniformIterate_def]
  have hint_term : ∀ k : Fin T, Integrable
      (fun z : Fin T × AsyncSampleSpace N (fun _ ↦ d) ↦
        (if z.1 = k then (1 : ℝ) else 0) *
          ‖gradf (asyncIterate f μ α x₀ k.1 z.2)‖ ^ 2) (Q.toMeasure.prod P) := by
    intro k
    have hgk_int : Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        ‖gradf (asyncIterate f μ α x₀ k.1 ω)‖ ^ 2) P :=
      (memLp_two_grad_asyncIterate p h hμ α x₀ k.1).norm.integrable_sq
    have hgk_snd : Integrable (fun z : Fin T × AsyncSampleSpace N (fun _ ↦ d) ↦
        ‖gradf (asyncIterate f μ α x₀ k.1 z.2)‖ ^ 2) (Q.toMeasure.prod P) :=
      hgk_int.comp_snd Q.toMeasure
    have hind_meas : Measurable (fun z : Fin T × AsyncSampleSpace N (fun _ ↦ d) ↦
        if z.1 = k then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_const
    have hg_meas : Measurable (fun z : Fin T × AsyncSampleSpace N (fun _ ↦ d) ↦
        ‖gradf (asyncIterate f μ α x₀ k.1 z.2)‖ ^ 2) :=
      (h.hasLipschitzGrad.continuous_grad.measurable.comp
        ((measurable_asyncIterate h.measurable μ α x₀ k.1).comp measurable_snd)).norm.pow_const 2
    refine hgk_snd.mono' (hind_meas.mul hg_meas).aestronglyMeasurable ?_
    filter_upwards with z
    split_ifs <;> simp
  rw [asyncUniformMeasure_def, hpt, integral_finsetSum Finset.univ fun k _ ↦ hint_term k]
  have hterm_eq : ∀ k ∈ (Finset.univ : Finset (Fin T)),
      ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
        (if z.1 = k then (1 : ℝ) else 0) *
          ‖gradf (asyncIterate f μ α x₀ k.1 z.2)‖ ^ 2 ∂(Q.toMeasure.prod P) =
        (1 / (T : ℝ)) * ∫ ω : AsyncSampleSpace N (fun _ ↦ d),
          ‖gradf (asyncIterate f μ α x₀ k.1 ω)‖ ^ 2 ∂P := by
    intro k _
    have hprod := integral_prod_mul (μ := Q.toMeasure) (ν := P)
      (fun i : Fin T ↦ if i = k then (1 : ℝ) else 0)
      (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ‖gradf (asyncIterate f μ α x₀ k.1 ω)‖ ^ 2)
    have hQ_int : ∫ i : Fin T, (if i = k then (1 : ℝ) else 0) ∂Q.toMeasure = 1 / (T : ℝ) := by
      rw [PMF.integral_eq_sum]
      simp [Q, toReal_uniformFinPMF_apply]
    rw [hprod, hQ_int]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ ∫ ω : AsyncSampleSpace N (fun _ ↦ d), ‖gradf (asyncIterate f μ α x₀ k ω)‖ ^ 2 ∂P) T

private lemma integrable_selected_real {N d : ℕ} (k : ℕ) (i : Fin N)
    {P : Measure (AsyncSampleSpace N (fun _ ↦ d))} {g : AsyncSampleSpace N (fun _ ↦ d) → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g P) :
    Integrable (fun ω ↦ (if selectedAgent k ω = i then (1 : ℝ) else 0) * g ω) P := by
  have hind_meas : Measurable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      if selectedAgent k ω = i then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun (measurable_selectedAgent k) measurable_const)
      measurable_const measurable_const
  refine hg_int.norm.mono' (hind_meas.mul hg_meas).aestronglyMeasurable ?_
  filter_upwards with ω
  split_ifs <;> simp

private lemma norm_blockGradProj_le {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v : BlockEuclidean N n) : ‖blockGradProj i v‖ ≤ ‖v‖ := by
  have hsq : ‖blockGradProj i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_blockGradProj v]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖blockGradProj j v‖)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma integral_selected_inner_grad_eq {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    let μ' : Fin N → ℝ := fun _ ↦ μ
    let α' : Fin N → ℝ := fun _ ↦ α
    ∫ ω : AsyncSampleSpace N (fun _ ↦ d),
        ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
          asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫ ∂(asyncMeasure p (fun _ ↦ d)) =
      ∑ i : Fin N, (p i).toReal * ∫ ω : AsyncSampleSpace N (fun _ ↦ d),
        ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
          blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))⟫
          ∂(asyncMeasure p (fun _ ↦ d)) := by
  intro μ' α'
  let P := asyncMeasure p (fun _ ↦ d)
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  have hpt : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
        asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫) =
      fun ω ↦ ∑ i : Fin N,
        (if selectedAgent k ω = i then (1 : ℝ) else 0) *
          ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
            asyncGradEst f μ' α' x₀ i k ω⟫ := funext fun ω ↦ by simp
  have hgrad_mem : MemLp (fun ω ↦ gradf (asyncIterate f μ' α' x₀ k ω)) 2 P :=
    memLp_two_grad_asyncIterate p h (fun _ ↦ hμ) α' x₀ k
  have hint_term : ∀ i : Fin N, Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      (if selectedAgent k ω = i then (1 : ℝ) else 0) *
        ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
          asyncGradEst f μ' α' x₀ i k ω⟫) P := by
    intro i
    have hg_mem : MemLp (fun ω ↦ ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖)
        2 P := by
      have hmeas : Measurable
          (fun ω ↦ ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖) :=
        ((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
          ((blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
            (h.hasLipschitzGrad.continuous_grad.measurable.comp
              (measurable_asyncIterate h.measurable μ' α' x₀ k)))).norm
      refine hgrad_mem.norm.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_blockGradProj_le i _
    have hinn_meas : Measurable (fun ω ↦
        ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
          asyncGradEst f μ' α' x₀ i k ω⟫) :=
      continuous_inner.measurable.comp
        (((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
          ((blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
            (h.hasLipschitzGrad.continuous_grad.measurable.comp
              (measurable_asyncIterate h.measurable μ' α' x₀ k)))).prodMk
          (measurable_asyncGradEst h.measurable μ' α' x₀ i k))
    have hinn_int : Integrable (fun ω ↦
        ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
          asyncGradEst f μ' α' x₀ i k ω⟫) P := by
      refine (hg_mem.integrable_mul
        (memLp_two_asyncGradEst p h.lipschitz_bound (fun _ ↦ hμ) α' x₀ i k).norm).mono'
        hinn_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    exact integrable_selected_real k i hinn_meas hinn_int
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let X₁ : AsyncSampleSpace N (fun _ ↦ d) → ℝ := fun ω ↦
    ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
      asyncGradEst f μ' α' x₀ i k ω⟫
  let X₂ : AsyncSampleSpace N (fun _ ↦ d) → ℝ :=
    fun ω ↦ if selectedAgent k ω = i then (1 : ℝ) else 0
  let detFn : (Finset.range k → Step) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ⟪blockGradProj i (gradf (asyncStatePrefix f μ' α' x₀ k q.1).1),
      ((f ((asyncStatePrefix f μ' α' x₀ k q.1).1 +
          μ • blockEmbed (n := fun _ ↦ d) i q.2) -
        f ((asyncStatePrefix f μ' α' x₀ k q.1).2 i)) / μ) •
        blockEmbed (n := fun _ ↦ d) i q.2⟫
  have hdet_meas : Measurable detFn := by
    have hst := (measurable_asyncStatePrefix h.measurable μ' α' x₀ k).comp
      (measurable_fst : Measurable (fun q : (Finset.range k → Step) ×
        EuclideanSpace ℝ (Fin d) ↦ q.1))
    have hemb := (blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
      (measurable_snd : Measurable (fun q : (Finset.range k → Step) ×
        EuclideanSpace ℝ (Fin d) ↦ q.2))
    have hleft : Measurable (fun q : (Finset.range k → Step) ×
        EuclideanSpace ℝ (Fin d) ↦
        blockGradProj i (gradf (asyncStatePrefix f μ' α' x₀ k q.1).1)) :=
      (blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
        ((blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
          (h.hasLipschitzGrad.continuous_grad.measurable.comp (measurable_fst.comp hst)))
    have hright : Measurable (fun q : (Finset.range k → Step) ×
        EuclideanSpace ℝ (Fin d) ↦
        ((f ((asyncStatePrefix f μ' α' x₀ k q.1).1 +
            μ • blockEmbed (n := fun _ ↦ d) i q.2) -
          f ((asyncStatePrefix f μ' α' x₀ k q.1).2 i)) / μ) •
          blockEmbed (n := fun _ ↦ d) i q.2) :=
      (((h.measurable.comp ((measurable_fst.comp hst).add (hemb.const_smul μ))).sub
        (h.measurable.comp ((measurable_pi_apply i).comp
          (measurable_snd.comp hst)))).div_const μ).smul hemb
    exact continuous_inner.measurable.comp (hleft.prodMk hright)
  have hcomp1 : X₁ = detFn ∘ fun ω ↦ ((Finset.range k).restrict ω, samplePerturb k ω i) := by
    ext ω; simp [X₁, detFn, asyncGradEst_def, asyncIterate_eq_prefix, asyncPrevQuery_eq_prefix, μ']
  have hX₁_meas : Measurable X₁ := by
    rw [hcomp1]
    exact hdet_meas.comp ((Finset.measurable_restrict (Finset.range k)).prodMk
      (measurable_samplePerturb k i))
  have hX₂_meas : Measurable X₂ :=
    Measurable.ite (measurableSet_eq_fun (measurable_selectedAgent k) measurable_const)
      measurable_const measurable_const
  have hindep : ProbabilityTheory.IndepFun X₁ X₂ P := by
    have hcomp2 : X₂ = (fun j : Fin N ↦ if j = i then (1 : ℝ) else 0) ∘ selectedAgent k := rfl
    rw [hcomp1, hcomp2]
    exact (indepFun_restrict_range_prod_samplePerturb_selectedAgent p k i).comp
      hdet_meas Measurable.of_discrete
  have hmul_eq : (fun ω ↦ (if selectedAgent k ω = i then (1 : ℝ) else 0) *
      ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
        asyncGradEst f μ' α' x₀ i k ω⟫) = fun ω ↦ X₁ ω * X₂ ω :=
    funext fun ω ↦ by simp [X₁, X₂, mul_comm]
  rw [hmul_eq, hindep.integral_fun_mul_eq_mul_integral
    hX₁_meas.aestronglyMeasurable hX₂_meas.aestronglyMeasurable]
  have hX₂_int : ∫ ω, X₂ ω ∂P = (p i).toReal := by
    change ∫ ω, ((fun j : Fin N ↦ if j = i then (1 : ℝ) else 0) ∘ selectedAgent k) ω ∂P =
      (p i).toReal
    have hdiscr : Measurable (fun j : Fin N ↦ if j = i then (1 : ℝ) else 0) :=
      Measurable.of_discrete
    rw [(selectedAgent_hasLaw p k).integral_comp hdiscr.aestronglyMeasurable]
    simp [PMF.integral_eq_sum]
  rw [hX₂_int, mul_comm]
  congr 1
  have hg_meas : Measurable (fun x : UniformBlockEuclidean N d ↦ blockGradProj i (gradf x)) :=
    (blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
      ((blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
        h.hasLipschitzGrad.continuous_grad.measurable)
  have hg_mem : MemLp
      (fun ω ↦ ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖) 2 P := by
    refine hgrad_mem.norm.mono' (hg_meas.comp
      (measurable_asyncIterate h.measurable μ' α' x₀ k)).norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact norm_blockGradProj_le i _
  have hl3 := lemma_3_inner_grad_eq p h μ' α' x₀ i hμ k hg_meas hg_mem
  simpa only [blockGradProj_idem] using hl3

private lemma theorem_1_descent_with_errSq {N d T : ℕ} (hT : 0 < T)
    (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (hpMin : 0 < pMin p) {μ α errSq : ℝ} (hμ : μ ≠ 0) (hα : 0 < α)
    (herr : ∀ (x : UniformBlockEuclidean N d) (i : Fin N),
      ‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ^ 2 ≤ errSq)
    (x₀ : UniformBlockEuclidean N d)
    (hγ_half : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2 ≤ pMin p / 2) :
    let μ' : Fin N → ℝ := fun _ ↦ μ
    let α' : Fin N → ℝ := fun _ ↦ α
    ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
        ‖gradf (uniformIterate f μ' α' x₀ T z)‖ ^ 2 ∂(asyncUniformMeasure p d T hT) ≤
      2 * (f x₀ - fStar) / (α * pMin p * (T : ℝ)) +
        8 * L₀ ^ 2 * L₁ * α * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p +
        errSq / pMin p := by
  intro μ' α'
  let P := asyncMeasure p (fun _ ↦ d)
  have hstep_descent : ∀ k : ℕ,
      (α * pMin p / 2) * ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P ≤
        ∫ ω, f (asyncIterate f μ' α' x₀ k ω) ∂P -
          ∫ ω, f (asyncIterate f μ' α' x₀ (k + 1) ω) ∂P +
        (L₁ * α ^ 2 / 2) * expectedSqNormGradEst f μ' α' x₀ p k +
        (α / 2) * errSq := by
    intro k
    have hfx_k : Integrable (fun ω ↦ f (asyncIterate f μ' α' x₀ k ω)) P :=
      integrable_obj_asyncIterate p h (fun _ ↦ hμ) α' x₀ k
    have hfx_k1 : Integrable (fun ω ↦ f (asyncIterate f μ' α' x₀ (k + 1) ω)) P :=
      integrable_obj_asyncIterate p h (fun _ ↦ hμ) α' x₀ (k + 1)
    have hgrad_mem : MemLp (fun ω ↦ gradf (asyncIterate f μ' α' x₀ k ω)) 2 P :=
      memLp_two_grad_asyncIterate p h (fun _ ↦ hμ) α' x₀ k
    have hgrad_sq_int : Integrable
        (fun ω ↦ ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2) P :=
      hgrad_mem.norm.integrable_sq
    have hpt : ∀ ω : AsyncSampleSpace N (fun _ ↦ d),
        α * ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
          asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫ ≤
        f (asyncIterate f μ' α' x₀ k ω) - f (asyncIterate f μ' α' x₀ (k + 1) ω) +
          (L₁ * α ^ 2 / 2) * ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2 := by
      intro ω
      set xk := asyncIterate f μ' α' x₀ k ω
      set xk1 := asyncIterate f μ' α' x₀ (k + 1) ω
      set ik := selectedAgent k ω
      set gk := asyncGradEst f μ' α' x₀ ik k ω
      have hdiff_x : xk1 - xk = -(α • gk) := by
        dsimp only [xk1, xk, ik, gk, α']
        rw [asyncIterate_succ]
        abel
      have hsand := (abs_le.1 (abs_sub_sub_inner_le_of_assumption h xk xk1)).2
      have hinner_gk : ⟪gradf xk, gk⟫ = ⟪blockGradProj ik (gradf xk), gk⟫ :=
        inner_eq_inner_blockGradProj_of_mem_range (gradf xk)
          (asyncGradEst_mem_range f μ' α' x₀ ik k ω)
      have hinner_dx : ⟪gradf xk, xk1 - xk⟫ = -α * ⟪blockGradProj ik (gradf xk), gk⟫ := by
        rw [hdiff_x, inner_neg_right, real_inner_smul_right, hinner_gk]
        ring
      have hnorm_dx : ‖xk - xk1‖ ^ 2 = α ^ 2 * ‖gk‖ ^ 2 := by
        rw [norm_sub_rev, hdiff_x, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hinner_dx, hnorm_dx] at hsand
      linarith
    have hinn_int : Integrable (fun ω ↦
        ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
          asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫) P := by
      have hpt_eq : (fun ω ↦
          ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
            asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫) =
          fun ω ↦ ∑ i : Fin N, (if selectedAgent k ω = i then (1 : ℝ) else 0) *
            ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
              asyncGradEst f μ' α' x₀ i k ω⟫ := funext fun ω ↦ by simp
      rw [hpt_eq]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hg_mem : MemLp (fun ω ↦ ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖)
          2 P := by
        have hmeas : Measurable
            (fun ω ↦ ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖) :=
          ((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
            (ContinuousLinearMap.adjoint
              (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap
              |>.continuous.measurable.comp
              (h.hasLipschitzGrad.continuous_grad.measurable.comp
                (measurable_asyncIterate h.measurable μ' α' x₀ k)))).norm
        refine hgrad_mem.norm.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_blockGradProj_le i _
      have hi_meas : Measurable (fun ω ↦
          ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
            asyncGradEst f μ' α' x₀ i k ω⟫) :=
        continuous_inner.measurable.comp
          (((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
            (ContinuousLinearMap.adjoint
              (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap
              |>.continuous.measurable.comp
              (h.hasLipschitzGrad.continuous_grad.measurable.comp
                (measurable_asyncIterate h.measurable μ' α' x₀ k)))).prodMk
            (measurable_asyncGradEst h.measurable μ' α' x₀ i k))
      have hi_int : Integrable (fun ω ↦
          ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
            asyncGradEst f μ' α' x₀ i k ω⟫) P := by
        refine (hg_mem.integrable_mul
          (memLp_two_asyncGradEst p h.lipschitz_bound (fun _ ↦ hμ) α' x₀ i k).norm).mono'
          hi_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      exact integrable_selected_real k i hi_meas hi_int
    have hgnorm_int : Integrable (fun ω ↦
        ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2) P := by
      have hpt_eq : (fun ω ↦ ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2) =
          fun ω ↦ ∑ i : Fin N, (if selectedAgent k ω = i then (1 : ℝ) else 0) *
            ‖asyncGradEst f μ' α' x₀ i k ω‖ ^ 2 := funext fun ω ↦ by simp
      rw [hpt_eq]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hsq_int : Integrable (fun ω ↦ ‖asyncGradEst f μ' α' x₀ i k ω‖ ^ 2) P :=
        (memLp_two_asyncGradEst p h.lipschitz_bound (fun _ ↦ hμ) α' x₀ i k).norm.integrable_sq
      have hsq_meas := (measurable_asyncGradEst h.measurable μ' α' x₀ i k).norm.pow_const 2
      exact integrable_selected_real k i hsq_meas hsq_int
    have hint_mono :
        α * ∫ ω, ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
          asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫ ∂P ≤
        (∫ ω, f (asyncIterate f μ' α' x₀ k ω) ∂P -
          ∫ ω, f (asyncIterate f μ' α' x₀ (k + 1) ω) ∂P) +
          (L₁ * α ^ 2 / 2) * expectedSqNormGradEst f μ' α' x₀ p k := by
      have h1 :
          ∫ ω, α *
              ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
                asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫ ∂P ≤
            ∫ ω, (f (asyncIterate f μ' α' x₀ k ω) - f (asyncIterate f μ' α' x₀ (k + 1) ω)) +
                (L₁ * α ^ 2 / 2) *
                  ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2 ∂P :=
        integral_mono (hinn_int.const_mul α)
          ((hfx_k.sub hfx_k1).add (hgnorm_int.const_mul (L₁ * α ^ 2 / 2))) hpt
      have hleft : α * ∫ ω,
          ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
            asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫ ∂P =
          ∫ ω, α *
            ⟪blockGradProj (selectedAgent k ω) (gradf (asyncIterate f μ' α' x₀ k ω)),
              asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω⟫ ∂P :=
        (integral_const_mul α _).symm
      have hadd := integral_add (hfx_k.sub hfx_k1) (hgnorm_int.const_mul (L₁ * α ^ 2 / 2))
      have hsub := integral_sub hfx_k hfx_k1
      have hcmul :
          ∫ ω, (L₁ * α ^ 2 / 2) *
              ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2 ∂P =
            (L₁ * α ^ 2 / 2) * expectedSqNormGradEst f μ' α' x₀ p k := by
        rw [integral_const_mul,
          integral_norm_sq_selected_gradEst_eq p h μ' α' (fun _ ↦ hμ) x₀ k]
      have hright :
          ∫ ω, (f (asyncIterate f μ' α' x₀ k ω) - f (asyncIterate f μ' α' x₀ (k + 1) ω)) +
              (L₁ * α ^ 2 / 2) *
                ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2 ∂P =
            (∫ ω, f (asyncIterate f μ' α' x₀ k ω) ∂P -
              ∫ ω, f (asyncIterate f μ' α' x₀ (k + 1) ω) ∂P) +
              (L₁ * α ^ 2 / 2) * expectedSqNormGradEst f μ' α' x₀ p k := by
        calc
          ∫ ω, (f (asyncIterate f μ' α' x₀ k ω) - f (asyncIterate f μ' α' x₀ (k + 1) ω)) +
              (L₁ * α ^ 2 / 2) *
                ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2 ∂P
              = ∫ ω, ((fun ω ↦ f (asyncIterate f μ' α' x₀ k ω)) -
                    fun ω ↦ f (asyncIterate f μ' α' x₀ (k + 1) ω)) ω ∂P +
                  ∫ ω, (L₁ * α ^ 2 / 2) *
                    ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2 ∂P := hadd
          _ = ∫ ω, (f (asyncIterate f μ' α' x₀ k ω) -
                  f (asyncIterate f μ' α' x₀ (k + 1) ω)) ∂P +
                ∫ ω, (L₁ * α ^ 2 / 2) *
                  ‖asyncGradEst f μ' α' x₀ (selectedAgent k ω) k ω‖ ^ 2 ∂P := by
              simp only [Pi.sub_apply]
          _ = (∫ ω, f (asyncIterate f μ' α' x₀ k ω) ∂P -
                ∫ ω, f (asyncIterate f μ' α' x₀ (k + 1) ω) ∂P) +
                (L₁ * α ^ 2 / 2) * expectedSqNormGradEst f μ' α' x₀ p k := by
              rw [hsub, hcmul]
      linarith
    have hproj_sq_int : ∀ i : Fin N, Integrable (fun ω ↦
        ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2) P := fun i ↦ by
      have hmeas : Measurable (fun ω ↦
          ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2) :=
        ((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
          (ContinuousLinearMap.adjoint
            (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap |>.continuous.measurable.comp
            (h.hasLipschitzGrad.continuous_grad.measurable.comp
              (measurable_asyncIterate h.measurable μ' α' x₀ k)))).norm.pow_const 2
      refine hgrad_sq_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_blockGradProj_le i (gradf (asyncIterate f μ' α' x₀ k ω))) 2
    have hinner_lb : (pMin p / 2) * ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P -
        (1 / 2) * errSq ≤
        ∑ i : Fin N, (p i).toReal * ∫ ω,
          ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
            blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))⟫ ∂P := by
      have hterm_lb : ∀ i : Fin N,
          (1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P -
            (1 / 2) * errSq ≤
          ∫ ω, ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
            blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))⟫ ∂P := by
        intro i
        have hsmooth := lemma_1_hasLipschitzGrad h i μ
        have hsgrad_mem : MemLp
            (fun ω ↦ localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω)) 2 P := by
          have hx := memLp_two_asyncIterate p h.lipschitz_bound (fun _ ↦ hμ) α' x₀ k
          have hmeas : Measurable
              (fun ω ↦ localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω)) :=
            hsmooth.continuous_grad.measurable.comp
              (measurable_asyncIterate h.measurable μ' α' x₀ k)
          refine ((memLp_const ‖localSmoothGrad gradf i μ 0‖).add
            (hx.norm.const_mul L₁)).mono'
            hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
          calc ‖localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω)‖
              ≤ ‖localSmoothGrad gradf i μ 0‖ +
                  ‖localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω) -
                    localSmoothGrad gradf i μ 0‖ := norm_le_insert' _ _
            _ ≤ ‖localSmoothGrad gradf i μ 0‖ +
                  L₁ * ‖asyncIterate f μ' α' x₀ k ω - 0‖ :=
                add_le_add_right (hsmooth.lipschitz _ _) _
            _ = ‖localSmoothGrad gradf i μ 0‖ +
                  L₁ * ‖asyncIterate f μ' α' x₀ k ω‖ := by rw [sub_zero]
        have hsproj_mem : MemLp (fun ω ↦
            ‖blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))‖) 2 P := by
          have hmeas : Measurable (fun ω ↦
              ‖blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))‖) :=
            ((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
              (ContinuousLinearMap.adjoint
                (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap
                |>.continuous.measurable.comp
                (hsmooth.continuous_grad.measurable.comp
                  (measurable_asyncIterate h.measurable μ' α' x₀ k)))).norm
          refine hsgrad_mem.norm.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact norm_blockGradProj_le i _
        have hgproj_mem : MemLp (fun ω ↦
            ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖) 2 P := by
          have hmeas : Measurable (fun ω ↦
              ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖) :=
            ((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
              (ContinuousLinearMap.adjoint
                (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap
                |>.continuous.measurable.comp
                (h.hasLipschitzGrad.continuous_grad.measurable.comp
                  (measurable_asyncIterate h.measurable μ' α' x₀ k)))).norm
          refine hgrad_mem.norm.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact norm_blockGradProj_le i _
        have hinn_i_int : Integrable (fun ω ↦
            ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
              blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))⟫) P := by
          have hmeas : Measurable (fun ω ↦
              ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
                blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))⟫) :=
            continuous_inner.measurable.comp
              (((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
                (ContinuousLinearMap.adjoint
                  (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap
                  |>.continuous.measurable.comp
                  (h.hasLipschitzGrad.continuous_grad.measurable.comp
                    (measurable_asyncIterate h.measurable μ' α' x₀ k)))).prodMk
                ((blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
                  (ContinuousLinearMap.adjoint
                    (blockEmbed (n := fun _ ↦ d) i).toContinuousLinearMap
                    |>.continuous.measurable.comp
                    (hsmooth.continuous_grad.measurable.comp
                      (measurable_asyncIterate h.measurable μ' α' x₀ k)))))
          refine (hgproj_mem.integrable_mul hsproj_mem).mono'
            hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
        have hpt_i : ∀ ω,
            (1 / 2 : ℝ) * ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 -
              (1 / 2 : ℝ) * errSq ≤
            ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
              blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))⟫ := by
          intro ω
          set a := blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))
          set b := blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))
          have hnsq := norm_sub_sq_real b a
          have herr_ω := herr (asyncIterate f μ' α' x₀ k ω) i
          have hb_nn : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
          rw [real_inner_comm a b] at hnsq
          linarith
        have him := integral_mono ((hproj_sq_int i).const_mul (1 / 2) |>.sub (integrable_const _))
          hinn_i_int hpt_i
        have hlhs_eq :
            ∫ ω, ((1 / 2 : ℝ) * ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 -
              (1 / 2 : ℝ) * errSq) ∂P =
              (1 / 2 : ℝ) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P -
                (1 / 2 : ℝ) * errSq := by
          rw [integral_sub ((hproj_sq_int i).const_mul (1 / 2)) (integrable_const _),
            integral_const_mul]
          simp [P, probReal_univ]
        exact hlhs_eq.symm.trans_le him
      have hsum_pi : ∑ i : Fin N, (p i).toReal = 1 := by
        have hne : ∀ i ∈ (Finset.univ : Finset (Fin N)), p i ≠ ⊤ := fun i _ ↦ p.apply_ne_top i
        have htsum : ∑' i : Fin N, p i = ∑ i : Fin N, p i := tsum_fintype (fun i : Fin N ↦ p i)
        rw [← ENNReal.toReal_sum hne, ← htsum, p.tsum_coe, ENNReal.toReal_one]
      have hsum_norm : ∑ i : Fin N,
          ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P =
          ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hproj_sq_int i]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        exact (norm_sq_eq_sum_blockGradProj (gradf (asyncIterate f μ' α' x₀ k ω))).symm
      have hstep1 : (pMin p / 2) * ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P -
          (1 / 2) * errSq ≤
          ∑ i : Fin N, (p i).toReal *
            ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P -
              (1 / 2) * errSq) := by
        have hlhs : (pMin p / 2) * ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P -
            (1 / 2) * errSq =
            ∑ i : Fin N, pMin p *
              ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P) -
              (1 / 2) * errSq := by
          rw [← hsum_norm, Finset.mul_sum]
          refine sub_eq_sub_iff_add_eq_add.2 ?_
          have heq : ∑ i : Fin N, (pMin p / 2) *
              ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P =
              ∑ i : Fin N, pMin p *
                ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [heq]
        have hmid : ∑ i : Fin N, pMin p *
              ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P) -
              (1 / 2) * errSq ≤
            ∑ i : Fin N, (p i).toReal *
              ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P) -
              (1 / 2) * errSq := by
          refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
          refine mul_le_mul_of_nonneg_right (pMin_le p i) ?_
          exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hrhs : ∑ i : Fin N, (p i).toReal *
              ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P) -
              (1 / 2) * errSq =
            ∑ i : Fin N, (p i).toReal *
              ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P -
                (1 / 2) * errSq) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_pi, one_mul]
        exact hlhs.trans_le (hmid.trans_eq hrhs)
      calc (pMin p / 2) * ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P - (1 / 2) * errSq
          ≤ ∑ i : Fin N, (p i).toReal *
              ((1 / 2) * ∫ ω, ‖blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω))‖ ^ 2 ∂P -
                (1 / 2) * errSq) := hstep1
        _ ≤ ∑ i : Fin N, (p i).toReal * ∫ ω,
              ⟪blockGradProj i (gradf (asyncIterate f μ' α' x₀ k ω)),
                blockGradProj i (localSmoothGrad gradf i μ (asyncIterate f μ' α' x₀ k ω))⟫
                ∂P :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hterm_lb i) ENNReal.toReal_nonneg
    have hmul_lb := mul_le_mul_of_nonneg_left hinner_lb hα.le
    rw [integral_selected_inner_grad_eq p h hμ α x₀ k] at hint_mono
    have hcomb_eq : (α * pMin p / 2) * ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P =
        α * ((pMin p / 2) * ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P -
          (1 / 2) * errSq) + (α / 2) * errSq := by ring
    linarith
  have hsum_step : (α * pMin p / 2) *
      ∑ k ∈ Finset.range T, ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P ≤
      (f x₀ - fStar) +
        (L₁ * α ^ 2 / 2) *
          ∑ k ∈ Finset.range T, expectedSqNormGradEst f μ' α' x₀ p k +
        (T : ℝ) * ((α / 2) * errSq) := by
    have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦ hstep_descent k
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have htele : ∑ k ∈ Finset.range T,
        (∫ ω, f (asyncIterate f μ' α' x₀ k ω) ∂P -
          ∫ ω, f (asyncIterate f μ' α' x₀ (k + 1) ω) ∂P) =
        f x₀ - ∫ ω, f (asyncIterate f μ' α' x₀ T ω) ∂P := by
      rw [Finset.sum_range_sub'
        (fun k ↦ ∫ ω, f (asyncIterate f μ' α' x₀ k ω) ∂P) T]
      simp [P, probReal_univ]
    have hfT_lb : fStar ≤ ∫ ω, f (asyncIterate f μ' α' x₀ T ω) ∂P := by
      have hfT_int := integrable_obj_asyncIterate p h (fun _ ↦ hμ) α' x₀ T
      calc fStar = ∫ _ω, fStar ∂P := by simp [P, probReal_univ]
        _ ≤ ∫ ω, f (asyncIterate f μ' α' x₀ T ω) ∂P :=
            integral_mono (integrable_const fStar) hfT_int fun ω ↦ h.le_apply _
    rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
    linarith
  have hL4_sum := sum_expectedSqNormGradEst_le_two_mul p h hpMin hμ α x₀ hT hγ_half
  have hL1_nn : 0 ≤ L₁ * α ^ 2 / 2 :=
    mul_nonneg (mul_nonneg h.hasLipschitzGrad.nonneg (sq_nonneg α)) (by norm_num)
  have hcomb : (α * pMin p / 2) *
      ∑ k ∈ Finset.range T, ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P ≤
      (f x₀ - fStar) +
        (L₁ * α ^ 2 / 2) * (2 * (T : ℝ) * (4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2))) +
        (T : ℝ) * ((α / 2) * errSq) := by
    have hmul_L4 := mul_le_mul_of_nonneg_left hL4_sum hL1_nn
    linarith
  rw [integral_norm_sq_grad_uniformIterate_eq hT p h (fun _ ↦ hμ) α' x₀]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hden_pos : 0 < α * pMin p * (T : ℝ) / 2 := by positivity
  have hdiv : ((α * pMin p / 2) *
      ∑ k ∈ Finset.range T, ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P) /
      (α * pMin p * (T : ℝ) / 2) ≤
      ((f x₀ - fStar) +
        (L₁ * α ^ 2 / 2) * (2 * (T : ℝ) * (4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2))) +
        (T : ℝ) * ((α / 2) * errSq)) /
      (α * pMin p * (T : ℝ) / 2) :=
    div_le_div_of_nonneg_right hcomb hden_pos.le
  have hlhs_eq : ((α * pMin p / 2) *
      ∑ k ∈ Finset.range T, ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P) /
      (α * pMin p * (T : ℝ) / 2) =
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        ∫ ω, ‖gradf (asyncIterate f μ' α' x₀ k ω)‖ ^ 2 ∂P := by
    field_simp
  have hrhs_eq : ((f x₀ - fStar) +
      (L₁ * α ^ 2 / 2) * (2 * (T : ℝ) * (4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2))) +
      (T : ℝ) * ((α / 2) * errSq)) /
      (α * pMin p * (T : ℝ) / 2) =
      2 * (f x₀ - fStar) / (α * pMin p * (T : ℝ)) +
        8 * L₀ ^ 2 * L₁ * α * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p +
        errSq / pMin p := by
    field_simp
    ring
  rwa [hlhs_eq, hrhs_eq] at hdiv

/-- General non-asymptotic convergence bound for Algorithm 1 for arbitrary positive stepsize `α`
and smoothing radius `μ` satisfying `2 d L₀² α² (T - 1) / μ² ≤ pMin p / 2`:
`𝔼[‖∇ f(x̃)‖²] ≤ 2 (f(x₀) - f*) / (α pMin p T) + 8 L₀² L₁ α ((4 + d)² + d²) / pMin p`
`+ μ² L₁² d / pMin p`. -/
theorem theorem_1_general_bound {N d T : ℕ} (hT : 0 < T)
    (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (hpMin : 0 < pMin p) {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    (x₀ : UniformBlockEuclidean N d)
    (hγ_half : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2 ≤ pMin p / 2) :
    let μ' : Fin N → ℝ := fun _ ↦ μ
    let α' : Fin N → ℝ := fun _ ↦ α
    ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
        ‖gradf (uniformIterate f μ' α' x₀ T z)‖ ^ 2 ∂(asyncUniformMeasure p d T hT) ≤
      2 * (f x₀ - fStar) / (α * pMin p * (T : ℝ)) +
        8 * L₀ ^ 2 * L₁ * α * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p +
        μ ^ 2 * L₁ ^ 2 * (d : ℝ) / pMin p := by
  refine theorem_1_descent_with_errSq hT p h hpMin hμ.ne' hα (fun x i ↦ ?_) x₀ hγ_half
  have hg := lemma_2_gradient_error_sqrt h i hμ.le x
  calc ‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ^ 2
      ≤ (μ * L₁ * Real.sqrt (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg 2
    _ = μ ^ 2 * L₁ ^ 2 * (Real.sqrt (d : ℝ)) ^ 2 := by ring
    _ = μ ^ 2 * L₁ ^ 2 * (d : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]

private lemma dim_poly_bound {d : ℕ} (hd : 1 ≤ d) :
    (4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2 ≤ 26 * (d : ℝ) ^ 3 := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hd_sq_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
  nlinarith

private lemma dim_cubic_bound {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) + 3) ^ 3 ≤ 64 * (d : ℝ) ^ 3 := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hlin : (d : ℝ) + 3 ≤ 4 * (d : ℝ) := by linarith
  calc ((d : ℝ) + 3) ^ 3
      ≤ (4 * (d : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
    _ = 64 * (d : ℝ) ^ 3 := by ring

/-- Explicit `O(d³ T^{-1/3})` convergence bound for Algorithm 1 under the Theorem 1 parameter
schedule `α = √(pMin p) / T^{2/3}` and `μ = 2 L₀ √d / T^{1/6}`:
`𝔼[‖∇ f(x̃)‖²] ≤ C · d³ · T^{-1/3}` for all `1 ≤ d` and `1 ≤ T`, where `C` is explicitly
determined by `f(x₀) - f*`, `L₀`, `L₁`, and `pMin p`. -/
theorem theorem_1_schedule_bound {N d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (hpMin : 0 < pMin p) (hL₀ : 0 < L₀)
    (x₀ : UniformBlockEuclidean N d) {α μ : ℝ}
    (hα_eq : α = Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3))
    (hμ_eq : μ = 2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)) :
    ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
        ‖gradf (uniformIterate f (fun _ ↦ μ) (fun _ ↦ α) x₀ T z)‖ ^ 2
          ∂(asyncUniformMeasure p d T hT) ≤
      (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p)) +
        208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p) +
        4 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
  subst hα_eq hμ_eq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have ht_ge : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
  have ht_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hμ_pos : 0 < 2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have hα_pos : 0 < Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have ht16_sq : ((T : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (T : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    norm_num
  have ht23_sq : ((T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (T : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    nth_rw 2 [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add ht_pos]
    norm_num
  have hγ_half :
      2 * (d : ℝ) * L₀ ^ 2 * (Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 *
          ((T - 1 : ℕ) : ℝ) /
        (2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 ≤
      pMin p / 2 := by
    have hsub_le : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Nat.sub_le T 1)
    have hcalc :
        2 * (d : ℝ) * L₀ ^ 2 * (Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 *
            ((T - 1 : ℕ) : ℝ) /
          (2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 =
        pMin p * ((T - 1 : ℕ) : ℝ) / (2 * (T : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hpMin.le, ht23_sq, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt hd_pos.le, ht16_sq]
      have ht13_ne : (T : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      field_simp
    rw [hcalc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hpMin.le]
  have hgen := theorem_1_general_bound hT p h hpMin hμ_pos hα_pos x₀ hγ_half
  dsimp only at hgen
  have hterm1 :
      2 * (f x₀ - fStar) /
          ((Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) * pMin p * (T : ℝ)) =
        (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p))) * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hrpow : (T : ℝ) ^ ((2 : ℝ) / 3) / (T : ℝ) = (T : ℝ) ^ (-(1 : ℝ) / 3) := by
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_sub ht_pos]
      norm_num
    have hsqrt_ne : Real.sqrt (pMin p) ≠ 0 := (Real.sqrt_pos.2 hpMin).ne'
    rw [← hrpow]
    field_simp
  have hterm1_le :
      2 * (f x₀ - fStar) /
          ((Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) * pMin p * (T : ℝ)) ≤
        (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p))) * (d : ℝ) ^ 3 *
          (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hterm1]
    have hnum_nn : 0 ≤ 2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p)) := by
      have hf0 : 0 ≤ f x₀ - fStar := sub_nonneg.2 (h.le_apply x₀)
      positivity
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have hd3_ge : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_ge
    have hrpow_nn : 0 ≤ (T : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg ht_pos.le _
    calc (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p))) * (T : ℝ) ^ (-(1 : ℝ) / 3)
        = (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p))) * 1 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by ring
      _ ≤ (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p))) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by gcongr
  have hterm2_le :
      8 * L₀ ^ 2 * L₁ * (Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) *
          ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p ≤
        (208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hL₁_nn : 0 ≤ L₁ := h.hasLipschitzGrad.nonneg
    have hdim := dim_poly_bound hd
    have hexp : (T : ℝ) ^ (-(2 : ℝ) / 3) ≤ (T : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge (by norm_num)
    have hinv23 : 1 / (T : ℝ) ^ ((2 : ℝ) / 3) = (T : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [one_div, ← Real.rpow_neg ht_pos.le, neg_div]
    have hsqrt_ne : Real.sqrt (pMin p) ≠ 0 := (Real.sqrt_pos.2 hpMin).ne'
    have hsqrt_sq : Real.sqrt (pMin p) ^ 2 = pMin p := Real.sq_sqrt hpMin.le
    have hrewrite :
        8 * L₀ ^ 2 * L₁ * (Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) *
            ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p =
          (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) *
            (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by
      have ht23_ne : (T : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have hdiv : Real.sqrt (pMin p) / pMin p = 1 / Real.sqrt (pMin p) := by
        rw [div_eq_div_iff hpMin.ne' hsqrt_ne, one_mul, ← sq, hsqrt_sq]
      calc 8 * L₀ ^ 2 * L₁ * (Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) *
            ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p
          = (8 * L₀ ^ 2 * L₁ * (Real.sqrt (pMin p) / pMin p)) *
              ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) * (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ = (8 * L₀ ^ 2 * L₁ * (1 / Real.sqrt (pMin p))) *
              ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) * (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [hdiv]
        _ = (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) *
              ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) * (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
    rw [hrewrite, hinv23]
    calc (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) *
          (T : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (26 * (d : ℝ) ^ 3) *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by
          gcongr
      _ = (208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by ring
  have hterm3_le :
      (2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 * L₁ ^ 2 *
          (d : ℝ) / pMin p ≤
        (4 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hinv13 : 1 / (T : ℝ) ^ ((1 : ℝ) / 3) = (T : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [one_div, ← Real.rpow_neg ht_pos.le, neg_div]
    have hrewrite :
        (2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 * L₁ ^ 2 *
            (d : ℝ) / pMin p =
          (4 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 2 * (1 / (T : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, ht16_sq]
      ring
    rw [hrewrite, hinv13]
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have hd_sq_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
    gcongr
  calc ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
          ‖gradf (uniformIterate f
              (fun _ ↦ 2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6))
              (fun _ ↦ Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) x₀ T z)‖ ^ 2
            ∂(asyncUniformMeasure p d T hT)
      ≤ 2 * (f x₀ - fStar) /
            ((Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) * pMin p * (T : ℝ)) +
          8 * L₀ ^ 2 * L₁ * (Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)) *
            ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p +
          (2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 *
            L₁ ^ 2 * (d : ℝ) / pMin p := hgen
    _ ≤ (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p))) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) +
          (208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) +
          (4 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
        linarith
    _ = (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p)) +
          208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p) +
          4 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by ring

/-- Convergence rate of Algorithm 1 (Section 3 Theorem 1): selecting
`α = √(pMin p) / T^{2/3}` and `μ = 2 L₀ √d / T^{1/6}`, the expected squared gradient norm at
the uniformly randomly selected iterate `x̃` satisfies `𝔼[‖∇ f(x̃)‖²] ≤ O(d³ T^{-1/3})`. -/
theorem theorem_1 {N d : ℕ} (hd : 1 ≤ d)
    (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (hpMin : 0 < pMin p) (hL₀ : 0 < L₀)
    (x₀ : UniformBlockEuclidean N d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T : ℕ} (hT : 1 ≤ T),
        let α : ℝ := Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)
        let μ : ℝ := 2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)
        ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
            ‖gradf (uniformIterate f (fun _ ↦ μ) (fun _ ↦ α) x₀ T z)‖ ^ 2
              ∂(asyncUniformMeasure p d T hT) ≤
          C * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hf0 : 0 ≤ f x₀ - fStar := sub_nonneg.2 (h.le_apply x₀)
  have hL₁ : 0 ≤ L₁ := h.hasLipschitzGrad.nonneg
  refine ⟨2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p)) +
      208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p) +
      4 * L₀ ^ 2 * L₁ ^ 2 / pMin p,
    by positivity, fun {T} hT ↦ theorem_1_schedule_bound hd hT p h hpMin hL₀ x₀ rfl rfl⟩

/-- Dimension-and-horizon-uniform `O(d³ T^{-1/3})` convergence bound for Algorithm 1: for any
initial suboptimality bound `f(x₀) - f* ≤ Δ`, there exists a single constant `C ≥ 0` independent
of both the local block dimension `d ≥ 1` and the time horizon `T ≥ 1` such that
`𝔼[‖∇ f(x̃)‖²] ≤ C · d³ · T^{-1/3}` for all `d ≥ 1` and `T ≥ 1`. -/
theorem theorem_1_uniform_dim {N : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar Δ : ℝ}
    (hpMin : 0 < pMin p) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {d T : ℕ}, 1 ≤ d → ∀ (hT : 1 ≤ T)
        (f : UniformBlockEuclidean N d → ℝ)
        (gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d)
        (x₀ : UniformBlockEuclidean N d),
        IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf →
        f x₀ - fStar ≤ Δ →
        let α : ℝ := Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)
        let μ : ℝ := 2 * L₀ * Real.sqrt (d : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 6)
        ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
            ‖gradf (uniformIterate f (fun _ ↦ μ) (fun _ ↦ α) x₀ T z)‖ ^ 2
              ∂(asyncUniformMeasure p d T hT) ≤
          C * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
  let C : ℝ := 2 * max Δ 0 / (pMin p * Real.sqrt (pMin p)) +
    208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p) +
    4 * L₀ ^ 2 * L₁ ^ 2 / pMin p
  refine ⟨C, by positivity, fun {d T} hd hT f gradf x₀ h hΔ ↦ ?_⟩
  have hsched := theorem_1_schedule_bound hd hT p h hpMin hL₀ x₀ rfl rfl
  have hsub_le : f x₀ - fStar ≤ max Δ 0 := hΔ.trans (le_max_left Δ 0)
  have hC_le : 2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p)) +
      208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p) +
      4 * L₀ ^ 2 * L₁ ^ 2 / pMin p ≤ C := by
    dsimp only [C]
    gcongr
  have hd_nn : 0 ≤ (d : ℝ) ^ 3 := by positivity
  have ht_nn : 0 ≤ (T : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg T) _
  exact hsched.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_le hd_nn) ht_nn)

/-- Dimension-and-horizon-uniform `O(d³ T^{-1/3})` convergence bound under the proof's balanced
parameter schedule `α = √(pMin p) / (√d T^{2/3})` and `μ = 2 L₀ / T^{1/6}` (using the cubic
projected-gradient approximation bound `lemma_2_gradient_error`). -/
theorem theorem_1_proof_schedule {N : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar Δ : ℝ}
    (hpMin : 0 < pMin p) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {d T : ℕ}, 1 ≤ d → ∀ (hT : 1 ≤ T)
        (f : UniformBlockEuclidean N d → ℝ)
        (gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d)
        (x₀ : UniformBlockEuclidean N d),
        IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf →
        f x₀ - fStar ≤ Δ →
        let α : ℝ := Real.sqrt (pMin p) / (Real.sqrt (d : ℝ) * (T : ℝ) ^ ((2 : ℝ) / 3))
        let μ : ℝ := 2 * L₀ / (T : ℝ) ^ ((1 : ℝ) / 6)
        ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
            ‖gradf (uniformIterate f (fun _ ↦ μ) (fun _ ↦ α) x₀ T z)‖ ^ 2
              ∂(asyncUniformMeasure p d T hT) ≤
          C * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
  let C : ℝ := 2 * max Δ 0 / (pMin p * Real.sqrt (pMin p)) +
    208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p) +
    64 * L₀ ^ 2 * L₁ ^ 2 / pMin p
  refine ⟨C, by positivity, fun {d T} hd hT f gradf x₀ h hΔ ↦ ?_⟩
  intro α μ
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have ht_ge : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
  have ht_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have ht16_sq : ((T : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (T : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    norm_num
  have ht23_sq : ((T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (T : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    nth_rw 2 [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add ht_pos]
    norm_num
  have hγ_half : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2 ≤ pMin p / 2 := by
    have hsub_le : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Nat.sub_le T 1)
    have hcalc : 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2 =
        pMin p * ((T - 1 : ℕ) : ℝ) / (2 * (T : ℝ)) := by
      dsimp only [α, μ]
      rw [div_pow, mul_pow, Real.sq_sqrt hpMin.le, Real.sq_sqrt hd_pos.le, ht23_sq,
        div_pow, mul_pow, ht16_sq]
      have ht13_ne : (T : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      field_simp
    rw [hcalc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hpMin.le]
  have herr : ∀ (x : UniformBlockEuclidean N d) (i : Fin N),
      ‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ^ 2 ≤
        μ ^ 2 / 4 * L₁ ^ 2 * ((d : ℝ) + 3) ^ 3 := by
    intro x i
    have hg := lemma_2_gradient_error h i hμ_pos.le x
    have hrpow32 : (((d : ℝ) + 3) ^ ((3 : ℝ) / 2)) ^ 2 = ((d : ℝ) + 3) ^ 3 := by
      rw [← Real.rpow_natCast (((d : ℝ) + 3) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    calc ‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ^ 2
        ≤ (μ / 2 * L₁ * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hg 2
      _ = μ ^ 2 / 4 * L₁ ^ 2 * (((d : ℝ) + 3) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
      _ = μ ^ 2 / 4 * L₁ ^ 2 * ((d : ℝ) + 3) ^ 3 := by rw [hrpow32]
  have hgen := theorem_1_descent_with_errSq hT p h hpMin hμ_pos.ne' hα_pos herr x₀ hγ_half
  dsimp only at hgen
  have hterm1_le : 2 * (f x₀ - fStar) / (α * pMin p * (T : ℝ)) ≤
      (2 * max Δ 0 / (pMin p * Real.sqrt (pMin p))) * (d : ℝ) ^ 3 *
        (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hrpow : (T : ℝ) ^ ((2 : ℝ) / 3) / (T : ℝ) = (T : ℝ) ^ (-(1 : ℝ) / 3) := by
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_sub ht_pos]
      norm_num
    have hsqrt_ne : Real.sqrt (pMin p) ≠ 0 := (Real.sqrt_pos.2 hpMin).ne'
    have hrewrite : 2 * (f x₀ - fStar) / (α * pMin p * (T : ℝ)) =
        (2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p))) * Real.sqrt (d : ℝ) *
          (T : ℝ) ^ (-(1 : ℝ) / 3) := by
      dsimp only [α]
      rw [← hrpow]
      field_simp
    rw [hrewrite]
    have hsub_le : f x₀ - fStar ≤ max Δ 0 := hΔ.trans (le_max_left Δ 0)
    have hnum_nn : 0 ≤ 2 * (f x₀ - fStar) / (pMin p * Real.sqrt (pMin p)) := by
      have hf0 : 0 ≤ f x₀ - fStar := sub_nonneg.2 (h.le_apply x₀)
      positivity
    have hsqrt_d_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) ^ 3 := by
      have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have h1 : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt hd_le_sq
          _ = (d : ℝ) := Real.sqrt_sq hd_pos.le
      calc Real.sqrt (d : ℝ) ≤ (d : ℝ) := h1
        _ ≤ (d : ℝ) ^ 3 := by nlinarith
    have hrpow_nn : 0 ≤ (T : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg ht_pos.le _
    gcongr
  have hterm2_le : 8 * L₀ ^ 2 * L₁ * α * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p ≤
      (208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (d : ℝ) ^ 3 *
        (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hdim := dim_poly_bound hd
    have hexp : (T : ℝ) ^ (-(2 : ℝ) / 3) ≤ (T : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge (by norm_num)
    have hinv23 : 1 / (T : ℝ) ^ ((2 : ℝ) / 3) = (T : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [one_div, ← Real.rpow_neg ht_pos.le, neg_div]
    have hsqrt_ne : Real.sqrt (pMin p) ≠ 0 := (Real.sqrt_pos.2 hpMin).ne'
    have hsqrt_sq : Real.sqrt (pMin p) ^ 2 = pMin p := Real.sq_sqrt hpMin.le
    have hrewrite : 8 * L₀ ^ 2 * L₁ * α * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p =
        (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) *
          (((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / Real.sqrt (d : ℝ)) *
          (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by
      dsimp only [α]
      have hdiv : Real.sqrt (pMin p) / pMin p = 1 / Real.sqrt (pMin p) := by
        rw [div_eq_div_iff hpMin.ne' hsqrt_ne, one_mul, ← sq, hsqrt_sq]
      calc 8 * L₀ ^ 2 * L₁ *
              (Real.sqrt (pMin p) / (Real.sqrt (d : ℝ) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
              ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p
          = (8 * L₀ ^ 2 * L₁ * (Real.sqrt (pMin p) / pMin p)) *
              (((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / Real.sqrt (d : ℝ)) *
              (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ = (8 * L₀ ^ 2 * L₁ * (1 / Real.sqrt (pMin p))) *
              (((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / Real.sqrt (d : ℝ)) *
              (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by rw [hdiv]
        _ = (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) *
              (((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / Real.sqrt (d : ℝ)) *
              (1 / (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
    rw [hrewrite, hinv23]
    have hdiv_d_le :
        ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / Real.sqrt (d : ℝ) ≤ 26 * (d : ℝ) ^ 3 := by
      have hsqrt_d_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        simpa using Real.sqrt_le_sqrt hd_ge
      calc ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / Real.sqrt (d : ℝ)
          ≤ ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_d_ge
        _ = (4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2 := div_one _
        _ ≤ 26 * (d : ℝ) ^ 3 := hdim
    calc (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) *
          (((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / Real.sqrt (d : ℝ)) *
          (T : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ (8 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (26 * (d : ℝ) ^ 3) *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by
          gcongr
      _ = (208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by ring
  have hterm3_le : (μ ^ 2 / 4 * L₁ ^ 2 * ((d : ℝ) + 3) ^ 3) / pMin p ≤
      (64 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hinv13 : 1 / (T : ℝ) ^ ((1 : ℝ) / 3) = (T : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [one_div, ← Real.rpow_neg ht_pos.le, neg_div]
    have hrewrite : (μ ^ 2 / 4 * L₁ ^ 2 * ((d : ℝ) + 3) ^ 3) / pMin p =
        (L₀ ^ 2 * L₁ ^ 2 / pMin p) * ((d : ℝ) + 3) ^ 3 *
          (1 / (T : ℝ) ^ ((1 : ℝ) / 3)) := by
      dsimp only [μ]
      rw [div_pow, mul_pow, ht16_sq]
      ring
    rw [hrewrite, hinv13]
    have hcub := dim_cubic_bound hd
    calc (L₀ ^ 2 * L₁ ^ 2 / pMin p) * ((d : ℝ) + 3) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3)
        ≤ (L₀ ^ 2 * L₁ ^ 2 / pMin p) * (64 * (d : ℝ) ^ 3) *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by
          gcongr
      _ = (64 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) := by ring
  calc ∫ z : Fin T × AsyncSampleSpace N (fun _ ↦ d),
          ‖gradf (uniformIterate f (fun _ ↦ μ) (fun _ ↦ α) x₀ T z)‖ ^ 2
            ∂(asyncUniformMeasure p d T hT)
      ≤ 2 * (f x₀ - fStar) / (α * pMin p * (T : ℝ)) +
          8 * L₀ ^ 2 * L₁ * α * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) / pMin p +
          (μ ^ 2 / 4 * L₁ ^ 2 * ((d : ℝ) + 3) ^ 3) / pMin p := hgen
    _ ≤ (2 * max Δ 0 / (pMin p * Real.sqrt (pMin p))) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) +
          (208 * L₀ ^ 2 * L₁ / Real.sqrt (pMin p)) * (d : ℝ) ^ 3 *
            (T : ℝ) ^ (-(1 : ℝ) / 3) +
          (64 * L₀ ^ 2 * L₁ ^ 2 / pMin p) * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
        linarith
    _ = C * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
        dsimp only [C]
        ring

/-- Concrete non-vacuity witness on `UniformBlockEuclidean 2 2` with horizon `T = 8`: instantiates
`lemma_5_recursive_G_nonneg`, `theorem_1_schedule_bound`, and `theorem_1` on a non-constant
`1`-Lipschitz, `1`-smooth objective with uniform activation distribution `p i = 1 / 2`. -/
theorem exists_uniformBlock_convergence_witness :
    ∃ (p : PMF (Fin 2)) (f : UniformBlockEuclidean 2 2 → ℝ)
      (gradf : UniformBlockEuclidean 2 2 → UniformBlockEuclidean 2 2) (C : ℝ),
      IsSmoothLipschitzBoundedBelow 1 1 (-1) f gradf ∧
      pMin p = 1 / 2 ∧
      0 ≤ C ∧
      ∀ {T : ℕ} (hT : 1 ≤ T),
        let α : ℝ := Real.sqrt (pMin p) / (T : ℝ) ^ ((2 : ℝ) / 3)
        let μ : ℝ := 2 * 1 * Real.sqrt 2 / (T : ℝ) ^ ((1 : ℝ) / 6)
        ∫ z : Fin T × AsyncSampleSpace 2 (fun _ ↦ 2),
            ‖gradf (uniformIterate f (fun _ ↦ μ) (fun _ ↦ α) 0 T z)‖ ^ 2
              ∂(asyncUniformMeasure p 2 T hT) ≤
          C * (2 : ℝ) ^ 3 * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
  let v : UniformBlockEuclidean 2 2 :=
    blockEmbed (n := fun _ ↦ 2) 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hv : ‖v‖ = 1 := by
    rw [(blockEmbed (n := fun _ ↦ 2) 0).norm_map]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ)).trans norm_one
  let p : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])
  let f : UniformBlockEuclidean 2 2 → ℝ := fun x ↦ Real.cos ⟪v, x⟫
  let gradf : UniformBlockEuclidean 2 2 → UniformBlockEuclidean 2 2 :=
    fun x ↦ (-Real.sin ⟪v, x⟫) • v
  have hreg := isSmoothLipschitzBoundedBelow_cos_inner hv
  have hpmin : pMin p = 1 / 2 := by
    rw [pMin_def, dite_eq_left (Finset.univ_nonempty)]
    refine le_antisymm
      ((Finset.inf'_le (fun j : Fin 2 ↦ (p j).toReal) (Finset.mem_univ 0)).trans_eq (by simp [p]))
      ((Finset.le_inf'_iff _ _).2 fun j _ ↦ by simp [p])
  have hpmin_pos : 0 < pMin p := by rw [hpmin]; norm_num
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    theorem_1 (by decide : 1 ≤ 2) p hreg hpmin_pos zero_lt_one (0 : UniformBlockEuclidean 2 2)
  refine ⟨p, f, gradf, C, hreg, hpmin, hC_nn, fun {T} hT ↦ ?_⟩
  have hbound := hC_bound hT
  simpa only [Nat.cast_ofNat, mul_one] using hbound

end ConvergenceAnalysis

end Papers.arxiv_2109_13866

end

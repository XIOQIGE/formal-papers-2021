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

public import Papers.arxiv_2109_13866.ProblemSetup

import PaperLib.Optimization.FirstOrder.ConvolutionalRecurrence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Errata Analysis and Repaired Finite-Horizon Convolutional Bounds

Formal analysis of the finite-horizon summation discrepancy in Appendix Lemma 6
(`root.tex`, lines 810–821) and Section 3 Lemma 5 (`root.tex`, lines 590–614) of Yi Shen,
Yan Zhang, Scott Nivison, Zachary I. Bell, and Michael M. Zavlanos, "Asynchronous Zeroth-Order
Distributed Optimization with Residual Feedback" (`arXiv:2109.13866v1`).

In Appendix Lemma 6, summing the pointwise geometric contraction bound
`V k ≤ γ * (γ + β) ^ (k - 1) * V 0 + (1 - β - γ * (γ + β) ^ (k - 1)) / (1 - (γ + β)) * M`
over `1 ≤ k ≤ T - 1` produces the finite geometric series
`∑ j ∈ Finset.range (T - 1), (γ + β) ^ j = (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β))`.
The paper replaces the finite-horizon numerator `1 - (γ + β) ^ (T - 1)` with its infinite-horizon
limit `1` in the subtracted `M`-term, yielding `- γ / (1 - (γ + β)) ^ 2 * M` in place of
`- γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M`. Because the subtracted term is made
strictly larger when `M > 0`, both the cumulative bound in Appendix Lemma 6 and its instantiation
on Algorithm 1 in Section 3 Lemma 5 fail for finite horizons `T ≥ 2`.

## Main declarations

* `Papers.arxiv_2109_13866.lemma_6_recursive_apply_le`: pointwise geometric contraction bound
  for `1 ≤ k < T`.
* `Papers.arxiv_2109_13866.lemma_6_recursive_repaired`: exact finite-horizon cumulative bound
  retaining the damping factor `1 - (γ + β) ^ (T - 1)`.
* `Papers.arxiv_2109_13866.lemma_6_recursive_nonneg`: simplified cumulative upper bound when
  `0 ≤ V 0` and `0 ≤ M`.
* `Papers.arxiv_2109_13866.lemma_6_counterexample`: counterexample refuting the unrepaired
  cumulative inequality on nonnegative sequences.
* `Papers.arxiv_2109_13866.lemma_5_counterexample`,
  `Papers.arxiv_2109_13866.not_forall_lemma_5_unrepaired`: explicit counterexample on
  Algorithm 1 with `N = 10` agents, local dimension `d = 1`, uniform agent selection `p_i = 1 / 10`,
  horizon `T = 2`, and a non-constant smooth Lipschitz bounded-below objective where the
  cumulative expected squared gradient-estimator norm lies in `[0, 1]` while the unrepaired
  bound is strictly negative.

## Source correspondence

* Appendix Lemma 6 (`root.tex`, lines 810–821): `lemma_6_recursive_apply_le`,
  `lemma_6_recursive_repaired`, `lemma_6_recursive_nonneg`, `lemma_6_counterexample`.
* Section 3 Lemma 5 (`root.tex`, lines 590–614):
  `lemma_5_counterexample`, `not_forall_lemma_5_unrepaired`.

## Formalization Notes

* Appendix Lemma 6 and Section 3 Lemma 5 omit the finite-horizon damping factor
  `1 - (γ + β) ^ (T - 1)` from the subtracted `M`-correction term; repaired in
  `lemma_6_recursive_repaired` and `lemma_6_recursive_nonneg`, and refuted by
  `lemma_6_counterexample`, `lemma_5_counterexample`, and `not_forall_lemma_5_unrepaired`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_13866

/-! ### Appendix Convolutional Recurrence: Repaired Bounds and Counterexample -/

section AppendixRecurrence

/-- Pointwise geometric contraction bound for a geometrically weighted convolutional linear
recurrence: if `0 ≤ γ`, `0 ≤ β`, `γ + β < 1`, and
`V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M` for all `1 ≤ k < T`, then for every
`1 ≤ k < T`,
`V k ≤ γ * (γ + β) ^ (k - 1) * V 0 +`
`(1 - β - γ * (γ + β) ^ (k - 1)) / (1 - (γ + β)) * M`. -/
theorem lemma_6_recursive_apply_le {V : ℕ → ℝ} {γ β M : ℝ} {T : ℕ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγβ : γ + β < 1)
    (hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k < T) :
    V k ≤ γ * (γ + β) ^ (k - 1) * V 0 +
      (1 - β - γ * (γ + β) ^ (k - 1)) / (1 - (γ + β)) * M :=
  Optimization.convolutionalRecurrence_apply_le hγ hβ hγβ hrec hk1 hkT

/-- Repaired cumulative finite-horizon sum bound retaining the finite-horizon damping factor
`1 - (γ + β) ^ (T - 1)` in the subtracted `M`-correction term: for `1 ≤ T`,
`∑ k ∈ Finset.range T, V k ≤ (1 - β - γ * (γ + β) ^ (T - 1)) / (1 - (γ + β)) * V 0 +`
`((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -`
`γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M`. -/
theorem lemma_6_recursive_repaired {V : ℕ → ℝ} {γ β M : ℝ} {T : ℕ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγβ : γ + β < 1)
    (hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M)
    (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, V k ≤
      (1 - β - γ * (γ + β) ^ (T - 1)) / (1 - (γ + β)) * V 0 +
        ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
        γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M :=
  Optimization.sum_convolutionalRecurrence_le hγ hβ hγβ hrec hT

/-- Simplified cumulative finite-horizon sum bound under `0 ≤ V 0` and `0 ≤ M`: dropping the
nonnegative `γ * (γ + β) ^ (T - 1)` damping terms gives
`∑ k ∈ Finset.range T, V k ≤ ((1 - β) / (1 - (γ + β))) * V 0 +`
`((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M`. -/
theorem lemma_6_recursive_nonneg {V : ℕ → ℝ} {γ β M : ℝ} {T : ℕ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγβ : γ + β < 1)
    (hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M)
    (hT : 1 ≤ T) (hV0 : 0 ≤ V 0) (hM : 0 ≤ M) :
    ∑ k ∈ Finset.range T, V k ≤
      ((1 - β) / (1 - (γ + β))) * V 0 +
        ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M :=
  Optimization.sum_convolutionalRecurrence_le_of_nonneg hγ hβ hγβ hrec hT hV0 hM

/-- Disproof of the unrepaired finite-horizon cumulative inequality where `1 - (γ + β) ^ (T - 1)`
is omitted from the subtracted `M`-term, even when `0 ≤ γ`, `0 ≤ β`, `0 < γ + β < 1`, `1 ≤ T`,
and `∀ k, 0 ≤ V k`. -/
theorem lemma_6_counterexample :
    ¬ (∀ (V : ℕ → ℝ) (γ β M : ℝ) (T : ℕ),
      0 ≤ γ → 0 ≤ β → 0 < γ + β → γ + β < 1 → 1 ≤ T →
      (∀ k, 0 ≤ V k) →
      (∀ k, 1 ≤ k → k < T →
        V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M) →
      ∑ k ∈ Finset.range T, V k ≤
        (1 - β) / (1 - (γ + β)) * V 0 +
          ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
          γ / (1 - (γ + β)) ^ 2 * M) :=
  Optimization.not_forall_sum_convolutionalRecurrence_unrepaired

end AppendixRecurrence

/-! ### Algorithm 1 Second-Moment Cumulative Bound Counterexample -/

section AlgorithmCounterexample

private noncomputable def counterexampleDir : UniformBlockEuclidean 10 1 :=
  blockEmbed (n := fun _ ↦ 1) 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private noncomputable def counterexampleObj (x : UniformBlockEuclidean 10 1) : ℝ :=
  (1 / 1000 : ℝ) * Real.cos ⟪counterexampleDir, x⟫

private noncomputable def counterexampleGrad (x : UniformBlockEuclidean 10 1) :
    UniformBlockEuclidean 10 1 :=
  (-(1 / 1000 : ℝ) * Real.sin ⟪counterexampleDir, x⟫) • counterexampleDir

private lemma norm_counterexampleDir : ‖counterexampleDir‖ = 1 := by
  dsimp only [counterexampleDir]
  rw [(blockEmbed (n := fun _ ↦ 1) 0).norm_map]
  simp [EuclideanSpace.single]

private lemma isSmoothLipschitzBoundedBelow_counterexampleObj :
    IsSmoothLipschitzBoundedBelow 1 1 (-1) counterexampleObj counterexampleGrad := by
  have hcos := isSmoothLipschitzBoundedBelow_cos_inner norm_counterexampleDir
  refine (isSmoothLipschitzBoundedBelow_iff (E := UniformBlockEuclidean 10 1)).2
    ⟨zero_le_one, fun x y ↦ ?_,
      (TauCeti.hasLipschitzGrad_iff (E := UniformBlockEuclidean 10 1)).2
        ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩,
      fun x ↦ ?_⟩
  · have hlip := hcos.lipschitz_bound x y
    rw [one_mul] at hlip
    calc |counterexampleObj x - counterexampleObj y|
        = (1 / 1000 : ℝ) *
            |Real.cos ⟪counterexampleDir, x⟫ - Real.cos ⟪counterexampleDir, y⟫| := by
          dsimp only [counterexampleObj]
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 1000 : ℝ) * ‖x - y‖ := by gcongr
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  · have hcomp : HasFDerivAt
        (fun z : UniformBlockEuclidean 10 1 ↦ Real.cos ⟪counterexampleDir, z⟫)
        ((-Real.sin ⟪counterexampleDir, x⟫) • innerSL ℝ counterexampleDir) x :=
      (innerSL ℝ counterexampleDir).hasFDerivAt.cos
    have hmul := hcomp.const_mul (1 / 1000 : ℝ)
    have hgrad_eq : innerSL ℝ (counterexampleGrad x) =
        (1 / 1000 : ℝ) • ((-Real.sin ⟪counterexampleDir, x⟫) • innerSL ℝ counterexampleDir) := by
      rw [← map_smul (innerSL ℝ), ← map_smul (innerSL ℝ), smul_smul]
      congr 1
      dsimp only [counterexampleGrad]
      congr 1
      ring
    rw [hgrad_eq]
    exact hmul
  · have hlip := hcos.hasLipschitzGrad.lipschitz x y
    rw [one_mul] at hlip
    have hgrad_eq : counterexampleGrad x - counterexampleGrad y =
        (1 / 1000 : ℝ) •
          ((-Real.sin ⟪counterexampleDir, x⟫) • counterexampleDir -
            (-Real.sin ⟪counterexampleDir, y⟫) • counterexampleDir) := by
      dsimp only [counterexampleGrad]
      module
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 1000 : ℝ) *
          ‖(-Real.sin ⟪counterexampleDir, x⟫) • counterexampleDir -
            (-Real.sin ⟪counterexampleDir, y⟫) • counterexampleDir‖
        ≤ (1 / 1000 : ℝ) * ‖x - y‖ := by gcongr
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  · calc (-1 : ℝ) ≤ (1 / 1000 : ℝ) * (-1) := by norm_num
      _ ≤ (1 / 1000 : ℝ) * Real.cos ⟪counterexampleDir, x⟫ :=
          mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (by norm_num)

private lemma counterexampleObj_ne :
    ∃ x y : UniformBlockEuclidean 10 1, counterexampleObj x ≠ counterexampleObj y := by
  refine ⟨0, Real.pi • counterexampleDir, ?_⟩
  dsimp only [counterexampleObj]
  rw [inner_zero_right, Real.cos_zero, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_counterexampleDir]
  simp [Real.cos_pi]
  norm_num

private lemma abs_counterexampleObj_sub_le (x y : UniformBlockEuclidean 10 1) :
    |counterexampleObj x - counterexampleObj y| ≤ (1 / 500 : ℝ) := by
  have hx : |counterexampleObj x| ≤ (1 / 1000 : ℝ) := by
    dsimp only [counterexampleObj]
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hy : |counterexampleObj y| ≤ (1 / 1000 : ℝ) := by
    dsimp only [counterexampleObj]
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  calc |counterexampleObj x - counterexampleObj y|
      ≤ |counterexampleObj x| + |counterexampleObj y| := abs_sub _ _
    _ ≤ (1 / 1000 : ℝ) + (1 / 1000 : ℝ) := add_le_add hx hy
    _ = (1 / 500 : ℝ) := by norm_num

private lemma norm_sq_asyncGradEst_counterexample_le
    (i : Fin 10) (k : ℕ) (ω : AsyncSampleSpace 10 (fun _ ↦ 1)) :
    ‖asyncGradEst counterexampleObj (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 8 : ℝ)) 0 i k ω‖ ^ 2 ≤
      (1 / 500 : ℝ) ^ 2 * ‖samplePerturb k ω i‖ ^ 2 := by
  rw [asyncGradEst_def]
  have hnorm :
      ‖((counterexampleObj (asyncIterate counterexampleObj (fun _ ↦ (1 : ℝ))
          (fun _ ↦ (1 / 8 : ℝ)) 0 k ω +
          (1 : ℝ) • blockEmbed (n := fun _ ↦ 1) i (samplePerturb k ω i)) -
        counterexampleObj (asyncPrevQuery counterexampleObj (fun _ ↦ (1 : ℝ))
          (fun _ ↦ (1 / 8 : ℝ)) 0 k ω i)) / (1 : ℝ)) •
        blockEmbed (n := fun _ ↦ 1) i (samplePerturb k ω i)‖ ≤
        (1 / 500 : ℝ) * ‖samplePerturb k ω i‖ := by
    rw [norm_smul, Real.norm_eq_abs, div_one, (blockEmbed (n := fun _ ↦ 1) i).norm_map]
    exact mul_le_mul_of_nonneg_right (abs_counterexampleObj_sub_le _ _) (norm_nonneg _)
  calc ‖((counterexampleObj (asyncIterate counterexampleObj (fun _ ↦ (1 : ℝ))
          (fun _ ↦ (1 / 8 : ℝ)) 0 k ω +
          (1 : ℝ) • blockEmbed (n := fun _ ↦ 1) i (samplePerturb k ω i)) -
        counterexampleObj (asyncPrevQuery counterexampleObj (fun _ ↦ (1 : ℝ))
          (fun _ ↦ (1 / 8 : ℝ)) 0 k ω i)) / (1 : ℝ)) •
        blockEmbed (n := fun _ ↦ 1) i (samplePerturb k ω i)‖ ^ 2
      ≤ ((1 / 500 : ℝ) * ‖samplePerturb k ω i‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
    _ = (1 / 500 : ℝ) ^ 2 * ‖samplePerturb k ω i‖ ^ 2 := by ring

private lemma integral_norm_sq_asyncGradEst_counterexample_le
    (p : PMF (Fin 10)) (i : Fin 10) (k : ℕ) :
    ∫ ω, ‖asyncGradEst counterexampleObj (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 8 : ℝ)) 0 i k ω‖ ^ 2
      ∂(asyncMeasure p (fun _ ↦ 1)) ≤ (1 / 500 : ℝ) ^ 2 := by
  have hint_lhs : Integrable
      (fun ω ↦ ‖asyncGradEst counterexampleObj (fun _ ↦ (1 : ℝ))
        (fun _ ↦ (1 / 8 : ℝ)) 0 i k ω‖ ^ 2)
      (asyncMeasure p (fun _ ↦ 1)) :=
    (memLp_two_asyncGradEst p isSmoothLipschitzBoundedBelow_counterexampleObj.lipschitz_bound
      (fun _ ↦ one_ne_zero) _ 0 i k).norm.integrable_sq
  have hint_rhs : Integrable
      (fun ω : AsyncSampleSpace 10 (fun _ ↦ 1) ↦
        (1 / 500 : ℝ) ^ 2 * ‖samplePerturb k ω i‖ ^ 2)
      (asyncMeasure p (fun _ ↦ 1)) :=
    (memLp_two_norm_samplePerturb p k i).integrable_sq.const_mul _
  have hmono :
      ∫ ω, ‖asyncGradEst counterexampleObj (fun _ ↦ (1 : ℝ))
        (fun _ ↦ (1 / 8 : ℝ)) 0 i k ω‖ ^ 2 ∂(asyncMeasure p (fun _ ↦ 1)) ≤
      ∫ ω : AsyncSampleSpace 10 (fun _ ↦ 1),
        (1 / 500 : ℝ) ^ 2 * ‖samplePerturb k ω i‖ ^ 2
        ∂(asyncMeasure p (fun _ ↦ 1)) :=
    integral_mono hint_lhs hint_rhs
      (fun ω ↦ norm_sq_asyncGradEst_counterexample_le i k ω)
  have hgauss :
      ∫ ω : AsyncSampleSpace 10 (fun _ ↦ 1), ‖samplePerturb k ω i‖ ^ 2
        ∂(asyncMeasure p (fun _ ↦ 1)) = 1 := by
    change ∫ ω : AsyncSampleSpace 10 (fun _ ↦ 1),
        ((fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u‖ ^ 2) ∘ fun ω ↦ samplePerturb k ω i) ω
        ∂(asyncMeasure p (fun _ ↦ 1)) = 1
    rw [(samplePerturb_hasLaw (N := 10) (n := fun _ ↦ 1) p k i).integral_comp (by fun_prop),
      ProbabilityTheory.integral_norm_sq_stdGaussian_of_inner (EuclideanSpace ℝ (Fin 1)),
      finrank_euclideanSpace_fin, Nat.cast_one]
  calc ∫ ω, ‖asyncGradEst counterexampleObj (fun _ ↦ (1 : ℝ))
          (fun _ ↦ (1 / 8 : ℝ)) 0 i k ω‖ ^ 2 ∂(asyncMeasure p (fun _ ↦ 1))
      ≤ ∫ ω : AsyncSampleSpace 10 (fun _ ↦ 1),
          (1 / 500 : ℝ) ^ 2 * ‖samplePerturb k ω i‖ ^ 2
          ∂(asyncMeasure p (fun _ ↦ 1)) := hmono
    _ = (1 / 500 : ℝ) ^ 2 *
          ∫ ω : AsyncSampleSpace 10 (fun _ ↦ 1), ‖samplePerturb k ω i‖ ^ 2
            ∂(asyncMeasure p (fun _ ↦ 1)) :=
        integral_const_mul _ _
    _ = (1 / 500 : ℝ) ^ 2 := by rw [hgauss, mul_one]

/-- Explicit counterexample on Algorithm 1 showing that omitting the finite-horizon damping factor
`1 - (γ + β) ^ (T - 1)` from the cumulative second-moment bound violates the inequality even under
all standing smoothness, Lipschitz, lower-boundedness, non-constancy, and uniform sampling
hypotheses: for `N = 10`, `d = 1`, `T = 2`, uniform agent weights `p i = 1 / 10`, `μ = 1`,
`α = 1 / 8`, and a non-constant `1`-Lipschitz `1`-smooth objective bounded below by `-1`, the
cumulative expected squared gradient-estimator norm lies in `[0, 1]` while the unrepaired upper
bound is strictly negative. -/
theorem lemma_5_counterexample :
    ∃ (N d T : ℕ) (p : PMF (Fin N)) (pMin : ℝ)
      (L₀ L₁ fStar : ℝ) (f : UniformBlockEuclidean N d → ℝ)
      (gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d)
      (x₀ : UniformBlockEuclidean N d) (μ α : ℝ),
      1 ≤ N ∧ 1 ≤ d ∧ 2 ≤ T ∧
      (∀ i : Fin N, pMin ≤ (p i).toReal) ∧ (∃ i : Fin N, (p i).toReal = pMin) ∧ 0 < pMin ∧
      0 < L₀ ∧ 0 < L₁ ∧
      IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf ∧
      (∃ x y : UniformBlockEuclidean N d, f x ≠ f y) ∧
      0 < μ ∧ 0 < α ∧
      let γ : ℝ := 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2
      let β : ℝ := 1 - pMin
      let M : ℝ := 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)
      let S : ℕ → ℝ := fun k ↦ ∑ i : Fin N, (p i).toReal *
        ∫ ω, ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i k ω‖ ^ 2
          ∂(asyncMeasure p (fun _ ↦ d))
      0 < γ + β ∧ γ + β < 1 ∧
      (1 - β) / (1 - (γ + β)) * S 0 +
        ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
        γ / (1 - (γ + β)) ^ 2 * M < 0 ∧
      0 ≤ ∑ k ∈ Finset.range T, S k ∧
      ∑ k ∈ Finset.range T, S k ≤ 1 ∧
      (1 - β) / (1 - (γ + β)) * S 0 +
        ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
        γ / (1 - (γ + β)) ^ 2 * M < ∑ k ∈ Finset.range T, S k := by
  let p : PMF (Fin 10) :=
    PMF.ofFintype (fun _ : Fin 10 ↦ (1 / 10 : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])
  have hp_eq : ∀ i : Fin 10, (p i).toReal = (1 / 10 : ℝ) := by
    intro i
    simp [p]
  refine ⟨10, 1, 2, p, (1 / 10 : ℝ), 1, 1, (-1 : ℝ), counterexampleObj, counterexampleGrad,
    0, 1, (1 / 8 : ℝ), by omega, by omega, by omega,
    fun i ↦ by rw [hp_eq i], ⟨0, hp_eq 0⟩, by norm_num,
    by norm_num, by norm_num, isSmoothLipschitzBoundedBelow_counterexampleObj,
    counterexampleObj_ne, by norm_num, by norm_num, ?_⟩
  dsimp only
  set S : ℕ → ℝ := fun k ↦ ∑ i : Fin 10, (p i).toReal *
    ∫ ω, ‖asyncGradEst counterexampleObj (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 8 : ℝ)) 0 i k ω‖ ^ 2
      ∂(asyncMeasure p (fun _ ↦ 1))
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  have hS_le : ∀ k, S k ≤ (1 / 500 : ℝ) ^ 2 := fun k ↦ by
    calc S k
        = ∑ i : Fin 10, (1 / 10 : ℝ) *
            ∫ ω, ‖asyncGradEst counterexampleObj (fun _ ↦ (1 : ℝ))
              (fun _ ↦ (1 / 8 : ℝ)) 0 i k ω‖ ^ 2 ∂(asyncMeasure p (fun _ ↦ 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hp_eq i]
      _ ≤ ∑ _i : Fin 10, (1 / 10 : ℝ) * (1 / 500 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (integral_norm_sq_asyncGradEst_counterexample_le p i k) (by norm_num)
      _ = (1 / 500 : ℝ) ^ 2 := by simp
  have hS0_le1 : S 0 ≤ 1 := (hS_le 0).trans (by norm_num)
  have hrhs_lt :
      (1 - (1 - (1 / 10 : ℝ))) /
          (1 - (2 * ((1 : ℕ) : ℝ) * 1 ^ 2 * (1 / 8 : ℝ) ^ 2 * (((2 - 1 : ℕ) : ℝ)) / 1 ^ 2 +
            (1 - (1 / 10 : ℝ)))) * S 0 +
        (((2 - 1 : ℕ) : ℝ)) * ((1 - (1 - (1 / 10 : ℝ))) /
          (1 - (2 * ((1 : ℕ) : ℝ) * 1 ^ 2 * (1 / 8 : ℝ) ^ 2 * (((2 - 1 : ℕ) : ℝ)) / 1 ^ 2 +
            (1 - (1 / 10 : ℝ))))) *
          (4 * 1 ^ 2 * ((4 + ((1 : ℕ) : ℝ)) ^ 2 + ((1 : ℕ) : ℝ) ^ 2)) -
        (2 * ((1 : ℕ) : ℝ) * 1 ^ 2 * (1 / 8 : ℝ) ^ 2 * (((2 - 1 : ℕ) : ℝ)) / 1 ^ 2) /
          (1 - (2 * ((1 : ℕ) : ℝ) * 1 ^ 2 * (1 / 8 : ℝ) ^ 2 * (((2 - 1 : ℕ) : ℝ)) / 1 ^ 2 +
            (1 - (1 / 10 : ℝ)))) ^ 2 *
          (4 * 1 ^ 2 * ((4 + ((1 : ℕ) : ℝ)) ^ 2 + ((1 : ℕ) : ℝ) ^ 2)) < 0 := by
    norm_num at *
    linarith
  have hlhs_nn : 0 ≤ ∑ k ∈ Finset.range 2, S k :=
    Finset.sum_nonneg fun k _ ↦ hS_nn k
  have hlhs_le : ∑ k ∈ Finset.range 2, S k ≤ 1 := by
    calc ∑ k ∈ Finset.range 2, S k
        ≤ ∑ _k ∈ Finset.range 2, (1 / 500 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hS_le k
      _ ≤ 1 := by norm_num
  refine ⟨by norm_num, by norm_num, hrhs_lt, hlhs_nn, hlhs_le, hrhs_lt.trans_le hlhs_nn⟩

/-- Negated universal statement refuting the unrepaired finite-horizon cumulative second-moment
inequality on Algorithm 1 under all standing smoothness, Lipschitz, lower-boundedness,
non-constancy, and positive sampling probability assumptions. -/
theorem not_forall_lemma_5_unrepaired :
    ¬ (∀ (N d T : ℕ) (p : PMF (Fin N)) (pMin : ℝ)
      (L₀ L₁ fStar : ℝ) (f : UniformBlockEuclidean N d → ℝ)
      (gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d)
      (x₀ : UniformBlockEuclidean N d) (μ α : ℝ),
      1 ≤ N → 1 ≤ d → 1 ≤ T →
      (∀ i : Fin N, pMin ≤ (p i).toReal) → (∃ i : Fin N, (p i).toReal = pMin) → 0 < pMin →
      0 < L₀ → 0 < L₁ →
      IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf →
      (∃ x y : UniformBlockEuclidean N d, f x ≠ f y) →
      0 < μ → 0 < α →
      let γ : ℝ := 2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * ((T - 1 : ℕ) : ℝ) / μ ^ 2
      let β : ℝ := 1 - pMin
      let M : ℝ := 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)
      0 < γ + β → γ + β < 1 →
      let S : ℕ → ℝ := fun k ↦ ∑ i : Fin N, (p i).toReal *
        ∫ ω, ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i k ω‖ ^ 2
          ∂(asyncMeasure p (fun _ ↦ d))
      ∑ k ∈ Finset.range T, S k ≤
        (1 - β) / (1 - (γ + β)) * S 0 +
          ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
          γ / (1 - (γ + β)) ^ 2 * M) := by
  intro h
  obtain ⟨N, d, T, p, pMin, L₀, L₁, fStar, f, gradf, x₀, μ, α,
    hN, hd, hT, hpMin_le, hpMin_eq, hpMin_pos, hL₀, hL₁, hreg, hne, hμ, hα,
    hγβ_pos, hγβ_lt, _, _, _, hrhs_lt_lhs⟩ := lemma_5_counterexample
  exact not_le_of_gt hrhs_lt_lhs
    (h N d T p pMin L₀ L₁ fStar f gradf x₀ μ α
      hN hd (by omega) hpMin_le hpMin_eq hpMin_pos hL₀ hL₁ hreg hne hμ hα hγβ_pos hγβ_lt)

end AlgorithmCounterexample

end Papers.arxiv_2109_13866

end

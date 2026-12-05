module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2107_01562.FiniteDimDistributions
public import Papers.arxiv_2107_01562.NetworkDefs
public import Papers.arxiv_2107_01562.ProcessLimit
public import Papers.arxiv_2107_01562.Tightness

import PaperLib.Probability.Distributions.GaussianConvergence

/-!
# Main Theorem: Random Neural Networks Converge to Gaussian Processes

Assembles finite-dimensional distribution convergence (`Papers.«arxiv-2107.01562».fdd_tendsto`),
explicit covariance convergence (`Papers.«arxiv-2107.01562».cov_preAct_tendsto_nngpKernel`),
path-space tightness (`Papers.«arxiv-2107.01562».isTightMeasureSet_preActContOut_netMeasure`), and
Prokhorov's functional limit
(`Papers.«arxiv-2107.01562».existsUnique_tendsto_gaussianProcess_of_tight_of_fdd`) to prove the
main infinite-width functional Gaussian process limit theorem, together with non-degenerate
depth-`2` witnesses for ReLU with Rademacher weights and `Real.sin` with Gaussian weights.

## Main declarations

- `Papers.«arxiv-2107.01562».nngp_gaussianProcess_limit`:
  general two-distribution (`μ₁`, `μDeep`) functional Gaussian process limit in
  `C(T, EuclideanSpace ℝ (Fin nOut))` with uniqueness, i.i.d. centered Gaussian coordinates,
  covariance kernel `nngpKernel`, finite-width covariance limit, initial condition, and layerwise
  recursion.
- `Papers.«arxiv-2107.01562».theorem_nngp`:
  single-weight-distribution specialization matching the main theorem of the paper.
- `Papers.«arxiv-2107.01562».nngp_relu_rademacher_depth2_witness`,
  `Papers.«arxiv-2107.01562».nngp_sin_gaussian_depth2_witness`:
  non-degenerate depth-`2` (`d = 1`) witnesses on `Metric.closedBall 0 1 ⊆ ℝ²` confirming joint
  satisfiability of all hypotheses and nontrivial limiting covariance.

## Source correspondence

Formalizes Theorem `T:NNGP` (Equations `E:K-rec` and `E:K-initial`, Section `S:main-result`) of
Boris Hanin, *Random Neural Networks in the Infinite Width Limit as Gaussian Processes*
(`NN_GP.tex`).

## Formalization notes

Theorem `T:NNGP` itself holds under the paper's exact stated hypotheses (`E:sigma-prop`,
`E:W-def`, `E:mu-W-def`, `E:b-def`). Its proof invokes `isTightMeasureSet_preActContOut_netMeasure`
(via metric-entropy Kolmogorov–Chentsov Hölder tightness for `γ ∈ (0, 1)`) rather than the
unrepaired equi-Lipschitz (`γ = 1`) claim in Proposition `P:tightness` (`TightnessErrata.lean`); for
`C¹` activations with `IsPolyBoundedAbsCont (deriv σ)`, the `γ = 1` equi-Lipschitz bound also
holds (`exists_lipschitz_and_norm_bound_prob_ge_netMeasure_of_smooth`), as shown for `Real.sin`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2107_01562

section MainNNGP

/-- **Infinite-Width Neural Network Gaussian Process Limit (General First/Hidden Weight Laws)**:
for any depth `L = d + 1 ≥ 1`, dimensions `n₀, nOut : ℕ`, compact `T ⊆ EuclideanSpace ℝ (Fin n₀)`,
activation `σ` satisfying `IsPolyBoundedAbsCont`, centered unit-variance all-moments weight laws
`μ₁` (layer `1`) and `μDeep` (layers `≥ 2`), `0 ≤ C_W`, and `C_b : ℝ≥0`, the sequence of random
network realizations `preActContOut σ hσ.continuous C_W w T` under `netMeasure μ₁ μDeep C_b`
converges weakly in `C(T, EuclideanSpace ℝ (Fin nOut))` along `widthsFilter (d + 1)` to a unique
Borel probability measure `μ_lim` which is a centered Gaussian process with i.i.d. coordinates and
covariance function `nngpKernel σ μ₁ C_W C_b n₀ d`. Furthermore, the finite-width pre-activation
covariances converge to `nngpKernel`, and `nngpKernel` satisfies the exact initial condition and
recursive Gaussian integral formula. -/
theorem nngp_gaussianProcess_limit
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (n₀ nOut d : ℕ) {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T) :
    let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut)) :=
      fun w ↦ ⟨(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)).map
          (preActContOut σ hσ.continuous C_W w T),
        isProbabilityMeasure_map_netMeasure_of_allMoments hμ₁ hμDeep C_b
          (fullWidths n₀ nOut w) _⟩
    (∃! μ_lim : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut)),
      Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim) ∧
      (∀ (m : ℕ) (x : Fin m → T),
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))).map (evalRows x) =
          Measure.pi fun _ : Fin nOut ↦
            multivariateGaussian 0
              (Matrix.of fun a b ↦ nngpKernel σ μ₁ C_W C_b n₀ d (x a).1 (x b).1)) ∧
      IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) ↦ γ x)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) ∧
      iIndepFun (fun i : Fin nOut ↦ coordProj (T := T) i)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) ∧
      (∀ i j : Fin nOut, IdentDistrib (coordProj (T := T) i) (coordProj (T := T) j)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))) ∧
      (∀ (x : T) (i : Fin nOut),
        ∫ γ, γ x i ∂(μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) = 0) ∧
      (∀ (x y : T) (i j : Fin nOut),
        cov[fun γ ↦ γ x i, fun γ ↦ γ y j;
            (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))] =
          if i = j then nngpKernel σ μ₁ C_W C_b n₀ d x.1 y.1 else 0)) ∧
    (∀ (i : Fin nOut) (x y : T),
      Tendsto (fun w : Fin (d + 1) → ℕ ↦
        cov[fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ x.1
              (Fin.cast (fullWidths_last n₀ nOut w).symm i),
            fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ y.1
              (Fin.cast (fullWidths_last n₀ nOut w).symm i);
            netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)])
        (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ d x.1 y.1))) ∧
    (∀ x y : T,
      nngpKernel σ μ₁ C_W C_b n₀ 0 x.1 y.1 =
        (C_b : ℝ) + C_W * ∫ θ : LayerParams n₀ 1,
          σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ x.1 (0 : Fin 1)) *
            σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ y.1 (0 : Fin 1))
          ∂layerMeasure μ₁ C_b n₀ 1) ∧
    (∀ (l : ℕ) (x y : T),
      nngpKernel σ μ₁ C_W C_b n₀ (l + 1) x.1 y.1 =
        (C_b : ℝ) + C_W * ∫ z : EuclideanSpace ℝ (Fin 2), σ (z 0) * σ (z 1)
          ∂multivariateGaussian 0 (kernelMatrix2 (nngpKernel σ μ₁ C_W C_b n₀ l) x.1 y.1)) := by
  intro μ_w
  let K : T → T → ℝ := fun x y ↦ nngpKernel σ μ₁ C_W C_b n₀ d x.1 y.1
  have hK_psd : ∀ (m : ℕ) (x : Fin m → T),
      (Matrix.of fun a b ↦ K (x a) (x b)).PosSemidef := fun m x ↦
    nngpKernelMatrix_posSemidef hσ hμ₁ hCW C_b n₀ d (fun a ↦ (x a).1)
  have hTight : ∃ s ∈ widthsFilter (d + 1),
      IsTightMeasureSet ((fun w ↦ (μ_w w : Measure C(T, EuclideanSpace ℝ (Fin nOut)))) '' s) := by
    refine ⟨{w : Fin (d + 1) → ℕ | ∀ l, 0 < w l}, eventually_pos_widthsFilter (d + 1), ?_⟩
    have himg : (fun w ↦ (μ_w w : Measure C(T, EuclideanSpace ℝ (Fin nOut)))) ''
        {w : Fin (d + 1) → ℕ | ∀ l, 0 < w l} =
        Set.range (fun w : {w : Fin (d + 1) → ℕ // ∀ l, 0 < w l} ↦
          (netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w.1)).map
            (preActContOut σ hσ.continuous C_W w.1 T)) :=
      Set.ext fun ν ↦ ⟨fun ⟨w, hw, h⟩ ↦ ⟨⟨w, hw⟩, h⟩, fun ⟨w, h⟩ ↦ ⟨w.1, w.2, h⟩⟩
    rw [himg]
    exact isTightMeasureSet_preActContOut_netMeasure hσ hμ₁ hμDeep hCW C_b hT
  have hFDD : ∀ (m : ℕ) (x : Fin m → T),
      Tendsto (fun w ↦ ProbabilityMeasure.map (μ_w w) (evalRows x))
        (widthsFilter (d + 1))
        (𝓝 ⟨Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)), inferInstance⟩) := by
    intro m x
    have hfdd := fdd_tendsto hσ hμ₁ hμDeep hCW C_b n₀ nOut d (fun a : Fin m ↦ (x a).1)
    refine hfdd.congr fun w ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    dsimp only [μ_w, ProbabilityMeasure.coe_mk]
    rw [Measure.map_map (measurable_evalRows x) (measurable_preActContOut σ hσ.continuous C_W w T)]
    rfl
  refine ⟨existsUnique_tendsto_gaussianProcess_of_tight_of_fdd hT μ_w hTight K hK_psd hFDD,
    fun i x y ↦ cov_preAct_tendsto_nngpKernel hσ hμ₁ hμDeep hCW C_b n₀ nOut d i x.1 y.1,
    fun x y ↦ nngpKernel_zero_eq σ μ₁ C_W C_b n₀ x.1 y.1,
    fun l x y ↦ nngpKernel_succ_eq σ μ₁ C_W C_b n₀ l x.1 y.1⟩

/-- **Infinite-Width Neural Network Gaussian Process Limit (Identically Distributed Weights)**:
for a fixed common weight distribution `μ` satisfying `IsCenteredUnitVarAllMoments`, activation `σ`
satisfying `IsPolyBoundedAbsCont`, `0 ≤ C_W`, `C_b : ℝ≥0`, depth `L = d + 1 ≥ 1`, and compact
`T ⊆ EuclideanSpace ℝ (Fin n₀)`, the neural network pre-activations converge weakly in
`C(T, EuclideanSpace ℝ (Fin nOut))` along `widthsFilter (d + 1)` to a unique centered Gaussian
process with i.i.d. coordinates and recursive NNGP covariance `nngpKernel σ μ C_W C_b n₀ d`. -/
theorem theorem_nngp
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (n₀ nOut d : ℕ) {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T) :
    let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut)) :=
      fun w ↦ ⟨(netMeasure μ μ C_b (fullWidths n₀ nOut w)).map
          (preActContOut σ hσ.continuous C_W w T),
        isProbabilityMeasure_map_netMeasure_of_allMoments hμ hμ C_b
          (fullWidths n₀ nOut w) _⟩
    (∃! μ_lim : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut)),
      Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim) ∧
      (∀ (m : ℕ) (x : Fin m → T),
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))).map (evalRows x) =
          Measure.pi fun _ : Fin nOut ↦
            multivariateGaussian 0
              (Matrix.of fun a b ↦ nngpKernel σ μ C_W C_b n₀ d (x a).1 (x b).1)) ∧
      IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) ↦ γ x)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) ∧
      iIndepFun (fun i : Fin nOut ↦ coordProj (T := T) i)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) ∧
      (∀ i j : Fin nOut, IdentDistrib (coordProj (T := T) i) (coordProj (T := T) j)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))) ∧
      (∀ (x : T) (i : Fin nOut),
        ∫ γ, γ x i ∂(μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) = 0) ∧
      (∀ (x y : T) (i j : Fin nOut),
        cov[fun γ ↦ γ x i, fun γ ↦ γ y j;
            (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))] =
          if i = j then nngpKernel σ μ C_W C_b n₀ d x.1 y.1 else 0)) ∧
    (∀ (i : Fin nOut) (x y : T),
      Tendsto (fun w : Fin (d + 1) → ℕ ↦
        cov[fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ x.1
              (Fin.cast (fullWidths_last n₀ nOut w).symm i),
            fun θ ↦ preAct σ C_W (fullWidths n₀ nOut w) θ y.1
              (Fin.cast (fullWidths_last n₀ nOut w).symm i);
            netMeasure μ μ C_b (fullWidths n₀ nOut w)])
        (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ C_W C_b n₀ d x.1 y.1))) ∧
    (∀ x y : T,
      nngpKernel σ μ C_W C_b n₀ 0 x.1 y.1 =
        (C_b : ℝ) + C_W * ∫ θ : LayerParams n₀ 1,
          σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ x.1 (0 : Fin 1)) *
            σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ y.1 (0 : Fin 1))
          ∂layerMeasure μ C_b n₀ 1) ∧
    (∀ (l : ℕ) (x y : T),
      nngpKernel σ μ C_W C_b n₀ (l + 1) x.1 y.1 =
        (C_b : ℝ) + C_W * ∫ z : EuclideanSpace ℝ (Fin 2), σ (z 0) * σ (z 1)
          ∂multivariateGaussian 0 (kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ l) x.1 y.1)) :=
  nngp_gaussianProcess_limit hσ hμ hμ hCW C_b n₀ nOut d hT

end MainNNGP

section Witnesses

/-- **Non-Vacuity Witness (Depth-`2` ReLU Network with Rademacher Weights)**: on the closed unit
ball `T = Metric.closedBall 0 1 ⊆ ℝ²` with `n₀ = 2`, `nOut = 2`, `L = 2` (`d = 1`), `C_W = 1`,
`C_b = 1`, ReLU activation `x ↦ max x 0`, and non-Gaussian Rademacher weights, all hypotheses of
`theorem_nngp` hold jointly, the unique limiting Gaussian process `μ_lim` exists on
`C(T, ℝ²)`, and its limiting coordinate variance at `e₀ = (1, 0) ∈ T` is at least `1`. -/
theorem nngp_relu_rademacher_depth2_witness :
    let σ : ℝ → ℝ := fun x ↦ max x 0
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)
    let T : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let μ_w : (Fin 2 → ℕ) → ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin 2)) :=
      fun w ↦ ⟨(netMeasure μ μ 1 (fullWidths 2 2 w)).map
          (preActContOut σ isPolyBoundedAbsCont_relu.continuous 1 w T),
        isProbabilityMeasure_map_netMeasure_of_allMoments
          isCenteredUnitVarAllMoments_rademacher isCenteredUnitVarAllMoments_rademacher
          1 (fullWidths 2 2 w) _⟩
    ∃ μ_lim : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin 2)),
      Tendsto μ_w (widthsFilter 2) (𝓝 μ_lim) ∧
      IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin 2))) ↦ γ x)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin 2))) ∧
      iIndepFun (fun i : Fin 2 ↦ coordProj (T := T) i)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin 2))) ∧
      (∀ (x : T) (i : Fin 2),
        ∫ γ, γ x i ∂(μ_lim : Measure C(T, EuclideanSpace ℝ (Fin 2))) = 0) ∧
      (1 : ℝ) ≤
        cov[fun γ ↦ γ ⟨EuclideanSpace.single 0 1, by simp [T, Metric.mem_closedBall]⟩ 0,
            fun γ ↦ γ ⟨EuclideanSpace.single 0 1, by simp [T, Metric.mem_closedBall]⟩ 0;
            (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin 2)))] := by
  intro σ μ T μ_w
  obtain ⟨⟨μ_lim, ⟨htend, _, hGP, hIndep, _, hMean, hCov⟩, _⟩, _, _, _⟩ :=
    theorem_nngp isPolyBoundedAbsCont_relu isCenteredUnitVarAllMoments_rademacher
      (zero_le_one : (0 : ℝ) ≤ 1) (1 : ℝ≥0) 2 2 1
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  refine ⟨μ_lim, htend, hGP, hIndep, hMean, ?_⟩
  let e₀ : T := ⟨EuclideanSpace.single 0 1, by simp [T, Metric.mem_closedBall]⟩
  rw [hCov e₀ e₀ 0 0, nngpKernel_succ_eq]; simp only [↓reduceIte]
  have hint_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), σ (z 0) * σ (z 1)
      ∂multivariateGaussian 0 (kernelMatrix2 (nngpKernel σ μ 1 1 2 0) e₀.1 e₀.1) := by
    refine integral_nonneg fun z ↦ mul_nonneg ?_ ?_ <;> exact le_max_right _ _
  dsimp only [σ] at hint_nn
  rw [NNReal.coe_one]
  linarith

/-- **Non-Vacuity Witness (Depth-`2` Smooth `Real.sin` Network with Gaussian Weights)**: on
`T = Metric.closedBall 0 1 ⊆ ℝ²` with `n₀ = 2`, `nOut = 2`, `L = 2` (`d = 1`), `C_W = 1`,
`C_b = 1`, smooth activation `Real.sin`, and standard Gaussian weights, both `theorem_nngp` and
the repaired `γ = 1` equi-Lipschitz bound
(`exists_lipschitz_and_norm_bound_prob_ge_netMeasure_of_smooth`) hold jointly with strictly positive
limiting variance `≥ 1`. -/
theorem nngp_sin_gaussian_depth2_witness :
    let T : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let μ_w : (Fin 2 → ℕ) → ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin 2)) :=
      fun w ↦ ⟨(netMeasure (gaussianReal 0 1) (gaussianReal 0 1) 1 (fullWidths 2 2 w)).map
          (preActContOut Real.sin Real.continuous_sin 1 w T),
        isProbabilityMeasure_map_netMeasure_of_allMoments
          isCenteredUnitVarAllMoments_gaussianReal isCenteredUnitVarAllMoments_gaussianReal
          1 (fullWidths 2 2 w) _⟩
    (∃ μ_lim : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin 2)),
      Tendsto μ_w (widthsFilter 2) (𝓝 μ_lim) ∧
      IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin 2))) ↦ γ x)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin 2))) ∧
      (1 : ℝ) ≤
        cov[fun γ ↦ γ ⟨EuclideanSpace.single 0 1, by simp [T, Metric.mem_closedBall]⟩ 0,
            fun γ ↦ γ ⟨EuclideanSpace.single 0 1, by simp [T, Metric.mem_closedBall]⟩ 0;
            (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin 2)))]) ∧
    (∃ C > (0 : ℝ), ∀ (w : Fin 2 → ℕ), (∀ l, 0 < w l) →
      1 - ENNReal.ofReal (1 / 2 : ℝ) ≤
        netMeasure (gaussianReal 0 1) (gaussianReal 0 1) 1 (fullWidths 2 2 w)
          {θ | (∀ s t : T, dist (preAct Real.sin 1 (fullWidths 2 2 w) θ s.1)
                  (preAct Real.sin 1 (fullWidths 2 2 w) θ t.1) ≤ C * dist s t) ∧
                (∀ t : T, ‖preAct Real.sin 1 (fullWidths 2 2 w) θ t.1‖ ≤ C)}) := by
  intro T μ_w
  have hσ_lip : LipschitzWith 1 Real.sin := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Real.dist_eq] using Real.abs_sin_sub_sin_le x y
  have hσ : IsPolyBoundedAbsCont Real.sin := IsPolyBoundedAbsCont.of_lipschitzWith hσ_lip
  have hcos_lip : LipschitzWith 1 Real.cos := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Real.dist_eq] using Real.abs_cos_sub_cos_le x y
  have hσ' : IsPolyBoundedAbsCont (deriv Real.sin) := by
    rw [show deriv Real.sin = Real.cos from funext fun x ↦ (Real.hasDerivAt_sin x).deriv]
    exact IsPolyBoundedAbsCont.of_lipschitzWith hcos_lip
  obtain ⟨⟨μ_lim, ⟨htend, _, hGP, _, _, _, hCov⟩, _⟩, _, _, _⟩ :=
    theorem_nngp hσ isCenteredUnitVarAllMoments_gaussianReal
      (zero_le_one : (0 : ℝ) ≤ 1) (1 : ℝ≥0) 2 2 1
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hlip := exists_lipschitz_and_norm_bound_prob_ge_netMeasure_of_smooth
    Real.differentiable_sin hσ' isCenteredUnitVarAllMoments_gaussianReal
    isCenteredUnitVarAllMoments_gaussianReal (zero_le_one : (0 : ℝ) ≤ 1) (1 : ℝ≥0)
    (n₀ := 2) (nOut := 2) (L := 2) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨⟨μ_lim, htend, hGP, ?_⟩, hlip⟩
  let e₀ : T := ⟨EuclideanSpace.single 0 1, by simp [T, Metric.mem_closedBall]⟩
  rw [hCov e₀ e₀ 0 0, nngpKernel_succ_eq]; simp only [↓reduceIte]
  have hpsd : (kernelMatrix2
      (nngpKernel Real.sin (gaussianReal 0 1) 1 1 2 0) e₀.1 e₀.1).PosSemidef := by
    have hmat : kernelMatrix2 (nngpKernel Real.sin (gaussianReal 0 1) 1 1 2 0) e₀.1 e₀.1 =
        nngpKernelMatrix Real.sin (gaussianReal 0 1) 1 1 2 0 (fun _ : Fin 2 ↦ e₀.1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmat]
    exact nngpKernelMatrix_posSemidef hσ isCenteredUnitVarAllMoments_gaussianReal
      (zero_le_one : (0 : ℝ) ≤ 1) (1 : ℝ≥0) 2 0 (fun _ : Fin 2 ↦ e₀.1)
  have hae_eq : ∀ᵐ z ∂multivariateGaussian 0 (kernelMatrix2
      (nngpKernel Real.sin (gaussianReal 0 1) 1 1 2 0) e₀.1 e₀.1), z 0 = z 1 := by
    let u : Fin 2 → ℝ := ![1, -1]
    have hmul : (kernelMatrix2 (nngpKernel Real.sin (gaussianReal 0 1) 1 1 2 0)
        e₀.1 e₀.1).mulVec u = 0 := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, u]
    have hperp := ae_inner_eq_zero_of_mulVec_eq_zero_multivariateGaussian hpsd hmul
    filter_upwards [hperp] with z hz
    have h1 : ⟪WithLp.toLp 2 u, z⟫ = z 0 - z 1 := by
      simp [PiLp.inner_apply, u, Fin.sum_univ_two]; ring
    linarith
  have hint_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), Real.sin (z 0) * Real.sin (z 1)
      ∂multivariateGaussian 0
        (kernelMatrix2 (nngpKernel Real.sin (gaussianReal 0 1) 1 1 2 0) e₀.1 e₀.1) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_eq] with z hz
    rw [hz]
    exact mul_self_nonneg _
  rw [NNReal.coe_one]
  linarith

end Witnesses

end Papers.arxiv_2107_01562

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci, Sergio
   Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial forward-backward-forward
   algorithm for Stochastic Generalized Nash equilibrium seeking", arXiv:2103.13115,
   https://arxiv.org/abs/2103.13115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2103_13115.BenchmarkGame
public import Papers.arxiv_2103_13115.Convergence
public import Papers.arxiv_2103_13115.OperatorSplitting
public import Papers.arxiv_2103_13115.StochasticAlgorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases

/-!
# Nonzero-Variance i.i.d. Mini-Batch Stochastic Multi-Agent Benchmark

Constructs a concrete, non-degenerate, nonzero-variance i.i.d. mini-batch stochastic multi-agent
game benchmark on Kolmogorov's infinite product measure `MeasureTheory.Measure.infinitePi` that
jointly satisfies Standing Assumptions 1–7 together with the step-size and inertial-schedule
hypotheses of Theorem 1, and instantiates almost-sure variational GNE and GNE convergence end-to-end
for Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl,
*"A relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking"* (`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.13115».benchmarkCommGraph`,
  `Papers.«arxiv-2103.13115».isStandingAssumption5_benchmarkCommGraph`,
  `Papers.«arxiv-2103.13115».norm_weightedLaplacian_benchmarkCommGraph`,
  `Papers.«arxiv-2103.13115».forwardLipschitzConst_twoPlayerBenchmarkGame_le`.
- `Papers.«arxiv-2103.13115».benchmarkBatchSize`,
  `Papers.«arxiv-2103.13115».isStandingAssumption6_benchmarkBatchSize`,
  `Papers.«arxiv-2103.13115».benchmarkStochasticSmoothCost`,
  `Papers.«arxiv-2103.13115».benchmarkSampleGrad`,
  `Papers.«arxiv-2103.13115».gradient_benchmarkStochasticSmoothCost`,
  `Papers.«arxiv-2103.13115».expectedSmoothCost_benchmarkStochasticSmoothCost`,
  `Papers.«arxiv-2103.13115».integral_benchmarkSampleGrad`,
  `Papers.«arxiv-2103.13115».variance_benchmarkSampleGrad_eq_one`.
- `Papers.«arxiv-2103.13115».BenchmarkSampleIdx`, `Papers.«arxiv-2103.13115».BenchmarkSampleSpace`,
  `Papers.«arxiv-2103.13115».benchmarkProbMeasure`, `Papers.«arxiv-2103.13115».benchmarkXi`,
  `Papers.«arxiv-2103.13115».benchmarkEta`,
  `Papers.«arxiv-2103.13115».isStandingAssumption7_benchmark`.
- `Papers.«arxiv-2103.13115».benchmarkStepSizes`,
  `Papers.«arxiv-2103.13115».isPositive_benchmarkStepSizes`,
  `Papers.«arxiv-2103.13115».minEigenvalue_benchmarkStepSizes`,
  `Papers.«arxiv-2103.13115».benchmark_step_condition`,
  `Papers.«arxiv-2103.13115».benchmarkInertialAlpha`,
  `Papers.«arxiv-2103.13115».benchmarkInertialAlpha_mem_Ioc`,
  `Papers.«arxiv-2103.13115».monotone_benchmarkInertialAlpha`,
  `Papers.«arxiv-2103.13115».memLp_risfbfX_benchmark`,
  `Papers.«arxiv-2103.13115».benchmark_risfbf_tendsto_isGNE`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- Section II.B (`\label{ass:graph}`, `\label{lemma_op}`, lines 649–674): `benchmarkCommGraph`,
  `isStandingAssumption5_benchmarkCommGraph`, `norm_weightedLaplacian_benchmarkCommGraph`,
  `forwardLipschitzConst_twoPlayerBenchmarkGame_le`.
- Section II.C (`\eqref{eq:Ef}`, `\eqref{eq:hatF}`, `\label{ass:batch}`, `\label{ass:variance}`,
  lines 702–748): `benchmarkBatchSize`, `isStandingAssumption6_benchmarkBatchSize`,
  `benchmarkStochasticSmoothCost`, `benchmarkSampleGrad`,
  `expectedSmoothCost_benchmarkStochasticSmoothCost`, `integral_benchmarkSampleGrad`,
  `variance_benchmarkSampleGrad_eq_one`, `benchmarkProbMeasure`, `isStandingAssumption7_benchmark`.
- Sections III and IV (`\label{th:RISFBF}`, lines 825–828 and line 933): `benchmarkStepSizes`,
  `minEigenvalue_benchmarkStepSizes`, `benchmark_step_condition`, `benchmarkInertialAlpha`,
  `benchmarkInertialAlpha_mem_Ioc`, `monotone_benchmarkInertialAlpha`.

## Formalization notes

In Theorem 1 (`\label{th:RISFBF}`, line 826 of `arXiv:2103.13115v1`), the step-size bound is
printed as $\lambda_{\min}(\Psi) \in (0, \frac{1-\nu}{2\ell_V})$ instead of the inverted bound
$2\ell_V / (1 - \nu) < \lambda_{\min}(\Psi)$ required by $1 - \rho_k \ell_{V,\Psi} > 0$ in Section
V.B; `benchmark_step_condition` verifies $2\ell_V / (1 - 1/2) \le 28 < 30 = \lambda_{\min}(\Psi)$
at $\nu = 1 / 2$.
-/

public section

namespace Papers.arxiv_2103_13115

open MeasureTheory MonotoneOperator ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Communication graph (`IsStandingAssumption5`) and forward Lipschitz bound -/

section CommunicationGraphBenchmark

/-- Symmetric two-agent unit-weight communication adjacency matrix `!![0, 1; 1, 0]`. -/
def benchmarkCommGraph : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Definitional unfolding of `benchmarkCommGraph`. -/
theorem benchmarkCommGraph_def : benchmarkCommGraph = !![0, 1; 1, 0] := by rfl

/-- Symmetry of `benchmarkCommGraph`. -/
theorem isSymm_benchmarkCommGraph : benchmarkCommGraph.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkCommGraph_def]

/-- Irreducibility of `benchmarkCommGraph` via unit edges $0 \to 1$ and $1 \to 0$. -/
theorem isIrreducible_benchmarkCommGraph : benchmarkCommGraph.IsIrreducible := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [benchmarkCommGraph_def], ?_⟩
  let : Quiver (Fin 2) := Matrix.toQuiver benchmarkCommGraph
  have e01 : (0 : Fin 2) ⟶ 1 := PLift.up (by simp [benchmarkCommGraph_def])
  have e10 : (1 : Fin 2) ⟶ 0 := PLift.up (by simp [benchmarkCommGraph_def])
  intro u v; fin_cases u <;> fin_cases v
  · exact ⟨(Quiver.Path.nil.cons e01).cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e01, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e10, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e10).cons e01, by simp⟩

/-- `IsStandingAssumption5` holds for `benchmarkCommGraph`. -/
theorem isStandingAssumption5_benchmarkCommGraph : IsStandingAssumption5 benchmarkCommGraph :=
  isStandingAssumption5_iff.mpr ⟨isSymm_benchmarkCommGraph, isIrreducible_benchmarkCommGraph⟩

private lemma weightedDegree_benchmarkCommGraph (i : Fin 2) :
    weightedDegree benchmarkCommGraph i = 1 := by
  fin_cases i <;> simp [weightedDegree_def, Fin.sum_univ_two, benchmarkCommGraph_def]

private lemma maxWeightedDegree_benchmarkCommGraph : maxWeightedDegree benchmarkCommGraph = 1 := by
  rw [maxWeightedDegree_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (weightedDegree_benchmarkCommGraph i).le)
    ((weightedDegree_benchmarkCommGraph 0).symm.trans_le
      (Finset.le_sup' (weightedDegree benchmarkCommGraph) (Finset.mem_univ 0)))

/-- Exact operator norm $\|\mathbf{L}\|_{\mathrm{op}} = 2$ for `benchmarkCommGraph`. -/
theorem norm_weightedLaplacian_benchmarkCommGraph :
    ‖weightedLaplacian benchmarkCommGraph‖ = 2 := by
  have hle : ‖weightedLaplacian benchmarkCommGraph‖ ≤ 2 :=
    (norm_weightedLaplacian_le_two_mul_maxWeightedDegree isSymm_benchmarkCommGraph
      isIrreducible_benchmarkCommGraph.nonneg).trans_eq
      (by rw [maxWeightedDegree_benchmarkCommGraph, mul_one])
  refine le_antisymm hle ?_
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]; norm_num
  have hLv : weightedLaplacian benchmarkCommGraph v = (2 : ℝ) • v := by
    ext i; rw [weightedLaplacian_apply_eq_sum_sub, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [v, benchmarkCommGraph_def] <;> norm_num
  have hbound := ContinuousLinearMap.le_opNorm (weightedLaplacian benchmarkCommGraph) v
  rw [hLv, norm_smul, Real.norm_of_nonneg zero_le_two, hv_norm] at hbound
  exact le_of_mul_le_mul_right hbound (Real.sqrt_pos.mpr zero_lt_two)

private lemma opNorm_blockCouplingMap_twoPlayerBenchmarkGame_le :
    ‖twoPlayerBenchmarkGame.blockCouplingMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  have hsq : ‖twoPlayerBenchmarkGame.blockCouplingMap u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [CoupledCompositeGame.blockCouplingMap_apply, twoPlayerBenchmarkGame_couplingBlock]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_benchmarkCouplingBlock_le i (u i)) 2
  exact le_of_sq_le_sq hsq (norm_nonneg u)

/-- Forward operator Lipschitz bound $\ell_V \le 7$ for `twoPlayerBenchmarkGame` at $\ell = 2$. -/
theorem forwardLipschitzConst_twoPlayerBenchmarkGame_le :
    (forwardLipschitzConst twoPlayerBenchmarkGame benchmarkCommGraph 2 : ℝ) ≤ 7 := by
  rw [forwardLipschitzConst_def]; push_cast
  linarith [norm_weightedLaplacian_benchmarkCommGraph,
    opNorm_blockCouplingMap_twoPlayerBenchmarkGame_le]

/-- Nonemptiness of $\mathrm{zer}(V + T)$ on `twoPlayerBenchmarkGame` and `benchmarkCommGraph`. -/
theorem nonempty_zeroSet_benchmark :
    (MonotoneOperator.zeroSet
      (distributedInclusionOp twoPlayerBenchmarkGame benchmarkCommGraph)).Nonempty :=
  nonempty_zeroSet_distributedInclusionOp isStandingAssumption1_twoPlayerBenchmarkGame
    isStandingAssumption3_twoPlayerBenchmarkGame isStandingAssumption4_twoPlayerBenchmarkGame
    isStandingAssumption5_benchmarkCommGraph

end CommunicationGraphBenchmark

/-! ### 2. Quadratic batch-size schedule (`IsStandingAssumption6`) -/

section BatchSizeBenchmark

/-- Quadratic mini-batch schedule $S_k = (k + 1)^2$. -/
def benchmarkBatchSize (k : ℕ) : ℕ := (k + 1) ^ 2

/-- Definitional unfolding of `benchmarkBatchSize`. -/
theorem benchmarkBatchSize_def (k : ℕ) : benchmarkBatchSize k = (k + 1) ^ 2 := by rfl

/-- `IsStandingAssumption6` holds for `benchmarkBatchSize`. -/
theorem isStandingAssumption6_benchmarkBatchSize : IsStandingAssumption6 benchmarkBatchSize := by
  rw [isStandingAssumption6_iff]
  refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · rw [benchmarkBatchSize_def]; exact Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
  · rw [benchmarkBatchSize_def, benchmarkBatchSize_def]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) 2
  · refine ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun k ↦ ?_
    rw [benchmarkBatchSize_def]; push_cast; rfl

end BatchSizeBenchmark

/-! ### 3. Nonzero-variance Rademacher integrands and `Measure.infinitePi` mini-batch space -/

section RademacherBenchmark

/-- Stochastic smooth cost integrand $\hat{f}_i(\mathbf{u}, b) = f_i(\mathbf{u}) +
\varepsilon(b) \langle \mathbf{1}_i, u_i \rangle$ with sign $\varepsilon(b) \in \{\pm 1\}$. -/
noncomputable def benchmarkStochasticSmoothCost (i : Fin 2)
    (u : CollectivePrimalSpace ![1, 1]) (b : Bool) : ℝ :=
  twoPlayerBenchmarkGame.smoothCost i u +
    (if b then (1 : ℝ) else -1) * ⟪benchmarkUnitVec i, u i⟫_ℝ

/-- Definitional unfolding of `benchmarkStochasticSmoothCost`. -/
theorem benchmarkStochasticSmoothCost_def (i : Fin 2) (u : CollectivePrimalSpace ![1, 1])
    (b : Bool) :
    benchmarkStochasticSmoothCost i u b =
      twoPlayerBenchmarkGame.smoothCost i u +
        (if b then (1 : ℝ) else -1) * ⟪benchmarkUnitVec i, u i⟫_ℝ := by rfl

/-- Individual Rademacher sample gradient $\hat{F}_i(\mathbf{u}, b) = F_i(\mathbf{u}) +
\varepsilon(b) \mathbf{1}_i$. -/
noncomputable def benchmarkSampleGrad (i : Fin 2)
    (u : CollectivePrimalSpace ![1, 1]) (b : Bool) : AgentSpace ![1, 1] i :=
  twoPlayerBenchmarkGame.pseudogradient u i + (if b then (1 : ℝ) else -1) • benchmarkUnitVec i

/-- Definitional unfolding of `benchmarkSampleGrad`. -/
theorem benchmarkSampleGrad_def (i : Fin 2) (u : CollectivePrimalSpace ![1, 1]) (b : Bool) :
    benchmarkSampleGrad i u b =
      twoPlayerBenchmarkGame.pseudogradient u i +
        (if b then (1 : ℝ) else -1) • benchmarkUnitVec i := by rfl

/-- Sample-gradient consistency $\nabla_{u_i} \hat{f}_i(\mathbf{u}, b) = \hat{F}_i(\mathbf{u}, b)$
for `benchmarkStochasticSmoothCost` and `benchmarkSampleGrad`. -/
theorem gradient_benchmarkStochasticSmoothCost (i : Fin 2) (u : CollectivePrimalSpace ![1, 1])
    (b : Bool) :
    gradient (fun ui ↦ benchmarkStochasticSmoothCost i
      (twoPlayerBenchmarkGame.updateAction u i ui) b) (u i) = benchmarkSampleGrad i u b := by
  let c : ℝ := if b then 1 else -1
  have hf1 : HasFDerivAt
      (fun ui ↦ twoPlayerBenchmarkGame.smoothCost i (twoPlayerBenchmarkGame.updateAction u i ui))
      (InnerProductSpace.toDual ℝ (AgentSpace ![1, 1] i)
        (twoPlayerBenchmarkGame.pseudogradient u i)) (u i) := by
    rw [CoupledCompositeGame.pseudogradient_apply, ← hasGradientAt_iff_hasFDerivAt]
    exact ((isStandingAssumption2_twoPlayerBenchmarkGame.differentiable i u) (u i)).hasGradientAt
  have hf2 : HasFDerivAt (fun ui : AgentSpace ![1, 1] i ↦ ⟪c • benchmarkUnitVec i, ui⟫_ℝ)
      (InnerProductSpace.toDual ℝ (AgentSpace ![1, 1] i) (c • benchmarkUnitVec i)) (u i) :=
    (innerSL ℝ (c • benchmarkUnitVec i)).hasFDerivAt
  have heq : (fun ui ↦ benchmarkStochasticSmoothCost i
        (twoPlayerBenchmarkGame.updateAction u i ui) b) =
      fun ui ↦ twoPlayerBenchmarkGame.smoothCost i (twoPlayerBenchmarkGame.updateAction u i ui) +
        ⟪c • benchmarkUnitVec i, ui⟫_ℝ := by
    ext ui; cases b <;> simp [benchmarkStochasticSmoothCost_def, c]
  rw [heq, benchmarkSampleGrad_def]
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    ((hf1.add hf2).congr_fderiv (map_add _ _ _).symm)).gradient

/-- Expectation identity $\mathbb{E}[\hat{f}_i(\mathbf{u}, \xi_i)] = f_i(\mathbf{u})$ for
`benchmarkStochasticSmoothCost` under fair Bernoulli coin flips. -/
theorem expectedSmoothCost_benchmarkStochasticSmoothCost (i : Fin 2)
    (u : CollectivePrimalSpace ![1, 1]) :
    expectedSmoothCost benchmarkStochasticSmoothCost
        (fun _ ↦ bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩) i u =
      twoPlayerBenchmarkGame.smoothCost i u := by
  rw [expectedSmoothCost_def, integral_bernoulliMeasure]
  simp [benchmarkStochasticSmoothCost_def]; ring

/-- Unbiasedness $\int \hat{F}_i(\mathbf{u}, b)\,\mathrm{d}\mu(b) = F_i(\mathbf{u})$ of
`benchmarkSampleGrad` under fair Bernoulli coin flips. -/
theorem integral_benchmarkSampleGrad (i : Fin 2) (u : CollectivePrimalSpace ![1, 1]) :
    ∫ b, benchmarkSampleGrad i u b
        ∂(bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩) =
      twoPlayerBenchmarkGame.pseudogradient u i := by
  rw [integral_bernoulliMeasure]; simp [benchmarkSampleGrad_def]; module

/-- Strictly positive unit sample variance
$\int \|\hat{F}_i(\mathbf{u}, b) - F_i(\mathbf{u})\|^2\,\mathrm{d}\mu(b) = 1 > 0$. -/
theorem variance_benchmarkSampleGrad_eq_one (i : Fin 2) (u : CollectivePrimalSpace ![1, 1]) :
    ∫ b, ‖benchmarkSampleGrad i u b - twoPlayerBenchmarkGame.pseudogradient u i‖ ^ 2
        ∂(bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩) = 1 := by
  rw [integral_bernoulliMeasure]; simp [benchmarkSampleGrad_def, norm_benchmarkUnitVec]

/-- Countable coordinate index `(k, stage, i, t)` for round, stage, agent, and mini-batch draw. -/
abbrev BenchmarkSampleIdx : Type := Σ (k : ℕ) (_ : Bool) (_ : Fin 2), Fin (benchmarkBatchSize k)

/-- Infinite-product sample space $\Omega = \mathrm{BenchmarkSampleIdx} \to \mathrm{Bool}$. -/
abbrev BenchmarkSampleSpace : Type := BenchmarkSampleIdx → Bool

/-- Kolmogorov infinite-product probability measure on `BenchmarkSampleSpace`. -/
noncomputable def benchmarkProbMeasure : Measure BenchmarkSampleSpace :=
  Measure.infinitePi (fun _ : BenchmarkSampleIdx ↦
    bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩)

/-- Definitional unfolding of `benchmarkProbMeasure`. -/
theorem benchmarkProbMeasure_def :
    benchmarkProbMeasure = Measure.infinitePi (fun _ : BenchmarkSampleIdx ↦
      bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩) := by rfl

/-- `benchmarkProbMeasure` is a probability measure on `BenchmarkSampleSpace`. -/
instance isProbabilityMeasure_benchmarkProbMeasure : IsProbabilityMeasure benchmarkProbMeasure := by
  rw [benchmarkProbMeasure_def]; infer_instance

/-- First-stage sample stream $\xi_k(\omega)_{i, t} = \omega(k, \mathrm{false}, i, t)$. -/
def benchmarkXi (k : ℕ) (ω : BenchmarkSampleSpace) (i : Fin 2)
    (t : Fin (benchmarkBatchSize k)) : Bool := ω ⟨k, false, i, t⟩

/-- Definitional unfolding of `benchmarkXi`. -/
theorem benchmarkXi_def (k : ℕ) (ω : BenchmarkSampleSpace) (i : Fin 2)
    (t : Fin (benchmarkBatchSize k)) : benchmarkXi k ω i t = ω ⟨k, false, i, t⟩ := by rfl

/-- Second-stage sample stream $\eta_k(\omega)_{i, t} = \omega(k, \mathrm{true}, i, t)$. -/
def benchmarkEta (k : ℕ) (ω : BenchmarkSampleSpace) (i : Fin 2)
    (t : Fin (benchmarkBatchSize k)) : Bool := ω ⟨k, true, i, t⟩

/-- Definitional unfolding of `benchmarkEta`. -/
theorem benchmarkEta_def (k : ℕ) (ω : BenchmarkSampleSpace) (i : Fin 2)
    (t : Fin (benchmarkBatchSize k)) : benchmarkEta k ω i t = ω ⟨k, true, i, t⟩ := by rfl

@[instance_reducible]
private def mCoord (idx : BenchmarkSampleIdx) : MeasurableSpace BenchmarkSampleSpace :=
  MeasurableSpace.comap (fun ω : BenchmarkSampleSpace ↦ ω idx) inferInstance
private lemma mCoord_le (idx : BenchmarkSampleIdx) :
    mCoord idx ≤ (inferInstance : MeasurableSpace BenchmarkSampleSpace) :=
  (measurable_pi_apply idx).comap_le

private lemma iIndepFun_coord_benchmarkProbMeasure :
    iIndepFun (fun (idx : BenchmarkSampleIdx) (ω : BenchmarkSampleSpace) ↦ ω idx)
      benchmarkProbMeasure := by
  rw [benchmarkProbMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)

private lemma benchmarkIdx_mk_injective (k : ℕ) (stage : Bool) (i : Fin 2) :
    Function.Injective
      (fun t : Fin (benchmarkBatchSize k) ↦ (⟨k, stage, i, t⟩ : BenchmarkSampleIdx)) := fun _ _ h ↦
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).2

private lemma comap_benchmarkStage_le (k : ℕ) (stage : Bool)
    (ζ : BenchmarkSampleSpace → ∀ _ : Fin 2, Fin (benchmarkBatchSize k) → Bool)
    (hζ : ∀ ω i t, ζ ω i t = ω ⟨k, stage, i, t⟩) :
    MeasurableSpace.comap ζ inferInstance ≤
      ⨆ idx ∈ {idx : BenchmarkSampleIdx | idx.1 = k ∧ idx.2.1 = stage}, mCoord idx := by
  have heq : MeasurableSpace.comap ζ inferInstance =
      ⨆ i : Fin 2, ⨆ t : Fin (benchmarkBatchSize k), mCoord ⟨k, stage, i, t⟩ := by
    rw [show ζ = fun ω i ↦ ζ ω i from rfl, MeasurableSpace.comap_process_pi]
    refine iSup_congr fun i ↦ ?_
    rw [show (fun ω ↦ ζ ω i) = fun ω t ↦ ω ⟨k, stage, i, t⟩ by ext ω t; exact hζ ω i t,
      MeasurableSpace.comap_process_pi]; rfl
  rw [heq]; exact iSup_le fun i ↦ iSup_le fun t ↦ le_biSup mCoord ⟨rfl, rfl⟩

private lemma risfbfSigmaF_benchmark_le : ∀ k : ℕ,
    risfbfSigmaF (fun _ : BenchmarkSampleSpace ↦ (0 : PrimalDualSpace ![1, 1] 1))
      (fun _ : BenchmarkSampleSpace ↦ (0 : PrimalDualSpace ![1, 1] 1))
      benchmarkXi benchmarkEta k ≤ ⨆ idx ∈ {idx : BenchmarkSampleIdx | idx.1 < k}, mCoord idx
  | 0 => by
      rw [risfbfSigmaF_zero]
      have h0 : @Measurable BenchmarkSampleSpace _ ⊥ inferInstance
          (fun _ ↦ ((0 : PrimalDualSpace ![1, 1] 1), (0 : PrimalDualSpace ![1, 1] 1))) :=
        @measurable_const _ _ inferInstance ⊥ _
      exact h0.comap_le.trans bot_le
  | k + 1 => by
      rw [risfbfSigmaF_succ]; refine sup_le (sup_le ?_ ?_) ?_
      · exact (risfbfSigmaF_benchmark_le k).trans
          (biSup_mono fun _ (h : _ < k) ↦ Nat.lt_succ_of_lt h)
      · exact (comap_benchmarkStage_le k false (benchmarkXi k) (benchmarkXi_def k)).trans
          (biSup_mono fun _ h ↦ h.1.trans_lt (Nat.lt_succ_self k))
      · exact (comap_benchmarkStage_le k true (benchmarkEta k) (benchmarkEta_def k)).trans
          (biSup_mono fun _ h ↦ h.1.trans_lt (Nat.lt_succ_self k))

private lemma risfbfSigmaG_benchmark_le (k : ℕ) :
    risfbfSigmaG (fun _ : BenchmarkSampleSpace ↦ (0 : PrimalDualSpace ![1, 1] 1))
      (fun _ : BenchmarkSampleSpace ↦ (0 : PrimalDualSpace ![1, 1] 1)) benchmarkXi benchmarkEta k ≤
      ⨆ idx ∈ {idx : BenchmarkSampleIdx | idx.1 < k ∨ (idx.1 = k ∧ idx.2.1 = false)},
        mCoord idx := by
  rw [risfbfSigmaG_def]
  exact sup_le
    ((risfbfSigmaF_benchmark_le k).trans (biSup_mono fun _ h ↦ Or.inl h))
    ((comap_benchmarkStage_le k false (benchmarkXi k) (benchmarkXi_def k)).trans
      (biSup_mono fun _ h ↦ Or.inr h))

/-- `IsStandingAssumption7` holds on `BenchmarkSampleSpace` equipped with `benchmarkProbMeasure`
for `twoPlayerBenchmarkGame`, `benchmarkCommGraph`, mini-batch Rademacher estimator
`miniBatchPseudogradient benchmarkSampleGrad benchmarkBatchSize`, deterministic zero initialization,
and variance constant $\sigma = 2$. -/
theorem isStandingAssumption7_benchmark :
    IsStandingAssumption7 twoPlayerBenchmarkGame benchmarkCommGraph
      (miniBatchPseudogradient benchmarkSampleGrad benchmarkBatchSize) benchmarkBatchSize
      (fun _ ↦ 0) (fun _ ↦ 0) benchmarkXi benchmarkEta benchmarkProbMeasure 2 := by
  have hind := iIndepFun_coord_benchmarkProbMeasure.iIndep
  refine isStandingAssumption7_of_iid_miniBatch (ℓ := 2)
    (μ := fun _ ↦ bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩)
    (σ_agent := fun _ ↦ 1)
    benchmarkCommGraph isStandingAssumption4_twoPlayerBenchmarkGame
    isStandingAssumption6_benchmarkBatchSize.one_le zero_lt_two (by simp; norm_num) ?_ ?_
    integral_benchmarkSampleGrad (fun i u ↦ by rw [variance_benchmarkSampleGrad_eq_one]; norm_num)
    measurable_const measurable_const
    (fun k i t ↦ measurable_pi_apply (⟨k, false, i, t⟩ : BenchmarkSampleIdx))
    (fun k i t ↦ measurable_pi_apply (⟨k, true, i, t⟩ : BenchmarkSampleIdx))
    (fun k i t ↦ benchmarkProbMeasure_def ▸
      Measure.infinitePi_map_eval _ (⟨k, false, i, t⟩ : BenchmarkSampleIdx))
    (fun k i t ↦ benchmarkProbMeasure_def ▸
      Measure.infinitePi_map_eval _ (⟨k, true, i, t⟩ : BenchmarkSampleIdx))
    (fun k i ↦ iIndepFun_coord_benchmarkProbMeasure.precomp (benchmarkIdx_mk_injective k false i))
    (fun k i ↦ iIndepFun_coord_benchmarkProbMeasure.precomp (benchmarkIdx_mk_injective k true i))
    (fun k ↦ ?_) (fun k ↦ ?_)
  · intro i
    have hpseudo : Measurable (fun p : CollectivePrimalSpace ![1, 1] × Bool ↦
        twoPlayerBenchmarkGame.pseudogradient p.1 i) :=
      ((PiLp.continuous_apply 2 (AgentSpace ![1, 1]) i).comp
        isStandingAssumption4_twoPlayerBenchmarkGame.continuous).measurable.comp measurable_fst
    have hnoise : Measurable (fun p : CollectivePrimalSpace ![1, 1] × Bool ↦
        (if p.2 then (1 : ℝ) else -1) • benchmarkUnitVec i) :=
      (Measurable.of_discrete (f := fun b : Bool ↦
        (if b then (1 : ℝ) else -1) • benchmarkUnitVec i)).comp measurable_snd
    rw [show Function.uncurry (benchmarkSampleGrad i) = fun p ↦
      twoPlayerBenchmarkGame.pseudogradient p.1 i +
        (if p.2 then (1 : ℝ) else -1) • benchmarkUnitVec i from
      funext fun p ↦ benchmarkSampleGrad_def i p.1 p.2]
    exact hpseudo.add hnoise
  · intro i u
    refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable
      (‖twoPlayerBenchmarkGame.pseudogradient u i‖ + 1) (Filter.Eventually.of_forall fun b ↦ ?_)
    rw [benchmarkSampleGrad_def]; refine (norm_add_le _ _).trans ?_
    cases b <;> simp [norm_benchmarkUnitVec]
  · have hdisj : Disjoint {idx : BenchmarkSampleIdx | idx.1 = k ∧ idx.2.1 = false}
        {idx : BenchmarkSampleIdx | idx.1 < k} :=
      Set.disjoint_left.mpr fun _ ⟨hk, _⟩ (hlt : _ < k) ↦ by omega
    exact indep_of_indep_of_le (indep_iSup_of_disjoint mCoord_le hind hdisj)
      (comap_benchmarkStage_le k false (benchmarkXi k) (benchmarkXi_def k))
      (risfbfSigmaF_benchmark_le k)
  · have hdisj : Disjoint {idx : BenchmarkSampleIdx | idx.1 = k ∧ idx.2.1 = true}
        {idx : BenchmarkSampleIdx | idx.1 < k ∨ (idx.1 = k ∧ idx.2.1 = false)} :=
      Set.disjoint_left.mpr fun idx ⟨hk, htrue⟩ hpast ↦ by
        rcases hpast with hlt | ⟨_, hfalse⟩
        · change idx.1 < k at hlt; omega
        · rw [htrue] at hfalse; exact Bool.false_ne_true hfalse.symm
    exact indep_of_indep_of_le (indep_iSup_of_disjoint mCoord_le hind hdisj)
      (comap_benchmarkStage_le k true (benchmarkEta k) (benchmarkEta_def k))
      (risfbfSigmaG_benchmark_le k)

end RademacherBenchmark

/-! ### 4. Step-size and inertial-schedule verification for Theorem 1 -/

section StepSizeAndScheduleBenchmark

/-- Uniform positive agent step sizes $\gamma_i = \sigma_i = \tau_i = 1 / 30$ for $i = 0, 1$. -/
noncomputable def benchmarkStepSizes : AgentStepSizes 2 :=
  ⟨fun _ ↦ 1 / 30, fun _ ↦ 1 / 30, fun _ ↦ 1 / 30⟩

/-- Definitional unfolding of `benchmarkStepSizes`. -/
theorem benchmarkStepSizes_def :
    benchmarkStepSizes = ⟨fun _ ↦ 1 / 30, fun _ ↦ 1 / 30, fun _ ↦ 1 / 30⟩ := by rfl

@[simp, grind =]
theorem benchmarkStepSizes_γ (i : Fin 2) : benchmarkStepSizes.γ i = 1 / 30 := by rfl
@[simp, grind =]
theorem benchmarkStepSizes_σ (i : Fin 2) : benchmarkStepSizes.σ i = 1 / 30 := by rfl
@[simp, grind =]
theorem benchmarkStepSizes_τ (i : Fin 2) : benchmarkStepSizes.τ i = 1 / 30 := by rfl

/-- Strict positivity $\gamma_i, \sigma_i, \tau_i > 0$ of `benchmarkStepSizes`. -/
theorem isPositive_benchmarkStepSizes : benchmarkStepSizes.IsPositive := by
  rw [AgentStepSizes.isPositive_iff]; intro _; norm_num

/-- Minimum preconditioning eigenvalue $\lambda_{\min}(\Psi) = 30$ of `benchmarkStepSizes`. -/
theorem minEigenvalue_benchmarkStepSizes : benchmarkStepSizes.minEigenvalue = 30 := by
  rw [AgentStepSizes.minEigenvalue_def]
  have hentry : ∀ i : Fin 2,
      min (benchmarkStepSizes.γ i)⁻¹ (min (benchmarkStepSizes.σ i)⁻¹ (benchmarkStepSizes.τ i)⁻¹) =
        30 := fun _ ↦ by norm_num
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hentry 0))
    (Finset.le_inf' _ _ fun i _ ↦ (hentry i).ge)

/-- Step-size spectral margin $2\ell_V / (1 - \nu) < \lambda_{\min}(\Psi)$ verified at $\nu = 1 / 2$
($2\ell_V / (1 - 1 / 2) \le 28 < 30$). -/
theorem benchmark_step_condition :
    2 * (forwardLipschitzConst twoPlayerBenchmarkGame benchmarkCommGraph 2 : ℝ) /
      (1 - (1 / 2 : ℝ)) < benchmarkStepSizes.minEigenvalue := by
  rw [minEigenvalue_benchmarkStepSizes]
  have hL := forwardLipschitzConst_twoPlayerBenchmarkGame_le
  norm_num; linarith

/-- Strictly positive time-varying inertial schedule
$\alpha_k = \frac{1}{2}(1 - \frac{1}{k + 2}) \in (0, 1 / 2]$. -/
noncomputable def benchmarkInertialAlpha (k : ℕ) : ℝ := (1 / 2) * (1 - 1 / ((k : ℝ) + 2))

/-- Definitional unfolding of `benchmarkInertialAlpha`. -/
theorem benchmarkInertialAlpha_def (k : ℕ) :
    benchmarkInertialAlpha k = (1 / 2) * (1 - 1 / ((k : ℝ) + 2)) := by rfl

/-- Every iterate $k \in \mathbb{N}$ satisfies $0 < \alpha_k \le 1 / 2$ for
`benchmarkInertialAlpha`. -/
theorem benchmarkInertialAlpha_mem_Ioc (k : ℕ) :
    0 < benchmarkInertialAlpha k ∧ benchmarkInertialAlpha k ≤ 1 / 2 := by
  rw [benchmarkInertialAlpha_def]
  have hk2_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr (by linarith)
  have hinv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hk2_ge
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `benchmarkInertialAlpha`: $\alpha_a \le \alpha_b$ whenever $a \le b$. -/
theorem monotone_benchmarkInertialAlpha : Monotone benchmarkInertialAlpha := by
  intro a b hab; rw [benchmarkInertialAlpha_def, benchmarkInertialAlpha_def]
  have ha_pos : (0 : ℝ) < (a : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hab_le : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by
    linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  linarith [one_div_le_one_div_of_le ha_pos hab_le]

/-- Square-integrability $X_k \in L^2(\mathbb{P})$ of every RISFBF primal-dual iterate on the
stochastic benchmark for any relaxation sequence $\rho : \mathbb{N} \to \mathbb{R}$. -/
theorem memLp_risfbfX_benchmark (ρ : ℕ → ℝ) (k : ℕ) :
    MemLp (risfbfX twoPlayerBenchmarkGame benchmarkCommGraph benchmarkStepSizes
      (miniBatchPseudogradient benchmarkSampleGrad benchmarkBatchSize)
      benchmarkInertialAlpha ρ (fun _ ↦ 0) (fun _ ↦ 0) benchmarkXi benchmarkEta k)
      2 benchmarkProbMeasure :=
  memLp_risfbfX benchmarkInertialAlpha ρ isStandingAssumption1_twoPlayerBenchmarkGame
    isStandingAssumption4_twoPlayerBenchmarkGame isPositive_benchmarkStepSizes
    isStandingAssumption7_benchmark (memLp_const 0) (memLp_const 0) k

/-- End-to-end instantiation of Theorem 1 on the nonzero-variance i.i.d. mini-batch benchmark:
with $\nu = 1/2$, $\bar{\alpha} = 1/2$, $\alpha_k = \frac{1}{2}(1 - \frac{1}{k+2})$, and
$\gamma_i = \sigma_i = \tau_i = 1/30$, the primal RISFBF iterates converge $\mathbb{P}$-a.s. to a
measurable strategy profile that is everywhere both a variational GNE and a GNE. -/
theorem benchmark_risfbf_tendsto_isGNE :
    let ν : ℝ := 1 / 2
    let αBar : ℝ := 1 / 2
    let ρ := fun k ↦ risfbfRho ν αBar
      (precondLipschitzConst twoPlayerBenchmarkGame benchmarkCommGraph 2 benchmarkStepSizes)
      (benchmarkInertialAlpha k)
    ∃ uInf : BenchmarkSampleSpace → CollectivePrimalSpace ![1, 1],
      Measurable uInf ∧
      (∀ ω, twoPlayerBenchmarkGame.IsVariationalGNE (uInf ω) ∧
        twoPlayerBenchmarkGame.IsGNE (uInf ω)) ∧
      ∀ᵐ ω ∂benchmarkProbMeasure,
        Filter.Tendsto
          (fun k ↦ primalProj ![1, 1] 1
            (risfbfX twoPlayerBenchmarkGame benchmarkCommGraph benchmarkStepSizes
              (miniBatchPseudogradient benchmarkSampleGrad benchmarkBatchSize)
              benchmarkInertialAlpha ρ (fun _ ↦ 0) (fun _ ↦ 0) benchmarkXi benchmarkEta k ω))
          Filter.atTop (nhds (uInf ω)) := by
  exact risfbf_tendsto_isGNE_const_init
    isStandingAssumption1_twoPlayerBenchmarkGame
    isStandingAssumption2_twoPlayerBenchmarkGame
    isStandingAssumption3_twoPlayerBenchmarkGame
    isStandingAssumption4_twoPlayerBenchmarkGame
    isStandingAssumption5_benchmarkCommGraph
    isStandingAssumption6_benchmarkBatchSize
    isPositive_benchmarkStepSizes
    isStandingAssumption7_benchmark
    ⟨by norm_num, by norm_num⟩
    benchmark_step_condition
    (by norm_num)
    benchmarkInertialAlpha_mem_Ioc

end StepSizeAndScheduleBenchmark

end Papers.arxiv_2103_13115

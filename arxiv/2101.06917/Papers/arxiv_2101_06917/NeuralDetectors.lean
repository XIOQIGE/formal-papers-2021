module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2101_06917.GossipAttackModel
public import Papers.arxiv_2101_06917.SpatialDetectors

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# AI-Based Neural Network Attack Detection and Localization (TDNN and SDNN)

This module formalizes Section III-B (`\label{sec:AI_methods}`,
`\eqref{num_12}`–`\eqref{num_3}`, `Fig. 2`), the Section V three-hidden-layer feedforward neural
network architecture (`[M, 200, 100, 50, 1]` and `[M, 200, 100, 50, M]`), and the Section V-A
`(K = 2, d = 1)` vs `(K = 1, d = 2)` TDNN/TD reshaping invariance of Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Training data collection process (`HasTrainingDataProcess`)**:
   a collection of `P` training networks `\mathcal{G}_p = (\mathcal{V}_p, \mathcal{E}_p)` (`0 < P`),
   each with a single chosen attacker (`|(part p).malicious| = 1`), graph-compatible gossip
   links, initial-state mean priors (`HasInitialStatePriors`), `K`-instance
   gossip-based DPS attack trajectories (`IsAttackTrajectory`), and positive ground-truth ND
   labels recorded at trustworthy monitoring
   agents `i` whether next to (`EventND1`) or far from (`EventND0`) the attacker.
2. **Spatial difference neighbor score `\chi_{ij}` (`sdScore`) and feature vectors (`tdFeatureVec`,
   `sdFeatureVec`)**:
   the spatial difference score `\chi_{ij} = \frac{1}{Kd} \sum_{k=1}^K \mathbf{1}^\top
   \mathbf{s}_{ij}^k`, its closed-neighborhood zero-sum
   conservation and quadratic relation to `\check{y}_i`, the `M`-dimensional input vectors
   `[\xi_{i1}, \dots, \xi_{iM}]^\top` and `[\chi_{i1}, \dots, \chi_{iM}]^\top`, translation
   invariance, and sample-dimension `(K, d)` reshaping invariance
   (`K_1 d_1 = K_2 d_2`, including `(K = 2, d = 1)` vs `(K = 1, d = 2)` in Section V-A).
3. **Sigmoid-output feedforward neural network classifiers (`nnDetectScore`, `nnLocalizeVec`,
   `nnDetectDecision`, `nnLocalizeDecision`, `oneHotTarget`)**:
   multi-layer feedforward networks `NeuralNetwork.ANN` with hidden activation `\sigma` and logistic
   sigmoid output `g(x) = (1 + e^{-x})^{-1}` (`\label{det_NN}`, `Fig. 2`),
   strict `(0, 1)` output bounds, `[0, 1]` threshold boundary behavior, logit threshold
   equivalence, and continuity under continuous activations (including `NeuralNetwork.relu`).
4. **Three-hidden-layer ReLU architecture (`IsPaperFFNNArch`, `mkPaperFFNN`)**:
   the `[M, 200, 100, 50, out]` architecture used in Section V, with exact depth, parameter-count,
   positivity, and 4-layer explicit evaluation formulas.

## Main declarations

- `Papers.arxiv_2101_06917.HasTrainingDataProcess`.
- `Papers.arxiv_2101_06917.sdScore`,
  `Papers.arxiv_2101_06917.tdFeatureVec`,
  `Papers.arxiv_2101_06917.sdFeatureVec`.
- `Papers.arxiv_2101_06917.nnDetectScore`,
  `Papers.arxiv_2101_06917.nnLocalizeVec`,
  `Papers.arxiv_2101_06917.nnDetectDecision`,
  `Papers.arxiv_2101_06917.nnLocalizeDecision`,
  `Papers.arxiv_2101_06917.oneHotTarget`.
- `Papers.arxiv_2101_06917.IsPaperFFNNArch`,
  `Papers.arxiv_2101_06917.mkPaperFFNN`.

## Source correspondence

- `\label{ass:net}`: `HasTrainingDataProcess`, `hasTrainingDataProcess_def`,
  `hasTrainingDataProcess_iff`, `HasTrainingDataProcess.exists_unique_attacker`,
  `HasTrainingDataProcess.next_or_far_from_attacker`.
- `\label{num_12}` & Section V-A: `tdFeatureVec`, `tdFeatureVec_translate`, `tdScore_eq_of_equiv`,
  `tdScore_two_one_eq_one_two`, `tdFeatureVec_eq_of_equiv`, `tdFeatureVec_two_one_eq_one_two`.
- `\label{SDNN_value}`, `\label{num_3}`: `sdScore`, `sdFeatureVec`,
  `sum_closedNeighbor_sdScore`, `sdDetectMetric_eq_avg_sq_sdScore`, `sdFeatureVec_translate`.
- `\label{det_NN}`, `Fig. 2`: `nnDetectScore`, `nnLocalizeVec`,
  `nnDetectDecision`, `nnLocalizeDecision`, `oneHotTarget`, `nnDetectScore_mem_Ioo`,
  `nnLocalizeVec_mem_Ioo`, `nnDetectDecision_eq_true_iff_logit`.
- Section V (`[M, 200, 100, 50, 1]` / `[M, 200, 100, 50, M]` ReLU FFNN): `IsPaperFFNNArch`,
  `mkPaperFFNN`, `mkPaperFFNN_def`, `inDim_mkPaperFFNN`, `outDim_mkPaperFFNN`,
  `dims_mkPaperFFNN`, `mkPaperFFNN_isPaperFFNNArch`, `mkPaperFFNN_dimAt`, `mkPaperFFNN_realize`,
  `mkPaperFFNN_realizeAt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_06917

open Finset
open scoped BigOperators InnerProductSpace

/-! ### 1. Training Data Collection Process -/

section TrainingDataProcess

/-- Assumption 4: training data collection process over `P` training
networks `\mathcal{G}_p = (\mathcal{V}_p, \mathcal{E}_p)` (`0 < P`), where each network has a
single chosen attacker (`|(part p).malicious| = 1`), graph-compatible gossip communication links,
initial-state mean priors (`HasInitialStatePriors`), `K`-instance (`0 < K`)
gossip-based DPS attack trajectories (`IsAttackTrajectory`),
and positive ground-truth ND labels (`ndLabel p i = true`) recorded at trustworthy monitoring
agents `i` whether next to (`EventND1`) or far from (`EventND0`) the attacker. -/
def HasTrainingDataProcess {P : ℕ} {V : Fin P → Type*}
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    (G : ∀ p : Fin P, SimpleGraph (V p))
    {Ω : Fin P → Type*} [∀ p, MeasurableSpace (Ω p)]
    (ℙ : ∀ p : Fin P, MeasureTheory.Measure (Ω p))
    {K d : ℕ}
    (net : ∀ p : Fin P, TimeVaryingNetwork (V p))
    (prob : ∀ p : Fin P, DistributedConvexProblem (V p) d)
    (part : ∀ p : Fin P, AgentPartition (V p))
    (γ : Fin P → ℕ → ℝ)
    (α : Fin P → EuclideanSpace ℝ (Fin d))
    (r : ∀ p : Fin P, Ω p → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (traj : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (g : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (αBar βBar : Fin P → EuclideanSpace ℝ (Fin d))
    (ndLabel : ∀ p : Fin P, V p → Bool) : Prop :=
  0 < P ∧
    0 < K ∧
    (∀ p : Fin P, (part p).malicious.card = 1) ∧
    (∀ p : Fin P, ∀ t : ℕ, 1 ≤ t → (net p).adj t ≤ G p) ∧
    (∀ p : Fin P, HasInitialStatePriors (ℙ p) (part p).trustworthy (part p).malicious
      (traj p) (αBar p) (βBar p)) ∧
    (∀ p : Fin P, ∀ ω : Ω p, ∀ k : Fin K,
      IsAttackTrajectory (net p) (prob p) (part p) (γ p) (α p) (r p ω)
        (fun t u ↦ traj p ω k t u) (fun t u ↦ g p ω k t u)) ∧
    (∀ p : Fin P, ∀ i ∈ (part p).trustworthy, ndLabel p i = true)

/-- Definitional unfolding of `HasTrainingDataProcess`. -/
theorem hasTrainingDataProcess_def {P : ℕ} {V : Fin P → Type*}
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    (G : ∀ p : Fin P, SimpleGraph (V p))
    {Ω : Fin P → Type*} [∀ p, MeasurableSpace (Ω p)]
    (ℙ : ∀ p : Fin P, MeasureTheory.Measure (Ω p))
    {K d : ℕ}
    (net : ∀ p : Fin P, TimeVaryingNetwork (V p))
    (prob : ∀ p : Fin P, DistributedConvexProblem (V p) d)
    (part : ∀ p : Fin P, AgentPartition (V p))
    (γ : Fin P → ℕ → ℝ)
    (α : Fin P → EuclideanSpace ℝ (Fin d))
    (r : ∀ p : Fin P, Ω p → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (traj : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (g : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (αBar βBar : Fin P → EuclideanSpace ℝ (Fin d))
    (ndLabel : ∀ p : Fin P, V p → Bool) :
    HasTrainingDataProcess G ℙ net prob part γ α r traj g αBar βBar ndLabel =
      (0 < P ∧
        0 < K ∧
        (∀ p : Fin P, (part p).malicious.card = 1) ∧
        (∀ p : Fin P, ∀ t : ℕ, 1 ≤ t → (net p).adj t ≤ G p) ∧
        (∀ p : Fin P, HasInitialStatePriors (ℙ p) (part p).trustworthy (part p).malicious
          (traj p) (αBar p) (βBar p)) ∧
        (∀ p : Fin P, ∀ ω : Ω p, ∀ k : Fin K,
          IsAttackTrajectory (net p) (prob p) (part p) (γ p) (α p) (r p ω)
            (fun t u ↦ traj p ω k t u) (fun t u ↦ g p ω k t u)) ∧
        (∀ p : Fin P, ∀ i ∈ (part p).trustworthy, ndLabel p i = true)) := by
  unfold HasTrainingDataProcess; rfl

@[simp, grind =]
theorem hasTrainingDataProcess_iff {P : ℕ} {V : Fin P → Type*}
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    (G : ∀ p : Fin P, SimpleGraph (V p))
    {Ω : Fin P → Type*} [∀ p, MeasurableSpace (Ω p)]
    (ℙ : ∀ p : Fin P, MeasureTheory.Measure (Ω p))
    {K d : ℕ}
    (net : ∀ p : Fin P, TimeVaryingNetwork (V p))
    (prob : ∀ p : Fin P, DistributedConvexProblem (V p) d)
    (part : ∀ p : Fin P, AgentPartition (V p))
    (γ : Fin P → ℕ → ℝ)
    (α : Fin P → EuclideanSpace ℝ (Fin d))
    (r : ∀ p : Fin P, Ω p → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (traj : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (g : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d))
    (αBar βBar : Fin P → EuclideanSpace ℝ (Fin d))
    (ndLabel : ∀ p : Fin P, V p → Bool) :
    HasTrainingDataProcess G ℙ net prob part γ α r traj g αBar βBar ndLabel ↔
      0 < P ∧
        0 < K ∧
        (∀ p : Fin P, (part p).malicious.card = 1) ∧
        (∀ p : Fin P, ∀ t : ℕ, 1 ≤ t → (net p).adj t ≤ G p) ∧
        (∀ p : Fin P, HasInitialStatePriors (ℙ p) (part p).trustworthy (part p).malicious
          (traj p) (αBar p) (βBar p)) ∧
        (∀ p : Fin P, ∀ ω : Ω p, ∀ k : Fin K,
          IsAttackTrajectory (net p) (prob p) (part p) (γ p) (α p) (r p ω)
            (fun t u ↦ traj p ω k t u) (fun t u ↦ g p ω k t u)) ∧
        (∀ p : Fin P, ∀ i ∈ (part p).trustworthy, ndLabel p i = true) := by
  unfold HasTrainingDataProcess; rfl

/-- Every training network `p` in `HasTrainingDataProcess` has a unique chosen attacker agent. -/
theorem HasTrainingDataProcess.exists_unique_attacker {P : ℕ} {V : Fin P → Type*}
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {G : ∀ p : Fin P, SimpleGraph (V p)}
    {Ω : Fin P → Type*} [∀ p, MeasurableSpace (Ω p)]
    {ℙ : ∀ p : Fin P, MeasureTheory.Measure (Ω p)}
    {K d : ℕ}
    {net : ∀ p : Fin P, TimeVaryingNetwork (V p)}
    {prob : ∀ p : Fin P, DistributedConvexProblem (V p) d}
    {part : ∀ p : Fin P, AgentPartition (V p)}
    {γ : Fin P → ℕ → ℝ}
    {α : Fin P → EuclideanSpace ℝ (Fin d)}
    {r : ∀ p : Fin P, Ω p → ℕ → V p → EuclideanSpace ℝ (Fin d)}
    {traj : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d)}
    {g : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d)}
    {αBar βBar : Fin P → EuclideanSpace ℝ (Fin d)}
    {ndLabel : ∀ p : Fin P, V p → Bool}
    (h : HasTrainingDataProcess G ℙ net prob part γ α r traj g αBar βBar ndLabel)
    (p : Fin P) :
    ∃! j : V p, j ∈ (part p).malicious := by
  rw [hasTrainingDataProcess_iff] at h
  rcases h with ⟨_, _, hcard, _, _, _, _⟩
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard p)
  refine ⟨j, ?_, fun y hy ↦ ?_⟩
  · simp [hj]
  · simpa [hj] using hy

/-- On any training network `p`, every trustworthy monitoring agent `i` is either in the
neighborhood of (`next to`, `EventND1`) or beyond the neighborhood of (`far from`, `EventND0`)
the attacker, and receives positive ND label `true`. -/
theorem HasTrainingDataProcess.next_or_far_from_attacker {P : ℕ} {V : Fin P → Type*}
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {G : ∀ p : Fin P, SimpleGraph (V p)} [∀ p, DecidableRel (G p).Adj]
    {Ω : Fin P → Type*} [∀ p, MeasurableSpace (Ω p)]
    {ℙ : ∀ p : Fin P, MeasureTheory.Measure (Ω p)}
    {K d : ℕ}
    {net : ∀ p : Fin P, TimeVaryingNetwork (V p)}
    {prob : ∀ p : Fin P, DistributedConvexProblem (V p) d}
    {part : ∀ p : Fin P, AgentPartition (V p)}
    {γ : Fin P → ℕ → ℝ}
    {α : Fin P → EuclideanSpace ℝ (Fin d)}
    {r : ∀ p : Fin P, Ω p → ℕ → V p → EuclideanSpace ℝ (Fin d)}
    {traj : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d)}
    {g : ∀ p : Fin P, Ω p → Fin K → ℕ → V p → EuclideanSpace ℝ (Fin d)}
    {αBar βBar : Fin P → EuclideanSpace ℝ (Fin d)}
    {ndLabel : ∀ p : Fin P, V p → Bool}
    (h : HasTrainingDataProcess G ℙ net prob part γ α r traj g αBar βBar ndLabel)
    (p : Fin P) {i : V p} (hi : i ∈ (part p).trustworthy) :
    (EventND1 (G p) (part p).malicious i ∨ EventND0 (G p) (part p).malicious i) ∧
      ndLabel p i = true := by
  rw [hasTrainingDataProcess_iff] at h
  rcases h with ⟨_, _, _, _, _, _, hlabel⟩
  exact ⟨(eventND0_or_eventND1 (G p) (part p).malicious i).symm, hlabel p i hi⟩

end TrainingDataProcess

/-! ### 2. Spatial Difference Score and TDNN / SDNN Input Feature Vectors -/

section SDFeatures

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Spatial difference score `\chi_{ij} = \frac{1}{Kd} \sum_{k=1}^K \mathbf{1}^\top
\mathbf{s}_{ij}^k`, where
`\mathbf{s}_{ij}^k = \overline{\boldsymbol{\varphi}}_{ij}^k` is `sdNeighborDiffSum`. -/
noncomputable def sdScore {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) : ℝ :=
  ((K : ℝ) * (d : ℝ))⁻¹ * ∑ k : Fin K, allOnesInner (sdNeighborDiffSum G traj T i j k)

/-- Definitional unfolding of `sdScore`. -/
theorem sdScore_def {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) :
    sdScore G traj T i j =
      ((K : ℝ) * (d : ℝ))⁻¹ * ∑ k : Fin K, allOnesInner (sdNeighborDiffSum G traj T i j k) := by
  unfold sdScore; rfl

/-- Translation invariance of `sdScore` under arbitrary per-instance time-dependent shifts
`c k t`. -/
theorem sdScore_translate {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) :
    sdScore G (fun k t u ↦ traj k t u + c k t) T i j = sdScore G traj T i j := by
  simp only [sdScore_def, sdNeighborDiffSum_translate]

/-- Closed-neighborhood zero-sum conservation of `sdScore`:
`\sum_{j \in \mathcal{N}_i \cup \{i\}} \chi_{ij} = 0`. -/
theorem sum_closedNeighbor_sdScore {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    ∑ j ∈ closedNeighborFinset G i, sdScore G traj T i j = 0 := by
  simp only [sdScore_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ k : Fin K,
      ∑ j ∈ closedNeighborFinset G i, allOnesInner (sdNeighborDiffSum G traj T i j k) = 0 := by
    intro k
    have hlin : ∀ s : Finset V,
        ∑ j ∈ s, allOnesInner (sdNeighborDiffSum G traj T i j k) =
          allOnesInner (∑ j ∈ s, sdNeighborDiffSum G traj T i j k) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, allOnesInner_add, ih]
    rw [hlin, sum_closedNeighbor_sdNeighborDiffSum, allOnesInner_zero]
  simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- Self-plus-neighbors conservation of `sdScore`:
`\chi_{ii} + \sum_{j \in \mathcal{N}_i} \chi_{ij} = 0`. -/
theorem sdScore_self_add_sum_neighbors {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    sdScore G traj T i i + ∑ j ∈ G.neighborFinset i, sdScore G traj T i j = 0 := by
  have h := sum_closedNeighbor_sdScore G traj T i
  rw [closedNeighborFinset_def, Finset.sum_insert (by simp)] at h
  exact h

/-- `sdDetectMetric` (`\check{y}_i`) equals the neighborhood average of
squared `sdScore` values `\frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i} \chi_{ij}^2`. -/
theorem sdDetectMetric_eq_avg_sq_sdScore {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    sdDetectMetric G traj T i =
      ((G.neighborFinset i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i, (sdScore G traj T i j) ^ 2 := by
  simp only [sdDetectMetric_def, sdScore_def]

/-- `M`-dimensional SDNN input vector `\mathbf{a}^0 = \hat{\mathbf{a}}^0 =
[\chi_{i1}, \dots, \chi_{iM}]^\top` indexed by a neighbor slot map
`nbr : Fin M → V`. -/
noncomputable def sdFeatureVec {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin M → V) : Fin M → ℝ :=
  fun m ↦ sdScore G traj T i (nbr m)

/-- Definitional unfolding of `sdFeatureVec`. -/
theorem sdFeatureVec_def {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin M → V) :
    sdFeatureVec G traj T i nbr = fun m ↦ sdScore G traj T i (nbr m) := by
  unfold sdFeatureVec; rfl

@[simp, grind =]
theorem sdFeatureVec_apply {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin M → V) (m : Fin M) :
    sdFeatureVec G traj T i nbr m = sdScore G traj T i (nbr m) := by
  unfold sdFeatureVec; rfl

/-- Translation invariance of `sdFeatureVec` under per-instance time-dependent shifts `c k t`. -/
theorem sdFeatureVec_translate {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) (nbr : Fin M → V) :
    sdFeatureVec G (fun k t u ↦ traj k t u + c k t) T i nbr =
      sdFeatureVec G traj T i nbr := by
  ext m
  exact sdScore_translate G traj c T i (nbr m)

end SDFeatures

section TDFeatures

variable {V : Type*}

/-- `M`-dimensional TDNN input vector `\mathbf{a}^0 = \hat{\mathbf{a}}^0 =
[\xi_{i1}, \dots, \xi_{iM}]^\top` indexed by a neighbor slot map
`nbr : Fin M → V`. -/
noncomputable def tdFeatureVec {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (nbr : Fin M → V) : Fin M → ℝ :=
  fun m ↦ tdScore traj T (nbr m)

/-- Definitional unfolding of `tdFeatureVec`. -/
theorem tdFeatureVec_def {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (nbr : Fin M → V) :
    tdFeatureVec traj T nbr = fun m ↦ tdScore traj T (nbr m) := by
  unfold tdFeatureVec; rfl

@[simp, grind =]
theorem tdFeatureVec_apply {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (nbr : Fin M → V) (m : Fin M) :
    tdFeatureVec traj T nbr m = tdScore traj T (nbr m) := by
  unfold tdFeatureVec; rfl

/-- Translation invariance of `tdFeatureVec` under per-instance shifts `c k`. -/
theorem tdFeatureVec_translate {K d M : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (T : ℕ) (nbr : Fin M → V) :
    tdFeatureVec (fun k t u ↦ traj k t u + c k) T nbr = tdFeatureVec traj T nbr := by
  ext m
  exact tdScore_translate traj c T (nbr m)

/-- Sample-dimension `(K, d)` reshaping invariance of `tdScore` (Section V-A): whenever an
equivalence `e : Fin K₁ × Fin d₁ ≃ Fin K₂ × Fin d₂` matches total net displacements
`(x_j^{k'}(T) - x_j^{k'}(0))_{m'} = (x_j^k(T) - x_j^k(0))_m`, `tdScore` is unchanged
(in particular for `K = 2, d = 1` vs `K = 1, d = 2`). -/
theorem tdScore_eq_of_equiv {K₁ d₁ K₂ d₂ : ℕ}
    (traj₁ : Fin K₁ → ℕ → V → EuclideanSpace ℝ (Fin d₁))
    (traj₂ : Fin K₂ → ℕ → V → EuclideanSpace ℝ (Fin d₂))
    (T : ℕ) (j : V) (e : Fin K₁ × Fin d₁ ≃ Fin K₂ × Fin d₂)
    (hmatch : ∀ p : Fin K₁ × Fin d₁,
      traj₂ (e p).1 T j (e p).2 - traj₂ (e p).1 0 j (e p).2 =
        traj₁ p.1 T j p.2 - traj₁ p.1 0 j p.2) :
    tdScore traj₁ T j = tdScore traj₂ T j := by
  have hcard : K₁ * d₁ = K₂ * d₂ := by
    simpa [Fintype.card_prod] using Fintype.card_congr e
  have hsum :
      ∑ k : Fin K₁, allOnesInner (traj₁ k T j - traj₁ k 0 j) =
        ∑ k : Fin K₂, allOnesInner (traj₂ k T j - traj₂ k 0 j) := by
    simp only [allOnesInner_apply, PiLp.sub_apply]
    rw [← Fintype.sum_prod_type (f := fun p : Fin K₁ × Fin d₁ ↦
        (traj₁ p.1 T j).ofLp p.2 - (traj₁ p.1 0 j).ofLp p.2),
      ← Fintype.sum_prod_type (f := fun q : Fin K₂ × Fin d₂ ↦
        (traj₂ q.1 T j).ofLp q.2 - (traj₂ q.1 0 j).ofLp q.2)]
    refine (Finset.sum_congr rfl fun p _ ↦ (hmatch p).symm).trans ?_
    exact Equiv.sum_comp e (fun q : Fin K₂ × Fin d₂ ↦
      (traj₂ q.1 T j).ofLp q.2 - (traj₂ q.1 0 j).ofLp q.2)
  rw [tdScore_def, tdScore_def, hsum]
  have hcast : (K₁ : ℝ) * (d₁ : ℝ) = (K₂ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast hcard
  rw [hcast]

/-- Section V-A `(K = 2, d = 1)` vs `(K = 1, d = 2)` reshaping invariance of `tdScore`:
splitting two 1-dimensional instances (`k = 0, 1`, coordinate `0`) into one 2-dimensional
instance (`k = 0`, coordinates `0, 1`) with matching net displacements leaves `\xi_{ij}`
unchanged. -/
theorem tdScore_two_one_eq_one_two
    (traj₁ : Fin 2 → ℕ → V → EuclideanSpace ℝ (Fin 1))
    (traj₂ : Fin 1 → ℕ → V → EuclideanSpace ℝ (Fin 2))
    (T : ℕ) (j : V)
    (h0 : traj₂ 0 T j 0 - traj₂ 0 0 j 0 = traj₁ 0 T j 0 - traj₁ 0 0 j 0)
    (h1 : traj₂ 0 T j 1 - traj₂ 0 0 j 1 = traj₁ 1 T j 0 - traj₁ 1 0 j 0) :
    tdScore traj₁ T j = tdScore traj₂ T j := by
  refine tdScore_eq_of_equiv traj₁ traj₂ T j (Equiv.prodComm (Fin 2) (Fin 1)) ?_
  rintro ⟨k, m⟩
  fin_cases k <;> fin_cases m
  · exact h0
  · exact h1

/-- Sample-dimension `(K, d)` reshaping invariance of `tdFeatureVec`. -/
theorem tdFeatureVec_eq_of_equiv {K₁ d₁ K₂ d₂ M : ℕ}
    (traj₁ : Fin K₁ → ℕ → V → EuclideanSpace ℝ (Fin d₁))
    (traj₂ : Fin K₂ → ℕ → V → EuclideanSpace ℝ (Fin d₂))
    (T : ℕ) (nbr : Fin M → V) (e : Fin K₁ × Fin d₁ ≃ Fin K₂ × Fin d₂)
    (hmatch : ∀ (m : Fin M) (p : Fin K₁ × Fin d₁),
      traj₂ (e p).1 T (nbr m) (e p).2 - traj₂ (e p).1 0 (nbr m) (e p).2 =
        traj₁ p.1 T (nbr m) p.2 - traj₁ p.1 0 (nbr m) p.2) :
    tdFeatureVec traj₁ T nbr = tdFeatureVec traj₂ T nbr := by
  ext m
  exact tdScore_eq_of_equiv traj₁ traj₂ T (nbr m) e (hmatch m)

/-- Section V-A `(K = 2, d = 1)` vs `(K = 1, d = 2)` reshaping invariance of `tdFeatureVec`:
the `M`-dimensional TDNN input vector `[\xi_{i1}, \dots, \xi_{iM}]^\top` is unchanged under
reshaping from `(K = 2, d = 1)` to `(K = 1, d = 2)` with matching net displacements. -/
theorem tdFeatureVec_two_one_eq_one_two {M : ℕ}
    (traj₁ : Fin 2 → ℕ → V → EuclideanSpace ℝ (Fin 1))
    (traj₂ : Fin 1 → ℕ → V → EuclideanSpace ℝ (Fin 2))
    (T : ℕ) (nbr : Fin M → V)
    (h0 : ∀ m : Fin M,
      traj₂ 0 T (nbr m) 0 - traj₂ 0 0 (nbr m) 0 =
        traj₁ 0 T (nbr m) 0 - traj₁ 0 0 (nbr m) 0)
    (h1 : ∀ m : Fin M,
      traj₂ 0 T (nbr m) 1 - traj₂ 0 0 (nbr m) 1 =
        traj₁ 1 T (nbr m) 0 - traj₁ 1 0 (nbr m) 0) :
    tdFeatureVec traj₁ T nbr = tdFeatureVec traj₂ T nbr := by
  ext m
  exact tdScore_two_one_eq_one_two traj₁ traj₂ T (nbr m) (h0 m) (h1 m)

end TDFeatures

/-! ### 3. Sigmoid-Output Neural Network Classifiers (`\eqref{det_NN}`, `\eqref{loc_NN}`) -/

section NNClassifiers

/-- Neural network ND detection score `\tilde{y}_i = g(\mathbf{W}^n \mathbf{a}^{n-1} +
\mathbf{b}^n)`, applying the logistic sigmoid `Real.sigmoid` to the scalar
output of a feedforward network `net` with hidden activation `\sigma`. -/
noncomputable def nnDetectScore (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) : ℝ :=
  Real.sigmoid (net.realizeAt σ hin hout x 0)

/-- Definitional unfolding of `nnDetectScore`. -/
theorem nnDetectScore_def (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) :
    nnDetectScore net σ hin hout x = Real.sigmoid (net.realizeAt σ hin hout x 0) := by
  unfold nnDetectScore; rfl

/-- Neural network NL localization score vector `\tilde{\mathbf{z}}_i =
g(\hat{\mathbf{W}}^n \hat{\mathbf{a}}^{n-1} + \hat{\mathbf{b}}^n) \in \mathbb{R}^M`, applying
`Real.sigmoid` coordinatewise to the `M`-dimensional output of
`net`. -/
noncomputable def nnLocalizeVec (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = M) (x : Fin M → ℝ) : Fin M → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (net.realizeAt σ hin hout x)

/-- Definitional unfolding of `nnLocalizeVec`. -/
theorem nnLocalizeVec_def (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = M) (x : Fin M → ℝ) :
    nnLocalizeVec net σ hin hout x =
      NeuralNetwork.multidimAct Real.sigmoid (net.realizeAt σ hin hout x) := by
  unfold nnLocalizeVec; rfl

@[simp, grind =]
theorem nnLocalizeVec_apply (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = M) (x : Fin M → ℝ) (m : Fin M) :
    nnLocalizeVec net σ hin hout x m = Real.sigmoid (net.realizeAt σ hin hout x m) := by
  unfold nnLocalizeVec; rfl

/-- Neural network ND binary decision rule: predicts attack
(`true`, `\mathcal{H}_1^i`) when `\tilde{y}_i > \delta_{\mathrm{NN}}`. -/
noncomputable def nnDetectDecision (score δ : ℝ) : Bool := decide (δ < score)

/-- Definitional unfolding of `nnDetectDecision`. -/
theorem nnDetectDecision_def (score δ : ℝ) : nnDetectDecision score δ = decide (δ < score) := by
  unfold nnDetectDecision; rfl

@[simp, grind =]
theorem nnDetectDecision_eq_true_iff (score δ : ℝ) :
    nnDetectDecision score δ = true ↔ δ < score := by
  simp [nnDetectDecision_def]

/-- Neural network NL binary decision rule: predicts slot `m` is an attacker
(`true`, `\mathcal{H}_1^{ij_m}`) when `\tilde{z}_{im} > \epsilon_{\mathrm{NN}}`. -/
noncomputable def nnLocalizeDecision {M : ℕ} (scores : Fin M → ℝ) (ε : ℝ) (m : Fin M) : Bool :=
  decide (ε < scores m)

/-- Definitional unfolding of `nnLocalizeDecision`. -/
theorem nnLocalizeDecision_def {M : ℕ} (scores : Fin M → ℝ) (ε : ℝ) (m : Fin M) :
    nnLocalizeDecision scores ε m = decide (ε < scores m) := by
  unfold nnLocalizeDecision; rfl

@[simp, grind =]
theorem nnLocalizeDecision_eq_true_iff {M : ℕ} (scores : Fin M → ℝ) (ε : ℝ) (m : Fin M) :
    nnLocalizeDecision scores ε m = true ↔ ε < scores m := by
  simp [nnLocalizeDecision_def]

/-- One-hot ground-truth target vector `\mathbf{e}_m \in \mathbb{R}^M` used in NL training
(`\label{loc_NN}`, `Fig. 2`). -/
def oneHotTarget (M : ℕ) (m : Fin M) : Fin M → ℝ := Pi.single m 1

/-- Definitional unfolding of `oneHotTarget`. -/
theorem oneHotTarget_def (M : ℕ) (m : Fin M) : oneHotTarget M m = Pi.single m 1 := by
  unfold oneHotTarget; rfl

@[simp, grind =]
theorem oneHotTarget_self (M : ℕ) (m : Fin M) : oneHotTarget M m m = 1 := by
  simp [oneHotTarget_def]

@[simp, grind =]
theorem oneHotTarget_of_ne (M : ℕ) {m k : Fin M} (h : k ≠ m) : oneHotTarget M m k = 0 := by
  simp [oneHotTarget_def, h]

theorem sum_oneHotTarget (M : ℕ) (m : Fin M) : ∑ k : Fin M, oneHotTarget M m k = 1 := by
  rw [Finset.sum_eq_single m (fun k _ hk ↦ oneHotTarget_of_ne M hk)
    (fun hm ↦ absurd (Finset.mem_univ m) hm), oneHotTarget_self]

/-- Strict positivity of `nnDetectScore`: `0 < \tilde{y}_i`. -/
theorem nnDetectScore_pos (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) :
    0 < nnDetectScore net σ hin hout x := by
  rw [nnDetectScore_def]
  exact Real.sigmoid_pos _

/-- Strict upper bound of `nnDetectScore`: `\tilde{y}_i < 1`. -/
theorem nnDetectScore_lt_one (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) :
    nnDetectScore net σ hin hout x < 1 := by
  rw [nnDetectScore_def]
  exact Real.sigmoid_lt_one _

/-- Adaptive `[0, 1]` normalization property (Section I / III-B): `\tilde{y}_i \in (0, 1)`. -/
theorem nnDetectScore_mem_Ioo (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) :
    nnDetectScore net σ hin hout x ∈ Set.Ioo 0 1 :=
  ⟨nnDetectScore_pos net σ hin hout x, nnDetectScore_lt_one net σ hin hout x⟩

/-- Coordinatewise `(0, 1)` bounds for `nnLocalizeVec`: `\tilde{z}_{im} \in (0, 1)`. -/
theorem nnLocalizeVec_mem_Ioo (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = M) (x : Fin M → ℝ) (m : Fin M) :
    nnLocalizeVec net σ hin hout x m ∈ Set.Ioo 0 1 := by
  rw [nnLocalizeVec_apply]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Boundary behavior for `\delta_{\mathrm{NN}} \le 0`: `nnDetectDecision` always predicts
`true`. -/
theorem nnDetectDecision_of_nonpos (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    nnDetectDecision (nnDetectScore net σ hin hout x) δ = true :=
  (nnDetectDecision_eq_true_iff _ _).mpr (lt_of_le_of_lt hδ (nnDetectScore_pos net σ hin hout x))

/-- Boundary behavior for `1 \le \delta_{\mathrm{NN}}`: `nnDetectDecision` always predicts
`false`. -/
theorem nnDetectDecision_of_one_le (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    nnDetectDecision (nnDetectScore net σ hin hout x) δ = false := by
  rw [Bool.eq_false_iff, ne_eq, nnDetectDecision_eq_true_iff, not_lt]
  exact (nnDetectScore_lt_one net σ hin hout x).le.trans hδ

/-- Logit threshold equivalence for `0 < \delta_{\mathrm{NN}} < 1`:
`\tilde{y}_i > \delta_{\mathrm{NN}} \iff \log(\delta_{\mathrm{NN}} / (1 - \delta_{\mathrm{NN}})) <
(\mathbf{W}^n \mathbf{a}^{n-1} + \mathbf{b}^n)_0`. -/
theorem nnDetectDecision_eq_true_iff_logit (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {M : ℕ}
    (hin : net.inDim = M) (hout : net.outDim = 1) (x : Fin M → ℝ) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ < 1) :
    nnDetectDecision (nnDetectScore net σ hin hout x) δ = true ↔
      Real.log (δ / (1 - δ)) < net.realizeAt σ hin hout x 0 := by
  rw [nnDetectDecision_eq_true_iff, nnDetectScore_def]
  conv_lhs => rw [← Real.sigmoid_log_div_one_sub h0 h1]
  exact Real.sigmoid_lt_iff

/-- Continuity of `nnDetectScore` for any continuous hidden activation `\sigma` (including
`NeuralNetwork.relu`). -/
theorem continuous_nnDetectScore (net : NeuralNetwork.ANN) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {M : ℕ} (hin : net.inDim = M) (hout : net.outDim = 1) :
    Continuous (nnDetectScore net σ hin hout) := by
  unfold nnDetectScore
  exact _root_.continuous_sigmoid.comp
    ((continuous_apply (0 : Fin 1)).comp (net.continuous_realizeAt hσ hin hout))

/-- Continuity of `nnLocalizeVec` for any continuous hidden activation `\sigma` (including
`NeuralNetwork.relu`). -/
theorem continuous_nnLocalizeVec (net : NeuralNetwork.ANN) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {M : ℕ} (hin : net.inDim = M) (hout : net.outDim = M) :
    Continuous (nnLocalizeVec net σ hin hout) := by
  unfold nnLocalizeVec
  exact (NeuralNetwork.continuous_multidimAct _root_.continuous_sigmoid).comp
    (net.continuous_realizeAt hσ hin hout)

end NNClassifiers

/-! ### 4. Section V Three-Hidden-Layer FFNN Architecture (`[M, 200, 100, 50, out]`) -/

section PaperArchitecture

/-- Predicate asserting that `net : NeuralNetwork.ANN` has the Section V three-hidden-layer
architecture with layer widths `[M, 200, 100, 50, out]`. -/
def IsPaperFFNNArch (net : NeuralNetwork.ANN) (M out : ℕ) : Prop :=
  net.dims = [M, 200, 100, 50, out]

/-- Definitional unfolding of `IsPaperFFNNArch`. -/
theorem isPaperFFNNArch_def (net : NeuralNetwork.ANN) (M out : ℕ) :
    IsPaperFFNNArch net M out = (net.dims = [M, 200, 100, 50, out]) := by
  unfold IsPaperFFNNArch; rfl

@[simp, grind =]
theorem isPaperFFNNArch_iff (net : NeuralNetwork.ANN) (M out : ℕ) :
    IsPaperFFNNArch net M out ↔ net.dims = [M, 200, 100, 50, out] := by
  unfold IsPaperFFNNArch; rfl

theorem IsPaperFFNNArch.length_eq {net : NeuralNetwork.ANN} {M out : ℕ}
    (h : IsPaperFFNNArch net M out) : net.length = 4 := by
  rw [isPaperFFNNArch_iff] at h
  have hl := congrArg List.length h
  simp only [NeuralNetwork.ANN.length_dims, List.length_cons, List.length_nil] at hl
  omega

theorem IsPaperFFNNArch.inDim_eq {net : NeuralNetwork.ANN} {M out : ℕ}
    (h : IsPaperFFNNArch net M out) : net.inDim = M := by
  rw [isPaperFFNNArch_iff] at h
  rw [← NeuralNetwork.ANN.dimAt_zero, NeuralNetwork.ANN.dimAt_def, h]
  rfl

theorem IsPaperFFNNArch.outDim_eq {net : NeuralNetwork.ANN} {M out : ℕ}
    (h : IsPaperFFNNArch net M out) : net.outDim = out := by
  have hlen := h.length_eq
  rw [isPaperFFNNArch_iff] at h
  rw [← NeuralNetwork.ANN.dimAt_length, hlen, NeuralNetwork.ANN.dimAt_def, h]
  rfl

theorem IsPaperFFNNArch.hiddenLength_eq {net : NeuralNetwork.ANN} {M out : ℕ}
    (h : IsPaperFFNNArch net M out) : net.hiddenLength = 3 := by
  rw [NeuralNetwork.ANN.hiddenLength_def, h.length_eq]

theorem IsPaperFFNNArch.dimAt_eq {net : NeuralNetwork.ANN} {M out : ℕ}
    (h : IsPaperFFNNArch net M out) (k : ℕ) :
    net.dimAt k = ([M, 200, 100, 50, out]).getD k 0 := by
  rw [isPaperFFNNArch_iff] at h
  rw [NeuralNetwork.ANN.dimAt_def, h]

theorem IsPaperFFNNArch.hasPosDims {net : NeuralNetwork.ANN} {M out : ℕ}
    (h : IsPaperFFNNArch net M out) (hM : 0 < M) (hout : 0 < out) :
    net.HasPosDims := by
  rw [isPaperFFNNArch_iff] at h
  rw [NeuralNetwork.ANN.hasPosDims_def, h]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

theorem IsPaperFFNNArch.paramCount_eq {net : NeuralNetwork.ANN} {M out : ℕ}
    (h : IsPaperFFNNArch net M out) :
    net.paramCount = 200 * (M + 1) + 100 * 201 + 50 * 101 + out * 51 := by
  have hlen := h.length_eq
  rw [isPaperFFNNArch_iff] at h
  rw [NeuralNetwork.ANN.paramCount_eq_sum_dimAt, hlen,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hd0 : net.dimAt 0 = M := by rw [NeuralNetwork.ANN.dimAt_def, h]; rfl
  have hd1 : net.dimAt 1 = 200 := by rw [NeuralNetwork.ANN.dimAt_def, h]; rfl
  have hd2 : net.dimAt 2 = 100 := by rw [NeuralNetwork.ANN.dimAt_def, h]; rfl
  have hd3 : net.dimAt 3 = 50 := by rw [NeuralNetwork.ANN.dimAt_def, h]; rfl
  have hd4 : net.dimAt 4 = out := by rw [NeuralNetwork.ANN.dimAt_def, h]; rfl
  rw [hd0, hd1, hd2, hd3, hd4]

/-- Construct a concrete 4-layer `NeuralNetwork.ANN` with dimensions `[M, 200, 100, 50, out]`
from its four affine layers `(W^1, b^1), (W^2, b^2), (W^3, b^3), (W^4, b^4)`. -/
def mkPaperFFNN (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ) : NeuralNetwork.ANN :=
  ⟨M, out,
    NeuralNetwork.ANNChain.cons ⟨W₁, b₁⟩
      (NeuralNetwork.ANNChain.cons ⟨W₂, b₂⟩
        (NeuralNetwork.ANNChain.cons ⟨W₃, b₃⟩
          (NeuralNetwork.ANNChain.single ⟨W₄, b₄⟩)))⟩

/-- Definitional unfolding of `mkPaperFFNN`. -/
theorem mkPaperFFNN_def (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ) :
    mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄ =
      ⟨M, out,
        NeuralNetwork.ANNChain.cons ⟨W₁, b₁⟩
          (NeuralNetwork.ANNChain.cons ⟨W₂, b₂⟩
            (NeuralNetwork.ANNChain.cons ⟨W₃, b₃⟩
              (NeuralNetwork.ANNChain.single ⟨W₄, b₄⟩)))⟩ := by
  unfold mkPaperFFNN; rfl

@[simp, grind =]
theorem inDim_mkPaperFFNN (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ) :
    (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).inDim = M := by
  unfold mkPaperFFNN; rfl

@[simp, grind =]
theorem outDim_mkPaperFFNN (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ) :
    (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).outDim = out := by
  unfold mkPaperFFNN; rfl

@[simp, grind =]
theorem dims_mkPaperFFNN (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ) :
    (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).dims = [M, 200, 100, 50, out] := by
  unfold mkPaperFFNN; rfl

/-- `mkPaperFFNN` satisfies `IsPaperFFNNArch M out`. -/
theorem mkPaperFFNN_isPaperFFNNArch (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ) :
    IsPaperFFNNArch (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄) M out := by
  rw [isPaperFFNNArch_iff, dims_mkPaperFFNN]

/-- Layer dimension `dimAt k` of `mkPaperFFNN` (`[M, 200, 100, 50, out]`). -/
@[simp, grind =]
theorem mkPaperFFNN_dimAt (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ) (k : ℕ) :
    (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).dimAt k =
      ([M, 200, 100, 50, out]).getD k 0 :=
  (mkPaperFFNN_isPaperFFNNArch M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).dimAt_eq k

/-- Explicit 4-layer forward-pass evaluation of `mkPaperFFNN` matching `\eqref{det_NN}` /
`\eqref{loc_NN}` (`n = 4`). -/
theorem mkPaperFFNN_realize (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ)
    (σ : ℝ → ℝ)
    (x : Fin (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).inDim → ℝ) :
    (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).realize σ x =
      NeuralNetwork.castVec (outDim_mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄)
        (let x₀ :=
          NeuralNetwork.castVec (inDim_mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).symm x
         let a₁ := NeuralNetwork.multidimAct σ (W₁.mulVec x₀ + b₁)
         let a₂ := NeuralNetwork.multidimAct σ (W₂.mulVec a₁ + b₂)
         let a₃ := NeuralNetwork.multidimAct σ (W₃.mulVec a₂ + b₃)
         W₄.mulVec a₃ + b₄) := by
  unfold mkPaperFFNN; rfl

/-- Explicit 4-layer dimension-transported forward-pass evaluation of `mkPaperFFNN` for callers
outside this module where `mkPaperFFNN` is opaque. -/
theorem mkPaperFFNN_realizeAt (M out : ℕ)
    (W₁ : Matrix (Fin 200) (Fin M) ℝ) (b₁ : Fin 200 → ℝ)
    (W₂ : Matrix (Fin 100) (Fin 200) ℝ) (b₂ : Fin 100 → ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ) (b₃ : Fin 50 → ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (b₄ : Fin out → ℝ)
    (σ : ℝ → ℝ)
    (hin : (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).inDim = M)
    (hout : (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).outDim = out)
    (x : Fin M → ℝ) :
    (mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).realizeAt σ hin hout x =
      let a₁ := NeuralNetwork.multidimAct σ (W₁.mulVec x + b₁)
      let a₂ := NeuralNetwork.multidimAct σ (W₂.mulVec a₁ + b₂)
      let a₃ := NeuralNetwork.multidimAct σ (W₃.mulVec a₂ + b₃)
      W₄.mulVec a₃ + b₄ := by
  rw [Subsingleton.elim hin (inDim_mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄),
    Subsingleton.elim hout (outDim_mkPaperFFNN M out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄)]
  unfold mkPaperFFNN
  rfl

end PaperArchitecture

end Papers.arxiv_2101_06917

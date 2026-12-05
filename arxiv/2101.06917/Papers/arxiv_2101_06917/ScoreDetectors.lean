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

public import Papers.arxiv_2101_06917.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Integral

/-!
# Neighborhood Detection/Localization Hypotheses and Temporal Difference Strategy

This module formalizes Section III and Section III-A of Wu, Li, Zhang,
and Lin, *"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Neighborhood Detection (ND) and Neighborhood Localization (NL) hypothesis tests
   (`EventND0`, `EventND1`, `EventNL0`, `EventNL1`, `isolateNeighbors`)**:
   binary hypothesis events `\mathcal{H}_0^i` vs `\mathcal{H}_1^i`,
   `\mathcal{H}_0^{ij}` vs `\mathcal{H}_1^{ij}`, exact event decomposition
   `\mathcal{H}_1^i = \bigcup_{j \in \mathcal{N}_i} \mathcal{H}_1^{ij}`, and neighbor-isolation
   graph pruning (`Fig. 1`).
2. **Initial-state prior assumption (`HasInitialStatePriors`)**:
   expected initial states `\mathbb{E}[\mathbf{x}_j^k(0)] = \bar{\boldsymbol{\alpha}}` for
   malicious agents and `\mathbb{E}[\mathbf{x}_i^k(0)] = \bar{\boldsymbol{\beta}}` for
   trustworthy agents with `\bar{\boldsymbol{\alpha}} \neq \bar{\boldsymbol{\beta}}`.
3. **Temporal Difference (TD) strategy (`tdScore`, `tdMeanNeighborScore`, `tdDetectMetric`,
   `tdLocalizeMetric`, `tdDetectDecision`, `tdLocalizeDecision`)**:
   temporal score `\xi_{ij}`, detection metric `\hat{y}_i`,
   localization metric `\hat{z}_{ij} = |\xi_{ij}|`, step-difference
   telescoping identity, translation invariance, vanishing characterization, Jensen expectation
   bounds, and expectation theorems under `HasInitialStatePriors`.

## Main declarations

- `Papers.arxiv_2101_06917.EventND0`, `Papers.arxiv_2101_06917.EventND1`,
  `Papers.arxiv_2101_06917.EventNL0`, `Papers.arxiv_2101_06917.EventNL1`,
  `Papers.arxiv_2101_06917.isolateNeighbors`.
- `Papers.arxiv_2101_06917.HasInitialStatePriors`.
- `Papers.arxiv_2101_06917.allOnesInner`, `Papers.arxiv_2101_06917.tdScore`,
  `Papers.arxiv_2101_06917.tdMeanNeighborScore`, `Papers.arxiv_2101_06917.tdDetectMetric`,
  `Papers.arxiv_2101_06917.tdLocalizeMetric`, `Papers.arxiv_2101_06917.tdDetectDecision`,
  `Papers.arxiv_2101_06917.tdLocalizeDecision`.
- `Papers.arxiv_2101_06917.integral_tdScore_of_hasInitialStatePriors`,
  `Papers.arxiv_2101_06917.integral_tdScore_sub_mean_eq_zero_of_eventND0`,
  `Papers.arxiv_2101_06917.integral_tdDetectMetric_eq_zero_of_eventND0`,
  `Papers.arxiv_2101_06917.integral_tdDetectMetric_pos_of_hasInitialStatePriors`.

## Source correspondence

- `\label{ND_task}`, `Fig. 1`: `EventND0`, `EventND1`, `EventNL0`, `EventNL1`,
  `eventND1_iff_exists_neighbor_eventNL1`, `isolateNeighbors`.
- `\label{ass:3}`: `HasInitialStatePriors`.
- `\label{eq:tdm}`, `\label{eq:tdm2}`: `tdScore`, `tdMeanNeighborScore`,
  `tdDetectMetric`, `tdLocalizeMetric`, `tdDetectDecision`, `tdLocalizeDecision`, and their
  telescoping, invariance, vanishing, Jensen, and prior-expectation theorems.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_06917

open MeasureTheory Finset
open scoped BigOperators InnerProductSpace

/-! ### 1. Neighborhood Detection and Localization Hypothesis Events -/

section HypothesisEvents

/-- Null hypothesis `\mathcal{H}_0^{ij}` for the neighborhood localization (NL) task:
neighbor `j` is not malicious. -/
@[expose] def EventNL0 {V : Type*} (Vm : Finset V) (j : V) : Prop := j ∉ Vm

/-- Definitional unfolding of `EventNL0`. -/
theorem eventNL0_def {V : Type*} (Vm : Finset V) (j : V) :
    EventNL0 Vm j = (j ∉ Vm) := rfl

@[simp, grind =]
theorem eventNL0_iff {V : Type*} (Vm : Finset V) (j : V) :
    EventNL0 Vm j ↔ j ∉ Vm := Iff.rfl

/-- Alternative hypothesis `\mathcal{H}_1^{ij}` for the neighborhood localization (NL) task:
neighbor `j` belongs to the malicious set `Vm`. -/
@[expose] def EventNL1 {V : Type*} (Vm : Finset V) (j : V) : Prop := j ∈ Vm

/-- Definitional unfolding of `EventNL1`. -/
theorem eventNL1_def {V : Type*} (Vm : Finset V) (j : V) :
    EventNL1 Vm j = (j ∈ Vm) := rfl

@[simp, grind =]
theorem eventNL1_iff {V : Type*} (Vm : Finset V) (j : V) :
    EventNL1 Vm j ↔ j ∈ Vm := Iff.rfl

/-- Pruned communication graph obtained when agent `i` disconnects from a localized subset
`S ⊆ V` of neighbors (`Fig. 1`). -/
@[expose] def isolateNeighbors {V : Type*} (G : SimpleGraph V) (i : V) (S : Finset V) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u = i ∧ v ∈ S) ∨ (v = i ∧ u ∈ S))
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, fun h' ↦ h.2 (h'.elim Or.inr Or.inl)⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional unfolding of `isolateNeighbors`. -/
theorem isolateNeighbors_def {V : Type*} (G : SimpleGraph V) (i : V)
    (S : Finset V) :
    isolateNeighbors G i S =
      { Adj := fun u v ↦ G.Adj u v ∧ ¬ ((u = i ∧ v ∈ S) ∨ (v = i ∧ u ∈ S))
        symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, fun h' ↦ h.2 (h'.elim Or.inr Or.inl)⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := rfl

@[simp, grind =]
theorem isolateNeighbors_adj {V : Type*} (G : SimpleGraph V) (i : V)
    (S : Finset V) (u v : V) :
    (isolateNeighbors G i S).Adj u v ↔ G.Adj u v ∧ ¬ ((u = i ∧ v ∈ S) ∨ (v = i ∧ u ∈ S)) :=
  Iff.rfl

/-- Decidability of adjacency in `isolateNeighbors G i S` inherited from `G`. -/
instance instDecidableRelIsolateNeighbors {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (S : Finset V) :
    DecidableRel (isolateNeighbors G i S).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

section GraphEvents

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Null hypothesis `\mathcal{H}_0^i` for the neighborhood detection (ND) task at agent `i`:
no neighbor of `i` belongs to the malicious set `Vm`. -/
@[expose] def EventND0 (Vm : Finset V) (i : V) : Prop :=
  Disjoint (G.neighborFinset i) Vm

/-- Definitional unfolding of `EventND0`. -/
theorem eventND0_def (Vm : Finset V) (i : V) :
    EventND0 G Vm i = Disjoint (G.neighborFinset i) Vm := rfl

@[simp, grind =]
theorem eventND0_iff (Vm : Finset V) (i : V) :
    EventND0 G Vm i ↔ Disjoint (G.neighborFinset i) Vm := Iff.rfl

/-- Alternative hypothesis `\mathcal{H}_1^i` for the neighborhood detection (ND) task at agent `i`:
at least one neighbor of `i` belongs to `Vm`. -/
@[expose] def EventND1 (Vm : Finset V) (i : V) : Prop :=
  ¬ Disjoint (G.neighborFinset i) Vm

/-- Definitional unfolding of `EventND1`. -/
theorem eventND1_def (Vm : Finset V) (i : V) :
    EventND1 G Vm i = ¬ Disjoint (G.neighborFinset i) Vm := rfl

@[simp, grind =]
theorem eventND1_iff (Vm : Finset V) (i : V) :
    EventND1 G Vm i ↔ ¬ Disjoint (G.neighborFinset i) Vm := Iff.rfl

/-- Exact dichotomy between `\mathcal{H}_0^i` and `\mathcal{H}_1^i`. -/
theorem eventND0_or_eventND1 (Vm : Finset V) (i : V) :
    EventND0 G Vm i ∨ EventND1 G Vm i :=
  em (EventND0 G Vm i)

/-- Mutual exclusion of `\mathcal{H}_0^i` and `\mathcal{H}_1^i`. -/
theorem not_eventND0_and_eventND1 (Vm : Finset V) (i : V) :
    ¬ (EventND0 G Vm i ∧ EventND1 G Vm i) :=
  fun ⟨h0, h1⟩ ↦ h1 h0

/-- Decomposition `\mathcal{H}_1^i = \bigcup_{j \in \mathcal{N}_i} \mathcal{H}_1^{ij}` linking
neighborhood detection to neighborhood localization. -/
theorem eventND1_iff_exists_neighbor_eventNL1 (Vm : Finset V) (i : V) :
    EventND1 G Vm i ↔ ∃ j ∈ G.neighborFinset i, EventNL1 Vm j := by
  classical
  simp [EventND1, EventNL1, Finset.not_disjoint_iff]

/-- Neighbor set of `i` after isolating `S`: `(G.neighborFinset i) \ S`. -/
theorem neighborFinset_isolateNeighbors [DecidableEq V] (i : V) (S : Finset V) :
    (isolateNeighbors G i S).neighborFinset i = G.neighborFinset i \ S := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, isolateNeighbors_adj, Finset.mem_sdiff]
  refine ⟨fun ⟨hadj, hnot⟩ ↦ ⟨hadj, fun hjS ↦ hnot (Or.inl ⟨trivial, hjS⟩)⟩,
    fun ⟨hadj, hjS⟩ ↦ ⟨hadj, ?_⟩⟩
  rintro (⟨_, h⟩ | ⟨rfl, _⟩)
  · exact hjS h
  · exact G.loopless.irrefl _ hadj

/-- Isolating `S` restores the attack-free neighborhood condition `EventND0` at agent `i` if and
only if `S` covers all malicious neighbors of `i` (`Fig. 1`). -/
theorem eventND0_isolateNeighbors_iff [DecidableEq V] (Vm : Finset V) (i : V) (S : Finset V) :
    EventND0 (isolateNeighbors G i S) Vm i ↔ G.neighborFinset i ∩ Vm ⊆ S := by
  rw [eventND0_iff, neighborFinset_isolateNeighbors, Finset.disjoint_left]
  simp only [Finset.mem_sdiff, Finset.subset_iff, Finset.mem_inter]
  exact ⟨fun h j ⟨hjN, hjV⟩ ↦ by_contra fun hjS ↦ h ⟨hjN, hjS⟩ hjV,
    fun h j ⟨hjN, hjS⟩ hjV ↦ hjS (h ⟨hjN, hjV⟩)⟩

end GraphEvents

end HypothesisEvents

/-! ### 2. Initial-State Prior Expectation Assumption -/

section InitialPriors

/-- Assumption 3: under probability measure `ℙ`, the expected initial states
at `t = 0` equal `\bar{\alpha}` for malicious agents `j ∈ Vm` and `\bar{\beta}` for trustworthy
agents `i ∈ Vt`, with `\bar{\alpha} \neq \bar{\beta}`. -/
def HasInitialStatePriors {Ω V : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {K d : ℕ} (Vt Vm : Finset V)
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (αBar βBar : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsProbabilityMeasure ℙ ∧
    (∀ k : Fin K, ∀ j ∈ Vm, ∫ ω, traj ω k 0 j ∂ℙ = αBar) ∧
    (∀ k : Fin K, ∀ i ∈ Vt, ∫ ω, traj ω k 0 i ∂ℙ = βBar) ∧
    αBar ≠ βBar

/-- Definitional unfolding of `HasInitialStatePriors`. -/
theorem hasInitialStatePriors_def {Ω V : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {K d : ℕ} (Vt Vm : Finset V)
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (αBar βBar : EuclideanSpace ℝ (Fin d)) :
    HasInitialStatePriors ℙ Vt Vm traj αBar βBar =
      (IsProbabilityMeasure ℙ ∧
        (∀ k : Fin K, ∀ j ∈ Vm, ∫ ω, traj ω k 0 j ∂ℙ = αBar) ∧
        (∀ k : Fin K, ∀ i ∈ Vt, ∫ ω, traj ω k 0 i ∂ℙ = βBar) ∧
        αBar ≠ βBar) := by
  unfold HasInitialStatePriors; rfl

@[simp, grind =]
theorem hasInitialStatePriors_iff {Ω V : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {K d : ℕ} (Vt Vm : Finset V)
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (αBar βBar : EuclideanSpace ℝ (Fin d)) :
    HasInitialStatePriors ℙ Vt Vm traj αBar βBar ↔
      IsProbabilityMeasure ℙ ∧
        (∀ k : Fin K, ∀ j ∈ Vm, ∫ ω, traj ω k 0 j ∂ℙ = αBar) ∧
        (∀ k : Fin K, ∀ i ∈ Vt, ∫ ω, traj ω k 0 i ∂ℙ = βBar) ∧
        αBar ≠ βBar := by
  unfold HasInitialStatePriors; rfl

end InitialPriors

/-! ### 3. Temporal Difference (TD) Detection and Localization Scores -/

section TemporalDifference

/-- Inner product `\mathbf{1}^\top \mathbf{v} = \sum_{m=1}^d v_m` with the all-ones vector in
`\mathbb{R}^d`. -/
noncomputable def allOnesInner {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin d, v m

/-- Definitional unfolding of `allOnesInner`. -/
theorem allOnesInner_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    allOnesInner v = ∑ m : Fin d, v m := by
  unfold allOnesInner; rfl

@[simp, grind =]
theorem allOnesInner_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    allOnesInner v = ∑ m : Fin d, v m := by
  unfold allOnesInner; rfl

theorem allOnesInner_zero {d : ℕ} : allOnesInner (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp

theorem allOnesInner_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    allOnesInner (u + v) = allOnesInner u + allOnesInner v := by
  simp [Finset.sum_add_distrib]

theorem allOnesInner_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    allOnesInner (u - v) = allOnesInner u - allOnesInner v := by
  simp [Finset.sum_sub_distrib]

theorem allOnesInner_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    allOnesInner (c • v) = c * allOnesInner v := by
  simp [Finset.mul_sum]

/-- `allOnesInner` equals the inner product `⟪allOnesVec, v⟫_ℝ` with `WithLp.toLp 2 (fun _ ↦ 1)`. -/
theorem allOnesInner_eq_inner {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    allOnesInner v = ⟪(WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)), v⟫_ℝ := by
  simp [PiLp.inner_apply]

private noncomputable def allOnesCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ))

private theorem allOnesCLM_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    allOnesCLM d v = allOnesInner v := by
  rw [allOnesInner_eq_inner]; rfl

/-- Temporal difference score `\xi_{ij}`:
`\xi_{ij} = \frac{1}{Kd} \sum_{k=1}^K \mathbf{1}^\top (\mathbf{x}_j^k(T) - \mathbf{x}_j^k(0))`. -/
noncomputable def tdScore {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V) : ℝ :=
  ((K : ℝ) * (d : ℝ))⁻¹ * ∑ k : Fin K, allOnesInner (traj k T j - traj k 0 j)

/-- Definitional unfolding of `tdScore`. -/
theorem tdScore_def {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V) :
    tdScore traj T j =
      ((K : ℝ) * (d : ℝ))⁻¹ * ∑ k : Fin K, allOnesInner (traj k T j - traj k 0 j) := by
  unfold tdScore; rfl

/-- Telescoping step-difference identity (Footnote 1 of Section III-A): `tdScore` equals the
averaged sum of single-step increments `\Delta_j^k(t) = \mathbf{x}_j^k(t+1) - \mathbf{x}_j^k(t)`
over `t = 0, \dots, T - 1`. -/
theorem tdScore_eq_sum_increments {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V) :
    tdScore traj T j =
      ((K : ℝ) * (d : ℝ))⁻¹ *
        ∑ k : Fin K, ∑ t ∈ Finset.range T,
          allOnesInner (traj k (t + 1) j - traj k t j) := by
  rw [tdScore_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : ∀ n : ℕ,
      allOnesInner (∑ t ∈ Finset.range n, (traj k (t + 1) j - traj k t j)) =
        ∑ t ∈ Finset.range n, allOnesInner (traj k (t + 1) j - traj k t j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, allOnesInner_add, ih]
  rw [← hlin T, Finset.sum_range_sub (fun t ↦ traj k t j) T]

/-- Translation invariance of `tdScore` under arbitrary per-instance vector shifts `c k`. -/
theorem tdScore_translate {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V) :
    tdScore (fun k t u ↦ traj k t u + c k) T j = tdScore traj T j := by
  simp [tdScore_def]

/-- Temporal difference NL localization metric `\hat{z}_{ij} = |\xi_{ij}|`. -/
noncomputable def tdLocalizeMetric {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V) : ℝ :=
  |tdScore traj T j|

/-- Definitional unfolding of `tdLocalizeMetric`. -/
theorem tdLocalizeMetric_def {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V) :
    tdLocalizeMetric traj T j = |tdScore traj T j| := by
  unfold tdLocalizeMetric; rfl

/-- Nonnegativity of `tdLocalizeMetric`. -/
theorem tdLocalizeMetric_nonneg {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V) :
    0 ≤ tdLocalizeMetric traj T j := by
  rw [tdLocalizeMetric_def]; exact abs_nonneg _

/-- TD detection decision rule: predicts attack (`true`, `\mathcal{H}_1^i`)
when `\hat{y}_i > \delta_{\mathrm{TD}}`. -/
noncomputable def tdDetectDecision (score δ : ℝ) : Bool := decide (δ < score)

/-- Definitional unfolding of `tdDetectDecision`. -/
theorem tdDetectDecision_def (score δ : ℝ) : tdDetectDecision score δ = decide (δ < score) := by
  unfold tdDetectDecision; rfl

@[simp, grind =]
theorem tdDetectDecision_eq_true_iff (score δ : ℝ) :
    tdDetectDecision score δ = true ↔ δ < score := by
  simp [tdDetectDecision_def]

/-- TD localization decision rule: predicts neighbor `j` is an attacker
(`true`, `\mathcal{H}_1^{ij}`) when `\hat{z}_{ij} < \epsilon_{\mathrm{TD}}`. -/
noncomputable def tdLocalizeDecision (score ε : ℝ) : Bool := decide (score < ε)

/-- Definitional unfolding of `tdLocalizeDecision`. -/
theorem tdLocalizeDecision_def (score ε : ℝ) : tdLocalizeDecision score ε = decide (score < ε) := by
  unfold tdLocalizeDecision; rfl

@[simp, grind =]
theorem tdLocalizeDecision_eq_true_iff (score ε : ℝ) :
    tdLocalizeDecision score ε = true ↔ score < ε := by
  simp [tdLocalizeDecision_def]

/-- Linearity of expectation for `tdScore` under integrable trajectories. -/
theorem integral_tdScore {Ω V : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) {K d : ℕ}
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (j : V)
    (hint : ∀ k : Fin K, Integrable (fun ω ↦ allOnesInner (traj ω k T j - traj ω k 0 j)) ℙ) :
    (∫ ω, tdScore (traj ω) T j ∂ℙ) =
      ((K : ℝ) * (d : ℝ))⁻¹ *
        ∑ k : Fin K, ∫ ω, allOnesInner (traj ω k T j - traj ω k 0 j) ∂ℙ := by
  simp only [tdScore_def]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ ↦ hint k)]

/-- Jensen lower bound on expected TD localization score:
`|\mathbb{E}[\xi_{ij}]| ≤ \mathbb{E}[\hat{z}_{ij}]`. -/
theorem abs_integral_tdScore_le_integral_tdLocalizeMetric {Ω V : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {K d : ℕ} (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (j : V) :
    |∫ ω, tdScore (traj ω) T j ∂ℙ| ≤ ∫ ω, tdLocalizeMetric (traj ω) T j ∂ℙ := by
  simpa only [tdLocalizeMetric_def, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (fun ω ↦ tdScore (traj ω) T j)

/-- Under Assumption 3, if agent `j`'s expected state at horizon `T` equals the
attack target mean `\bar{\alpha}` (`\mathbb{E}[\mathbf{x}_j^k(T)] = \bar{\alpha}`), then
`\mathbb{E}[\xi_{ij}] = 0` for a malicious agent `j ∈ Vm`, whereas
`\mathbb{E}[\xi_{ij}] = d^{-1} \mathbf{1}^\top (\bar{\alpha} - \bar{\beta})` for a trustworthy
agent `j ∈ Vt`. -/
theorem integral_tdScore_of_hasInitialStatePriors {Ω V : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {K d : ℕ} (hK : 0 < K) (Vt Vm : Finset V)
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (αBar βBar : EuclideanSpace ℝ (Fin d))
    (hpriors : HasInitialStatePriors ℙ Vt Vm traj αBar βBar)
    (T : ℕ) (j : V)
    (hsteady : ∀ k : Fin K, ∫ ω, traj ω k T j ∂ℙ = αBar)
    (hIntT : ∀ k : Fin K, Integrable (fun ω ↦ traj ω k T j) ℙ)
    (hInt0 : ∀ k : Fin K, Integrable (fun ω ↦ traj ω k 0 j) ℙ) :
    (j ∈ Vm → ∫ ω, tdScore (traj ω) T j ∂ℙ = 0) ∧
      (j ∈ Vt → ∫ ω, tdScore (traj ω) T j ∂ℙ = (d : ℝ)⁻¹ * allOnesInner (αBar - βBar)) := by
  have hint : ∀ k : Fin K,
      Integrable (fun ω ↦ allOnesInner (traj ω k T j - traj ω k 0 j)) ℙ := fun k ↦ by
    simp_rw [← allOnesCLM_apply]
    exact (allOnesCLM d).integrable_comp ((hIntT k).sub (hInt0 k))
  have hexpr : (∫ ω, tdScore (traj ω) T j ∂ℙ) =
      ((K : ℝ) * (d : ℝ))⁻¹ *
        ∑ k : Fin K, allOnesInner ((∫ ω, traj ω k T j ∂ℙ) - (∫ ω, traj ω k 0 j ∂ℙ)) := by
    rw [integral_tdScore ℙ traj T j hint]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm := (allOnesCLM d).integral_comp_comm ((hIntT k).sub (hInt0 k))
    simp_rw [← allOnesCLM_apply]
    rw [← integral_sub (hIntT k) (hInt0 k)]
    exact hcomm
  obtain ⟨_, hVm, hVt, _⟩ := hpriors
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [hexpr]
    simp [hsteady, hVm _ j hj]
  · rw [hexpr]
    have hsum :
        (∑ k : Fin K, allOnesInner ((∫ ω, traj ω k T j ∂ℙ) - (∫ ω, traj ω k 0 j ∂ℙ))) =
          (K : ℝ) * allOnesInner (αBar - βBar) := by
      simp_rw [hsteady, hVt _ j hj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    rw [hsum, mul_inv, mul_comm ((K : ℝ)⁻¹), mul_assoc, ← mul_assoc (K : ℝ)⁻¹,
      inv_mul_cancel₀ hKne, one_mul]

section GraphTD

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighborhood mean temporal difference score
`\overline{\xi}_i = \frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i} \xi_{ij}`. -/
noncomputable def tdMeanNeighborScore {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) : ℝ :=
  ((G.neighborFinset i).card : ℝ)⁻¹ * ∑ j ∈ G.neighborFinset i, tdScore traj T j

/-- Definitional unfolding of `tdMeanNeighborScore`. -/
theorem tdMeanNeighborScore_def {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    tdMeanNeighborScore G traj T i =
      ((G.neighborFinset i).card : ℝ)⁻¹ * ∑ j ∈ G.neighborFinset i, tdScore traj T j := by
  unfold tdMeanNeighborScore; rfl

/-- Temporal difference ND detection metric `\hat{y}_i`:
`\hat{y}_i = \frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i} |\xi_{ij} - \overline{\xi}_i|`. -/
noncomputable def tdDetectMetric {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) : ℝ :=
  ((G.neighborFinset i).card : ℝ)⁻¹ *
    ∑ j ∈ G.neighborFinset i, |tdScore traj T j - tdMeanNeighborScore G traj T i|

/-- Definitional unfolding of `tdDetectMetric`. -/
theorem tdDetectMetric_def {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    tdDetectMetric G traj T i =
      ((G.neighborFinset i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i, |tdScore traj T j - tdMeanNeighborScore G traj T i| := by
  unfold tdDetectMetric; rfl

/-- Nonnegativity of `tdDetectMetric`. -/
theorem tdDetectMetric_nonneg {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    0 ≤ tdDetectMetric G traj T i := by
  rw [tdDetectMetric_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Translation invariance of `tdDetectMetric` under per-instance shifts. -/
theorem tdDetectMetric_translate {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    tdDetectMetric G (fun k t u ↦ traj k t u + c k) T i = tdDetectMetric G traj T i := by
  simp only [tdDetectMetric_def, tdMeanNeighborScore_def, tdScore_translate]

/-- Vanishing characterization of `tdDetectMetric`: for a node with at least one neighbor,
`\hat{y}_i = 0` if and only if all neighbors of `i` share the same temporal score `\xi_{ij}`. -/
theorem tdDetectMetric_eq_zero_iff {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (hne : (G.neighborFinset i).Nonempty) :
    tdDetectMetric G traj T i = 0 ↔
      ∀ j ∈ G.neighborFinset i, tdScore traj T j = tdMeanNeighborScore G traj T i := by
  have hcard : ((G.neighborFinset i).card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hne.card_pos.ne')
  rw [tdDetectMetric_def, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact forall₂_congr fun _ _ ↦ abs_eq_zero.trans sub_eq_zero

/-- If all neighbors of `i` start at a common state `x₀ k` at `t = 0` and reach a common consensus
state `xT k` at `t = T`, then `\hat{y}_i = 0`. -/
theorem tdDetectMetric_eq_zero_of_consensus {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (x₀ xT : Fin K → EuclideanSpace ℝ (Fin d))
    (hinit : ∀ k : Fin K, ∀ j ∈ G.neighborFinset i, traj k 0 j = x₀ k)
    (hfinal : ∀ k : Fin K, ∀ j ∈ G.neighborFinset i, traj k T j = xT k) :
    tdDetectMetric G traj T i = 0 := by
  by_cases hne : (G.neighborFinset i).Nonempty
  · rw [tdDetectMetric_eq_zero_iff G traj T i hne]
    have hconst : ∀ j ∈ G.neighborFinset i,
        tdScore traj T j = ((K : ℝ) * (d : ℝ))⁻¹ * ∑ k : Fin K, allOnesInner (xT k - x₀ k) := by
      intro j hj
      rw [tdScore_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hfinal k j hj, hinit k j hj]
    have hcard : ((G.neighborFinset i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    intro j hj
    rw [tdMeanNeighborScore_def,
      Finset.sum_congr rfl (fun l hl ↦ hconst l hl), Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hcard, one_mul, hconst j hj]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [tdDetectMetric_def, hne]

/-- Jensen lower bound on expected TD detection metric:
`\frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i} |\mathbb{E}[\xi_{ij} - \overline{\xi}_i]|
≤ \mathbb{E}[\hat{y}_i]`. -/
theorem tdDetectMetric_integral_le_integral {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {K d : ℕ} (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (i : V)
    (hint : ∀ j ∈ G.neighborFinset i,
      Integrable (fun ω ↦ |tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i|) ℙ) :
    ((G.neighborFinset i).card : ℝ)⁻¹ *
      ∑ j ∈ G.neighborFinset i,
        |∫ ω, (tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i) ∂ℙ| ≤
        ∫ ω, tdDetectMetric G (traj ω) T i ∂ℙ := by
  simp only [tdDetectMetric_def]
  rw [integral_const_mul, integral_finsetSum _ hint]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm
      (fun ω ↦ tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i)

/-- Under the null hypothesis `\mathcal{H}_0^i` (`EventND0`), when all neighbors of agent `i`
evolve along identical trajectories (`traj ω k t j = traj ω k t j₀`), the expected TD detection
metric vanishes: `\mathbb{E}[\hat{y}_i] = 0`. -/
theorem integral_tdDetectMetric_eq_zero_of_eventND0 {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {K d : ℕ} (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (i j₀ : V)
    (hident : ∀ ω : Ω, ∀ j ∈ G.neighborFinset i, ∀ k : Fin K, ∀ t : ℕ,
      traj ω k t j = traj ω k t j₀) :
    ∫ ω, tdDetectMetric G (traj ω) T i ∂ℙ = 0 := by
  have hzero : ∀ ω : Ω, tdDetectMetric G (traj ω) T i = 0 := fun ω ↦
    tdDetectMetric_eq_zero_of_consensus G (traj ω) T i
      (fun k ↦ traj ω k 0 j₀) (fun k ↦ traj ω k T j₀)
      (fun k j hj ↦ hident ω j hj k 0) (fun k j hj ↦ hident ω j hj k T)
  simp [hzero]

/-- Under Assumption 3 and null hypothesis `\mathcal{H}_0^i` (`EventND0`),
when all neighbors of `i` converge in expectation to `\bar{\alpha}` at horizon `T`, every
neighbor `j ∈ \mathcal{N}_i` has zero expected score deviation
`\mathbb{E}[\xi_{ij} - \overline{\xi}_i] = 0`. -/
theorem integral_tdScore_sub_mean_eq_zero_of_eventND0 {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {K d : ℕ} (hK : 0 < K) [DecidableEq V] (part : AgentPartition V)
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (αBar βBar : EuclideanSpace ℝ (Fin d))
    (hpriors : HasInitialStatePriors ℙ part.trustworthy part.malicious traj αBar βBar)
    (T : ℕ) (i : V) (hND0 : EventND0 G part.malicious i)
    (hsteady : ∀ j ∈ G.neighborFinset i, ∀ k : Fin K, ∫ ω, traj ω k T j ∂ℙ = αBar)
    (hIntT : ∀ j ∈ G.neighborFinset i, ∀ k : Fin K, Integrable (fun ω ↦ traj ω k T j) ℙ)
    (hInt0 : ∀ j ∈ G.neighborFinset i, ∀ k : Fin K, Integrable (fun ω ↦ traj ω k 0 j) ℙ)
    {j : V} (hj : j ∈ G.neighborFinset i) :
    ∫ ω, (tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i) ∂ℙ = 0 := by
  have hint_score : ∀ l ∈ G.neighborFinset i, Integrable (fun ω ↦ tdScore (traj ω) T l) ℙ := by
    intro l hl
    simp only [tdScore_def]
    refine (MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_).const_mul _
    simp_rw [← allOnesCLM_apply]
    exact (allOnesCLM d).integrable_comp ((hIntT l hl k).sub (hInt0 l hl k))
  have hint_mean : Integrable (fun ω ↦ tdMeanNeighborScore G (traj ω) T i) ℙ := by
    simp only [tdMeanNeighborScore_def]
    exact (MeasureTheory.integrable_finsetSum _ hint_score).const_mul _
  have hmem_trust : ∀ l ∈ G.neighborFinset i, l ∈ part.trustworthy := fun l hl ↦ by
    have hnot_mal : l ∉ part.malicious :=
      Finset.disjoint_left.mp ((eventND0_iff G part.malicious i).mp hND0) hl
    have huniv : l ∈ part.trustworthy ∪ part.malicious := by
      rw [part.union_eq]; exact Finset.mem_univ l
    exact (Finset.mem_union.mp huniv).resolve_right hnot_mal
  have hscore_eq : ∀ l ∈ G.neighborFinset i,
      ∫ ω, tdScore (traj ω) T l ∂ℙ = (d : ℝ)⁻¹ * allOnesInner (αBar - βBar) := fun l hl ↦
    (integral_tdScore_of_hasInitialStatePriors ℙ hK part.trustworthy part.malicious traj αBar βBar
      hpriors T l (hsteady l hl) (hIntT l hl) (hInt0 l hl)).2 (hmem_trust l hl)
  have hmean_eq : ∫ ω, tdMeanNeighborScore G (traj ω) T i ∂ℙ =
      (d : ℝ)⁻¹ * allOnesInner (αBar - βBar) := by
    simp only [tdMeanNeighborScore_def]
    rw [integral_const_mul, integral_finsetSum _ hint_score]
    have hne : ((G.neighborFinset i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j, hj⟩).ne'
    rw [Finset.sum_congr rfl hscore_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  rw [integral_sub (hint_score j hj) hint_mean, hscore_eq j hj, hmean_eq, sub_self]

/-- Under Assumption 3, when all neighbors of `i` converge in expectation to
`\bar{\alpha}` at horizon `T` with `\mathbf{1}^\top(\bar{\alpha} - \bar{\beta}) \neq 0`, if
agent `i` has at least one trustworthy neighbor `j_t ∈ \mathcal{N}_i \cap \mathcal{V}_t` and at
least one malicious neighbor `j_m ∈ \mathcal{N}_i \cap \mathcal{V}_m`, then the expected TD
detection metric is strictly positive: `0 < \mathbb{E}[\hat{y}_i]`. -/
theorem integral_tdDetectMetric_pos_of_hasInitialStatePriors {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {K d : ℕ} (hK : 0 < K) (hd : 0 < d) (Vt Vm : Finset V)
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (αBar βBar : EuclideanSpace ℝ (Fin d))
    (hpriors : HasInitialStatePriors ℙ Vt Vm traj αBar βBar)
    (hne_inner : allOnesInner (αBar - βBar) ≠ 0)
    (T : ℕ) (i j_t j_m : V)
    (hjtN : j_t ∈ G.neighborFinset i) (hjtV : j_t ∈ Vt)
    (hjmN : j_m ∈ G.neighborFinset i) (hjmV : j_m ∈ Vm)
    (hsteady : ∀ j ∈ G.neighborFinset i, ∀ k : Fin K, ∫ ω, traj ω k T j ∂ℙ = αBar)
    (hIntT : ∀ j ∈ G.neighborFinset i, ∀ k : Fin K, Integrable (fun ω ↦ traj ω k T j) ℙ)
    (hInt0 : ∀ j ∈ G.neighborFinset i, ∀ k : Fin K, Integrable (fun ω ↦ traj ω k 0 j) ℙ) :
    0 < ∫ ω, tdDetectMetric G (traj ω) T i ∂ℙ := by
  have hint_score : ∀ j ∈ G.neighborFinset i, Integrable (fun ω ↦ tdScore (traj ω) T j) ℙ := by
    intro j hj
    simp only [tdScore_def]
    refine (MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_).const_mul _
    simp_rw [← allOnesCLM_apply]
    exact (allOnesCLM d).integrable_comp ((hIntT j hj k).sub (hInt0 j hj k))
  have hint_mean : Integrable (fun ω ↦ tdMeanNeighborScore G (traj ω) T i) ℙ := by
    simp only [tdMeanNeighborScore_def]
    exact (MeasureTheory.integrable_finsetSum _ hint_score).const_mul _
  have hint_abs : ∀ j ∈ G.neighborFinset i,
      Integrable (fun ω ↦ |tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i|) ℙ :=
    fun j hj ↦ ((hint_score j hj).sub hint_mean).norm
  have hEt : (∫ ω, tdScore (traj ω) T j_t ∂ℙ) = (d : ℝ)⁻¹ * allOnesInner (αBar - βBar) :=
    (integral_tdScore_of_hasInitialStatePriors ℙ hK Vt Vm traj αBar βBar hpriors T j_t
      (hsteady j_t hjtN) (hIntT j_t hjtN) (hInt0 j_t hjtN)).2 hjtV
  have hEm : (∫ ω, tdScore (traj ω) T j_m ∂ℙ) = 0 :=
    (integral_tdScore_of_hasInitialStatePriors ℙ hK Vt Vm traj αBar βBar hpriors T j_m
      (hsteady j_m hjmN) (hIntT j_m hjmN) (hInt0 j_m hjmN)).1 hjmV
  have hdne : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  have hEt_ne_Em : (∫ ω, tdScore (traj ω) T j_t ∂ℙ) ≠ ∫ ω, tdScore (traj ω) T j_m ∂ℙ := by
    rw [hEt, hEm]
    exact mul_ne_zero hdne hne_inner
  set μ := ∫ ω, tdMeanNeighborScore G (traj ω) T i ∂ℙ
  have hpos_term :
      0 < |∫ ω, (tdScore (traj ω) T j_t - tdMeanNeighborScore G (traj ω) T i) ∂ℙ| ∨
        0 < |∫ ω, (tdScore (traj ω) T j_m - tdMeanNeighborScore G (traj ω) T i) ∂ℙ| := by
    rw [integral_sub (hint_score j_t hjtN) hint_mean,
      integral_sub (hint_score j_m hjmN) hint_mean]
    by_contra hnot
    push Not at hnot
    have h1 : (∫ ω, tdScore (traj ω) T j_t ∂ℙ) - μ = 0 :=
      abs_eq_zero.mp (le_antisymm hnot.1 (abs_nonneg _))
    have h2 : (∫ ω, tdScore (traj ω) T j_m ∂ℙ) - μ = 0 :=
      abs_eq_zero.mp (le_antisymm hnot.2 (abs_nonneg _))
    exact hEt_ne_Em ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm)
  have hsum_pos :
      0 < ∑ j ∈ G.neighborFinset i,
        |∫ ω, (tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i) ∂ℙ| := by
    rcases hpos_term with ht | hm
    · exact lt_of_lt_of_le ht
        (Finset.single_le_sum
          (f := fun j ↦ |∫ ω, (tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i) ∂ℙ|)
          (fun _ _ ↦ abs_nonneg _) hjtN)
    · exact lt_of_lt_of_le hm
        (Finset.single_le_sum
          (f := fun j ↦ |∫ ω, (tdScore (traj ω) T j - tdMeanNeighborScore G (traj ω) T i) ∂ℙ|)
          (fun _ _ ↦ abs_nonneg _) hjmN)
  have hcard_pos : 0 < ((G.neighborFinset i).card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j_t, hjtN⟩))
  exact lt_of_lt_of_le (mul_pos hcard_pos hsum_pos)
    (tdDetectMetric_integral_le_integral (G := G) ℙ traj T i hint_abs)

end GraphTD

end TemporalDifference

end Papers.arxiv_2101_06917

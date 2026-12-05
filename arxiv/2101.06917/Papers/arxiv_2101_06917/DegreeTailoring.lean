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

public import Papers.arxiv_2101_06917.NeuralDetectors
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.HasLaw

/-!
# Tailor-Degree Network Adaptation and Mismatched Prior Scenarios

This module formalizes Section IV-C (`\label{sec: some_issues}`, `Fig. 3`) and
the irregular-degree adaptation used in Section V-C and Section V-F of Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scenario 1 (`|\mathcal{N}_i| > M`): sliding-window `M`-neighbor cover (`numTailorGroups`,
   `tailorWindowIndex`, `tailorGroupNbr`, `tailorGroupDetectDecision`,
   `tailorGroupLocalizeDecision`)**:
   divides `deg = |\mathcal{N}_i| > M` neighbors into `\lceil \mathrm{deg} / M \rceil`
   overlapping groups of exact size `M` (`Fig. 3` Scenario 1), proving injectivity within every
   group, complete coverage of all `deg` neighbors, and aggregated ND and NL decision rules.
2. **Scenario 2 (`|\mathcal{N}_i| < M`): self-score reference padding (`padFeatureVec`,
   `tdTailoredFeatureVec`, `sdTailoredFeatureVec`)**:
   reconstructs `M`-dimensional inputs by padding deficient entries with the monitoring agent's
   own score (`\xi_{ii}` for TDNN and `\chi_{ii}` for SDNN, `Fig. 3` Scenario 2), proving
   translation invariance and self-score conservation properties.
3. **Mismatched initial-state prior scenarios (`UniformBoxScenario`, `scenarioS0`–`scenarioS4`,
   `scenarioCoordMeasure`, `scenarioMeasure`)**:
   connects the five uniform hypercube test distributions `\mathcal{U}[a, b]^d` of Table 1
   (`S0`–`S4`) to genuine product uniform probability measures via
   `TauCeti.Probability.uniformMeasure` and `MeasureTheory.Measure.pi`, verifying their exact
   coordinate expectations (`0.5, 0.5, 0.5, 0.7, 0.3`), support widths (`1.0, 0.6, 1.4, 1.0, 1.0`),
   coordinate variances, variance ordering, and mean-separation gap relative to
   `\boldsymbol{\alpha} \sim \mathcal{U}[-0.5, 0.5]^d` (`\bar{\alpha} \neq \bar{\beta}`).

## Main declarations

- `Papers.arxiv_2101_06917.numTailorGroups`,
  `Papers.arxiv_2101_06917.tailorWindowIndex`,
  `Papers.arxiv_2101_06917.tailorGroupNbr`,
  `Papers.arxiv_2101_06917.tdTailorGroupFeatures`,
  `Papers.arxiv_2101_06917.sdTailorGroupFeatures`,
  `Papers.arxiv_2101_06917.tailorGroupDetectDecision`,
  `Papers.arxiv_2101_06917.tailorGroupLocalizeDecision`.
- `Papers.arxiv_2101_06917.padFeatureVec`,
  `Papers.arxiv_2101_06917.tdTailoredFeatureVec`,
  `Papers.arxiv_2101_06917.sdTailoredFeatureVec`.
- `Papers.arxiv_2101_06917.scenarioS0`,
  `Papers.arxiv_2101_06917.scenarioS1`,
  `Papers.arxiv_2101_06917.scenarioS2`,
  `Papers.arxiv_2101_06917.scenarioS3`,
  `Papers.arxiv_2101_06917.scenarioS4`,
  `Papers.arxiv_2101_06917.scenarioCoordMeasure`,
  `Papers.arxiv_2101_06917.scenarioMeasure`,
  `Papers.arxiv_2101_06917.scenarioMean_eq_integral`,
  `Papers.arxiv_2101_06917.scenarioVariance_eq_variance`,
  `Papers.arxiv_2101_06917.integral_coord_scenarioMeasure`,
  `Papers.arxiv_2101_06917.variance_coord_scenarioMeasure`,
  `Papers.arxiv_2101_06917.table1_scenarios_hasInitialStatePriors_mean_gap`.

## Source correspondence

- `\label{sec: some_issues}`, `Fig. 3` (Scenario 1, `|\mathcal{N}_i| > M`): `numTailorGroups`,
  `numTailorGroups_spec`, `tailorWindowIndex`, `tailorWindowIndex_injective`,
  `tailorWindowIndex_surjective`, `tailorGroupNbr`, `tailorGroupDetectDecision`,
  `tailorGroupLocalizeDecision`.
- `\label{sec: some_issues}`, `Fig. 3` (Scenario 2, `|\mathcal{N}_i| < M`): `padFeatureVec`,
  `tdTailoredFeatureVec`, `sdTailoredFeatureVec`, `tdTailoredFeatureVec_translate`,
  `sdTailoredFeatureVec_translate`.
- `\label{tab:1}`: `UniformBoxScenario`, `scenarioMean`, `scenarioWidth`, `scenarioVariance`,
  `scenarioS0`–`scenarioS4`, `scenarioCoordMeasure`, `scenarioMeasure`,
  `scenarioMean_eq_integral`, `scenarioVariance_eq_variance`, `integral_coord_scenarioMeasure`,
  `variance_coord_scenarioMeasure`, `table1_scenarios_mean_and_width`, `table1_variance_order`,
  `table1_mean_gap_order`, `table1_scenarios_hasInitialStatePriors_mean_gap`.

## Formalization notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2101_06917

/-! ### 1. Scenario 1 (`|\mathcal{N}_i| > M`): Overlapping `M`-Neighbor Cover (`Fig. 3`) -/

section HighDegreeTailoring

/-- Number of groups `\lceil \mathrm{deg} / M \rceil` used to cover `deg` neighbors with
windows of size `M`. -/
def numTailorGroups (deg M : ℕ) : ℕ :=
  (deg + M - 1) / M

/-- Definitional unfolding of `numTailorGroups`. -/
theorem numTailorGroups_def (deg M : ℕ) :
    numTailorGroups deg M = (deg + M - 1) / M := by
  unfold numTailorGroups; rfl

/-- Exact ceiling specification of `numTailorGroups` for `0 < M` and `0 < deg`:
`(numTailorGroups deg M - 1) * M < deg ≤ numTailorGroups deg M * M`. -/
theorem numTailorGroups_spec {deg M : ℕ} (hM : 0 < M) (hdeg : 0 < deg) :
    (numTailorGroups deg M - 1) * M < deg ∧ deg ≤ numTailorGroups deg M * M := by
  rw [numTailorGroups_def]
  have hmod := Nat.div_add_mod (deg + M - 1) M
  have hlt := Nat.mod_lt (deg + M - 1) hM
  have hpos : 1 ≤ (deg + M - 1) / M := Nat.div_pos (by omega) hM
  have hmul : ((deg + M - 1) / M - 1) * M + M = M * ((deg + M - 1) / M) := by
    calc ((deg + M - 1) / M - 1) * M + M
        = ((deg + M - 1) / M - 1 + 1) * M := by ring
      _ = ((deg + M - 1) / M) * M := by rw [Nat.sub_add_cancel hpos]
      _ = M * ((deg + M - 1) / M) := Nat.mul_comm _ _
  rw [Nat.mul_comm ((deg + M - 1) / M) M]
  constructor <;> omega

/-- When `M < deg`, at least two groups are formed (`2 ≤ numTailorGroups deg M`). -/
theorem two_le_numTailorGroups {deg M : ℕ} (hM : 0 < M) (hdeg : M < deg) :
    2 ≤ numTailorGroups deg M := by
  rw [numTailorGroups_def]
  exact (Nat.le_div_iff_mul_le hM).mpr (by omega)

/-- Index map for group `g : Fin (numTailorGroups deg M)` and slot `k : Fin M` into
`Fin deg` when `M < deg` (`Fig. 3` Scenario 1): consecutive blocks `[g * M, g * M + M)` with
the final group anchored at `deg - M` so every group has exact size `M`. -/
def tailorWindowIndex (deg M : ℕ) (hdeg : M < deg)
    (g : Fin (numTailorGroups deg M)) (k : Fin M) : Fin deg :=
  ⟨min (g.val * M) (deg - M) + k.val, by
    have hk : k.val < M := k.isLt
    have hmin : min (g.val * M) (deg - M) ≤ deg - M := min_le_right _ _
    omega⟩

/-- Definitional unfolding of `tailorWindowIndex`. -/
@[simp, grind =]
theorem tailorWindowIndex_val (deg M : ℕ) (hdeg : M < deg)
    (g : Fin (numTailorGroups deg M)) (k : Fin M) :
    (tailorWindowIndex deg M hdeg g k).val = min (g.val * M) (deg - M) + k.val := by
  unfold tailorWindowIndex; rfl

/-- Within each group `g`, all `M` neighbor slots are pairwise distinct. -/
theorem tailorWindowIndex_injective (deg M : ℕ) (hdeg : M < deg)
    (g : Fin (numTailorGroups deg M)) :
    Function.Injective (tailorWindowIndex deg M hdeg g) := by
  intro k₁ k₂ h
  have hv := congrArg Fin.val h
  simp only [tailorWindowIndex_val, add_right_inj] at hv
  exact Fin.ext hv

/-- Complete neighbor coverage (`Fig. 3` Scenario 1): every neighbor index `idx : Fin deg`
belongs to at least one `M`-element group `g`. -/
theorem tailorWindowIndex_surjective (deg M : ℕ) (hM : 0 < M) (hdeg : M < deg)
    (idx : Fin deg) :
    ∃ (g : Fin (numTailorGroups deg M)) (k : Fin M),
      tailorWindowIndex deg M hdeg g k = idx := by
  by_cases hlt : idx.val < deg - M
  · have hg_lt : idx.val / M < numTailorGroups deg M := by
      rw [numTailorGroups_def]
      have hdiv_le : idx.val / M ≤ (deg - M - 1) / M := Nat.div_le_div_right (by omega)
      have h1 : (deg - M - 1) / M + 1 = (deg - 1) / M := by
        have hstep : deg - 1 = (deg - M - 1) + M := by omega
        rw [hstep, Nat.add_div_right _ hM]
      have h2 : (deg - 1) / M < (deg + M - 1) / M := by
        have hstep : deg + M - 1 = (deg - 1) + M := by omega
        rw [hstep, Nat.add_div_right _ hM]
        omega
      omega
    refine ⟨⟨idx.val / M, hg_lt⟩, ⟨idx.val % M, Nat.mod_lt _ hM⟩, Fin.ext ?_⟩
    simp only [tailorWindowIndex_val]
    have hmul_le : (idx.val / M) * M ≤ idx.val := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le idx.val M
    rw [min_eq_left (by omega)]
    have hdm := Nat.div_add_mod idx.val M
    rw [Nat.mul_comm] at hdm
    omega
  · have h2le : 2 ≤ numTailorGroups deg M := two_le_numTailorGroups hM hdeg
    have hg_lt : numTailorGroups deg M - 1 < numTailorGroups deg M := by omega
    refine ⟨⟨numTailorGroups deg M - 1, hg_lt⟩, ⟨idx.val - (deg - M), by omega⟩, Fin.ext ?_⟩
    simp only [tailorWindowIndex_val]
    have hspec := (numTailorGroups_spec hM (by omega : 0 < deg)).2
    have hge : deg - M ≤ (numTailorGroups deg M - 1) * M := by
      have hmul : (numTailorGroups deg M - 1) * M + M = numTailorGroups deg M * M := by
        calc (numTailorGroups deg M - 1) * M + M
            = (numTailorGroups deg M - 1 + 1) * M := by ring
          _ = numTailorGroups deg M * M := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [min_eq_right hge]
    omega

/-- Neighbor slot map `Fin M → V` for group `g` extracted from a degree-`deg` neighbor list
`nbr : Fin deg → V`. -/
def tailorGroupNbr {V : Type*} (deg M : ℕ) (hdeg : M < deg)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) : Fin M → V :=
  fun k ↦ nbr (tailorWindowIndex deg M hdeg g k)

/-- Definitional unfolding of `tailorGroupNbr`. -/
theorem tailorGroupNbr_def {V : Type*} (deg M : ℕ) (hdeg : M < deg)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) :
    tailorGroupNbr deg M hdeg nbr g = fun k ↦ nbr (tailorWindowIndex deg M hdeg g k) := by
  unfold tailorGroupNbr; rfl

@[simp, grind =]
theorem tailorGroupNbr_apply {V : Type*} (deg M : ℕ) (hdeg : M < deg)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) (k : Fin M) :
    tailorGroupNbr deg M hdeg nbr g k = nbr (tailorWindowIndex deg M hdeg g k) := by
  unfold tailorGroupNbr; rfl

/-- If `nbr : Fin deg → V` enumerates distinct neighbors, then every tailored group
`tailorGroupNbr deg M hdeg nbr g` also consists of `M` distinct vertices. -/
theorem tailorGroupNbr_injective {V : Type*} (deg M : ℕ) (hdeg : M < deg)
    {nbr : Fin deg → V} (hnbr : Function.Injective nbr) (g : Fin (numTailorGroups deg M)) :
    Function.Injective (tailorGroupNbr deg M hdeg nbr g) := by
  rw [tailorGroupNbr_def]
  exact hnbr.comp (tailorWindowIndex_injective deg M hdeg g)

/-- TDNN `M`-dimensional feature vector extracted for tailored neighbor group `g` (`Fig. 3`
Scenario 1). -/
noncomputable def tdTailorGroupFeatures {V : Type*} {K d : ℕ} (deg M : ℕ) (hdeg : M < deg)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) : Fin M → ℝ :=
  tdFeatureVec traj T (tailorGroupNbr deg M hdeg nbr g)

/-- Definitional unfolding of `tdTailorGroupFeatures`. -/
theorem tdTailorGroupFeatures_def {V : Type*} {K d : ℕ} (deg M : ℕ) (hdeg : M < deg)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) :
    tdTailorGroupFeatures deg M hdeg traj T nbr g =
      tdFeatureVec traj T (tailorGroupNbr deg M hdeg nbr g) := by
  unfold tdTailorGroupFeatures; rfl

/-- Translation invariance of `tdTailorGroupFeatures`. -/
theorem tdTailorGroupFeatures_translate {V : Type*} {K d : ℕ} (deg M : ℕ) (hdeg : M < deg)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) :
    tdTailorGroupFeatures deg M hdeg (fun k t u ↦ traj k t u + c k) T nbr g =
      tdTailorGroupFeatures deg M hdeg traj T nbr g := by
  simp only [tdTailorGroupFeatures_def, tdFeatureVec_translate]

/-- SDNN `M`-dimensional feature vector extracted for tailored neighbor group `g` (`Fig. 3`
Scenario 1). -/
noncomputable def sdTailorGroupFeatures {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d : ℕ} (deg M : ℕ) (hdeg : M < deg)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) : Fin M → ℝ :=
  sdFeatureVec G traj T i (tailorGroupNbr deg M hdeg nbr g)

/-- Definitional unfolding of `sdTailorGroupFeatures`. -/
theorem sdTailorGroupFeatures_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d : ℕ} (deg M : ℕ) (hdeg : M < deg)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) :
    sdTailorGroupFeatures G deg M hdeg traj T i nbr g =
      sdFeatureVec G traj T i (tailorGroupNbr deg M hdeg nbr g) := by
  unfold sdTailorGroupFeatures; rfl

/-- Translation invariance of `sdTailorGroupFeatures`. -/
theorem sdTailorGroupFeatures_translate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d : ℕ} (deg M : ℕ) (hdeg : M < deg)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin deg → V) (g : Fin (numTailorGroups deg M)) :
    sdTailorGroupFeatures G deg M hdeg (fun k t u ↦ traj k t u + c k t) T i nbr g =
      sdTailorGroupFeatures G deg M hdeg traj T i nbr g := by
  simp only [sdTailorGroupFeatures_def, sdFeatureVec_translate]

/-- Aggregated ND detection across all `\lceil \mathrm{deg} / M \rceil` tailored groups:
flags an attack (`true`) iff at least one `M`-neighbor window triggers `nnDetectDecision`. -/
noncomputable def tailorGroupDetectDecision (deg M : ℕ)
    (groupScores : Fin (numTailorGroups deg M) → Fin M → ℝ)
    (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : net.inDim = M) (hout : net.outDim = 1)
    (δ : ℝ) : Bool :=
  decide (∃ g : Fin (numTailorGroups deg M),
    nnDetectDecision (nnDetectScore net σ hin hout (groupScores g)) δ = true)

/-- Definitional unfolding of `tailorGroupDetectDecision`. -/
theorem tailorGroupDetectDecision_def (deg M : ℕ)
    (groupScores : Fin (numTailorGroups deg M) → Fin M → ℝ)
    (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : net.inDim = M) (hout : net.outDim = 1)
    (δ : ℝ) :
    tailorGroupDetectDecision deg M groupScores net σ hin hout δ =
      decide (∃ g : Fin (numTailorGroups deg M),
        nnDetectDecision (nnDetectScore net σ hin hout (groupScores g)) δ = true) := by
  unfold tailorGroupDetectDecision; rfl

/-- Equivalence characterization of `tailorGroupDetectDecision = true`. -/
@[simp, grind =]
theorem tailorGroupDetectDecision_eq_true_iff (deg M : ℕ)
    (groupScores : Fin (numTailorGroups deg M) → Fin M → ℝ)
    (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : net.inDim = M) (hout : net.outDim = 1)
    (δ : ℝ) :
    tailorGroupDetectDecision deg M groupScores net σ hin hout δ = true ↔
      ∃ g : Fin (numTailorGroups deg M),
        nnDetectDecision (nnDetectScore net σ hin hout (groupScores g)) δ = true := by
  simp [tailorGroupDetectDecision_def]

/-- Aggregated NL localization decision across all `\lceil \mathrm{deg} / M \rceil` tailored
groups (`Fig. 3` Scenario 1, Section IV-C): flags neighbor `idx : Fin deg` as an attacker
(`true`) iff some `M`-neighbor group `g` and slot `k` covering `idx` triggers
`nnLocalizeDecision`. -/
noncomputable def tailorGroupLocalizeDecision (deg M : ℕ) (hdeg : M < deg)
    (groupScores : Fin (numTailorGroups deg M) → Fin M → ℝ)
    (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : net.inDim = M) (hout : net.outDim = M)
    (ε : ℝ) (idx : Fin deg) : Bool :=
  decide (∃ (g : Fin (numTailorGroups deg M)) (k : Fin M),
    tailorWindowIndex deg M hdeg g k = idx ∧
      nnLocalizeDecision (nnLocalizeVec net σ hin hout (groupScores g)) ε k = true)

/-- Definitional unfolding of `tailorGroupLocalizeDecision`. -/
theorem tailorGroupLocalizeDecision_def (deg M : ℕ) (hdeg : M < deg)
    (groupScores : Fin (numTailorGroups deg M) → Fin M → ℝ)
    (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : net.inDim = M) (hout : net.outDim = M)
    (ε : ℝ) (idx : Fin deg) :
    tailorGroupLocalizeDecision deg M hdeg groupScores net σ hin hout ε idx =
      decide (∃ (g : Fin (numTailorGroups deg M)) (k : Fin M),
        tailorWindowIndex deg M hdeg g k = idx ∧
          nnLocalizeDecision (nnLocalizeVec net σ hin hout (groupScores g)) ε k = true) := by
  unfold tailorGroupLocalizeDecision; rfl

/-- Equivalence characterization of `tailorGroupLocalizeDecision = true`. -/
@[simp, grind =]
theorem tailorGroupLocalizeDecision_eq_true_iff (deg M : ℕ) (hdeg : M < deg)
    (groupScores : Fin (numTailorGroups deg M) → Fin M → ℝ)
    (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : net.inDim = M) (hout : net.outDim = M)
    (ε : ℝ) (idx : Fin deg) :
    tailorGroupLocalizeDecision deg M hdeg groupScores net σ hin hout ε idx = true ↔
      ∃ (g : Fin (numTailorGroups deg M)) (k : Fin M),
        tailorWindowIndex deg M hdeg g k = idx ∧
          nnLocalizeDecision (nnLocalizeVec net σ hin hout (groupScores g)) ε k = true := by
  simp [tailorGroupLocalizeDecision_def]

end HighDegreeTailoring

/-! ### 2. Scenario 2 (`|\mathcal{N}_i| < M`): Self-Score Reference Padding (`Fig. 3`) -/

section LowDegreeTailoring

/-- Pads a length-`deg` score vector to length `M` by repeating a reference value
`refVal` in the `M - deg` deficient slots (`Fig. 3` Scenario 2). -/
def padFeatureVec {deg : ℕ} (M : ℕ) (scores : Fin deg → ℝ) (refVal : ℝ) :
    Fin M → ℝ :=
  fun m ↦ if h : m.val < deg then scores ⟨m.val, h⟩ else refVal

/-- Definitional unfolding of `padFeatureVec`. -/
theorem padFeatureVec_def {deg : ℕ} (M : ℕ) (scores : Fin deg → ℝ) (refVal : ℝ) :
    padFeatureVec M scores refVal =
      fun m ↦ if h : m.val < deg then scores ⟨m.val, h⟩ else refVal := by
  unfold padFeatureVec; rfl

@[simp, grind =]
theorem padFeatureVec_of_lt {deg M : ℕ} (scores : Fin deg → ℝ) (refVal : ℝ)
    (m : Fin M) (hm : m.val < deg) :
    padFeatureVec M scores refVal m = scores ⟨m.val, hm⟩ := by
  simp [padFeatureVec_def, hm]

@[simp, grind =]
theorem padFeatureVec_of_ge {deg M : ℕ} (scores : Fin deg → ℝ) (refVal : ℝ)
    (m : Fin M) (hm : deg ≤ m.val) :
    padFeatureVec M scores refVal m = refVal := by
  have hnot : ¬ m.val < deg := not_lt.mpr hm
  simp [padFeatureVec_def, hnot]

/-- When `deg < M`, every original coordinate `j : Fin deg` is preserved in the prefix of
`padFeatureVec`. -/
theorem padFeatureVec_castLT {deg M : ℕ} (hdeg : deg < M) (scores : Fin deg → ℝ) (refVal : ℝ)
    (j : Fin deg) :
    padFeatureVec M scores refVal (j.castLT (lt_trans j.isLt hdeg)) = scores j := by
  simp [padFeatureVec_of_lt]

/-- Tailored TDNN input vector for a low-degree agent (`|\mathcal{N}_i| = deg < M`, Section IV-C):
`[\xi_{i1}, \dots, \xi_{i\,\mathrm{deg}}, \xi_{ii}, \dots, \xi_{ii}]^\top`, using agent `i`'s
self temporal-difference score `\xi_{ii} = \mathrm{tdScore}\ \mathrm{traj}\ T\ i` as the
reference value. -/
noncomputable def tdTailoredFeatureVec {V : Type*} {K d deg : ℕ} (M : ℕ)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin deg → V) : Fin M → ℝ :=
  padFeatureVec M (tdFeatureVec traj T nbr) (tdScore traj T i)

/-- Definitional unfolding of `tdTailoredFeatureVec`. -/
theorem tdTailoredFeatureVec_def {V : Type*} {K d deg : ℕ} (M : ℕ)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin deg → V) :
    tdTailoredFeatureVec M traj T i nbr =
      padFeatureVec M (tdFeatureVec traj T nbr) (tdScore traj T i) := by
  unfold tdTailoredFeatureVec; rfl

/-- Translation invariance of `tdTailoredFeatureVec` under per-instance shifts `c k`. -/
theorem tdTailoredFeatureVec_translate {V : Type*} {K d deg : ℕ} (M : ℕ)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) (nbr : Fin deg → V) :
    tdTailoredFeatureVec M (fun k t u ↦ traj k t u + c k) T i nbr =
      tdTailoredFeatureVec M traj T i nbr := by
  simp only [tdTailoredFeatureVec_def, tdFeatureVec_translate, tdScore_translate]

/-- When agent `i`'s initial and final states coincide across all `K` instances, its self
reference score `\xi_{ii}` vanishes. -/
theorem tdScore_self_eq_zero_of_static {V : Type*} {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (hstat : ∀ k : Fin K, traj k T i = traj k 0 i) :
    tdScore traj T i = 0 := by
  simp [tdScore_def, hstat]

/-- Tailored SDNN input vector for a low-degree agent (`|\mathcal{N}_i| = deg < M`, Section IV-C):
`[\chi_{i1}, \dots, \chi_{i\,\mathrm{deg}}, \chi_{ii}, \dots, \chi_{ii}]^\top`, using agent `i`'s
self spatial-difference score `\chi_{ii} = \mathrm{sdScore}\ G\ \mathrm{traj}\ T\ i\ i` as the
reference value. -/
noncomputable def sdTailoredFeatureVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d deg : ℕ} (M : ℕ)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin deg → V) : Fin M → ℝ :=
  padFeatureVec M (sdFeatureVec G traj T i nbr) (sdScore G traj T i i)

/-- Definitional unfolding of `sdTailoredFeatureVec`. -/
theorem sdTailoredFeatureVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d deg : ℕ} (M : ℕ)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (nbr : Fin deg → V) :
    sdTailoredFeatureVec G M traj T i nbr =
      padFeatureVec M (sdFeatureVec G traj T i nbr) (sdScore G traj T i i) := by
  unfold sdTailoredFeatureVec; rfl

/-- Translation invariance of `sdTailoredFeatureVec` under per-instance time-dependent shifts
`c k t`. -/
theorem sdTailoredFeatureVec_translate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d deg : ℕ} (M : ℕ)
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) (nbr : Fin deg → V) :
    sdTailoredFeatureVec G M (fun k t u ↦ traj k t u + c k t) T i nbr =
      sdTailoredFeatureVec G M traj T i nbr := by
  simp only [sdTailoredFeatureVec_def, sdFeatureVec_translate, sdScore_translate]

/-- The SDNN self reference score `\chi_{ii}` equals the negative sum of neighbor scores:
`\chi_{ii} = -\sum_{j \in \mathcal{N}_i} \chi_{ij}`. -/
theorem sdScore_self_eq_neg_sum_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    sdScore G traj T i i = - ∑ j ∈ G.neighborFinset i, sdScore G traj T i j := by
  linarith [sdScore_self_add_sum_neighbors G traj T i]

end LowDegreeTailoring

/-! ### 3. Mismatched Prior Test Scenarios (`Table 1`) -/

section MismatchedPriors

/-- Coordinate mean `\mathbb{E}[\beta_m] = (\mathrm{low} + \mathrm{high}) / 2` of
`UniformBoxScenario`. -/
noncomputable def scenarioMean (s : UniformBoxScenario) : ℝ :=
  (s.low + s.high) / 2

/-- Definitional unfolding of `scenarioMean`. -/
theorem scenarioMean_def (s : UniformBoxScenario) :
    scenarioMean s = (s.low + s.high) / 2 := by
  unfold scenarioMean; rfl

/-- Support width (`Deviation` column in `\label{tab:1}`): `\mathrm{high} - \mathrm{low}`. -/
def scenarioWidth (s : UniformBoxScenario) : ℝ :=
  s.high - s.low

/-- Definitional unfolding of `scenarioWidth`. -/
theorem scenarioWidth_def (s : UniformBoxScenario) :
    scenarioWidth s = s.high - s.low := by
  unfold scenarioWidth; rfl

/-- Coordinate variance `\mathrm{Var}(\beta_m) = (\mathrm{high} - \mathrm{low})^2 / 12` of
`UniformBoxScenario`. -/
noncomputable def scenarioVariance (s : UniformBoxScenario) : ℝ :=
  (s.high - s.low) ^ 2 / 12

/-- Definitional unfolding of `scenarioVariance`. -/
theorem scenarioVariance_def (s : UniformBoxScenario) :
    scenarioVariance s = (s.high - s.low) ^ 2 / 12 := by
  unfold scenarioVariance; rfl

theorem scenarioWidth_pos (s : UniformBoxScenario) : 0 < scenarioWidth s := by
  rw [scenarioWidth_def]
  exact sub_pos.mpr s.low_lt_high

theorem scenarioVariance_pos (s : UniformBoxScenario) : 0 < scenarioVariance s := by
  rw [scenarioVariance_def]
  have hw := scenarioWidth_pos s
  rw [scenarioWidth_def] at hw
  positivity

/-- One-dimensional coordinate uniform probability measure `\mathcal{U}[\mathrm{low},
\mathrm{high}]` associated with `s : UniformBoxScenario`. -/
noncomputable def scenarioCoordMeasure (s : UniformBoxScenario) : MeasureTheory.Measure ℝ :=
  TauCeti.Probability.uniformMeasure s.low s.high

/-- Definitional unfolding of `scenarioCoordMeasure`. -/
theorem scenarioCoordMeasure_def (s : UniformBoxScenario) :
    scenarioCoordMeasure s = TauCeti.Probability.uniformMeasure s.low s.high := by
  unfold scenarioCoordMeasure; rfl

/-- Every `scenarioCoordMeasure s` is a probability measure. -/
theorem isProbabilityMeasure_scenarioCoordMeasure (s : UniformBoxScenario) :
    MeasureTheory.IsProbabilityMeasure (scenarioCoordMeasure s) := by
  rw [scenarioCoordMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure s.low_lt_high

/-- Product uniform measure `\mathcal{U}[\mathrm{low}, \mathrm{high}]^d` on `Fin d → ℝ`
associated with `s : UniformBoxScenario`. -/
noncomputable def scenarioMeasure (s : UniformBoxScenario) (d : ℕ) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi fun _ ↦ scenarioCoordMeasure s

/-- Definitional unfolding of `scenarioMeasure`. -/
theorem scenarioMeasure_def (s : UniformBoxScenario) (d : ℕ) :
    scenarioMeasure s d = MeasureTheory.Measure.pi fun _ ↦ scenarioCoordMeasure s := by
  unfold scenarioMeasure; rfl

/-- Every `scenarioMeasure s d` is a probability measure. -/
theorem isProbabilityMeasure_scenarioMeasure (s : UniformBoxScenario) (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (scenarioMeasure s d) := by
  rw [scenarioMeasure_def]
  have := isProbabilityMeasure_scenarioCoordMeasure s
  infer_instance

/-- `scenarioMean s` equals the expectation `\int x \,\mathrm{d}\mathcal{U}[a, b]` under
`scenarioCoordMeasure s`. -/
theorem scenarioMean_eq_integral (s : UniformBoxScenario) :
    scenarioMean s = ∫ x, x ∂(scenarioCoordMeasure s) := by
  rw [scenarioMean_def, scenarioCoordMeasure_def,
    TauCeti.Probability.integral_id_uniformMeasure s.low_lt_high]

/-- `scenarioVariance s` equals `ProbabilityTheory.variance id (scenarioCoordMeasure s)`. -/
theorem scenarioVariance_eq_variance (s : UniformBoxScenario) :
    scenarioVariance s = ProbabilityTheory.variance id (scenarioCoordMeasure s) := by
  rw [scenarioVariance_def, scenarioCoordMeasure_def,
    TauCeti.Probability.variance_id_uniformMeasure s.low_lt_high]

/-- Every coordinate projection `x ↦ x m` under the product uniform measure `scenarioMeasure s d`
has expectation `scenarioMean s`. -/
theorem integral_coord_scenarioMeasure (s : UniformBoxScenario) (d : ℕ) (m : Fin d) :
    ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure s d) = scenarioMean s := by
  have := isProbabilityMeasure_scenarioCoordMeasure s
  have hmp : MeasureTheory.MeasurePreserving (fun x : Fin d → ℝ ↦ x m)
      (scenarioMeasure s d) (scenarioCoordMeasure s) := by
    rw [scenarioMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ scenarioCoordMeasure s) m
  have hint : ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure s d) =
      ∫ y, y ∂(scenarioCoordMeasure s) :=
    hmp.hasLaw.integral_comp (f := id) aestronglyMeasurable_id
  rw [hint, ← scenarioMean_eq_integral]

/-- Every coordinate projection `x ↦ x m` under the product uniform measure `scenarioMeasure s d`
has variance `scenarioVariance s`. -/
theorem variance_coord_scenarioMeasure (s : UniformBoxScenario) (d : ℕ) (m : Fin d) :
    ProbabilityTheory.variance (fun x : Fin d → ℝ ↦ x m) (scenarioMeasure s d) =
      scenarioVariance s := by
  have := isProbabilityMeasure_scenarioCoordMeasure s
  have hmp : MeasureTheory.MeasurePreserving (fun x : Fin d → ℝ ↦ x m)
      (scenarioMeasure s d) (scenarioCoordMeasure s) := by
    rw [scenarioMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ scenarioCoordMeasure s) m
  rw [hmp.hasLaw.variance_eq, ← scenarioVariance_eq_variance]

/-- Baseline training scenario `S0`: `\boldsymbol{\beta} \sim
\mathcal{U}[0.0, 1.0]^d` (Mean `0.5`, Deviation `1.0`). -/
def scenarioS0 : UniformBoxScenario where
  low := 0
  high := 1
  low_lt_high := by norm_num

/-- Definitional unfolding of `scenarioS0`. -/
theorem scenarioS0_def : scenarioS0 = ⟨0, 1, by norm_num⟩ := by
  unfold scenarioS0; rfl

/-- Reduced-deviation test scenario `S1`: `\boldsymbol{\beta} \sim
\mathcal{U}[0.2, 0.8]^d` (Mean `0.5`, Deviation `0.6`). -/
noncomputable def scenarioS1 : UniformBoxScenario where
  low := 2 / 10
  high := 8 / 10
  low_lt_high := by norm_num

/-- Definitional unfolding of `scenarioS1`. -/
theorem scenarioS1_def : scenarioS1 = ⟨2 / 10, 8 / 10, by norm_num⟩ := by
  unfold scenarioS1; rfl

/-- Increased-deviation test scenario `S2`: `\boldsymbol{\beta} \sim
\mathcal{U}[-0.2, 1.2]^d` (Mean `0.5`, Deviation `1.4`). -/
noncomputable def scenarioS2 : UniformBoxScenario where
  low := -(2 / 10)
  high := 12 / 10
  low_lt_high := by norm_num

/-- Definitional unfolding of `scenarioS2`. -/
theorem scenarioS2_def : scenarioS2 = ⟨-(2 / 10), 12 / 10, by norm_num⟩ := by
  unfold scenarioS2; rfl

/-- Upward-shifted-mean test scenario `S3`: `\boldsymbol{\beta} \sim
\mathcal{U}[0.2, 1.2]^d` (Mean `0.7`, Deviation `1.0`). -/
noncomputable def scenarioS3 : UniformBoxScenario where
  low := 2 / 10
  high := 12 / 10
  low_lt_high := by norm_num

/-- Definitional unfolding of `scenarioS3`. -/
theorem scenarioS3_def : scenarioS3 = ⟨2 / 10, 12 / 10, by norm_num⟩ := by
  unfold scenarioS3; rfl

/-- Downward-shifted-mean test scenario `S4`: `\boldsymbol{\beta} \sim
\mathcal{U}[-0.2, 0.8]^d` (Mean `0.3`, Deviation `1.0`). -/
noncomputable def scenarioS4 : UniformBoxScenario where
  low := -(2 / 10)
  high := 8 / 10
  low_lt_high := by norm_num

/-- Definitional unfolding of `scenarioS4`. -/
theorem scenarioS4_def : scenarioS4 = ⟨-(2 / 10), 8 / 10, by norm_num⟩ := by
  unfold scenarioS4; rfl

/-- Exact Table 1 mean and deviation values for scenarios `S0`–`S4`. -/
theorem table1_scenarios_mean_and_width :
    (scenarioMean scenarioS0 = 1 / 2 ∧ scenarioWidth scenarioS0 = 1) ∧
    (scenarioMean scenarioS1 = 1 / 2 ∧ scenarioWidth scenarioS1 = 3 / 5) ∧
    (scenarioMean scenarioS2 = 1 / 2 ∧ scenarioWidth scenarioS2 = 7 / 5) ∧
    (scenarioMean scenarioS3 = 7 / 10 ∧ scenarioWidth scenarioS3 = 1) ∧
    (scenarioMean scenarioS4 = 3 / 10 ∧ scenarioWidth scenarioS4 = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [scenarioMean_def, scenarioWidth_def,
      scenarioS0_def, scenarioS1_def, scenarioS2_def, scenarioS3_def, scenarioS4_def] <;>
    norm_num

/-- Variance ordering across the equal-mean scenarios `S1`, `S0`, `S2` (Section V-D):
`\mathrm{Var}(S1) < \mathrm{Var}(S0) < \mathrm{Var}(S2)`. -/
theorem table1_variance_order :
    scenarioVariance scenarioS1 < scenarioVariance scenarioS0 ∧
      scenarioVariance scenarioS0 < scenarioVariance scenarioS2 := by
  constructor <;>
    simp [scenarioVariance_def, scenarioS0_def, scenarioS1_def, scenarioS2_def] <;>
    norm_num

/-- Mean-separation ordering relative to `\mathbb{E}[\boldsymbol{\alpha}] = \mathbf{0}`
(`\boldsymbol{\alpha} \sim \mathcal{U}[-0.5, 0.5]^d`, Section V-D):
`|\mathbb{E}[S4] - 0| < |\mathbb{E}[S0] - 0| < |\mathbb{E}[S3] - 0|`. -/
theorem table1_mean_gap_order :
    |scenarioMean scenarioS4 - 0| < |scenarioMean scenarioS0 - 0| ∧
      |scenarioMean scenarioS0 - 0| < |scenarioMean scenarioS3 - 0| := by
  have hm := table1_scenarios_mean_and_width
  rw [hm.1.1, hm.2.2.2.1.1, hm.2.2.2.2.1]
  norm_num

/-- Connection between Table 1 scenarios `S0`, `S3`, `S4` and Assumption 3
(`\bar{\alpha} \neq \bar{\beta}`) for `\boldsymbol{\alpha} \sim
\mathcal{U}[-0.5, 0.5]^d`: every coordinate expectation under `\mathcal{U}[-0.5, 0.5]^d` vanishes,
whereas the coordinate expectations of `S0`, `S3`, and `S4` (`0.5`, `0.7`, `0.3`) are all
strictly distinct from `0` and hence from `\bar{\alpha}_m`. -/
theorem table1_scenarios_hasInitialStatePriors_mean_gap (d : ℕ) (m : Fin d) :
    let αScenario : UniformBoxScenario := ⟨-(1 / 2), 1 / 2, by norm_num⟩
    (∫ x : Fin d → ℝ, x m ∂(scenarioMeasure αScenario d) = 0) ∧
      (∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS0 d) = 1 / 2 ∧
        ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS0 d) ≠
          ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure αScenario d)) ∧
      (∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS3 d) = 7 / 10 ∧
        ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS3 d) ≠
          ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure αScenario d)) ∧
      (∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS4 d) = 3 / 10 ∧
        ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS4 d) ≠
          ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure αScenario d)) := by
  intro αScenario
  have hα : ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure αScenario d) = 0 := by
    rw [integral_coord_scenarioMeasure, scenarioMean_def]
    norm_num [αScenario]
  have hm := table1_scenarios_mean_and_width
  have hs0 : ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS0 d) = 1 / 2 := by
    rw [integral_coord_scenarioMeasure, hm.1.1]
  have hs3 : ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS3 d) = 7 / 10 := by
    rw [integral_coord_scenarioMeasure, hm.2.2.2.1.1]
  have hs4 : ∫ x : Fin d → ℝ, x m ∂(scenarioMeasure scenarioS4 d) = 3 / 10 := by
    rw [integral_coord_scenarioMeasure, hm.2.2.2.2.1]
  refine ⟨hα, ⟨hs0, ?_⟩, ⟨hs3, ?_⟩, ⟨hs4, ?_⟩⟩ <;> rw [hα]
  · rw [hs0]; norm_num
  · rw [hs3]; norm_num
  · rw [hs4]; norm_num

end MismatchedPriors

end Papers.arxiv_2101_06917

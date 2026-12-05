module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2101_06917.ScoreDetectors

import Mathlib.Analysis.Convex.Integral

/-!
# Spatial Difference Detection and Localization Strategy

This module formalizes Section III-A of Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Closed neighborhoods and spatial averages (`closedNeighborFinset`, `neighborAvg`)**:
   closed neighborhood `\mathcal{N}_i \cup \{i\}` and closed-neighborhood state average
   `\overline{\mathbf{x}}_i^k(t)`.
2. **Spatial Difference (SD) discrepancies and metrics (`sdNeighborDiffSum`, `sdDetectMetric`,
   `sdLocalizeVec`, `sdLocalizeMetric`, `sdDetectDecision`, `sdLocalizeDecision`)**:
   cumulative transient discrepancy `\overline{\boldsymbol{\varphi}}_{ij}^k`,
   detection metric `\check{y}_i`, localization vector
   `\boldsymbol{\varphi}_{ij}^k` and metric `\check{z}_{ij}`, and decision
   rules.
3. **Conservation, invariance, consensus vanishing, and Jensen bound**:
   zero-sum closed-neighborhood conservation, translation invariance under arbitrary time-dependent
   shifts, vanishing under local consensus, and the second-moment Jensen inequality.

## Main declarations

- `Papers.arxiv_2101_06917.closedNeighborFinset`, `Papers.arxiv_2101_06917.neighborAvg`,
  `Papers.arxiv_2101_06917.sdNeighborDiffSum`.
- `Papers.arxiv_2101_06917.sdDetectMetric`, `Papers.arxiv_2101_06917.sdLocalizeVec`,
  `Papers.arxiv_2101_06917.sdLocalizeMetric`,
  `Papers.arxiv_2101_06917.sdDetectDecision`, `Papers.arxiv_2101_06917.sdLocalizeDecision`.
- `Papers.arxiv_2101_06917.sum_closedNeighbor_sdNeighborDiffSum`,
  `Papers.arxiv_2101_06917.sdMetrics_eq_zero_of_consensus`,
  `Papers.arxiv_2101_06917.sq_integral_le_integral_sdLocalizeMetric`.

## Source correspondence

- `\label{eq:avg}`: `closedNeighborFinset`, `neighborAvg`.
- `\label{eq:sdm}`: `sdNeighborDiffSum`, `sum_closedNeighbor_sdNeighborDiffSum`,
  `sdNeighborDiffSum_self_add_sum_neighbors`.
- `\label{eq:sdm1}`: `sdDetectMetric`, `sdDetectDecision`.
- `\label{eq:sdm2}`: `sdLocalizeVec`, `sdLocalizeVec_eq_sub_two_smul`, `sdLocalizeMetric`,
  `sdLocalizeDecision`, `sq_integral_le_integral_sdLocalizeMetric`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_06917

open MeasureTheory Finset
open scoped BigOperators

section SpatialDifference

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Closed neighborhood `\mathcal{N}_i \cup \{i\}` of agent `i` in `G`. -/
def closedNeighborFinset (i : V) : Finset V :=
  insert i (G.neighborFinset i)

/-- Definitional unfolding of `closedNeighborFinset`. -/
theorem closedNeighborFinset_def (i : V) :
    closedNeighborFinset G i = insert i (G.neighborFinset i) := by
  unfold closedNeighborFinset; rfl

@[simp, grind =]
theorem mem_closedNeighborFinset_iff (i j : V) :
    j ∈ closedNeighborFinset G i ↔ j = i ∨ G.Adj i j := by
  simp [closedNeighborFinset_def]

theorem self_mem_closedNeighborFinset (i : V) :
    i ∈ closedNeighborFinset G i :=
  Finset.mem_insert_self i _

theorem card_closedNeighborFinset (i : V) :
    (closedNeighborFinset G i).card = (G.neighborFinset i).card + 1 := by
  rw [closedNeighborFinset_def, Finset.card_insert_of_notMem]
  simp

theorem card_closedNeighborFinset_pos (i : V) :
    0 < (closedNeighborFinset G i).card := by
  rw [card_closedNeighborFinset]; omega

/-- Closed-neighborhood average `\overline{\mathbf{x}}_i^k(t) =
\frac{1}{|\mathcal{N}_i \cup \{i\}|} \sum_{j \in \mathcal{N}_i \cup \{i\}} \mathbf{x}_j^k(t)`. -/
noncomputable def neighborAvg {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) (i : V) : EuclideanSpace ℝ (Fin d) :=
  ((closedNeighborFinset G i).card : ℝ)⁻¹ • ∑ j ∈ closedNeighborFinset G i, x j

/-- Definitional unfolding of `neighborAvg`. -/
theorem neighborAvg_def {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    neighborAvg G x i =
      ((closedNeighborFinset G i).card : ℝ)⁻¹ • ∑ j ∈ closedNeighborFinset G i, x j := by
  unfold neighborAvg; rfl

/-- Shifting all states by a constant vector `c` shifts `neighborAvg` by `c`. -/
theorem neighborAvg_translate {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) (i : V) :
    neighborAvg G (fun j ↦ x j + c) i = neighborAvg G x i + c := by
  have hne : ((closedNeighborFinset G i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_closedNeighborFinset_pos G i).ne'
  rw [neighborAvg_def, neighborAvg_def, Finset.sum_add_distrib, smul_add,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Cumulative transient discrepancy `\overline{\boldsymbol{\varphi}}_{ij}^k =
\sum_{t=0}^T (\mathbf{x}_j^k(t) - \overline{\mathbf{x}}_i^k(t))`. -/
noncomputable def sdNeighborDiffSum {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ t ∈ Finset.range (T + 1), (traj k t j - neighborAvg G (traj k t) i)

/-- Definitional unfolding of `sdNeighborDiffSum`. -/
theorem sdNeighborDiffSum_def {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) (k : Fin K) :
    sdNeighborDiffSum G traj T i j k =
      ∑ t ∈ Finset.range (T + 1), (traj k t j - neighborAvg G (traj k t) i) := by
  unfold sdNeighborDiffSum; rfl

/-- Translation invariance of `sdNeighborDiffSum` under per-instance time-dependent shifts
`c k t`. -/
theorem sdNeighborDiffSum_translate {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) (k : Fin K) :
    sdNeighborDiffSum G (fun k' t u ↦ traj k' t u + c k' t) T i j k =
      sdNeighborDiffSum G traj T i j k := by
  simp only [sdNeighborDiffSum_def, neighborAvg_translate, add_sub_add_right_eq_sub]

/-- Closed-neighborhood zero-sum conservation:
`\overline{\boldsymbol{\varphi}}_{ii}^k +
\sum_{j \in \mathcal{N}_i} \overline{\boldsymbol{\varphi}}_{ij}^k = 0`. -/
theorem sum_closedNeighbor_sdNeighborDiffSum {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) (k : Fin K) :
    ∑ j ∈ closedNeighborFinset G i, sdNeighborDiffSum G traj T i j k = 0 := by
  have hne : ((closedNeighborFinset G i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_closedNeighborFinset_pos G i).ne'
  simp only [sdNeighborDiffSum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, neighborAvg_def,
    smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]

/-- Corollary splitting off the self-term `\overline{\boldsymbol{\varphi}}_{ii}^k`:
`\overline{\boldsymbol{\varphi}}_{ii}^k +
\sum_{j \in \mathcal{N}_i} \overline{\boldsymbol{\varphi}}_{ij}^k = 0`. -/
theorem sdNeighborDiffSum_self_add_sum_neighbors {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) (k : Fin K) :
    sdNeighborDiffSum G traj T i i k +
      ∑ j ∈ G.neighborFinset i, sdNeighborDiffSum G traj T i j k = 0 := by
  have h := sum_closedNeighbor_sdNeighborDiffSum G traj T i k
  rw [closedNeighborFinset_def, Finset.sum_insert (by simp)] at h
  exact h

/-- Spatial difference ND detection metric `\check{y}_i`:
`\check{y}_i = \frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i}
\left(\frac{1}{Kd} \sum_{k=1}^K \mathbf{1}^\top \overline{\boldsymbol{\varphi}}_{ij}^k\right)^2`.
-/
noncomputable def sdDetectMetric {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) : ℝ :=
  ((G.neighborFinset i).card : ℝ)⁻¹ *
    ∑ j ∈ G.neighborFinset i,
      (((K : ℝ) * (d : ℝ))⁻¹ *
        ∑ k : Fin K, allOnesInner (sdNeighborDiffSum G traj T i j k)) ^ 2

/-- Definitional unfolding of `sdDetectMetric`. -/
theorem sdDetectMetric_def {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    sdDetectMetric G traj T i =
      ((G.neighborFinset i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i,
          (((K : ℝ) * (d : ℝ))⁻¹ *
            ∑ k : Fin K, allOnesInner (sdNeighborDiffSum G traj T i j k)) ^ 2 := by
  unfold sdDetectMetric; rfl

/-- Spatial difference NL vector `\boldsymbol{\varphi}_{ij}^k =
\sum_{t=0}^T (\mathbf{x}_j^k(t) - \mathbf{x}_i^k(t)) - \overline{\boldsymbol{\varphi}}_{ii}^k`. -/
noncomputable def sdLocalizeVec {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ t ∈ Finset.range (T + 1), (traj k t j - traj k t i)) - sdNeighborDiffSum G traj T i i k

/-- Definitional unfolding of `sdLocalizeVec`. -/
theorem sdLocalizeVec_def {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) (k : Fin K) :
    sdLocalizeVec G traj T i j k =
      (∑ t ∈ Finset.range (T + 1), (traj k t j - traj k t i)) -
        sdNeighborDiffSum G traj T i i k := by
  unfold sdLocalizeVec; rfl

/-- Algebraic identity relating `\boldsymbol{\varphi}_{ij}^k` and
`\overline{\boldsymbol{\varphi}}_{ij}^k`:
`\boldsymbol{\varphi}_{ij}^k = \overline{\boldsymbol{\varphi}}_{ij}^k -
2 \overline{\boldsymbol{\varphi}}_{ii}^k`. -/
theorem sdLocalizeVec_eq_sub_two_smul {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) (k : Fin K) :
    sdLocalizeVec G traj T i j k =
      sdNeighborDiffSum G traj T i j k - (2 : ℝ) • sdNeighborDiffSum G traj T i i k := by
  rw [sdLocalizeVec_def, two_smul ℝ (sdNeighborDiffSum G traj T i i k),
    sdNeighborDiffSum_def, sdNeighborDiffSum_def, sub_add_eq_sub_sub]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  abel

/-- Spatial difference NL localization metric `\check{z}_{ij}`:
`\check{z}_{ij} = \left(\frac{1}{Kd} \sum_{k=1}^K
\mathbf{1}^\top \boldsymbol{\varphi}_{ij}^k\right)^2`. -/
noncomputable def sdLocalizeMetric {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) : ℝ :=
  (((K : ℝ) * (d : ℝ))⁻¹ * ∑ k : Fin K, allOnesInner (sdLocalizeVec G traj T i j k)) ^ 2

/-- Definitional unfolding of `sdLocalizeMetric`. -/
theorem sdLocalizeMetric_def {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) :
    sdLocalizeMetric G traj T i j =
      (((K : ℝ) * (d : ℝ))⁻¹ *
        ∑ k : Fin K, allOnesInner (sdLocalizeVec G traj T i j k)) ^ 2 := by
  unfold sdLocalizeMetric; rfl

/-- SD detection decision rule (`\eqref{eq:sdm1}`): predicts attack (`true`, `\mathcal{H}_1^i`)
when `\check{y}_i > \delta_{\mathrm{SD}}`. -/
noncomputable def sdDetectDecision (score δ : ℝ) : Bool := decide (δ < score)

/-- Definitional unfolding of `sdDetectDecision`. -/
theorem sdDetectDecision_def (score δ : ℝ) : sdDetectDecision score δ = decide (δ < score) := by
  unfold sdDetectDecision; rfl

@[simp, grind =]
theorem sdDetectDecision_eq_true_iff (score δ : ℝ) :
    sdDetectDecision score δ = true ↔ δ < score := by
  simp [sdDetectDecision_def]

/-- SD localization decision rule (`\eqref{eq:sdm2}`): predicts neighbor `j` is an attacker
(`true`, `\mathcal{H}_1^{ij}`) when `\check{z}_{ij} > \epsilon_{\mathrm{SD}}`. -/
noncomputable def sdLocalizeDecision (score ε : ℝ) : Bool := decide (ε < score)

/-- Definitional unfolding of `sdLocalizeDecision`. -/
theorem sdLocalizeDecision_def (score ε : ℝ) :
    sdLocalizeDecision score ε = decide (ε < score) := by
  unfold sdLocalizeDecision; rfl

@[simp, grind =]
theorem sdLocalizeDecision_eq_true_iff (score ε : ℝ) :
    sdLocalizeDecision score ε = true ↔ ε < score := by
  simp [sdLocalizeDecision_def]

/-- Nonnegativity of `sdDetectMetric`. -/
theorem sdDetectMetric_nonneg {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    0 ≤ sdDetectMetric G traj T i := by
  rw [sdDetectMetric_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `sdLocalizeMetric`. -/
theorem sdLocalizeMetric_nonneg {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) :
    0 ≤ sdLocalizeMetric G traj T i j :=
  sq_nonneg _

/-- Translation invariance of `sdDetectMetric` under per-instance time-dependent shifts. -/
theorem sdDetectMetric_translate {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V) :
    sdDetectMetric G (fun k t u ↦ traj k t u + c k t) T i = sdDetectMetric G traj T i := by
  simp only [sdDetectMetric_def, sdNeighborDiffSum_translate]

/-- Translation invariance of `sdLocalizeMetric` under per-instance time-dependent shifts. -/
theorem sdLocalizeMetric_translate {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V) :
    sdLocalizeMetric G (fun k t u ↦ traj k t u + c k t) T i j =
      sdLocalizeMetric G traj T i j := by
  simp only [sdLocalizeMetric_def, sdLocalizeVec_eq_sub_two_smul, sdNeighborDiffSum_translate]

/-- If all nodes in `closedNeighborFinset G i` share a common state `c k t` at every step
`0 ≤ t ≤ T`, then both `\check{y}_i = 0` and `\check{z}_{ij} = 0` for all `j ∈ \mathcal{N}_i`.
-/
theorem sdMetrics_eq_zero_of_consensus {K d : ℕ}
    (traj : Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : V)
    (c : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (hcons : ∀ k : Fin K, ∀ t ≤ T, ∀ j ∈ closedNeighborFinset G i, traj k t j = c k t) :
    sdDetectMetric G traj T i = 0 ∧
      ∀ j ∈ G.neighborFinset i, sdLocalizeMetric G traj T i j = 0 := by
  have hne : ((closedNeighborFinset G i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_closedNeighborFinset_pos G i).ne'
  have havg : ∀ k : Fin K, ∀ t ≤ T, neighborAvg G (traj k t) i = c k t := fun k t ht ↦ by
    rw [neighborAvg_def, Finset.sum_congr rfl (fun j hj ↦ hcons k t ht j hj),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hdiff0 : ∀ k : Fin K, ∀ j ∈ closedNeighborFinset G i,
      sdNeighborDiffSum G traj T i j k = 0 := fun k j hj ↦ by
    rw [sdNeighborDiffSum_def]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht_le : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [hcons k t ht_le j hj, havg k t ht_le, sub_self]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [sdDetectMetric_def]
    have hsum0 : ∑ j ∈ G.neighborFinset i,
        (((K : ℝ) * (d : ℝ))⁻¹ *
          ∑ k : Fin K, allOnesInner (sdNeighborDiffSum G traj T i j k)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj' : j ∈ closedNeighborFinset G i := Finset.mem_insert_of_mem hj
        simp [hdiff0 _ j hj']
    rw [hsum0, mul_zero]
  · have hj' : j ∈ closedNeighborFinset G i := Finset.mem_insert_of_mem hj
    have hi' : i ∈ closedNeighborFinset G i := self_mem_closedNeighborFinset G i
    simp [sdLocalizeMetric_def, sdLocalizeVec_eq_sub_two_smul, hdiff0 _ j hj', hdiff0 _ i hi']

/-- Second-moment Jensen lower bound on expected SD localization metric:
`(\mathbb{E}[Z_{ij}])^2 ≤ \mathbb{E}[\check{z}_{ij}]` for a probability measure `ℙ`. -/
theorem sq_integral_le_integral_sdLocalizeMetric {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {K d : ℕ}
    (traj : Ω → Fin K → ℕ → V → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i j : V)
    (hint : Integrable (fun ω ↦
      ((K : ℝ) * (d : ℝ))⁻¹ *
        ∑ k : Fin K, allOnesInner (sdLocalizeVec G (traj ω) T i j k)) ℙ)
    (hint_sq : Integrable (fun ω ↦ sdLocalizeMetric G (traj ω) T i j) ℙ) :
    (∫ ω, ((K : ℝ) * (d : ℝ))⁻¹ *
        ∑ k : Fin K, allOnesInner (sdLocalizeVec G (traj ω) T i j k) ∂ℙ) ^ 2 ≤
      ∫ ω, sdLocalizeMetric G (traj ω) T i j ∂ℙ := by
  have hj := (Even.convexOn_pow (by decide : Even 2)).map_integral_le
    (by fun_prop) isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hint hint_sq
  simpa only [sdLocalizeMetric_def, Function.comp_def] using hj

end SpatialDifference

end Papers.arxiv_2101_06917

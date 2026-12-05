module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Veremyev and Mikhail Goubko, "Mixed-Integer Approaches to Constrained Optimum
Communication Spanning Tree Problem", arXiv:2101.03872 (v1), https://arxiv.org/abs/2101.03872.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2101_03872.BilinearLaplacian
public import Papers.arxiv_2101_03872.BinaryDistanceMIP
public import Papers.arxiv_2101_03872.FlowAndIntegralMILP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Non-Monotone Flow Extension (`F0L`) and Variable-Edge-Length MILP (`F1L`)

Formalizes the non-monotone "no return to vertex" multicommodity flow extension of Problem `F0L`
(Section 4.2.1 `` line 530 and Section 6 `` Table 4) together
with the repaired variable-edge-length extension of Problem `F1L` (Section 4.2.2 ``
lines 590–594, Eq. `(12c)'`, and Section 6 `` Table 4) from Veremyev and Goubko
(`arXiv:2101.03872v1`).

## Main declarations

- **Non-monotone no-return `F0L` extension & counterexamples**:
  `f0l_noReturn_printed_tree_counterexample`, `flowDistMatrix`, `flowDistMatrix_def`,
  `flowDistMatrix_of_lt`, `flowDistMatrix_of_gt`, `flowDistMatrix_self`, `flowDistMatrix_comm`,
  `IsF0LNoReturnFeasible`, `isF0LNoReturnFeasible_def`, `isF0LNoReturnFeasible_iff`,
  `IsF0LNoReturnOptimal`, `isF0LNoReturnOptimal_def`, `isF0LNoReturnOptimal_iff`,
  `IsF0LNoReturnFeasible.isAdmissibleTree`, `IsF0LNoReturnFeasible.sum_flow_eq_dist`,
  `IsF0LNoReturnFeasible.flowDistMatrix_eq_dist`, `isF0LNoReturnFeasible_of_isAdmissibleTree`,
  `isF0LNoReturnOptimal_iff_tree`, `exists_isF0LNoReturnOptimal_iff_tree`,
  `f0l_noReturn_cycle_counterexample`, `pathGraph_three_f0l_noReturn_witness`.
- **Weighted tree distance bounds & repaired weighted `F1L`**:
  `weightedTreeDist_le_walkWeight`, `weightedTreeDist_triangle`, `IsWeightedF1LFeasible`,
  `isWeightedF1LFeasible_def`, `isWeightedF1LFeasible_iff`, `IsWeightedF1LFeasible.symm_x`,
  `IsWeightedF1LFeasible.bin_x`, `IsWeightedF1LFeasible.deg_x`, `IsWeightedF1LOptimal`,
  `isWeightedF1LOptimal_def`, `isWeightedF1LOptimal_iff`, `IsWeightedF1LFeasible.connected`,
  `IsWeightedF1LFeasible.isAdmissibleTree`, `IsWeightedF1LFeasible.weightedTreeDist_le_D`,
  `isWeightedF1LFeasible_of_isAdmissibleTree`, `weighted_f1l_validity_forall`,
  `weighted_f1l_eq_dist_of_pos`, `weighted_f1l_validity_exists`,
  `pathGraph_three_weighted_f1l_witness`.

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`):
- `` (Section 4.2.1, line 530) and `` (Section 6, Table 4):
  non-monotone distance-cost extension of `F0L` via vertex no-return inequalities on trees and its
  failure on cyclic graphs.
- `` (Section 4.2.2, lines 590–594, Eq. `(12c)'`) and `` (Section
  6, Table 4): variable-edge-length OCSTP generalization of `F1L` with continuous `d_{ij}` and
  weighted Bellman big-`M` constraints.

## Formalization Notes

- `` (Section 4.2.1, line 530 of `arXiv:2101.03872v1`) states that `F0L` extends
  to non-monotone cost functions on tree search problems solely by adding the vertex no-return
  inequalities `∑_{j:(i,j)∈E_s} u^{st}_{ij} ≤ 1` and `∑_{j:(i,j)∈E_s} u^{st}_{ji} ≤ 1`. On
  `pathGraph 4` (`d = (1, 2, 2, 1)`), routing commodity `(0, 1)` along `0 → 1` together with a
  detached bidirected 2-cycle `2 → 3 → 2` satisfies all `F0L` constraints, binary integrality of
  `u`, and both vertex no-return inequalities while producing total arc flow `3 ≠ 1 = dist(0, 1)`
  (`f0l_noReturn_printed_tree_counterexample`). Enforcing binary flow values together with the
  single-direction undirected edge bound `u^{st}_{ij} + u^{st}_{ji} ≤ x_{ij}` rules out detached
  bidirected 2-cycles and makes per-commodity arc flow equal tree distance for arbitrary
  non-monotone objectives (`IsF0LNoReturnFeasible.sum_flow_eq_dist`,
  `isF0LNoReturnOptimal_iff_tree`), while cyclic networks still admit longer simple paths even
  under the repaired constraints (`f0l_noReturn_cycle_counterexample`).
- `` (Section 4.2.2, lines 590–594, Eq. `(12c)'` of `arXiv:2101.03872v1`) relaxes
  integrality of `d_{ij}` and replaces `1` by `t_{ik}` in Eq. (12c) without imposing the
  active-edge lower bound `d_{ij} ≥ t_{ij} x_{ij}` (see `weighted_f1l_printed_lb_counterexample` in
  `FlowAndIntegralMILP`). Adding `t_{ij} x_{ij} ≤ d_{ij}` on edges of `G` with `0 ≤ d_{ij} ≤ L`
  and `L + t_{ik} ≤ M` restores exact validity for all positive symmetric edge lengths
  (`weighted_f1l_validity_forall`, `weighted_f1l_validity_exists`).
-/

@[expose] public section

namespace Papers.arxiv_2101_03872

open SimpleGraph

/-! ### 1. Non-Monotone "No Return to Vertex" Extension of `F0L` -/

section F0LNoReturn

private lemma sum_neighbor_swap_local {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (f : V → V → ℝ)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, G.Adj i j → f i j = 0 ∧ f j i = 0) :
    ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, f i j = ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, f j i := by
  classical
  have hred : ∀ g : V → V → ℝ, (∀ i ∈ S, ∀ j ∉ S, G.Adj i j → g i j = 0) →
      ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, g i j =
        ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then g i j else 0 := fun g hg ↦
    Finset.sum_congr rfl fun i hi ↦ by
      rw [show ∑ j ∈ G.neighborFinset i, g i j = ∑ j : V, if G.Adj i j then g i j else 0 from by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [G.mem_neighborFinset],
        ← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS; split_ifs with hadj; exacts [hg i hi j hjS hadj, rfl]
  rw [hred f (fun i hi j hj h ↦ (hcut i hi j hj h).1),
    hred (fun i j ↦ f j i) (fun i hi j hj h ↦ (hcut i hi j hj h).2), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [G.adj_comm]

private lemma isAdmissibleTree_of_f0l_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} (harb : IsArborescent d) {x : V → V → ℝ}
    (hsym : ∀ i j, G.Adj i j → x i j = x j i) (hbin : ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1)
    (hdeg : ∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ))
    (hconn : (graphOfBin G x hsym).Connected) : IsAdmissibleTree G d (graphOfBin G x hsym) := by
  classical
  have hncard : ∀ v, ((graphOfBin G x hsym).neighborSet v).ncard = d v := fun v ↦ by
    have h1 := ncard_neighborSet_graphOfBin_eq_sum G x hsym hbin v
    rw [hdeg v] at h1; exact_mod_cast h1
  have hdeg' : ∀ v, (graphOfBin G x hsym).degree v = d v := fun v ↦ by
    rw [← (graphOfBin G x hsym).ncard_neighborSet, hncard v]
  exact ⟨graphOfBin_le G x hsym, isTree_of_connected_of_isArborescent hconn
    (by simpa only [isArborescent_iff, hdeg'] using harb), hncard⟩

private lemma isF0LFeasible_of_int {V : Type*} [Fintype V] [LinearOrder V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : V → ℕ} (hle : H ≤ G)
    (hdeg : ∀ v, H.degree v = d v) (w : V → V → V → V → ℤ)
    (hw : ∀ s t, s < t →
      (1 ≤ ∑ j ∈ G.neighborFinset s, w s t s j - ∑ i ∈ G.neighborFinset s, w s t i s) ∧
      (1 ≤ ∑ i ∈ G.neighborFinset t, w s t i t - ∑ j ∈ G.neighborFinset t, w s t t j) ∧
      (∀ i, i ≠ s → i ≠ t → ∑ j ∈ G.neighborFinset i, (w s t i j - w s t j i) = 0) ∧
      (∀ i j, G.Adj i j → 0 ≤ w s t i j ∧ w s t i j ≤ if H.Adj i j then 1 else 0)) :
    IsF0LFeasible G d (edgeInd H) (fun s t i j ↦ (w s t i j : ℝ)) := by
  refine ⟨fun i j _ ↦ ⟨edgeInd_symm H i j, edgeInd_eq_zero_or_one H i j⟩,
    fun i ↦ by rw [sum_edgeInd_eq_degree hle i, hdeg i], fun s t hst ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hw s t hst
  refine ⟨by dsimp only; exact_mod_cast h1, by dsimp only; exact_mod_cast h2,
    fun i his hit ↦ by dsimp only; exact_mod_cast h3 i his hit,
    fun i j hij ↦ ⟨by dsimp only; exact_mod_cast (h4 i j hij).1, ?_⟩⟩
  dsimp only; rw [edgeInd_def]; have hle_ij := (h4 i j hij).2
  split_ifs at hle_ij ⊢ <;> exact_mod_cast hle_ij

/-- Counterexample on `Fin 4` (`G = ⊤`, `d = ![1, 2, 2, 1]`, `T = pathGraph 4`) showing that
adjoining only the vertex no-return bounds `∑_j u s t i j ≤ 1` and `∑_j u s t j i ≤ 1` to
`IsF0LFeasible` (even with binary flows) fails to recover tree distances: routing commodity
`(0, 1)` along `0 → 1` together with the detached bidirected 2-cycle `2 → 3 → 2` yields arc-flow
sum `3 ≠ 1 = (pathGraph 4).dist 0 1`. -/
theorem f0l_noReturn_printed_tree_counterexample :
    let G : SimpleGraph (Fin 4) := ⊤; let d : Fin 4 → ℕ := ![1, 2, 2, 1]
    let T : SimpleGraph (Fin 4) := pathGraph 4
    ∃ u : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      IsArborescent d ∧ IsAdmissibleTree G d T ∧ (∀ s t i j, u s t i j = 0 ∨ u s t i j = 1) ∧
      IsF0LFeasible G d (edgeInd T) u ∧
      (∀ s t, s < t → ∀ i,
        (∑ j ∈ G.neighborFinset i, u s t i j ≤ 1) ∧ (∑ j ∈ G.neighborFinset i, u s t j i ≤ 1)) ∧
      u 0 1 0 1 = 1 ∧ u 0 1 2 3 = 1 ∧ u 0 1 3 2 = 1 ∧
      ∑ i : Fin 4, ∑ j ∈ G.neighborFinset i, u 0 1 i j = 3 ∧ ((T.dist 0 1 : ℝ) = 1) ∧
      ∑ i : Fin 4, ∑ j ∈ G.neighborFinset i, u 0 1 i j ≠ (T.dist 0 1 : ℝ) := by
  let G : SimpleGraph (Fin 4) := ⊤; let d : Fin 4 → ℕ := ![1, 2, 2, 1]
  let T : SimpleGraph (Fin 4) := pathGraph 4
  let w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ := fun s t i j ↦
    if s < t ∧ ((s ≤ i ∧ j.1 = i.1 + 1 ∧ j ≤ t) ∨
        (s = 0 ∧ t = 1 ∧ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))) then 1 else 0
  have hadm : IsAdmissibleTree G d T := (isAdmissibleTree_iff_degree G d T).mpr
    ⟨le_top, isTree_pathGraph_add_one 3, fun v ↦ by
      rw [← T.card_neighborFinset_eq_degree]; fin_cases v <;> decide⟩
  have hfeas := isF0LFeasible_of_int le_top ((isAdmissibleTree_iff_degree G d T).mp hadm).2.2 w
    (by decide)
  have hnr_int : ∀ s t : Fin 4, s < t → ∀ i : Fin 4,
      (∑ j ∈ G.neighborFinset i, w s t i j ≤ 1) ∧ (∑ j ∈ G.neighborFinset i, w s t j i ≤ 1) := by
    decide
  have hsum : ∑ i : Fin 4, ∑ j ∈ G.neighborFinset i, (w 0 1 i j : ℝ) = 3 := by
    exact_mod_cast (by decide : ∑ i : Fin 4, ∑ j ∈ G.neighborFinset i, w 0 1 i j = 3)
  have hdist : (T.dist 0 1 : ℝ) = 1 :=
    by exact_mod_cast T.dist_eq_one_iff_adj.mpr (by decide : T.Adj 0 1)
  exact ⟨fun s t i j ↦ (w s t i j : ℝ), hadm.isArborescent, hadm,
    fun s t i j ↦ by dsimp only [w]; split_ifs <;> simp, hfeas,
    fun s t hst i ↦ ⟨by dsimp only; exact_mod_cast (hnr_int s t hst i).1,
      by dsimp only; exact_mod_cast (hnr_int s t hst i).2⟩,
    by norm_num [w], by norm_num [w], by norm_num [w], hsum, hdist, by rw [hsum, hdist]; norm_num⟩

section F0LNoReturnDefs

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Symmetric flow-induced distance matrix reconstructed from upper-triangular `(s < t)` commodity
arc flows `u`. -/
def flowDistMatrix (u : V → V → V → V → ℝ) (s t : V) : ℝ :=
  if s < t then ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j
  else if t < s then ∑ i : V, ∑ j ∈ G.neighborFinset i, u t s i j else 0

/-- Definitional expansion of `flowDistMatrix`. -/
theorem flowDistMatrix_def (u : V → V → V → V → ℝ) (s t : V) :
    flowDistMatrix G u s t = if s < t then ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j
      else if t < s then ∑ i : V, ∑ j ∈ G.neighborFinset i, u t s i j else 0 := rfl

/-- Upper-triangular evaluation of `flowDistMatrix` for `s < t`. -/
@[simp, grind =]
theorem flowDistMatrix_of_lt (u : V → V → V → V → ℝ) {s t : V} (h : s < t) :
    flowDistMatrix G u s t = ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j := by
  rw [flowDistMatrix_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Lower-triangular evaluation of `flowDistMatrix` for `t < s`. -/
@[simp, grind =]
theorem flowDistMatrix_of_gt (u : V → V → V → V → ℝ) {s t : V} (h : t < s) :
    flowDistMatrix G u s t = ∑ i : V, ∑ j ∈ G.neighborFinset i, u t s i j := by
  rw [flowDistMatrix_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_gt h),
    ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Diagonal entries of `flowDistMatrix` vanish. -/
@[simp, grind =]
theorem flowDistMatrix_self (u : V → V → V → V → ℝ) (s : V) : flowDistMatrix G u s s = 0 := by
  simp [flowDistMatrix_def]

/-- `flowDistMatrix` is symmetric in its source and sink arguments. -/
theorem flowDistMatrix_comm (u : V → V → V → V → ℝ) (s t : V) :
    flowDistMatrix G u s t = flowDistMatrix G u t s := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [flowDistMatrix_of_lt G u hlt, flowDistMatrix_of_gt G u hlt]
  · rfl
  · rw [flowDistMatrix_of_gt G u hgt, flowDistMatrix_of_lt G u hgt]

/-- Repaired feasibility predicate for the non-monotone no-return multicommodity flow formulation,
combining `IsF0LFeasible` with binary arc flows, single-direction undirected edge capacity
`u s t i j + u s t j i ≤ x i j`, and vertex outflow/inflow bounds `≤ 1`. -/
def IsF0LNoReturnFeasible (d : V → ℕ) (x : V → V → ℝ) (u : V → V → V → V → ℝ) : Prop :=
  IsF0LFeasible G d x u ∧ (∀ s t, s < t → ∀ i j, G.Adj i j → u s t i j = 0 ∨ u s t i j = 1) ∧
    (∀ s t, s < t → ∀ i j, G.Adj i j → u s t i j + u s t j i ≤ x i j) ∧
    (∀ s t, s < t → ∀ i,
      (∑ j ∈ G.neighborFinset i, u s t i j ≤ 1) ∧ (∑ j ∈ G.neighborFinset i, u s t j i ≤ 1))

/-- Definitional expansion of `IsF0LNoReturnFeasible`. -/
theorem isF0LNoReturnFeasible_def (d : V → ℕ) (x : V → V → ℝ) (u : V → V → V → V → ℝ) :
    IsF0LNoReturnFeasible G d x u = (IsF0LFeasible G d x u ∧
      (∀ s t, s < t → ∀ i j, G.Adj i j → u s t i j = 0 ∨ u s t i j = 1) ∧
      (∀ s t, s < t → ∀ i j, G.Adj i j → u s t i j + u s t j i ≤ x i j) ∧
      (∀ s t, s < t → ∀ i, (∑ j ∈ G.neighborFinset i, u s t i j ≤ 1) ∧
        (∑ j ∈ G.neighborFinset i, u s t j i ≤ 1))) := rfl

/-- Logical characterization of `IsF0LNoReturnFeasible`. -/
@[simp, grind =]
theorem isF0LNoReturnFeasible_iff (d : V → ℕ) (x : V → V → ℝ) (u : V → V → V → V → ℝ) :
    IsF0LNoReturnFeasible G d x u ↔ IsF0LFeasible G d x u ∧
      (∀ s t, s < t → ∀ i j, G.Adj i j → u s t i j = 0 ∨ u s t i j = 1) ∧
      (∀ s t, s < t → ∀ i j, G.Adj i j → u s t i j + u s t j i ≤ x i j) ∧
      (∀ s t, s < t → ∀ i, (∑ j ∈ G.neighborFinset i, u s t i j ≤ 1) ∧
        (∑ j ∈ G.neighborFinset i, u s t j i ≤ 1)) := Iff.rfl

/-- Optimality predicate for the repaired no-return multicommodity flow formulation under an
arbitrary (not necessarily monotone) distance-matrix cost functional `cost : (V → V → ℝ) → ℝ`. -/
def IsF0LNoReturnOptimal (d : V → ℕ) (cost : (V → V → ℝ) → ℝ) (x : V → V → ℝ)
    (u : V → V → V → V → ℝ) : Prop :=
  IsF0LNoReturnFeasible G d x u ∧ ∀ x' u', IsF0LNoReturnFeasible G d x' u' →
    cost (flowDistMatrix G u) ≤ cost (flowDistMatrix G u')

/-- Definitional expansion of `IsF0LNoReturnOptimal`. -/
theorem isF0LNoReturnOptimal_def (d : V → ℕ) (cost : (V → V → ℝ) → ℝ) (x : V → V → ℝ)
    (u : V → V → V → V → ℝ) : IsF0LNoReturnOptimal G d cost x u =
      (IsF0LNoReturnFeasible G d x u ∧ ∀ x' u', IsF0LNoReturnFeasible G d x' u' →
        cost (flowDistMatrix G u) ≤ cost (flowDistMatrix G u')) := rfl

/-- Logical characterization of `IsF0LNoReturnOptimal`. -/
@[simp, grind =]
theorem isF0LNoReturnOptimal_iff (d : V → ℕ) (cost : (V → V → ℝ) → ℝ) (x : V → V → ℝ)
    (u : V → V → V → V → ℝ) : IsF0LNoReturnOptimal G d cost x u ↔
      IsF0LNoReturnFeasible G d x u ∧ ∀ x' u', IsF0LNoReturnFeasible G d x' u' →
        cost (flowDistMatrix G u) ≤ cost (flowDistMatrix G u') := Iff.rfl

end F0LNoReturnDefs

section F0LNoReturnTheory

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : V → ℕ}

/-- Under an arborescent degree sequence on a nonempty finite vertex set, every feasible solution
of `IsF0LNoReturnFeasible` defines an admissible spanning tree `graphOfBin G x h.1.symm_x`. -/
theorem IsF0LNoReturnFeasible.isAdmissibleTree [Nonempty V] (harb : IsArborescent d)
    {x : V → V → ℝ} {u : V → V → V → V → ℝ} (h : IsF0LNoReturnFeasible G d x u) :
    IsAdmissibleTree G d (graphOfBin G x h.1.symm_x) :=
  isAdmissibleTree_of_f0l_connected harb h.1.symm_x h.1.bin_x h.1.deg_x h.1.connected

/-- Exact per-commodity distance recovery on trees: for any `IsF0LNoReturnFeasible` solution under
an arborescent degree sequence `d`, the active subgraph `T := graphOfBin G x h.1.symm_x` is an
admissible tree and every commodity `s < t` has total arc flow equal to `(T.dist s t : ℝ)`. -/
theorem IsF0LNoReturnFeasible.sum_flow_eq_dist [Nonempty V] (harb : IsArborescent d)
    {x : V → V → ℝ} {u : V → V → V → V → ℝ} (h : IsF0LNoReturnFeasible G d x u) :
    let T := graphOfBin G x h.1.symm_x
    IsAdmissibleTree G d T ∧
      ∀ s t, s < t → ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j = (T.dist s t : ℝ) := by
  classical
  set T := graphOfBin G x h.1.symm_x
  have hadm : IsAdmissibleTree G d T := h.isAdmissibleTree harb
  have hT : T.IsTree := hadm.2.1
  refine ⟨hadm, fun s t hst ↦ ?_⟩
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist s t
  have hnn : ∀ i : V, ∀ j ∈ G.neighborFinset i, 0 ≤ u s t i j ∧ 0 ≤ u s t j i := fun i j hj ↦ by
    have hij := (G.mem_neighborFinset i j).mp hj
    exact ⟨((h.1.2.2 s t hst).2.2.2 i j hij).1, ((h.1.2.2 s t hst).2.2.2 j i hij.symm).1⟩
  have hdiv : ∀ v : V, ∑ b ∈ G.neighborFinset v, (u s t v b - u s t b v) =
      (if v = s then 1 else 0) - (if v = t then 1 else 0) := fun v ↦ by
    by_cases hvs : v = s
    · subst hvs; have hst_ne : v ≠ t := ne_of_lt hst
      have hin_nn : 0 ≤ ∑ a ∈ G.neighborFinset v, u v t a v :=
        Finset.sum_nonneg fun a ha ↦ (hnn v a ha).2
      rw [Finset.sum_sub_distrib]; simp only [↓reduceIte, hst_ne]
      linarith [(h.1.2.2 v t hst).1, (h.2.2.2 v t hst v).1]
    · by_cases hvt : v = t
      · subst hvt; have hout_nn : 0 ≤ ∑ b ∈ G.neighborFinset v, u s v v b :=
          Finset.sum_nonneg fun b hb ↦ (hnn v b hb).1
        rw [Finset.sum_sub_distrib]; simp only [hvs, ↓reduceIte]
        linarith [(h.1.2.2 s v hst).2.1, (h.2.2.2 s v hst v).2]
      · simpa only [hvs, hvt, ↓reduceIte, sub_zero] using (h.1.2.2 s t hst).2.2.1 v hvs hvt
  have hoff_path : ∀ i j : V, G.Adj i j → s(i, j) ∉ p.edges → u s t i j = 0 := by
    intro i j hij hnmem
    by_cases hTA : T.Adj i j
    · have hbr : T.IsBridge s(i, j) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hTA
      let S : Finset V := T.edgeSide i j
      have hiS : i ∈ S := self_mem_edgeSide T i j; have hjS : j ∉ S := hbr.notMem_edgeSide
      have hreach_st : (T.deleteEdges {s(i, j)}).Reachable s t := by
        by_contra hnr
        exact hnmem ((hp.mem_edges_iff_not_reachable_deleteEdges hT.isAcyclic).mpr hnr)
      have hst_iff : s ∈ S ↔ t ∈ S := by
        simp only [S, mem_edgeSide]
        exact ⟨fun hs ↦ hs.trans hreach_st, fun ht ↦ ht.trans hreach_st.symm⟩
      let g : V → V → ℝ := fun a b ↦ if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 0 else u s t a b
      have hg_cut : ∀ a ∈ S, ∀ b ∉ S, G.Adj a b → g a b = 0 ∧ g b a = 0 := by
        intro a ha b hb hab; have haj : a ≠ j := fun hEq ↦ hjS (hEq ▸ ha)
        by_cases heq : a = i ∧ b = j
        · simp [g, heq]
        · have hne_sym : s(a, b) ≠ s(i, j) := by
            rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h1 h2 ↦ heq ⟨h1, h2⟩, fun h1 _ ↦ haj h1⟩
          have hnTA : ¬T.Adj a b := fun hT_ab ↦ hb ((hT_ab.mem_edgeSide_iff hne_sym).mp ha)
          have hx0 : x a b = 0 := (h.1.bin_x a b hab).resolve_right fun h1 ↦ hnTA ⟨hab, h1⟩
          have hx0' : x b a = 0 := (h.1.symm_x a b hab).symm.trans hx0
          have hu1 := (h.1.2.2 s t hst).2.2.2 a b hab
          have hu2 := (h.1.2.2 s t hst).2.2.2 b a hab.symm
          simp [g, show u s t a b = 0 by linarith, show u s t b a = 0 by linarith]
      have hg_zero : ∑ a ∈ S, ∑ b ∈ G.neighborFinset a, (g a b - g b a) = 0 := by
        simp_rw [Finset.sum_sub_distrib]; linarith [sum_neighbor_swap_local G S g hg_cut]
      have hdiff_eq : ∑ a ∈ S, ∑ b ∈ G.neighborFinset a, (u s t a b - u s t b a) -
          ∑ a ∈ S, ∑ b ∈ G.neighborFinset a, (g a b - g b a) = u s t i j - u s t j i := by
        have hterm : ∀ a ∈ S, ∀ b ∈ G.neighborFinset a,
            (u s t a b - u s t b a) - (g a b - g b a) =
              if a = i ∧ b = j then u s t i j - u s t j i else 0 := fun a ha b _ ↦ by
          have haj : a ≠ j := fun hEq ↦ hjS (hEq ▸ ha); have hij_ne := hij.ne
          dsimp only [g]; split_ifs <;> simp_all
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp [hterm i hiS j ((G.mem_neighborFinset i j).mpr hij)]
          · intro b hb hbj; simp [hterm i hiS b hb, hbj]
          · exact fun hjN ↦ absurd ((G.mem_neighborFinset i j).mpr hij) hjN
        · intro a ha hai; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun b hb ↦ by simp [hterm a ha b hb, hai]
        · exact fun hiN ↦ absurd hiS hiN
      have hsum_div : ∑ a ∈ S, ∑ b ∈ G.neighborFinset a, (u s t a b - u s t b a) = 0 := by
        simp_rw [hdiv, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        by_cases hsS : s ∈ S <;> [simp [hsS, hst_iff.mp hsS]; simp [hsS, mt hst_iff.mpr hsS]]
      have hcap : u s t i j + u s t j i ≤ 1 := by
        have := h.2.2.1 s t hst i j hij; rwa [hTA.2] at this
      rcases h.2.1 s t hst i j hij with h0 | h1; exacts [h0, by linarith]
    · have hx0 : x i j = 0 := (h.1.bin_x i j hij).resolve_right fun h1 ↦ hTA ⟨hij, h1⟩
      linarith [(h.1.2.2 s t hst).2.2.2 i j hij]
  have hswap := sum_neighbor_swap_local G Finset.univ (u s t)
    (fun _ _ _ hj _ ↦ absurd (Finset.mem_univ _) hj)
  let Lpairs : List (V × V) :=
    p.darts.map (fun d ↦ (d.fst, d.snd)) ++ p.darts.map (fun d ↦ (d.snd, d.fst))
  let F : Finset (V × V) := Lpairs.toFinset
  have hmem_F : ∀ i j : V, s(i, j) ∈ p.edges → (i, j) ∈ F := fun i j hmem ↦ by
    rw [Walk.edges, List.mem_map] at hmem; obtain ⟨d, hd, hde⟩ := hmem
    change s(d.fst, d.snd) = s(i, j) at hde; rw [Sym2.eq_iff] at hde
    simp only [F, Lpairs, List.mem_toFinset, List.mem_append, List.mem_map]
    rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl ⟨d, hd, rfl⟩, Or.inr ⟨d, hd, rfl⟩]
  have hF_card : F.card ≤ 2 * p.length :=
    (List.toFinset_card_le Lpairs).trans_eq (by simp [Lpairs, two_mul])
  have hdouble : 2 * ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j ≤ (F.card : ℝ) := by
    rw [show 2 * ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, (u s t i j + u s t j i) by
        simp_rw [Finset.sum_add_distrib]; linarith]
    calc ∑ i : V, ∑ j ∈ G.neighborFinset i, (u s t i j + u s t j i)
        ≤ ∑ i : V, ∑ j ∈ G.neighborFinset i, (if (i, j) ∈ F then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ by
            have hij := (G.mem_neighborFinset i j).mp hj
            by_cases hp_mem : s(i, j) ∈ p.edges
            · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hmem_F i j hp_mem) hn]
              have hcap := h.2.2.1 s t hst i j hij
              rcases h.1.bin_x i j hij with hx0 | hx1 <;> linarith
            · rw [hoff_path i j hij hp_mem,
                hoff_path j i hij.symm (by rwa [Sym2.eq_swap]), add_zero]
              split_ifs <;> norm_num
      _ ≤ ∑ q : V × V, (if q ∈ F then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ by split_ifs <;> norm_num
      _ = (F.card : ℝ) := by simp
  have hFc : (F.card : ℝ) ≤ 2 * (T.dist s t : ℝ) := by rw [← hlen]; exact_mod_cast hF_card
  exact le_antisymm (by linarith) (h.1.dist_le_sum_flow hst)

/-- Under an arborescent degree sequence on a nonempty finite vertex set, `flowDistMatrix G u`
equals the exact tree distance matrix of `graphOfBin G x h.1.symm_x` on all vertex pairs. -/
theorem IsF0LNoReturnFeasible.flowDistMatrix_eq_dist [Nonempty V] (harb : IsArborescent d)
    {x : V → V → ℝ} {u : V → V → V → V → ℝ} (h : IsF0LNoReturnFeasible G d x u) (s t : V) :
    flowDistMatrix G u s t = ((graphOfBin G x h.1.symm_x).dist s t : ℝ) := by
  have hsum := (h.sum_flow_eq_dist harb).2
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [flowDistMatrix_of_lt G u hlt, hsum s t hlt]
  · simp
  · rw [flowDistMatrix_of_gt G u hgt, hsum t s hgt, (graphOfBin G x h.1.symm_x).dist_comm]

private lemma pathStep_sum_neighbor {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (v : W) (m : ℕ) (idx₁ idx₂ : Fin m → W)
    (h1 : Function.Injective idx₁) (hf : ∀ w, (∃ r, idx₁ r = v ∧ idx₂ r = w) → H.Adj v w) :
    ∑ w ∈ H.neighborFinset v, (if ∃ r, idx₁ r = v ∧ idx₂ r = w then (1 : ℝ) else 0) =
      if ∃ r, idx₁ r = v then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨r, hr⟩ := hex; rw [Finset.sum_eq_single (idx₂ r)]
    · exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨r, hr, rfl⟩ hnot
    · intro w _ hne; simp only [ite_eq_right_iff, one_ne_zero]; rintro ⟨r', hr'1, hr'2⟩
      exact hne (hr'2.symm.trans (congrArg idx₂ (h1 (hr'1.trans hr.symm))))
    · exact fun hnot ↦ absurd ((H.mem_neighborFinset v _).mpr (hf _ ⟨r, hr, rfl⟩)) hnot
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero]; rintro ⟨r, hr, -⟩; exact hex ⟨r, hr⟩

/-- Every admissible spanning tree `T` of `G` with degree sequence `d` admits a binary unit-path
flow `u` satisfying `IsF0LNoReturnFeasible G d (edgeInd T) u`. -/
theorem isF0LNoReturnFeasible_of_isAdmissibleTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hadm : IsAdmissibleTree G d T) :
    ∃ u : V → V → V → V → ℝ, IsF0LNoReturnFeasible G d (edgeInd T) u := by
  obtain ⟨hle, hT, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hadm
  let pathOf : ∀ s t : V, T.Walk s t := fun s t ↦ (hT.existsUnique_path s t).choose
  have hp : ∀ s t : V, (pathOf s t).IsPath := fun s t ↦ (hT.existsUnique_path s t).choose_spec.1
  let u : V → V → V → V → ℝ := fun s t i j ↦
    if s < t ∧ ∃ r : Fin (pathOf s t).length,
      (pathOf s t).getVert r.1 = i ∧ (pathOf s t).getVert (r.1 + 1) = j then 1 else 0
  have hout_sum : ∀ s t, s < t → ∀ v, ∑ j ∈ G.neighborFinset v, u s t v j =
      if ∃ r : Fin (pathOf s t).length, (pathOf s t).getVert r.1 = v then 1 else 0 :=
    fun s t hst v ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ show u s t v j = if ∃ r : Fin (pathOf s t).length,
        (pathOf s t).getVert r.1 = v ∧ (pathOf s t).getVert (r.1 + 1) = j then 1 else 0 by
          simp only [u, hst, true_and]]
      exact pathStep_sum_neighbor v _ (fun r ↦ (pathOf s t).getVert r.1)
        (fun r ↦ (pathOf s t).getVert (r.1 + 1))
        (fun r₁ r₂ h ↦ Fin.ext <| (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) h)
        (fun _ ⟨r, hr1, hr2⟩ ↦ hle (by rw [← hr1, ← hr2]; exact (pathOf s t).adj_getVert_succ r.2))
  have hin_sum : ∀ s t, s < t → ∀ v, ∑ i ∈ G.neighborFinset v, u s t i v =
      if ∃ r : Fin (pathOf s t).length, (pathOf s t).getVert (r.1 + 1) = v then 1 else 0 :=
    fun s t hst v ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ show u s t i v = if ∃ r : Fin (pathOf s t).length,
        (pathOf s t).getVert (r.1 + 1) = v ∧ (pathOf s t).getVert r.1 = i then 1 else 0 by
          simp only [u, hst, true_and, and_comm]]
      exact pathStep_sum_neighbor v _ (fun r ↦ (pathOf s t).getVert (r.1 + 1))
        (fun r ↦ (pathOf s t).getVert r.1)
        (fun r₁ r₂ h ↦ Fin.ext <| by
          have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h; omega)
        (fun _ ⟨r, hr1, hr2⟩ ↦
          (hle (by rw [← hr2, ← hr1]; exact (pathOf s t).adj_getVert_succ r.2)).symm)
  refine ⟨u, ⟨fun i j _ ↦ ⟨edgeInd_symm T i j, edgeInd_eq_zero_or_one T i j⟩,
      fun i ↦ by rw [sum_edgeInd_eq_degree hle i, hdeg i], fun s t hst ↦ ?_⟩,
    fun _ _ _ _ _ _ ↦ by dsimp only [u]; split_ifs <;> simp, fun s t _ i j _ ↦ ?_,
    fun s t hst i ↦ by rw [hout_sum s t hst i, hin_sum s t hst i]; constructor <;> split_ifs <;>
      norm_num⟩
  · have hpos : 0 < (pathOf s t).length :=
      Nat.pos_of_ne_zero (mt Walk.length_eq_zero_iff.mp (Walk.not_nil_of_ne (ne_of_lt hst)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hout_sum s t hst, hin_sum s t hst]
      have hout : ∃ r : Fin (pathOf s t).length, (pathOf s t).getVert r.1 = s :=
        ⟨⟨0, hpos⟩, Walk.getVert_zero _⟩
      have hin : ¬∃ r : Fin (pathOf s t).length, (pathOf s t).getVert (r.1 + 1) = s :=
        fun ⟨r, hr⟩ ↦ by
          have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) (hr.trans (Walk.getVert_zero _).symm); omega
      simp [hout, hin]
    · rw [hin_sum s t hst, hout_sum s t hst]
      have hin : ∃ r : Fin (pathOf s t).length, (pathOf s t).getVert (r.1 + 1) = t :=
        ⟨⟨(pathOf s t).length - 1, by omega⟩, by
          rw [show (pathOf s t).length - 1 + 1 = (pathOf s t).length by omega, Walk.getVert_length]⟩
      have hout : ¬∃ r : Fin (pathOf s t).length, (pathOf s t).getVert r.1 = t := fun ⟨r, hr⟩ ↦ by
        have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]) (hr.trans (Walk.getVert_length _).symm); omega
      simp [hin, hout]
    · intro i his hit; rw [Finset.sum_sub_distrib, hout_sum s t hst, hin_sum s t hst]
      have hiff : (∃ r : Fin (pathOf s t).length, (pathOf s t).getVert r.1 = i) ↔
          (∃ r : Fin (pathOf s t).length, (pathOf s t).getVert (r.1 + 1) = i) :=
        ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.1 - 1, by omega⟩, by
          have : r.1 ≠ 0 := fun h0 ↦ his (by rw [← hr, h0, Walk.getVert_zero])
          rwa [show r.1 - 1 + 1 = r.1 by omega]⟩,
         fun ⟨r, hr⟩ ↦ ⟨⟨r.1 + 1, by
          have : r.1 + 1 ≠ (pathOf s t).length :=
            fun hl ↦ hit (by rw [← hr, hl, Walk.getVert_length]); omega⟩, hr⟩⟩
      by_cases h1 : ∃ r : Fin (pathOf s t).length, (pathOf s t).getVert r.1 = i <;>
        [simp [h1, hiff.mp h1]; simp [h1, mt hiff.mpr h1]]
    · intro i j _; dsimp only [u]; split_ifs with hex
      · obtain ⟨-, r, hr1, hr2⟩ := hex
        rw [edgeInd_of_adj (by rw [← hr1, ← hr2]; exact (pathOf s t).adj_getVert_succ r.2)]
        exact ⟨by norm_num, le_rfl⟩
      · rcases edgeInd_eq_zero_or_one T i j with hx0 | hx1 <;> constructor <;> linarith
  · dsimp only [u]; split_ifs with h1 h2 h2
    · obtain ⟨-, r₁, hr₁a, hr₁b⟩ := h1; obtain ⟨-, r₂, hr₂a, hr₂b⟩ := h2
      have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (hr₁b.trans hr₂a.symm)
      have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (hr₂b.trans hr₁a.symm); omega
    · obtain ⟨-, r₁, hr₁a, hr₁b⟩ := h1
      rw [edgeInd_of_adj (by rw [← hr₁a, ← hr₁b]; exact (pathOf s t).adj_getVert_succ r₁.2)]
      norm_num
    · obtain ⟨-, r₂, hr₂a, hr₂b⟩ := h2
      rw [edgeInd_of_adj
        (by rw [← hr₂b, ← hr₂a]; exact ((pathOf s t).adj_getVert_succ r₂.2).symm)]; norm_num
    · rcases edgeInd_eq_zero_or_one T i j with hx0 | hx1 <;> linarith

/-- Exact non-monotone tree optimality characterization of `(x, u)` for the repaired no-return
multicommodity flow formulation under an arborescent degree sequence `d` and an arbitrary objective
`cost : (V → V → ℝ) → ℝ`. -/
theorem isF0LNoReturnOptimal_iff_tree [Nonempty V] (harb : IsArborescent d)
    (cost : (V → V → ℝ) → ℝ) {x : V → V → ℝ} {u : V → V → V → V → ℝ} :
    IsF0LNoReturnOptimal G d cost x u ↔ IsF0LNoReturnFeasible G d x u ∧
      ∃ T : SimpleGraph V, IsAdmissibleTree G d T ∧
        (∀ T', IsAdmissibleTree G d T' →
          cost (fun i j ↦ (T.dist i j : ℝ)) ≤ cost (fun i j ↦ (T'.dist i j : ℝ))) ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) ∧
        (∀ i j, flowDistMatrix G u i j = (T.dist i j : ℝ)) := by
  classical
  constructor
  · rintro ⟨hfeas, hmin⟩
    let T := graphOfBin G x hfeas.1.symm_x
    have hdist := hfeas.flowDistMatrix_eq_dist harb
    have hmat : flowDistMatrix G u = fun i j ↦ (T.dist i j : ℝ) := funext₂ hdist
    refine ⟨hfeas, T, hfeas.isAdmissibleTree harb, fun T' hadm' ↦ ?_,
      fun i j hij ↦ ⟨fun hTA ↦ hTA.2,
        fun hTA ↦ (hfeas.1.bin_x i j hij).resolve_right fun h1 ↦ hTA ⟨hij, h1⟩⟩, hdist⟩
    obtain ⟨u', hfeas'⟩ := isF0LNoReturnFeasible_of_isAdmissibleTree hadm'
    have hT'_eq := graphOfBin_edgeInd hadm'.1 hfeas'.1.symm_x
    have hmat' : flowDistMatrix G u' = fun i j ↦ (T'.dist i j : ℝ) :=
      funext₂ fun i j ↦ by rw [hfeas'.flowDistMatrix_eq_dist harb, hT'_eq]
    rw [← hmat, ← hmat']; exact hmin (edgeInd T') u' hfeas'
  · rintro ⟨hfeas, T, _, hmin, _, hdist⟩
    refine ⟨hfeas, fun x' u' hfeas' ↦ ?_⟩
    rw [show flowDistMatrix G u = fun i j ↦ (T.dist i j : ℝ) from funext₂ hdist,
      show flowDistMatrix G u' = fun i j ↦ ((graphOfBin G x' hfeas'.1.symm_x).dist i j : ℝ) from
        funext₂ (hfeas'.flowDistMatrix_eq_dist harb)]
    exact hmin _ (hfeas'.isAdmissibleTree harb)

/-- Projection form of non-monotone tree optimality: an edge-indicator matrix `x` extends to an
optimal solution `(x, u)` of `IsF0LNoReturnOptimal` if and only if `x` encodes an admissible
spanning tree `T` minimizing `cost` over all admissible spanning trees. -/
theorem exists_isF0LNoReturnOptimal_iff_tree [Nonempty V] (harb : IsArborescent d)
    (cost : (V → V → ℝ) → ℝ) {x : V → V → ℝ} :
    (∃ u, IsF0LNoReturnOptimal G d cost x u) ↔
      ∃ T : SimpleGraph V, IsAdmissibleTree G d T ∧
        (∀ T', IsAdmissibleTree G d T' →
          cost (fun i j ↦ (T.dist i j : ℝ)) ≤ cost (fun i j ↦ (T'.dist i j : ℝ))) ∧
        (∀ i j, G.Adj i j → (T.Adj i j → x i j = 1) ∧ (¬T.Adj i j → x i j = 0)) := by
  classical
  refine ⟨fun ⟨u, hopt⟩ ↦ by
    obtain ⟨_, T, hadm, hmin, hx, _⟩ := (isF0LNoReturnOptimal_iff_tree harb cost).mp hopt
    exact ⟨T, hadm, hmin, hx⟩, ?_⟩
  rintro ⟨T, hadm, hmin, hx⟩
  obtain ⟨u, hu_ind⟩ := isF0LNoReturnFeasible_of_isAdmissibleTree hadm
  have hx_eq : ∀ i j, G.Adj i j → x i j = edgeInd T i j := fun i j hij ↦ by
    by_cases hTA : T.Adj i j <;>
      [rw [(hx i j hij).1 hTA, edgeInd_of_adj hTA]; rw [(hx i j hij).2 hTA, edgeInd_of_not_adj hTA]]
  have hfeas : IsF0LNoReturnFeasible G d x u :=
    ⟨⟨fun i j hij ↦ by rw [hx_eq i j hij, hx_eq j i hij.symm]; exact hu_ind.1.1 i j hij,
      fun i ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ hx_eq i j ((G.mem_neighborFinset i j).mp hj)]
        exact hu_ind.1.2.1 i,
      fun s t hst ↦ ⟨(hu_ind.1.2.2 s t hst).1, (hu_ind.1.2.2 s t hst).2.1,
        (hu_ind.1.2.2 s t hst).2.2.1, fun i j hij ↦ by
          rw [hx_eq i j hij]; exact (hu_ind.1.2.2 s t hst).2.2.2 i j hij⟩⟩,
      hu_ind.2.1, fun s t hst i j hij ↦ by rw [hx_eq i j hij]; exact hu_ind.2.2.1 s t hst i j hij,
      hu_ind.2.2.2⟩
  have hT_eq := graphOfBin_edgeInd hadm.1 hu_ind.1.symm_x
  exact ⟨u, (isF0LNoReturnOptimal_iff_tree harb cost).mpr ⟨hfeas, T, hadm, hmin, hx,
    fun i j ↦ by rw [hu_ind.flowDistMatrix_eq_dist harb i j, hT_eq]⟩⟩

end F0LNoReturnTheory

/-- Cyclic-network failure witness on `Fin 4` (`cycleGraph 4`, `d = ![2, 2, 2, 2]`): even under the
full repaired `IsF0LNoReturnFeasible` constraints, routing commodity `(0, 1)` along the 3-hop
simple path `0 → 3 → 2 → 1` is feasible and produces `flowDistMatrix ⊤ u 0 1 = 3`, strictly
exceeding the true cycle distance `(cycleGraph 4).dist 0 1 = 1`. -/
theorem f0l_noReturn_cycle_counterexample :
    let G : SimpleGraph (Fin 4) := ⊤; let d : Fin 4 → ℕ := ![2, 2, 2, 2]
    let C4 : SimpleGraph (Fin 4) := cycleGraph 4
    ∃ u : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      ¬IsArborescent d ∧ IsAdmissibleConnected G d C4 ∧
      IsF0LNoReturnFeasible G d (edgeInd C4) u ∧ flowDistMatrix G u 0 1 = 3 ∧
      ((C4.dist 0 1 : ℝ) = 1) ∧ (C4.dist 0 1 : ℝ) < flowDistMatrix G u 0 1 := by
  let G : SimpleGraph (Fin 4) := ⊤; let d : Fin 4 → ℕ := ![2, 2, 2, 2]
  let C4 : SimpleGraph (Fin 4) := cycleGraph 4
  let w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ := fun s t i j ↦
    if (s = 0 ∧ t = 1 ∧ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 1))) ∨
       (s = 0 ∧ t = 2 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))) ∨
       (s = 0 ∧ t = 3 ∧ i = 0 ∧ j = 3) ∨ (s = 1 ∧ t = 2 ∧ i = 1 ∧ j = 2) ∨
       (s = 1 ∧ t = 3 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))) ∨
       (s = 2 ∧ t = 3 ∧ i = 2 ∧ j = 3) then 1 else 0
  have hadm : IsAdmissibleConnected G d C4 := (isAdmissibleConnected_iff_degree G d C4).mpr
    ⟨le_top, connected_cycleGraph_add_one, fun v ↦ by
      rw [cycleGraph_degree_three_le]; fin_cases v <;> rfl⟩
  have hfeas0 := isF0LFeasible_of_int le_top ((isAdmissibleConnected_iff_degree G d C4).mp hadm).2.2
    w (by decide)
  have hcap_int : ∀ s t : Fin 4, s < t → ∀ i j : Fin 4, G.Adj i j →
      w s t i j + w s t j i ≤ if C4.Adj i j then 1 else 0 := by decide
  have hnr_int : ∀ s t : Fin 4, s < t → ∀ i : Fin 4,
      (∑ j ∈ G.neighborFinset i, w s t i j ≤ 1) ∧ (∑ j ∈ G.neighborFinset i, w s t j i ≤ 1) := by
    decide
  have hnr : IsF0LNoReturnFeasible G d (edgeInd C4) (fun s t i j ↦ (w s t i j : ℝ)) :=
    ⟨hfeas0, fun s t _ i j _ ↦ by dsimp only [w]; split_ifs <;> simp,
      fun s t hst i j hij ↦ by
        dsimp only; rw [edgeInd_def]; have hc := hcap_int s t hst i j hij
        split_ifs at hc ⊢ <;> exact_mod_cast hc,
      fun s t hst i ↦ ⟨by dsimp only; exact_mod_cast (hnr_int s t hst i).1,
        by dsimp only; exact_mod_cast (hnr_int s t hst i).2⟩⟩
  have hflow01 : flowDistMatrix G (fun s t i j ↦ (w s t i j : ℝ)) 0 1 = 3 := by
    rw [flowDistMatrix_of_lt G _ (by decide : (0 : Fin 4) < 1)]
    exact_mod_cast (by decide : ∑ i : Fin 4, ∑ j ∈ G.neighborFinset i, w 0 1 i j = 3)
  have hdist01 : (C4.dist 0 1 : ℝ) = 1 :=
    by exact_mod_cast C4.dist_eq_one_iff_adj.mpr (by decide : C4.Adj 0 1)
  exact ⟨fun s t i j ↦ (w s t i j : ℝ), by rw [isArborescent_iff]; decide, hadm, hnr, hflow01,
    hdist01, by rw [hflow01, hdist01]; norm_num⟩

/-- Concrete non-monotone witness on `Fin 3` (`G = ⊤`, `d = ![1, 2, 1]`, `T = pathGraph 3`) with
quadratic target-distance objective `cost D = (D 0 2 - 2) ^ 2` (`¬Monotone cost`), verifying joint
satisfiability and optimality of `IsF0LNoReturnOptimal`. -/
theorem pathGraph_three_f0l_noReturn_witness :
    let G : SimpleGraph (Fin 3) := ⊤; let d : Fin 3 → ℕ := ![1, 2, 1]
    let cost : (Fin 3 → Fin 3 → ℝ) → ℝ := fun D ↦ (D 0 2 - 2) ^ 2
    ¬Monotone cost ∧ ∃ u : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
      IsF0LNoReturnOptimal G d cost (edgeInd (pathGraph 3)) u ∧ cost (flowDistMatrix G u) = 0 := by
  let G : SimpleGraph (Fin 3) := ⊤; let d : Fin 3 → ℕ := ![1, 2, 1]
  let cost : (Fin 3 → Fin 3 → ℝ) → ℝ := fun D ↦ (D 0 2 - 2) ^ 2
  have hnot_mono : ¬Monotone cost := fun hmono ↦ by
    have := hmono (fun _ _ ↦ (by norm_num : (0 : ℝ) ≤ 2)); norm_num [cost] at this
  have hadm : IsAdmissibleTree G d (pathGraph 3) := pathGraph_three_hub_leaf_neighbors.1
  obtain ⟨u, hopt⟩ := (exists_isF0LNoReturnOptimal_iff_tree hadm.isArborescent cost
    (x := edgeInd (pathGraph 3))).mpr ⟨pathGraph 3, hadm,
      fun T' _ ↦ by simp [cost, dist_pathGraph_three_zero_two, sq_nonneg],
      fun _ _ _ ↦ ⟨edgeInd_of_adj, edgeInd_of_not_adj⟩⟩
  refine ⟨hnot_mono, u, hopt, ?_⟩; change (flowDistMatrix G u 0 2 - 2) ^ 2 = 0
  rw [hopt.1.flowDistMatrix_eq_dist hadm.isArborescent 0 2,
    graphOfBin_edgeInd le_top hopt.1.1.symm_x, dist_pathGraph_three_zero_two]; norm_num

end F0LNoReturn

/-! ### 2. Repaired Variable-Edge-Length Extension of `F1L` -/

section WeightedF1L

private lemma walkWeight_dropUntil_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} (ht : ∀ a b, G.Adj a b → 0 ≤ t a b) {v w : V} (q : G.Walk v w)
    {u : V} (hu : u ∈ q.support) : walkWeight t (q.dropUntil u hu) ≤ walkWeight t q := by
  have h := congrArg (walkWeight t) (Walk.take_spec q hu)
  rw [walkWeight_append] at h; linarith [walkWeight_nonneg ht (q.takeUntil u hu)]

private lemma walkWeight_bypass_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} (ht : ∀ a b, G.Adj a b → 0 ≤ t a b) {i j : V} (w : G.Walk i j) :
    walkWeight t w.bypass ≤ walkWeight t w := by
  induction w with
  | nil => rfl
  | cons hadj p ih =>
    simp only [Walk.bypass]; split_ifs with hu
    · exact (walkWeight_dropUntil_le ht p.bypass hu).trans
        (ih.trans (le_add_of_nonneg_left (ht _ _ hadj)))
    · rw [walkWeight_cons, walkWeight_cons]; linarith

/-- Under nonnegative edge lengths `t` on a tree `T`, the weighted tree distance between `i` and
`j` never exceeds the weight `walkWeight t w` of any walk `w : T.Walk i j`. -/
theorem weightedTreeDist_le_walkWeight {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {t : V → V → ℝ} (ht : ∀ a b, T.Adj a b → 0 ≤ t a b) {i j : V} (w : T.Walk i j) :
    weightedTreeDist T hT t i j ≤ walkWeight t w := by
  classical
  rw [weightedTreeDist_eq_walkWeight hT t w.bypass_isPath]; exact walkWeight_bypass_le ht w

/-- Triangle inequality for `weightedTreeDist` under nonnegative edge lengths on a tree `T`. -/
theorem weightedTreeDist_triangle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {t : V → V → ℝ} (ht : ∀ a b, T.Adj a b → 0 ≤ t a b) (i k j : V) :
    weightedTreeDist T hT t i j ≤
      weightedTreeDist T hT t i k + weightedTreeDist T hT t k j := by
  rw [weightedTreeDist_def T hT t i k, weightedTreeDist_def T hT t k j, ← walkWeight_append]
  exact weightedTreeDist_le_walkWeight hT ht
    (((hT.existsUnique_path i k).choose).append ((hT.existsUnique_path k j).choose))

section WeightedF1LDefs

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : V → ℕ) (L M : ℝ) (t μ x D : V → V → ℝ) (y : V → V → V → ℝ)

/-- Repaired feasibility predicate for variable-edge-length Bellman-distance MILP, incorporating
continuous distances `D i j ∈ [0, L]`, the active-edge lower bound `t i j * x i j ≤ D i j`, and
the weighted big-`M` step `D k j + t i k - M * (1 - y i k j) ≤ D i j`. -/
def IsWeightedF1LFeasible : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
    (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
    (∀ i j, i ≠ j → D i j = D j i ∧ 0 ≤ D i j ∧ D i j ≤ L) ∧
    (∀ i j, G.Adj i j → t i j * x i j ≤ D i j) ∧
    (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j = 0 ∨ y i k j = 1) ∧
    (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j ≤ x i k) ∧
    (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
    (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
    (∀ i j k, i < j → G.Adj i k → k ≠ j → D k j + t i k - M * (1 - y i k j) ≤ D i j)

/-- Definitional expansion of `IsWeightedF1LFeasible`. -/
theorem isWeightedF1LFeasible_def : IsWeightedF1LFeasible G d L M t x D y =
    ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ 0 ≤ D i j ∧ D i j ≤ L) ∧
      (∀ i j, G.Adj i j → t i j * x i j ≤ D i j) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j = 0 ∨ y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j ≤ x i k) ∧
      (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
      (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → D k j + t i k - M * (1 - y i k j) ≤ D i j)) := rfl

/-- Logical characterization of `IsWeightedF1LFeasible`. -/
@[simp, grind =]
theorem isWeightedF1LFeasible_iff : IsWeightedF1LFeasible G d L M t x D y ↔
    (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ 0 ≤ D i j ∧ D i j ≤ L) ∧
      (∀ i j, G.Adj i j → t i j * x i j ≤ D i j) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j = 0 ∨ y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j ≤ x i k) ∧
      (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
      (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → D k j + t i k - M * (1 - y i k j) ≤ D i j) := Iff.rfl

/-- Optimality predicate for `IsWeightedF1LFeasible` minimizing the linear requirement-weighted
distance objective `f1lObj μ D`. -/
def IsWeightedF1LOptimal : Prop :=
  IsWeightedF1LFeasible G d L M t x D y ∧
    ∀ x' D' y', IsWeightedF1LFeasible G d L M t x' D' y' → f1lObj μ D ≤ f1lObj μ D'

/-- Definitional expansion of `IsWeightedF1LOptimal`. -/
theorem isWeightedF1LOptimal_def : IsWeightedF1LOptimal G d L M t μ x D y =
    (IsWeightedF1LFeasible G d L M t x D y ∧
      ∀ x' D' y', IsWeightedF1LFeasible G d L M t x' D' y' → f1lObj μ D ≤ f1lObj μ D') := rfl

/-- Logical characterization of `IsWeightedF1LOptimal`. -/
@[simp, grind =]
theorem isWeightedF1LOptimal_iff : IsWeightedF1LOptimal G d L M t μ x D y ↔
    IsWeightedF1LFeasible G d L M t x D y ∧
      ∀ x' D' y', IsWeightedF1LFeasible G d L M t x' D' y' → f1lObj μ D ≤ f1lObj μ D' := Iff.rfl

end WeightedF1LDefs

private lemma exists_min_bad_lt_local {V : Type*} [Finite V] [LinearOrder V] (D : V → V → ℝ)
    (P : V → V → Prop) (hP_refl : ∀ v, P v v) (hP_symm : ∀ u v, u ≠ v → P u v → P v u)
    (hD_symm : ∀ u v, u ≠ v → D u v = D v u) (hbad : ∃ a b, ¬P a b) :
    ∃ i j, i < j ∧ ¬P i j ∧ ∀ u v, D u v < D i j → P u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨a, b, hab⟩ := hbad
  let S : Finset (V × V) := Finset.univ.filter (fun q ↦ ¬P q.1 q.2)
  obtain ⟨⟨u, v⟩, huv_mem, huv_min⟩ := Finset.exists_min_image S (fun q ↦ D q.1 q.2)
    ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have huv_bad : ¬P u v := (Finset.mem_filter.mp huv_mem).2
  have huv_ne : u ≠ v := fun hEq ↦ huv_bad (hEq ▸ hP_refl u)
  have hmin : ∀ p q, D p q < D u v → P p q := fun p q hlt ↦ by
    by_contra hpq; linarith [huv_min (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)]
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · exact ⟨u, v, hlt, huv_bad, hmin⟩
  · exact ⟨v, u, hgt, fun h ↦ huv_bad (hP_symm v u huv_ne.symm h),
      by rw [hD_symm v u huv_ne.symm]; exact hmin⟩

section WeightedF1LTheory

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : V → ℕ} {L M : ℝ} {t x D : V → V → ℝ} {y : V → V → V → ℝ}

/-- Edge-variable symmetry extracted from `IsWeightedF1LFeasible`. -/
theorem IsWeightedF1LFeasible.symm_x (h : IsWeightedF1LFeasible G d L M t x D y) :
    ∀ i j, G.Adj i j → x i j = x j i := fun i j hij ↦ (h.1 i j hij).1

/-- Edge-variable binarity extracted from `IsWeightedF1LFeasible`. -/
theorem IsWeightedF1LFeasible.bin_x (h : IsWeightedF1LFeasible G d L M t x D y) :
    ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1 := fun i j hij ↦ (h.1 i j hij).2

/-- Prescribed vertex-degree equations extracted from `IsWeightedF1LFeasible`. -/
theorem IsWeightedF1LFeasible.deg_x (h : IsWeightedF1LFeasible G d L M t x D y) :
    ∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ) := h.2.1

private lemma IsWeightedF1LFeasible.exists_step (h : IsWeightedF1LFeasible G d L M t x D y)
    {i j : V} (hij : i < j) (hna : ¬(graphOfBin G x h.symm_x).Adj i j) :
    ∃ k : V, (graphOfBin G x h.symm_x).Adj i k ∧ D k j + t i k ≤ D i j := by
  have hsum : ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 := by
    by_cases hadj : G.Adj i j
    · rw [h.2.2.2.2.2.2.2.1 i j hij hadj,
        (h.bin_x i j hadj).resolve_right fun h1 ↦ hna ⟨hadj, h1⟩]; norm_num
    · exact h.2.2.2.2.2.2.2.2.1 i j hij hadj
  obtain ⟨k, hk_mem, hky_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; norm_num)
  have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
  have hik : G.Adj i k := (G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk_mem).2
  have hky1 : y i k j = 1 := (h.2.2.2.2.2.1 i j k hij hik hkj).resolve_left hky_ne
  have hxik1 : x i k = 1 := by
    have hle := h.2.2.2.2.2.2.1 i j k hij hik hkj; rcases h.bin_x i k hik with h0 | h1 <;> linarith
  have hbig := h.2.2.2.2.2.2.2.2.2 i j k hij hik hkj; rw [hky1] at hbig
  exact ⟨k, ⟨hik, hxik1⟩, by linarith⟩

/-- Under strictly positive edge lengths `t` on a nonempty finite vertex set, every feasible
solution of `IsWeightedF1LFeasible` defines a connected active subgraph `graphOfBin G x h.symm_x`.
-/
theorem IsWeightedF1LFeasible.connected [Nonempty V] (ht_pos : ∀ a b, G.Adj a b → 0 < t a b)
    (h : IsWeightedF1LFeasible G d L M t x D y) : (graphOfBin G x h.symm_x).Connected := by
  set H := graphOfBin G x h.symm_x; refine SimpleGraph.Connected.mk ?_; by_contra hnot
  have hbad : ∃ a b : V, ¬H.Reachable a b := by simpa [SimpleGraph.Preconnected] using hnot
  obtain ⟨i, j, hij, hnr, hmin⟩ := exists_min_bad_lt_local D H.Reachable Reachable.refl
    (fun _ _ _ hr ↦ hr.symm) (fun u v huv ↦ (h.2.2.2.1 u v huv).1) hbad
  obtain ⟨k, hik, hstep⟩ := h.exists_step hij (fun hadj ↦ hnr hadj.reachable)
  exact hnr (hik.reachable.trans (hmin k j (by linarith [ht_pos i k hik.1])))

/-- Under an arborescent degree sequence and strictly positive edge lengths, the active subgraph of
any `IsWeightedF1LFeasible` solution is an admissible spanning tree. -/
theorem IsWeightedF1LFeasible.isAdmissibleTree [Nonempty V] (harb : IsArborescent d)
    (ht_pos : ∀ a b, G.Adj a b → 0 < t a b) (h : IsWeightedF1LFeasible G d L M t x D y) :
    IsAdmissibleTree G d (graphOfBin G x h.symm_x) :=
  isAdmissibleTree_of_f0l_connected harb h.symm_x h.bin_x h.deg_x (h.connected ht_pos)

/-- Distance lower bound for `IsWeightedF1LFeasible`: under an arborescent degree sequence `d` and
positive symmetric edge lengths `t`, `D a b` bounds `weightedTreeDist` of the active tree from
above for every vertex pair `(a, b)`. -/
theorem IsWeightedF1LFeasible.weightedTreeDist_le_D [Nonempty V] (harb : IsArborescent d)
    (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a)
    (h : IsWeightedF1LFeasible G d L M t x D y) (a b : V) :
    weightedTreeDist (graphOfBin G x h.symm_x)
      (h.isAdmissibleTree harb (fun u v huv ↦ (ht u v huv).1)).2.1 t a b ≤ D a b := by
  set T := graphOfBin G x h.symm_x
  let hT : T.IsTree := (h.isAdmissibleTree harb (fun u v huv ↦ (ht u v huv).1)).2.1
  have ht_nn : ∀ u v, T.Adj u v → 0 ≤ t u v := fun u v huv ↦ le_of_lt (ht u v huv.1).1
  have ht_sym : ∀ u v, T.Adj u v → t u v = t v u := fun u v huv ↦ (ht u v huv.1).2
  by_contra hnot
  obtain ⟨i, j, hij, hlt, hmin⟩ := exists_min_bad_lt_local D
    (fun u v ↦ weightedTreeDist T hT t u v ≤ D u v) (fun v ↦ by simp [h.2.2.1])
    (fun u v huv hle ↦ by
      rw [weightedTreeDist_comm hT ht_sym, (h.2.2.2.1 v u huv.symm).1]; exact hle)
    (fun u v huv ↦ (h.2.2.2.1 u v huv).1) ⟨a, b, hnot⟩
  push Not at hlt
  have hna : ¬T.Adj i j := fun hadj ↦ by
    rw [weightedTreeDist_of_adj hT t hadj] at hlt
    have hlb := h.2.2.2.2.1 i j hadj.1; rw [hadj.2, mul_one] at hlb; linarith
  obtain ⟨k, hik, hstep⟩ := h.exists_step hij hna
  have hkj_ge := hmin k j (by linarith [(ht i k hik.1).1])
  have htri := weightedTreeDist_triangle hT ht_nn i k j
  rw [weightedTreeDist_of_adj hT t hik] at htri; linarith

/-- Canonical feasible realization for `IsWeightedF1LFeasible`: every admissible spanning tree `T`
with weighted diameter bounded by `L` and big-`M` satisfying `L + t i k ≤ M` on edges of `G` admits
binary path-step indicators `y` making `(edgeInd T, weightedTreeDist T hadm.2.1 t, y)` feasible. -/
theorem isWeightedF1LFeasible_of_isAdmissibleTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hadm : IsAdmissibleTree G d T) (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a)
    (hL : ∀ i j, weightedTreeDist T hadm.2.1 t i j ≤ L)
    (hM : ∀ i k, G.Adj i k → L + t i k ≤ M) : ∃ y : V → V → V → ℝ,
      IsWeightedF1LFeasible G d L M t (edgeInd T) (weightedTreeDist T hadm.2.1 t) y := by
  classical
  obtain ⟨hle, hT, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hadm
  have ht_nn : ∀ a b, T.Adj a b → 0 ≤ t a b := fun a b hab ↦ le_of_lt (ht a b (hle hab)).1
  have ht_sym : ∀ a b, T.Adj a b → t a b = t b a := fun a b hab ↦ (ht a b (hle hab)).2
  let nextV : V → V → V := fun i j ↦ (hT.existsUnique_path i j).choose.snd
  have hstep : ∀ i j : V, i ≠ j → T.Adj i (nextV i j) ∧
      weightedTreeDist T hT t i j = t i (nextV i j) + weightedTreeDist T hT t (nextV i j) j := by
    intro i j hij; let p := (hT.existsUnique_path i j).choose
    have hp : p.IsPath := (hT.existsUnique_path i j).choose_spec.1
    cases hpeq : p with
    | nil => exact absurd rfl hij
    | @cons _ q _ hadj_iq p_tail =>
      have hp_cons : (Walk.cons hadj_iq p_tail).IsPath := hpeq ▸ hp
      have hsnd : nextV i j = q := by change p.snd = q; rw [hpeq, Walk.snd_cons]
      rw [hsnd]; refine ⟨hadj_iq, ?_⟩
      rw [weightedTreeDist_eq_walkWeight hT t hp_cons,
        weightedTreeDist_eq_walkWeight hT t hp_cons.of_cons, walkWeight_cons]
  let y : V → V → V → ℝ := fun i k j ↦ if i ≠ j ∧ ¬T.Adj i j ∧ k = nextV i j then 1 else 0
  have hsum_na : ∀ i j, i < j → ¬T.Adj i j →
      ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 := fun i j hij hna ↦ by
    have hne : i ≠ j := ne_of_lt hij; have hk₀_T : T.Adj i (nextV i j) := (hstep i j hne).1
    rw [Finset.sum_eq_single (nextV i j)]; · simp [y, hne, hna]
    · intro k _ hkne; simp [y, hne, hna, hkne]
    · exact fun hnot ↦ absurd (Finset.mem_erase.mpr
        ⟨fun (hEq : nextV i j = j) ↦ hna (hEq ▸ hk₀_T),
          (G.mem_neighborFinset i _).mpr (hle hk₀_T)⟩) hnot
  refine ⟨y, fun i j _ ↦ ⟨edgeInd_symm T i j, edgeInd_eq_zero_or_one T i j⟩,
    fun i ↦ by rw [sum_edgeInd_eq_degree hle i, hdeg i], fun i ↦ weightedTreeDist_self T hT t i,
    fun i j _ ↦ ⟨weightedTreeDist_comm hT ht_sym i j, weightedTreeDist_nonneg hT ht_nn i j, hL i j⟩,
    fun i j _ ↦ ?_, fun _ _ _ _ _ _ ↦ by dsimp only [y]; split_ifs <;> simp,
    fun i j k _ _ _ ↦ ?_, fun i j hij _ ↦ ?_,
    fun i j hij hna_G ↦ hsum_na i j hij fun h ↦ hna_G (hle h), fun i j k _ hik _ ↦ ?_⟩
  · by_cases hTA : T.Adj i j
    · rw [edgeInd_of_adj hTA, mul_one, weightedTreeDist_of_adj hT t hTA]
    · rw [edgeInd_of_not_adj hTA, mul_zero]; exact weightedTreeDist_nonneg hT ht_nn i j
  · dsimp only [y]; split_ifs with h1
    · rw [h1.2.2, edgeInd_of_adj (hstep i j h1.1).1]
    · rcases edgeInd_eq_zero_or_one T i k with h0 | h1' <;> linarith
  · by_cases hTA : T.Adj i j
    · rw [edgeInd_of_adj hTA, sub_self]; exact Finset.sum_eq_zero fun k _ ↦ by simp [y, hTA]
    · rw [edgeInd_of_not_adj hTA, sub_zero]; exact hsum_na i j hij hTA
  · dsimp only [y]; split_ifs with h1
    · have hEq : weightedTreeDist T hT t i j = t i k + weightedTreeDist T hT t k j := by
        rw [h1.2.2]; exact (hstep i j h1.1).2
      linarith
    · linarith [hL k j, weightedTreeDist_nonneg hT ht_nn i j, hM i k hik]

/-- Universal validity of `IsWeightedF1LOptimal`: under an arborescent degree sequence `d`,
positive symmetric edge lengths `t`, weighted tree-diameter bound `L`, big-`M` bound
`L + t i k ≤ M`, and nonnegative off-diagonal requirements `μ`, every optimal solution `(x, D, y)`
defines an admissible tree minimizing weighted communication cost with matching objective value. -/
theorem weighted_f1l_validity_forall [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a)
    (hL : ∀ (T : SimpleGraph V) (hadm : IsAdmissibleTree G d T) (i j : V),
      weightedTreeDist T hadm.2.1 t i j ≤ L)
    (hM : ∀ i k, G.Adj i k → L + t i k ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hopt : IsWeightedF1LOptimal G d L M t μ x D y) :
    let T := graphOfBin G x hopt.1.symm_x
    ∃ hadm : IsAdmissibleTree G d T,
      (∀ (T' : SimpleGraph V) (hadm' : IsAdmissibleTree G d T'),
        f1lObj μ (weightedTreeDist T hadm.2.1 t) ≤ f1lObj μ (weightedTreeDist T' hadm'.2.1 t)) ∧
      f1lObj μ D = f1lObj μ (weightedTreeDist T hadm.2.1 t) := by
  classical
  set T := graphOfBin G x hopt.1.symm_x
  have hadm : IsAdmissibleTree G d T := hopt.1.isAdmissibleTree harb fun a b hab ↦ (ht a b hab).1
  have hge_obj : f1lObj μ (weightedTreeDist T hadm.2.1 t) ≤ f1lObj μ D :=
    sum_mul_mono_dist hμ fun i j _ ↦ hopt.1.weightedTreeDist_le_D harb ht i j
  obtain ⟨yT, hyT⟩ := isWeightedF1LFeasible_of_isAdmissibleTree hadm ht (hL T hadm) hM
  refine ⟨hadm, fun T' hadm' ↦ ?_,
    le_antisymm (hopt.2 (edgeInd T) (weightedTreeDist T hadm.2.1 t) yT hyT) hge_obj⟩
  obtain ⟨y', hy'⟩ := isWeightedF1LFeasible_of_isAdmissibleTree hadm' ht (hL T' hadm') hM
  linarith [hopt.2 (edgeInd T') (weightedTreeDist T' hadm'.2.1 t) y' hy',
    le_antisymm (hopt.2 (edgeInd T) (weightedTreeDist T hadm.2.1 t) yT hyT) hge_obj]

/-- Under strictly positive off-diagonal requirement weights `μ`, every `IsWeightedF1LOptimal`
solution recovers the exact weighted tree distances `D i j = weightedTreeDist T hadm.2.1 t i j` on
all vertex pairs. -/
theorem weighted_f1l_eq_dist_of_pos [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a)
    (hL : ∀ (T : SimpleGraph V) (hadm : IsAdmissibleTree G d T) (i j : V),
      weightedTreeDist T hadm.2.1 t i j ≤ L)
    (hM : ∀ i k, G.Adj i k → L + t i k ≤ M) (hμ : ∀ i j, i ≠ j → 0 < μ i j)
    (hopt : IsWeightedF1LOptimal G d L M t μ x D y) :
    let T := graphOfBin G x hopt.1.symm_x
    ∃ hadm : IsAdmissibleTree G d T, ∀ i j : V, D i j = weightedTreeDist T hadm.2.1 t i j := by
  obtain ⟨hadm, -, heq⟩ :=
    weighted_f1l_validity_forall harb ht hL hM (fun i j hij ↦ (hμ i j hij).le) hopt
  set T := graphOfBin G x hopt.1.symm_x; refine ⟨hadm, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hopt.1.2.2.1, weightedTreeDist_self]
  · have hzero : ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        μ u v * (D u v - weightedTreeDist T hadm.2.1 t u v) = 0 := by
      have hdiff : f1lObj μ D - f1lObj μ (weightedTreeDist T hadm.2.1 t) = 0 := sub_eq_zero.mpr heq
      rw [f1lObj_def, f1lObj_def, ← Finset.sum_sub_distrib] at hdiff
      convert hdiff using 2 with u; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hnn : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
        0 ≤ μ u v * (D u v - weightedTreeDist T hadm.2.1 t u v) :=
      fun u v hv ↦ mul_nonneg (hμ u v (Finset.mem_erase.mp hv).1.symm).le
        (sub_nonneg.mpr (hopt.1.weightedTreeDist_le_D harb ht u v))
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg (hnn u)).mp hzero i (Finset.mem_univ i)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (hnn i)).mp hrow j
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hμ i j hij)))

/-- Existential validity of `IsWeightedF1LOptimal`: whenever at least one admissible spanning tree
exists, there exists an admissible spanning tree `T` minimizing weighted communication cost and a
corresponding `IsWeightedF1LOptimal` solution `(x, D, y)` with `D = weightedTreeDist T hadm.2.1 t`.
-/
theorem weighted_f1l_validity_exists {μ : V → V → ℝ}
    (ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a)
    (hL : ∀ (T : SimpleGraph V) (hadm : IsAdmissibleTree G d T) (i j : V),
      weightedTreeDist T hadm.2.1 t i j ≤ L)
    (hM : ∀ i k, G.Adj i k → L + t i k ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hex : ∃ T : SimpleGraph V, IsAdmissibleTree G d T) :
    ∃ (T : SimpleGraph V) (hadm : IsAdmissibleTree G d T) (x D : V → V → ℝ) (y : V → V → V → ℝ),
      (∀ (T' : SimpleGraph V) (hadm' : IsAdmissibleTree G d T'),
        f1lObj μ (weightedTreeDist T hadm.2.1 t) ≤ f1lObj μ (weightedTreeDist T' hadm'.2.1 t)) ∧
      IsWeightedF1LOptimal G d L M t μ x D y ∧
      (∀ i j, D i j = weightedTreeDist T hadm.2.1 t i j) := by
  classical
  obtain ⟨T₀, hadm₀⟩ := hex; have : Nonempty V := hadm₀.2.1.connected.nonempty
  obtain ⟨⟨T, hadm⟩, -, hmin_sub⟩ :=
    Finset.exists_min_image (Finset.univ : Finset {T : SimpleGraph V // IsAdmissibleTree G d T})
      (fun q ↦ f1lObj μ (weightedTreeDist q.1 q.2.2.1 t)) ⟨⟨T₀, hadm₀⟩, Finset.mem_univ _⟩
  have hmin : ∀ (T' : SimpleGraph V) (hadm' : IsAdmissibleTree G d T'),
      f1lObj μ (weightedTreeDist T hadm.2.1 t) ≤ f1lObj μ (weightedTreeDist T' hadm'.2.1 t) :=
    fun T' hadm' ↦ hmin_sub ⟨T', hadm'⟩ (Finset.mem_univ _)
  obtain ⟨y, hy⟩ := isWeightedF1LFeasible_of_isAdmissibleTree hadm ht (hL T hadm) hM
  refine ⟨T, hadm, edgeInd T, weightedTreeDist T hadm.2.1 t, y, hmin, ⟨hy, fun x' D' y' hf' ↦ ?_⟩,
    fun _ _ ↦ rfl⟩
  exact (hmin _ (hf'.isAdmissibleTree hadm.isArborescent fun a b hab ↦ (ht a b hab).1)).trans
    (sum_mul_mono_dist hμ fun i j _ ↦ hf'.weightedTreeDist_le_D hadm.isArborescent ht i j)

end WeightedF1LTheory

end WeightedF1L

/-! ### 3. Concrete Non-Unit-Weight Intended-Domain Witness (`pathGraph 3`) -/

section WeightedF1LWitness

private lemma eq_pathGraph_three_of_adm {T : SimpleGraph (Fin 3)}
    (hT : IsAdmissibleTree ⊤ ![1, 2, 1] T) : T = pathGraph 3 := by
  classical
  obtain ⟨-, -, hdeg⟩ := (isAdmissibleTree_iff_degree ⊤ ![1, 2, 1] T).mp hT
  have h1 : T.neighborFinset 1 = {0, 2} := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ by
      have hne : v ≠ 1 := (T.ne_of_adj ((T.mem_neighborFinset 1 v).mp hv)).symm
      fin_cases v <;> simp at hne ⊢)
    (by rw [T.card_neighborFinset_eq_degree, hdeg 1]; decide)
  have hadj10 : T.Adj 1 0 := (T.mem_neighborFinset 1 0).mp (by rw [h1]; decide)
  have hadj12 : T.Adj 1 2 := (T.mem_neighborFinset 1 2).mp (by rw [h1]; decide)
  have hna02 : ¬T.Adj 0 2 := hT.not_adj_leaves (by decide) (by decide) (by decide)
  have hna20 : ¬T.Adj 2 0 := hT.not_adj_leaves (by decide) (by decide) (by decide)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, pathGraph_adj,
      hadj10, hadj10.symm, hadj12, hadj12.symm, hna02, hna20, T.loopless.irrefl] <;> decide

/-- Concrete non-unit-weight witness on `Fin 3` (`G = ⊤`, `d = ![1, 2, 1]`, `t 0 1 = t 1 0 = 2`,
`t 1 2 = t 2 1 = 3`, `t 0 2 = t 2 0 = 10`, `L = 5`, `M = 15`, positive off-diagonal `μ`) verifying
joint satisfiability and exact distance recovery for `IsWeightedF1LOptimal` on `pathGraph 3` with
optimal objective value `20`. -/
theorem pathGraph_three_weighted_f1l_witness :
    let G : SimpleGraph (Fin 3) := ⊤; let d : Fin 3 → ℕ := ![1, 2, 1]
    let t : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 10 else 0
    let μ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
    (∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a) ∧
      t 0 1 = 2 ∧ t 1 2 = 3 ∧ t 0 2 = 10 ∧
      ∃ (D : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → Fin 3 → Fin 3 → ℝ),
        IsWeightedF1LOptimal G d 5 15 t μ (edgeInd (pathGraph 3)) D y ∧
        D 0 1 = 2 ∧ D 1 2 = 3 ∧ D 0 2 = 5 ∧ f1lObj μ D = 20 := by
  let G : SimpleGraph (Fin 3) := ⊤; let d : Fin 3 → ℕ := ![1, 2, 1]
  let t : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 10 else 0
  let μ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
  have ht : ∀ a b, G.Adj a b → 0 < t a b ∧ t a b = t b a := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      simp only [G, top_adj, ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hab
    all_goals first | contradiction | norm_num [t]
  have hadm : IsAdmissibleTree G d (pathGraph 3) := pathGraph_three_hub_leaf_neighbors.1
  have htree : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hw01 : weightedTreeDist (pathGraph 3) htree t 0 1 = 2 := by
    rw [weightedTreeDist_of_adj htree t h01]; norm_num [t]
  have hw12 : weightedTreeDist (pathGraph 3) htree t 1 2 = 3 := by
    rw [weightedTreeDist_of_adj htree t h12]; norm_num [t]
  have hw02 : weightedTreeDist (pathGraph 3) htree t 0 2 = 5 := by
    let p : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
    have hp : p.IsPath := (Walk.IsPath.nil.cons (by decide) (h := h12)).cons
      (by simp [Walk.support_cons, Walk.support_nil]) (h := h01)
    rw [weightedTreeDist_eq_walkWeight htree t hp]
    simp only [p, walkWeight_cons, walkWeight_nil, add_zero, t]; norm_num
  have ht_sym : ∀ a b, (pathGraph 3).Adj a b → t a b = t b a := fun a b hab ↦
    (ht a b ((pathGraph 3).ne_of_adj hab)).2
  have hw_le : ∀ i j : Fin 3, weightedTreeDist (pathGraph 3) htree t i j ≤ 5 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    exacts [by rw [weightedTreeDist_self]; norm_num, by linarith [hw01], by linarith [hw02],
      by rw [weightedTreeDist_comm htree ht_sym]; linarith [hw01],
      by rw [weightedTreeDist_self]; norm_num, by linarith [hw12],
      by rw [weightedTreeDist_comm htree ht_sym]; linarith [hw02],
      by rw [weightedTreeDist_comm htree ht_sym]; linarith [hw12],
      by rw [weightedTreeDist_self]; norm_num]
  have hM : ∀ i k : Fin 3, G.Adj i k → 5 + t i k ≤ 15 := by
    intro i k _; fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> norm_num [t]
  have hμ : ∀ i j : Fin 3, i ≠ j → 0 < μ i j := fun i j hij ↦ by simp [μ, hij]
  obtain ⟨y, hy⟩ := isWeightedF1LFeasible_of_isAdmissibleTree hadm ht hw_le hM
  let D : Fin 3 → Fin 3 → ℝ := weightedTreeDist (pathGraph 3) hadm.2.1 t
  have hopt : IsWeightedF1LOptimal G d 5 15 t μ (edgeInd (pathGraph 3)) D y := by
    refine ⟨hy, fun x' D' y' hf' ↦ ?_⟩
    have hadm' := hf'.isAdmissibleTree hadm.isArborescent fun a b hab ↦ (ht a b hab).1
    have hle := sum_mul_mono_dist (μ := μ) (fun i j hij ↦ (hμ i j hij).le)
      fun i j _ ↦ hf'.weightedTreeDist_le_D hadm.isArborescent ht i j
    have hsame : weightedTreeDist (graphOfBin G x' hf'.symm_x) hadm'.2.1 t = D := by
      have hEq' := eq_pathGraph_three_of_adm hadm'; revert hadm'; rw [hEq']; intro _; rfl
    rwa [hsame] at hle
  have hval : f1lObj μ D = 20 := by
    rw [f1lObj_def]; change ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      μ i j * weightedTreeDist (pathGraph 3) htree t i j = 20
    have hE0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have hE1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have hE2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    simp only [Fin.sum_univ_three, hE0, hE1, hE2]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      weightedTreeDist_comm htree ht_sym 1 0, weightedTreeDist_comm htree ht_sym 2 0,
      weightedTreeDist_comm htree ht_sym 2 1, hw01, hw12, hw02]; norm_num [μ]
  exact ⟨ht, by norm_num [t], by norm_num [t], by norm_num [t], D, y, hopt, hw01, hw12, hw02, hval⟩

end WeightedF1LWitness

end Papers.arxiv_2101_03872

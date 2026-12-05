module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li,
Qing Xu, Jianqiang Wang, and Keqiang Li, "Cooperation Method of Connected and Automated Vehicles
at Unsignalized Intersections: Lane Changing and Arrival Scheduling", arXiv:2109.14175 (v1),
https://arxiv.org/abs/2109.14175. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Data.List.Sort

/-!
# Arrival Scheduling, Minimum Clique Covers, and Traffic Evaluation

This module formalizes the graph-based arrival scheduling method and evaluation indices from
Sections IV-B through IV-D and Section V of `arXiv:2109.14175v1`.

## Main declarations

- `Papers.arxiv_2109_14175.IntersectionConflicts`, `Papers.arxiv_2109_14175.IsArrivalOrdered`,
  `Papers.arxiv_2109_14175.unidirectionalEdges`, `Papers.arxiv_2109_14175.bidirectionalEdges`,
  `Papers.arxiv_2109_14175.symBidirectionalEdges`, `Papers.arxiv_2109_14175.cdgEdges`,
  `Papers.arxiv_2109_14175.conflictGraph`, `Papers.arxiv_2109_14175.coexistingGraph`:
  conflict-set representation, arrival-index ordering, directed conflict edges, symmetrized
  conflict graph, and complement coexisting undirected graph.
- `Papers.arxiv_2109_14175.isClique_iff_induce_eq_top`,
  `Papers.arxiv_2109_14175.IsOrderedCliqueCover`, `Papers.arxiv_2109_14175.cliqueCoverNumber`,
  `Papers.arxiv_2109_14175.IsMinimumCliqueCover`:
  clique characterization via complete induced subgraphs, ordered clique partitions, minimum
  clique cover number $\theta(G)$, and graph-coloring / independent-set duality.
- `Papers.arxiv_2109_14175.bfsOrder`, `Papers.arxiv_2109_14175.greedyCliqueCover`,
  `Papers.arxiv_2109_14175.rankLayersDesc`, `Papers.arxiv_2109_14175.mccHeuristicSchedule`:
  queue-based breadth-first search ordering, first-fit greedy clique covering, descending
  cardinality layer ranking, and complete heuristic clique-cover schedule.
- `Papers.arxiv_2109_14175.layerDepth`, `Papers.arxiv_2109_14175.weightedDepthSum`,
  `Papers.arxiv_2109_14175.weightedDepthSum_rankLayersDesc_le_of_perm`,
  `Papers.arxiv_2109_14175.evacuationTime`, `Papers.arxiv_2109_14175.avgTravelTimeDelay`,
  `Papers.arxiv_2109_14175.platoonArrivalTime`, `Papers.arxiv_2109_14175.poissonArrivalProb`,
  `Papers.arxiv_2109_14175.poissonArrivalProb_eq_poissonMeasure_real`,
  `Papers.arxiv_2109_14175.constantSPATCycleTime`:
  spanning-tree layer depth, rearrangement optimality of descending layer sizes, evacuation
  time, average travel time delay, Poisson arrival law bridged to
  `ProbabilityTheory.poissonMeasure`, and fixed-time signal cycle duration.
- `Papers.arxiv_2109_14175.fig7Conflicts`, `Papers.arxiv_2109_14175.tableISol1` ..
  `Papers.arxiv_2109_14175.tableISol6`, `Papers.arxiv_2109_14175.IsPrecedenceFeasible`,
  `Papers.arxiv_2109_14175.swapVehiclesInLayers`, `Papers.arxiv_2109_14175.AreExternalTwins`:
  concrete 7-vehicle benchmark, precedence feasibility, counterexamples to unrestricted pair
  swapping, and external-twin swap invariance.

## Source correspondence

Corresponds to `bare_jrnl_v1.tex` (`arXiv:2109.14175v1`):
- `\label{equ:ElementRelationship}`, `\label{def:CDG}`, `\label{def:CUG}`:
  `Papers.arxiv_2109_14175.IsArrivalOrdered`, `Papers.arxiv_2109_14175.unidirectionalEdges`,
  `Papers.arxiv_2109_14175.bidirectionalEdges`, `Papers.arxiv_2109_14175.symBidirectionalEdges`,
  `Papers.arxiv_2109_14175.cdgEdges`, `Papers.arxiv_2109_14175.conflictGraph`,
  `Papers.arxiv_2109_14175.coexistingGraph`, `Papers.arxiv_2109_14175.compl_coexistingGraph`,
  `Papers.arxiv_2109_14175.unsymmetrizedCUGEdges_not_symm`.
- `\label{def:clique}`, `\label{def:MCC}`, `\label{algo:MCC}`:
  `Papers.arxiv_2109_14175.isClique_iff_induce_eq_top`,
  `Papers.arxiv_2109_14175.IsOrderedCliqueCover`, `Papers.arxiv_2109_14175.cliqueCoverNumber`,
  `Papers.arxiv_2109_14175.IsMinimumCliqueCover`, `Papers.arxiv_2109_14175.bfsOrder`,
  `Papers.arxiv_2109_14175.greedyCliqueCover`, `Papers.arxiv_2109_14175.rankLayersDesc`,
  `Papers.arxiv_2109_14175.mccHeuristicSchedule`.
- `\label{tab:MCC}`, `\label{equ:ATTD_MCC}`, `\label{Pro:1}`:
  `Papers.arxiv_2109_14175.fig7Conflicts`, `Papers.arxiv_2109_14175.cliqueCoverNumber_fig7CUG`,
  `Papers.arxiv_2109_14175.tableISol1` .. `Papers.arxiv_2109_14175.tableISol6`,
  `Papers.arxiv_2109_14175.weightedDepthSum`,
  `Papers.arxiv_2109_14175.weightedDepthSum_rankLayersDesc_le_of_perm`,
  `Papers.arxiv_2109_14175.swapVehiclesInLayers`,
  `Papers.arxiv_2109_14175.erratum_lemma1_fig7_counterexample`,
  `Papers.arxiv_2109_14175.erratum_lemma1_sameLane_counterexample`,
  `Papers.arxiv_2109_14175.AreExternalTwins`,
  `Papers.arxiv_2109_14175.isMinimumCliqueCover_swapVehiclesInLayers_of_areExternalTwins`.
- `\label{equ:Poisson}`, `\label{def:EvacuationTime}`, `\label{def:ATTD}`:
  `Papers.arxiv_2109_14175.poissonArrivalProb`, `Papers.arxiv_2109_14175.hasSum_poissonArrivalProb`,
  `Papers.arxiv_2109_14175.hasSum_mean_poissonArrivalProb`,
  `Papers.arxiv_2109_14175.hasSum_variance_poissonArrivalProb`,
  `Papers.arxiv_2109_14175.evacuationTime`, `Papers.arxiv_2109_14175.avgTravelTimeDelay`,
  `Papers.arxiv_2109_14175.constantSPATCycleTime`.

## Formalization notes

In `arXiv:2109.14175v1`:
1. Formalization note on `\label{def:CDG}` and `\label{def:CUG}`: under arrival ordering
   (`\label{equ:ElementRelationship}`), $\mathcal{E}_N$ has only pairs with $i < j$, so its
   literal complement is asymmetric when $\mathcal{E}_N \neq \emptyset$
   (`unsymmetrizedCUGEdges_not_symm`); `conflictGraph` and `coexistingGraph` symmetrize it.
2. Statement discrepancy in `\label{Pro:1}`: swapping two conflicting vehicles across layers of a
   minimum clique cover need not preserve cliques (`erratum_lemma1_fig7_counterexample` and
   `erratum_lemma1_sameLane_counterexample`); it does so whenever they are external twins
   (`AreExternalTwins`, `areExternalTwins_fig7_four_five_and_swap_tableISol2`).
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2109_14175

/-! ### 1. Conflict Sets, Arrival Ordering, CDG, and CUG -/

/-- Pairwise conflict sets for $N$ connected and automated vehicles in the car-following zone,
recording for each vehicle $j$ the sets of vehicles having crossing, diverging, converging, or
reachability conflicts with $j$. -/
@[ext]
structure IntersectionConflicts (N : ℕ) where
  /-- Crossing conflict set $\mathcal{C}_j$ of vehicle $j$. -/
  crossing : Fin N → Finset (Fin N)
  /-- Diverging (same-lane car-following) conflict set $\mathcal{D}_j$ of vehicle $j$. -/
  diverging : Fin N → Finset (Fin N)
  /-- Converging (merging) conflict set $\mathcal{V}_j$ of vehicle $j$. -/
  converging : Fin N → Finset (Fin N)
  /-- Reachability conflict set $\mathcal{R}_j$ of vehicle $j$. -/
  reachability : Fin N → Finset (Fin N)
  deriving DecidableEq

/-- Arrival-index ordering condition on conflict sets: every vehicle $i$ recorded in any conflict
set of vehicle $j$ has strictly smaller arrival index $i < j$. -/
def IsArrivalOrdered {N : ℕ} (conf : IntersectionConflicts N) : Prop :=
  ∀ i j : Fin N,
    i ∈ conf.crossing j ∪ conf.diverging j ∪ conf.converging j ∪ conf.reachability j → i < j

lemma isArrivalOrdered_def {N : ℕ} (conf : IntersectionConflicts N) :
    IsArrivalOrdered conf =
      ∀ i j : Fin N,
        i ∈ conf.crossing j ∪ conf.diverging j ∪ conf.converging j ∪ conf.reachability j →
          i < j := rfl

@[simp, grind =]
theorem isArrivalOrdered_iff {N : ℕ} {conf : IntersectionConflicts N} :
    IsArrivalOrdered conf ↔
      ∀ i j : Fin N,
        i ∈ conf.crossing j ∪ conf.diverging j ∪ conf.converging j ∪ conf.reachability j →
          i < j := Iff.rfl

/-- Decidability of `IsArrivalOrdered conf` on `Fin N`. -/
instance instDecidableIsArrivalOrdered {N : ℕ} (conf : IntersectionConflicts N) :
    Decidable (IsArrivalOrdered conf) :=
  inferInstanceAs <| Decidable (∀ i j : Fin N, _ → i < j)

/-- Unidirectional conflict edge set $\mathcal{E}_N^u = \{(i, j) \mid i \in \mathcal{D}_j \cup
\mathcal{R}_j\}$, encoding strict passing-order precedence of $i$ before $j$. -/
def unidirectionalEdges {N : ℕ} (conf : IntersectionConflicts N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e ↦ e.1 ∈ conf.diverging e.2 ∪ conf.reachability e.2

lemma unidirectionalEdges_def {N : ℕ} (conf : IntersectionConflicts N) :
    unidirectionalEdges conf =
      Finset.univ.filter fun e ↦ e.1 ∈ conf.diverging e.2 ∪ conf.reachability e.2 := rfl

@[simp, grind =]
theorem mem_unidirectionalEdges {N : ℕ} {conf : IntersectionConflicts N} {e : Fin N × Fin N} :
    e ∈ unidirectionalEdges conf ↔ e.1 ∈ conf.diverging e.2 ∪ conf.reachability e.2 := by
  simp [unidirectionalEdges]

/-- Raw bidirectional conflict edge set $\mathcal{E}_N^b = \{(i, j) \mid i \in \mathcal{C}_j \cup
\mathcal{V}_j\}$ of interchangeable route conflicts. -/
def bidirectionalEdges {N : ℕ} (conf : IntersectionConflicts N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e ↦ e.1 ∈ conf.crossing e.2 ∪ conf.converging e.2

lemma bidirectionalEdges_def {N : ℕ} (conf : IntersectionConflicts N) :
    bidirectionalEdges conf =
      Finset.univ.filter fun e ↦ e.1 ∈ conf.crossing e.2 ∪ conf.converging e.2 := rfl

@[simp, grind =]
theorem mem_bidirectionalEdges {N : ℕ} {conf : IntersectionConflicts N} {e : Fin N × Fin N} :
    e ∈ bidirectionalEdges conf ↔ e.1 ∈ conf.crossing e.2 ∪ conf.converging e.2 := by
  simp [bidirectionalEdges]

/-- Symmetrized bidirectional conflict edge set containing $(i, j)$ whenever $(i, j)$ or $(j, i)$
lies in `bidirectionalEdges conf`. -/
def symBidirectionalEdges {N : ℕ} (conf : IntersectionConflicts N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e ↦ e ∈ bidirectionalEdges conf ∨ (e.2, e.1) ∈ bidirectionalEdges conf

lemma symBidirectionalEdges_def {N : ℕ} (conf : IntersectionConflicts N) :
    symBidirectionalEdges conf = Finset.univ.filter fun e ↦
      e ∈ bidirectionalEdges conf ∨ (e.2, e.1) ∈ bidirectionalEdges conf := rfl

@[simp, grind =]
theorem mem_symBidirectionalEdges {N : ℕ} {conf : IntersectionConflicts N} {e : Fin N × Fin N} :
    e ∈ symBidirectionalEdges conf ↔
      e ∈ bidirectionalEdges conf ∨ (e.2, e.1) ∈ bidirectionalEdges conf := by
  simp [symBidirectionalEdges]

/-- Conflict directed graph (CDG) edge set $\mathcal{E}_N = \mathcal{E}_N^u \cup
\mathcal{E}_N^b$. -/
def cdgEdges {N : ℕ} (conf : IntersectionConflicts N) : Finset (Fin N × Fin N) :=
  unidirectionalEdges conf ∪ bidirectionalEdges conf

lemma cdgEdges_def {N : ℕ} (conf : IntersectionConflicts N) :
    cdgEdges conf = unidirectionalEdges conf ∪ bidirectionalEdges conf := rfl

@[simp, grind =]
theorem mem_cdgEdges {N : ℕ} {conf : IntersectionConflicts N} {e : Fin N × Fin N} :
    e ∈ cdgEdges conf ↔ e ∈ unidirectionalEdges conf ∨ e ∈ bidirectionalEdges conf :=
  Finset.mem_union

/-- Underlying undirected conflict graph $\mathcal{G}_N$ on `Fin N`, where distinct vehicles $i$
and $j$ are adjacent if and only if $(i, j)$ or $(j, i)$ belongs to `cdgEdges conf`. -/
def conflictGraph {N : ℕ} (conf : IntersectionConflicts N) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ cdgEdges conf ∨ (j, i) ∈ cdgEdges conf)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

lemma conflictGraph_def {N : ℕ} (conf : IntersectionConflicts N) :
    (conflictGraph conf).Adj =
      fun i j ↦ i ≠ j ∧ ((i, j) ∈ cdgEdges conf ∨ (j, i) ∈ cdgEdges conf) := rfl

@[simp, grind =]
theorem conflictGraph_adj {N : ℕ} (conf : IntersectionConflicts N) (i j : Fin N) :
    (conflictGraph conf).Adj i j ↔
      i ≠ j ∧ ((i, j) ∈ cdgEdges conf ∨ (j, i) ∈ cdgEdges conf) := Iff.rfl

private lemma mem_cdgEdges_iff_sets {N : ℕ} (conf : IntersectionConflicts N) (i j : Fin N) :
    (i, j) ∈ cdgEdges conf ↔
      i ∈ conf.diverging j ∨ i ∈ conf.reachability j ∨
        i ∈ conf.crossing j ∨ i ∈ conf.converging j := by
  simp [cdgEdges, or_assoc]

/-- Decidability of adjacency in `conflictGraph conf`. -/
instance instDecidableRelConflictGraphAdj {N : ℕ} (conf : IntersectionConflicts N) :
    DecidableRel (conflictGraph conf).Adj := fun i j ↦
  decidable_of_iff
    (i ≠ j ∧
      ((i ∈ conf.diverging j ∨ i ∈ conf.reachability j ∨
          i ∈ conf.crossing j ∨ i ∈ conf.converging j) ∨
        (j ∈ conf.diverging i ∨ j ∈ conf.reachability i ∨
          j ∈ conf.crossing i ∨ j ∈ conf.converging i)))
    (by rw [conflictGraph_adj, mem_cdgEdges_iff_sets, mem_cdgEdges_iff_sets])

/-- Coexisting undirected graph (CUG) $\overline{\mathcal{G}}_N$, defined as the graph complement
of `conflictGraph conf`, in which adjacent vehicles are conflict-free and may cross the
intersection simultaneously. -/
def coexistingGraph {N : ℕ} (conf : IntersectionConflicts N) : SimpleGraph (Fin N) :=
  (conflictGraph conf)ᶜ

lemma coexistingGraph_def {N : ℕ} (conf : IntersectionConflicts N) :
    coexistingGraph conf = (conflictGraph conf)ᶜ := rfl

@[simp, grind =]
theorem coexistingGraph_adj {N : ℕ} (conf : IntersectionConflicts N) (i j : Fin N) :
    (coexistingGraph conf).Adj i j ↔
      i ≠ j ∧ (i, j) ∉ cdgEdges conf ∧ (j, i) ∉ cdgEdges conf := by
  rw [coexistingGraph_def, SimpleGraph.compl_adj, conflictGraph_adj]; tauto

/-- Decidability of adjacency in `coexistingGraph conf`. -/
instance instDecidableRelCoexistingGraphAdj {N : ℕ} (conf : IntersectionConflicts N) :
    DecidableRel (coexistingGraph conf).Adj :=
  inferInstanceAs <| DecidableRel (conflictGraph conf)ᶜ.Adj

/-- Taking the complement of the coexisting undirected graph recovers the conflict graph. -/
@[simp, grind =]
theorem compl_coexistingGraph {N : ℕ} (conf : IntersectionConflicts N) :
    (coexistingGraph conf)ᶜ = conflictGraph conf :=
  compl_compl (conflictGraph conf)

/-- Unsymmetrized pair complement $\{(u, v) \mid u \neq v \wedge (u, v) \notin \mathcal{E}_N\}$
formed directly from `cdgEdges conf` without symmetrizing reverse pairs. -/
def unsymmetrizedCUGEdges {N : ℕ} (conf : IntersectionConflicts N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e ↦ e.1 ≠ e.2 ∧ e ∉ cdgEdges conf

lemma unsymmetrizedCUGEdges_def {N : ℕ} (conf : IntersectionConflicts N) :
    unsymmetrizedCUGEdges conf = Finset.univ.filter fun e ↦ e.1 ≠ e.2 ∧ e ∉ cdgEdges conf := rfl

@[simp, grind =]
theorem mem_unsymmetrizedCUGEdges {N : ℕ} {conf : IntersectionConflicts N} {e : Fin N × Fin N} :
    e ∈ unsymmetrizedCUGEdges conf ↔ e.1 ≠ e.2 ∧ e ∉ cdgEdges conf := by
  simp [unsymmetrizedCUGEdges]

/-- Under arrival ordering, every edge $(i, j) \in \mathcal{E}_N$ satisfies $i < j$, so its
reverse $(j, i)$ lies in `unsymmetrizedCUGEdges conf` while $(i, j)$ does not; hence the literal
unsymmetrized complement is not symmetric whenever `cdgEdges conf` is nonempty. -/
theorem unsymmetrizedCUGEdges_not_symm {N : ℕ} {conf : IntersectionConflicts N}
    (hord : IsArrivalOrdered conf) (hne : (cdgEdges conf).Nonempty) :
    ∃ i j : Fin N, (j, i) ∈ unsymmetrizedCUGEdges conf ∧ (i, j) ∉ unsymmetrizedCUGEdges conf := by
  have hlt_of_mem : ∀ {u v : Fin N}, (u, v) ∈ cdgEdges conf → u < v := fun {u v} huv ↦ by
    apply hord u v
    rw [mem_cdgEdges, mem_unidirectionalEdges, mem_bidirectionalEdges] at huv
    rcases huv with huv | huv <;> simp only [Finset.mem_union] at huv ⊢ <;> tauto
  obtain ⟨⟨i, j⟩, hij⟩ := hne
  have hlt : i < j := hlt_of_mem hij
  exact ⟨i, j, mem_unsymmetrizedCUGEdges.mpr ⟨hlt.ne', fun hji ↦ lt_asymm hlt (hlt_of_mem hji)⟩,
    fun h ↦ (mem_unsymmetrizedCUGEdges.mp h).2 hij⟩

/-! ### 2. Cliques, Ordered Clique Covers, and Coloring Duality -/

/-- A subset $C$ of vertices of a simple graph $G$ is a clique if and only if the subgraph of $G$
induced by $C$ is the complete graph $\top$. -/
theorem isClique_iff_induce_eq_top {V : Type*} (G : SimpleGraph V) (C : Set V) :
    G.IsClique C ↔ G.induce C = ⊤ :=
  G.induce_eq_top.symm

/-- An ordered clique cover of a simple graph $G$ is a list of nonempty, pairwise disjoint finite
cliques of $G$ whose union covers every vertex of $V$. -/
def IsOrderedCliqueCover {V : Type*} (G : SimpleGraph V) (layers : List (Finset V)) : Prop :=
  (∀ S ∈ layers, S.Nonempty) ∧ (∀ S ∈ layers, G.IsClique (S : Set V)) ∧
    layers.Pairwise Disjoint ∧ (∀ v : V, ∃ S ∈ layers, v ∈ S)

lemma isOrderedCliqueCover_def {V : Type*} (G : SimpleGraph V) (layers : List (Finset V)) :
    IsOrderedCliqueCover G layers = ((∀ S ∈ layers, S.Nonempty) ∧
      (∀ S ∈ layers, G.IsClique (S : Set V)) ∧
      layers.Pairwise Disjoint ∧ (∀ v : V, ∃ S ∈ layers, v ∈ S)) := rfl

@[simp, grind =]
theorem isOrderedCliqueCover_iff {V : Type*} {G : SimpleGraph V} {layers : List (Finset V)} :
    IsOrderedCliqueCover G layers ↔ (∀ S ∈ layers, S.Nonempty) ∧
      (∀ S ∈ layers, G.IsClique (S : Set V)) ∧
      layers.Pairwise Disjoint ∧ (∀ v : V, ∃ S ∈ layers, v ∈ S) := Iff.rfl

/-- Decidability of `IsOrderedCliqueCover G layers` on a finite decidable graph. -/
instance instDecidableIsOrderedCliqueCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (layers : List (Finset V)) :
    Decidable (IsOrderedCliqueCover G layers) :=
  decidable_of_iff
    ((layers.all fun S ↦ decide S.Nonempty) = true ∧
      (layers.all fun S ↦ decide (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)) = true ∧
      layers.Pairwise (fun A B ↦ ∀ x ∈ A, x ∉ B) ∧
      (∀ v : V, (layers.any fun S ↦ decide (v ∈ S)) = true))
    (by
      rw [isOrderedCliqueCover_iff]
      refine and_congr (by simp) (and_congr ?_ (and_congr ?_ (by simp)))
      · simp [SimpleGraph.isClique_iff, Set.Pairwise]
      · simp [List.pairwise_iff_getElem, Finset.disjoint_left])

private lemma mem_foldr_union_iff {V : Type*} [DecidableEq V] {layers : List (Finset V)} {v : V} :
    v ∈ layers.foldr (fun A B : Finset V ↦ A ∪ B) ∅ ↔ ∃ S ∈ layers, v ∈ S := by
  induction layers with
  | nil => simp
  | cons S rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private lemma card_disjiUnion_list {V : Type*} [DecidableEq V] :
    ∀ (layers : List (Finset V)), layers.Pairwise Disjoint →
      (layers.foldr (fun A B : Finset V ↦ A ∪ B) ∅).card = (layers.map Finset.card).sum
  | [], _ => by simp
  | S :: rest, hpw => by
    obtain ⟨hdisj, hrest⟩ := List.pairwise_cons.mp hpw
    have hd : Disjoint S (rest.foldr (fun A B : Finset V ↦ A ∪ B) ∅) :=
      Finset.disjoint_left.mpr fun _ hxS hxU ↦
        let ⟨T, hT, hxT⟩ := mem_foldr_union_iff.mp hxU
        Finset.disjoint_left.mp (hdisj T hT) hxS hxT
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hd, card_disjiUnion_list rest hrest]

/-- The sum of layer cardinalities in any ordered clique cover of a finite graph equals the total
number of vertices $\sum_{i=1}^k |V_i| = |V|$. -/
theorem sum_card_of_isOrderedCliqueCover {V : Type*} [Fintype V] {G : SimpleGraph V}
    {layers : List (Finset V)} (h : IsOrderedCliqueCover G layers) :
    (layers.map Finset.card).sum = Fintype.card V := by
  classical
  rw [← card_disjiUnion_list layers h.2.2.1]
  have huniv : layers.foldr (fun A B : Finset V ↦ A ∪ B) ∅ = Finset.univ := by
    ext v; simp [mem_foldr_union_iff, h.2.2.2 v]
  rw [huniv, Finset.card_univ]

/-- The minimum clique cover number $\theta(G) \in \mathbb{N}$ of a finite simple graph $G$,
defined as the least $k \in \mathbb{N}$ for which the complement $G^c$ is $k$-colorable. -/
noncomputable def cliqueCoverNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  @Nat.find (fun k : ℕ ↦ Gᶜ.Colorable k) (Classical.decPred _)
    ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩

lemma cliqueCoverNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueCoverNumber G =
      @Nat.find (fun k : ℕ ↦ Gᶜ.Colorable k) (Classical.decPred _)
        ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩ := rfl

/-- Every finite simple graph has a complement colorable with `cliqueCoverNumber G` colors. -/
theorem colorable_compl_cliqueCoverNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Gᶜ.Colorable (cliqueCoverNumber G) :=
  @Nat.find_spec (fun k : ℕ ↦ Gᶜ.Colorable k) (Classical.decPred _)
    ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩

/-- Agreement of `cliqueCoverNumber G` with the natural infimum of complement colorings. -/
theorem cliqueCoverNumber_eq_sInf {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueCoverNumber G = sInf {k : ℕ | Gᶜ.Colorable k} := by
  apply le_antisymm
  · exact @Nat.find_min' (fun k : ℕ ↦ Gᶜ.Colorable k) (Classical.decPred _)
      ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩ _
      (Nat.sInf_mem (s := {k : ℕ | Gᶜ.Colorable k}) ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩)
  · exact Nat.sInf_le (colorable_compl_cliqueCoverNumber G)

/-- The natural cast of `cliqueCoverNumber G` agrees with the extended-natural chromatic number
`Gᶜ.chromaticNumber`. -/
theorem coe_cliqueCoverNumber_eq_chromaticNumber_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (cliqueCoverNumber G : ℕ∞) = Gᶜ.chromaticNumber := by
  rw [cliqueCoverNumber_eq_sInf]
  exact (Gᶜ.colorable_of_fintype.chromaticNumber_eq_sInf).symm

/-- An ordered clique cover of $G$ of length $k$ induces a proper $k$-coloring of the complement
graph $G^c$. -/
theorem colorable_compl_of_isOrderedCliqueCover {V : Type*} {G : SimpleGraph V}
    {layers : List (Finset V)} (h : IsOrderedCliqueCover G layers) :
    Gᶜ.Colorable layers.length := by
  classical
  have hmem : ∀ v : V, ∃ idx : Fin layers.length, v ∈ layers.get idx := fun v ↦ by
    obtain ⟨S, hS, hvS⟩ := h.2.2.2 v
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
    exact ⟨⟨i, hi⟩, hvS⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ Classical.choose (hmem v)) fun {u v} huv heq ↦ ?_⟩
  rw [SimpleGraph.compl_adj] at huv
  have hu : u ∈ layers.get (Classical.choose (hmem u)) := Classical.choose_spec (hmem u)
  have hv : v ∈ layers.get (Classical.choose (hmem u)) := heq ▸ Classical.choose_spec (hmem v)
  exact huv.2 (h.2.1 _ (List.get_mem layers _) hu hv huv.1)

/-- The length of any ordered clique cover of $G$ is at least `cliqueCoverNumber G`. -/
theorem cliqueCoverNumber_le_length {V : Type*} [Fintype V] {G : SimpleGraph V}
    {layers : List (Finset V)} (h : IsOrderedCliqueCover G layers) :
    cliqueCoverNumber G ≤ layers.length :=
  @Nat.find_min' (fun k : ℕ ↦ Gᶜ.Colorable k) (Classical.decPred _)
    ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩ _ (colorable_compl_of_isOrderedCliqueCover h)

/-- Every proper $k$-coloring of $G^c$ induces an ordered clique cover of $G$ with at most $k$
nonempty clique layers (obtained by retaining all nonempty color classes). -/
theorem exists_isOrderedCliqueCover_of_colorable_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hc : Gᶜ.Colorable k) :
    ∃ layers : List (Finset V), IsOrderedCliqueCover G layers ∧ layers.length ≤ k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨C⟩ := hc
  let raw : List (Finset V) :=
    (List.finRange k).map (fun c ↦ Finset.univ.filter fun v ↦ C v = c)
  let layers : List (Finset V) := raw.filter (fun S ↦ decide S.Nonempty)
  refine ⟨layers, ⟨fun S hS ↦ of_decide_eq_true (List.mem_filter.mp hS).2, ?_, ?_, ?_⟩, ?_⟩
  · intro S hS u hu v hv huv
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hS).1
    have hC : C u = C v := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    exact by_contra fun hnot ↦ C.valid ((SimpleGraph.compl_adj G u v).mpr ⟨huv, hnot⟩) hC
  · have hraw_pw : raw.Pairwise Disjoint := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange k).imp ?_; intro _ _ hne; rw [Finset.disjoint_left]
      exact fun _ h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    exact hraw_pw.filter _
  · intro v
    let S : Finset V := Finset.univ.filter fun w ↦ C w = C v
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    exact ⟨S, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨C v, List.mem_finRange (C v), rfl⟩, decide_eq_true ⟨v, hvS⟩⟩, hvS⟩
  · exact (List.length_filter_le _ _).trans_eq (by simp [raw])

/-- Every finite simple graph $G$ admits an ordered clique cover of length equal to
`cliqueCoverNumber G`. -/
theorem exists_isOrderedCliqueCover_length_eq_cliqueCoverNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ layers : List (Finset V),
      IsOrderedCliqueCover G layers ∧ layers.length = cliqueCoverNumber G := by
  obtain ⟨layers, hcov, hle⟩ :=
    exists_isOrderedCliqueCover_of_colorable_compl (colorable_compl_cliqueCoverNumber G)
  exact ⟨layers, hcov, le_antisymm hle (cliqueCoverNumber_le_length hcov)⟩

/-- Every independent set of $G$ has cardinality at most `cliqueCoverNumber G`, since no two
distinct non-adjacent vertices can belong to the same clique. -/
theorem card_le_cliqueCoverNumber_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    I.card ≤ cliqueCoverNumber G :=
  (G.isClique_compl.mpr hI).card_le_of_colorable (colorable_compl_cliqueCoverNumber G)

/-- A minimum clique cover (MCC) of a finite simple graph $G$ is an ordered clique cover whose
number of layers achieves `cliqueCoverNumber G`. -/
def IsMinimumCliqueCover {V : Type*} [Fintype V] (G : SimpleGraph V)
    (layers : List (Finset V)) : Prop :=
  IsOrderedCliqueCover G layers ∧ layers.length = cliqueCoverNumber G

lemma isMinimumCliqueCover_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (layers : List (Finset V)) :
    IsMinimumCliqueCover G layers =
      (IsOrderedCliqueCover G layers ∧ layers.length = cliqueCoverNumber G) := rfl

@[simp, grind =]
theorem isMinimumCliqueCover_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {layers : List (Finset V)} :
    IsMinimumCliqueCover G layers ↔
      IsOrderedCliqueCover G layers ∧ layers.length = cliqueCoverNumber G := Iff.rfl

/-! ### 3. Algorithm 2: BFS Ordering, Greedy Clique Cover, and Descending Ranking -/

/-- Fuel-bounded breadth-first search traversal across all connected components of a simple graph
$H$ on `Fin N`, maintaining a FIFO queue of frontier vertices and the list of already-visited
vertices in discovery order. -/
def bfsTraverseLoop {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    ℕ → List (Fin N) → List (Fin N) → List (Fin N)
  | 0, _, visited => visited
  | fuel + 1, [], visited =>
      match (List.finRange N).find? (fun v ↦ decide (v ∉ visited)) with
      | none => visited
      | some root => bfsTraverseLoop H fuel [root] (visited ++ [root])
  | fuel + 1, u :: rest, visited =>
      let fresh := (List.finRange N).filter (fun w ↦ decide (H.Adj u w ∧ w ∉ visited))
      bfsTraverseLoop H fuel (rest ++ fresh) (visited ++ fresh)

/-- Breadth-first search vertex sequence $K = (v_1, \dots, v_N)$ across all connected components
of $H$ on `Fin N`, seeding each unvisited component from its smallest-index vertex. -/
def bfsOrder {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] : List (Fin N) :=
  bfsTraverseLoop H (2 * N) [] []

lemma bfsOrder_def {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    bfsOrder H = bfsTraverseLoop H (2 * N) [] [] := rfl

private lemma nodup_append_singleton_of_notMem {α : Type*} {l : List α} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup := by
  refine List.nodup_append.mpr ⟨hl, List.nodup_singleton a, fun x hx y hy hxy ↦ ?_⟩
  rw [List.mem_singleton] at hy
  subst hxy hy
  exact ha hx

private lemma nodup_bfsTraverseLoop {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    ∀ (fuel : ℕ) (queue visited : List (Fin N)),
      visited.Nodup → (bfsTraverseLoop H fuel queue visited).Nodup
  | 0, _, visited, hnodup => hnodup
  | fuel + 1, [], visited, hnodup => by
      simp only [bfsTraverseLoop]
      split
      · exact hnodup
      · next root hfind =>
        have hdec := @List.find?_some _ (fun v : Fin N ↦ decide (v ∉ visited)) _ _ hfind
        exact nodup_bfsTraverseLoop H fuel [root] (visited ++ [root])
          (nodup_append_singleton_of_notMem hnodup (of_decide_eq_true hdec))
  | fuel + 1, u :: rest, visited, hnodup => by
      simp only [bfsTraverseLoop]
      let fresh := (List.finRange N).filter (fun w ↦ decide (H.Adj u w ∧ w ∉ visited))
      refine nodup_bfsTraverseLoop H fuel (rest ++ fresh) (visited ++ fresh)
        (List.nodup_append.mpr ⟨hnodup, (List.nodup_finRange N).filter _, fun x hx y hy hxy ↦ ?_⟩)
      subst hxy
      exact (of_decide_eq_true (List.mem_filter.mp hy).2).2 hx

private lemma length_visited_le_N {N : ℕ} {visited : List (Fin N)} (hnodup : visited.Nodup) :
    visited.length ≤ N := by
  simpa [Fintype.card_fin] using hnodup.length_le_card

private lemma mem_bfsTraverseLoop_of_fuel {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    ∀ (fuel : ℕ) (queue visited : List (Fin N)),
      visited.Nodup → (∀ q ∈ queue, q ∈ visited) →
      2 * (N - visited.length) + queue.length ≤ fuel →
      ∀ v : Fin N, v ∈ bfsTraverseLoop H fuel queue visited
  | 0, queue, visited, hnodup, _, hfuel, v => by
      simp only [bfsTraverseLoop]
      have hlen : visited.length = N := by have := length_visited_le_N hnodup; omega
      by_contra hv
      have hle' := length_visited_le_N (List.nodup_cons.mpr ⟨hv, hnodup⟩)
      simp [hlen] at hle'
  | fuel + 1, [], visited, hnodup, _, hfuel, v => by
      simp only [bfsTraverseLoop]
      split
      · next hfind =>
        by_contra hv
        exact (List.find?_eq_none.mp hfind v (List.mem_finRange v)) (decide_eq_true hv)
      · next root hfind =>
        have hnotMem : root ∉ visited :=
          of_decide_eq_true (@List.find?_some _ (fun w : Fin N ↦ decide (w ∉ visited)) _ _ hfind)
        have hlt : visited.length < N := by
          have hle' := length_visited_le_N (List.nodup_cons.mpr ⟨hnotMem, hnodup⟩)
          simp at hle'; omega
        refine mem_bfsTraverseLoop_of_fuel H fuel [root] (visited ++ [root])
          (nodup_append_singleton_of_notMem hnodup hnotMem)
          (fun _ hq ↦ List.mem_append_right _ hq) ?_ v
        simp only [List.length_append, List.length_singleton] at hfuel ⊢
        omega
  | fuel + 1, u :: rest, visited, hnodup, hq_sub, hfuel, v => by
      simp only [bfsTraverseLoop]
      let fresh := (List.finRange N).filter (fun w ↦ decide (H.Adj u w ∧ w ∉ visited))
      have hnodup_next : (visited ++ fresh).Nodup :=
        List.nodup_append.mpr ⟨hnodup, (List.nodup_finRange N).filter _, fun x hx y hy hxy ↦ by
          subst hxy; exact (of_decide_eq_true (List.mem_filter.mp hy).2).2 hx⟩
      have hq_next : ∀ q ∈ rest ++ fresh, q ∈ visited ++ fresh := fun q hq ↦
        (List.mem_append.mp hq).elim
          (fun hqr ↦ List.mem_append_left _ (hq_sub q (List.mem_cons_of_mem u hqr)))
          (List.mem_append_right _)
      have hle_next := length_visited_le_N hnodup_next
      refine mem_bfsTraverseLoop_of_fuel H fuel (rest ++ fresh) (visited ++ fresh)
        hnodup_next hq_next ?_ v
      simp only [List.length_append] at hle_next ⊢
      simp only [List.length_cons] at hfuel
      omega

/-- The breadth-first search vertex sequence `bfsOrder H` contains no duplicate vertices. -/
theorem nodup_bfsOrder {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    (bfsOrder H).Nodup :=
  nodup_bfsTraverseLoop H (2 * N) [] [] List.nodup_nil

/-- Every vertex $v \in \mathrm{Fin}\,N$ appears in the breadth-first search sequence
`bfsOrder H`. -/
@[simp]
theorem mem_bfsOrder {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (v : Fin N) :
    v ∈ bfsOrder H :=
  mem_bfsTraverseLoop_of_fuel H (2 * N) [] [] List.nodup_nil (by simp) (by simp) v

/-- First-fit insertion of vertex $v$ into the earliest clique $S$ in `layers` in which $v$ is
adjacent to every member of $S$, appending a new singleton clique $\{v\}$ if none fits. -/
def insertFirstFitClique {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : List (Finset V) → List (Finset V)
  | [] => [{v}]
  | S :: rest =>
      if decide (∀ u ∈ S, v ≠ u ∧ G.Adj v u) then insert v S :: rest
      else S :: insertFirstFitClique G v rest

/-- First-fit greedy clique-cover construction processing vertices sequentially along `order`. -/
def greedyCliqueCover {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : List V) : List (Finset V) :=
  order.foldl (fun layers v ↦ insertFirstFitClique G v layers) []

lemma greedyCliqueCover_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : List V) :
    greedyCliqueCover G order =
      order.foldl (fun layers v ↦ insertFirstFitClique G v layers) [] := rfl

private lemma mem_insertFirstFitClique_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v w : V) :
    ∀ layers : List (Finset V),
      (∃ S ∈ insertFirstFitClique G v layers, w ∈ S) ↔ w = v ∨ ∃ S ∈ layers, w ∈ S
  | [] => by simp [insertFirstFitClique]
  | S :: rest => by
      simp only [insertFirstFitClique]
      split_ifs
      · simp only [List.mem_cons, Finset.mem_insert, exists_eq_or_imp]; tauto
      · simp only [List.mem_cons, exists_eq_or_imp, mem_insertFirstFitClique_iff G v w rest]; tauto

private lemma nonempty_of_mem_insertFirstFitClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∀ {layers : List (Finset V)}, (∀ S ∈ layers, S.Nonempty) →
      ∀ T ∈ insertFirstFitClique G v layers, T.Nonempty
  | [], _, T, hT => by
      simp only [insertFirstFitClique, List.mem_singleton] at hT
      exact hT ▸ Finset.singleton_nonempty v
  | S :: rest, hne, T, hT => by
      simp only [insertFirstFitClique] at hT
      split_ifs at hT
      · rcases List.mem_cons.mp hT with rfl | hT'
        · exact Finset.insert_nonempty v S
        · exact hne T (List.mem_cons_of_mem _ hT')
      · rcases List.mem_cons.mp hT with rfl | hT'
        · exact hne T List.mem_cons_self
        · exact nonempty_of_mem_insertFirstFitClique G v
            (fun U hU ↦ hne U (List.mem_cons_of_mem _ hU)) T hT'

private lemma isClique_of_mem_insertFirstFitClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∀ {layers : List (Finset V)}, (∀ S ∈ layers, G.IsClique (S : Set V)) →
      ∀ T ∈ insertFirstFitClique G v layers, G.IsClique (T : Set V)
  | [], _, T, hT => by
      simp only [insertFirstFitClique, List.mem_singleton] at hT; subst hT; simp
  | S :: rest, hcl, T, hT => by
      simp only [insertFirstFitClique] at hT
      split_ifs at hT with hfit
      · rcases List.mem_cons.mp hT with rfl | hT'
        · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
          exact ⟨hcl S List.mem_cons_self, fun b hb _ ↦ (of_decide_eq_true hfit b hb).2⟩
        · exact hcl T (List.mem_cons_of_mem _ hT')
      · rcases List.mem_cons.mp hT with rfl | hT'
        · exact hcl T List.mem_cons_self
        · exact isClique_of_mem_insertFirstFitClique G v
            (fun U hU ↦ hcl U (List.mem_cons_of_mem _ hU)) T hT'

private lemma pairwise_disjoint_insertFirstFitClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∀ {layers : List (Finset V)}, layers.Pairwise Disjoint → (∀ S ∈ layers, v ∉ S) →
      (insertFirstFitClique G v layers).Pairwise Disjoint
  | [], _, _ => List.pairwise_singleton Disjoint {v}
  | S :: rest, hpw, hnotMem => by
      obtain ⟨hdisj, hrest⟩ := List.pairwise_cons.mp hpw
      simp only [insertFirstFitClique]
      split_ifs
      · exact List.pairwise_cons.mpr ⟨fun T hT ↦ Finset.disjoint_insert_left.mpr
          ⟨hnotMem T (List.mem_cons_of_mem _ hT), hdisj T hT⟩, hrest⟩
      · refine List.pairwise_cons.mpr ⟨fun T hT ↦ Finset.disjoint_left.mpr fun x hxS hxT ↦ ?_,
          pairwise_disjoint_insertFirstFitClique G v hrest
            (fun T hT ↦ hnotMem T (List.mem_cons_of_mem _ hT))⟩
        rcases (mem_insertFirstFitClique_iff G v x rest).mp ⟨T, hT, hxT⟩ with rfl | ⟨U, hU, hxU⟩
        · exact hnotMem S List.mem_cons_self hxS
        · exact Finset.disjoint_left.mp (hdisj U hU) hxS hxU

private lemma foldl_insertFirstFitClique_inv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (order : List V) (layers : List (Finset V)),
      order.Nodup → (∀ S ∈ layers, S.Nonempty) → (∀ S ∈ layers, G.IsClique (S : Set V)) →
      layers.Pairwise Disjoint → (∀ v ∈ order, ∀ S ∈ layers, v ∉ S) →
      let out := order.foldl (fun acc v ↦ insertFirstFitClique G v acc) layers
      (∀ S ∈ out, S.Nonempty) ∧ (∀ S ∈ out, G.IsClique (S : Set V)) ∧
        out.Pairwise Disjoint ∧ (∀ w : V, (∃ S ∈ out, w ∈ S) ↔ w ∈ order ∨ ∃ S ∈ layers, w ∈ S)
  | [], layers, _, hne, hcl, hpw, _ => ⟨hne, hcl, hpw, fun _ ↦ by simp⟩
  | v :: rest, layers, hnodup, hne, hcl, hpw, hfresh => by
      obtain ⟨hv_rest, hnodup_rest⟩ := List.nodup_cons.mp hnodup
      have hfresh' : ∀ u ∈ rest, ∀ S ∈ insertFirstFitClique G v layers, u ∉ S := by
        intro u hu S hS huS
        rcases (mem_insertFirstFitClique_iff G v u layers).mp ⟨S, hS, huS⟩ with rfl | ⟨T, hT, huT⟩
        · exact hv_rest hu
        · exact hfresh u (List.mem_cons_of_mem _ hu) T hT huT
      obtain ⟨ih1, ih2, ih3, ih4⟩ := foldl_insertFirstFitClique_inv G rest
        (insertFirstFitClique G v layers) hnodup_rest
        (nonempty_of_mem_insertFirstFitClique G v hne)
        (isClique_of_mem_insertFirstFitClique G v hcl)
        (pairwise_disjoint_insertFirstFitClique G v hpw (hfresh v List.mem_cons_self)) hfresh'
      refine ⟨ih1, ih2, ih3, fun w ↦ ?_⟩
      rw [List.foldl_cons, ih4 w, mem_insertFirstFitClique_iff, List.mem_cons]
      tauto

/-- Given any duplicate-free vertex ordering `order` covering all vertices of a graph $G$,
`greedyCliqueCover G order` produces a valid ordered clique cover of $G$. -/
theorem isOrderedCliqueCover_greedyCliqueCover {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {order : List V}
    (hnodup : order.Nodup) (hfull : ∀ v : V, v ∈ order) :
    IsOrderedCliqueCover G (greedyCliqueCover G order) := by
  obtain ⟨h1, h2, h3, h4⟩ := foldl_insertFirstFitClique_inv G order [] hnodup
    (by simp) (by simp) List.Pairwise.nil (by simp)
  exact ⟨h1, h2, h3, fun v ↦ (h4 v).mpr (Or.inl (hfull v))⟩

/-- Insertion-sort ranking of clique layers in descending order of cardinality
$|V_1| \ge |V_2| \ge \dots \ge |V_k|$. -/
def rankLayersDesc {V : Type*} (layers : List (Finset V)) : List (Finset V) :=
  layers.insertionSort (fun A B ↦ B.card ≤ A.card)

lemma rankLayersDesc_def {V : Type*} (layers : List (Finset V)) :
    rankLayersDesc layers = layers.insertionSort (fun A B ↦ B.card ≤ A.card) := rfl

/-- `rankLayersDesc layers` is a permutation of `layers`. -/
theorem rankLayersDesc_perm {V : Type*} (layers : List (Finset V)) :
    List.Perm (rankLayersDesc layers) layers :=
  List.perm_insertionSort _ layers

@[simp, grind =]
theorem length_rankLayersDesc {V : Type*} (layers : List (Finset V)) :
    (rankLayersDesc layers).length = layers.length :=
  (rankLayersDesc_perm layers).length_eq

/-- The layers returned by `rankLayersDesc layers` are pairwise ordered in descending
cardinality. -/
theorem pairwise_card_ge_rankLayersDesc {V : Type*} (layers : List (Finset V)) :
    (rankLayersDesc layers).Pairwise (fun A B ↦ B.card ≤ A.card) := by
  have htot : Std.Total (fun A B : Finset V ↦ B.card ≤ A.card) :=
    ⟨fun A B ↦ le_total B.card A.card⟩
  have htr : IsTrans (Finset V) (fun A B : Finset V ↦ B.card ≤ A.card) :=
    ⟨fun _ _ _ hab hbc ↦ le_trans hbc hab⟩
  exact List.pairwise_insertionSort (fun A B : Finset V ↦ B.card ≤ A.card) layers

private lemma pairwise_disjoint_of_perm {V : Type*} {l₁ l₂ : List (Finset V)}
    (hp : List.Perm l₁ l₂) (hpw : l₂.Pairwise Disjoint) : l₁.Pairwise Disjoint := by
  induction hp with
  | nil => exact List.Pairwise.nil
  | cons x h ih =>
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hpw
    exact List.pairwise_cons.mpr ⟨fun y hy ↦ hx y (h.subset hy), ih hrest⟩
  | swap x y l =>
    obtain ⟨hy, hxl⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hxl
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr
      ⟨fun z hz ↦ hy z (List.mem_cons_of_mem _ hz), hl⟩⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact (hy _ List.mem_cons_self).symm
    · exact hx z hz'
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hpw)

/-- Any permutation of an ordered clique cover remains an ordered clique cover of the same graph. -/
theorem isOrderedCliqueCover_of_perm {V : Type*} {G : SimpleGraph V}
    {layers layers' : List (Finset V)} (h : IsOrderedCliqueCover G layers)
    (hp : List.Perm layers' layers) :
    IsOrderedCliqueCover G layers' :=
  ⟨fun S hS ↦ h.1 S (hp.subset hS), fun S hS ↦ h.2.1 S (hp.subset hS),
    pairwise_disjoint_of_perm hp h.2.2.1, fun v ↦
      let ⟨S, hS, hvS⟩ := h.2.2.2 v
      ⟨S, hp.symm.subset hS, hvS⟩⟩

/-- Ranking the layers of an ordered clique cover in descending order of cardinality preserves the
ordered clique cover property. -/
theorem isOrderedCliqueCover_rankLayersDesc {V : Type*} {G : SimpleGraph V}
    {layers : List (Finset V)} (h : IsOrderedCliqueCover G layers) :
    IsOrderedCliqueCover G (rankLayersDesc layers) :=
  isOrderedCliqueCover_of_perm h (rankLayersDesc_perm layers)

/-- Complete heuristic minimum clique cover schedule on a coexisting undirected graph $G$ over
`Fin N`: compute the breadth-first search vertex sequence on $G^c$, greedily assign vertices to
the earliest compatible clique of $G$, and rank the resulting cliques in descending cardinality. -/
def mccHeuristicSchedule {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    List (Finset (Fin N)) :=
  rankLayersDesc (greedyCliqueCover G (bfsOrder Gᶜ))

lemma mccHeuristicSchedule_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    mccHeuristicSchedule G = rankLayersDesc (greedyCliqueCover G (bfsOrder Gᶜ)) := rfl

/-- `mccHeuristicSchedule G` always produces a valid ordered clique cover of $G$. -/
theorem isOrderedCliqueCover_mccHeuristicSchedule {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    IsOrderedCliqueCover G (mccHeuristicSchedule G) :=
  isOrderedCliqueCover_rankLayersDesc
    (isOrderedCliqueCover_greedyCliqueCover (nodup_bfsOrder Gᶜ) (mem_bfsOrder Gᶜ))

/-- The clique layers in `mccHeuristicSchedule G` are arranged in descending order of
cardinality. -/
theorem pairwise_card_ge_mccHeuristicSchedule {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    (mccHeuristicSchedule G).Pairwise (fun A B ↦ B.card ≤ A.card) :=
  pairwise_card_ge_rankLayersDesc _

/-! ### 4. Spanning-Tree Depth, Evacuation Time, ATTD, Poisson Arrival, and ConstantSPAT -/

/-- One-indexed spanning-tree layer depth $d_v \in \{1, \dots, k\}$ of vehicle $v$ in an ordered
list of clique layers, returning $0$ if $v$ does not belong to any layer in `layers`. -/
def layerDepth {V : Type*} [DecidableEq V] (layers : List (Finset V)) (v : V) : ℕ :=
  match layers.findIdx? (fun S ↦ decide (v ∈ S)) with
  | some idx => idx + 1
  | none => 0

lemma layerDepth_def {V : Type*} [DecidableEq V] (layers : List (Finset V)) (v : V) :
    layerDepth layers v =
      match layers.findIdx? (fun S ↦ decide (v ∈ S)) with
      | some idx => idx + 1
      | none => 0 := rfl

@[simp, grind =]
theorem layerDepth_nil {V : Type*} [DecidableEq V] (v : V) :
    layerDepth ([] : List (Finset V)) v = 0 := rfl

@[simp, grind =]
theorem layerDepth_cons_of_mem {V : Type*} [DecidableEq V] {S : Finset V}
    {rest : List (Finset V)} {v : V} (hv : v ∈ S) :
    layerDepth (S :: rest) v = 1 := by
  simp [layerDepth, List.findIdx?_cons, hv]

@[simp, grind =]
theorem layerDepth_cons_of_notMem {V : Type*} [DecidableEq V] {S : Finset V}
    {rest : List (Finset V)} {v : V} (hv : v ∉ S) :
    layerDepth (S :: rest) v =
      if ∃ T ∈ rest, v ∈ T then layerDepth rest v + 1 else 0 := by
  simp only [layerDepth, List.findIdx?_cons, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
  cases hfind : rest.findIdx? (fun T ↦ decide (v ∈ T)) with
  | none =>
    have hno : ¬ ∃ T ∈ rest, v ∈ T := fun ⟨T, hT, hvT⟩ ↦ by
      have hnone := List.findIdx?_eq_none_iff.mp hfind T hT; simp [hvT] at hnone
    simp [hno]
  | some idx =>
    obtain ⟨hidx, hT, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
    simp [show ∃ T ∈ rest, v ∈ T from ⟨rest[idx]'hidx, List.getElem_mem hidx, of_decide_eq_true hT⟩]

/-- Exact 1-indexed depth characterization for pairwise disjoint layers: if
$v \in \text{layers}[i]$, then `layerDepth layers v = i + 1`. -/
theorem layerDepth_eq_of_get_mem {V : Type*} [DecidableEq V] {layers : List (Finset V)}
    (hpw : layers.Pairwise Disjoint) (idx : Fin layers.length) {v : V}
    (hv : v ∈ layers.get idx) :
    layerDepth layers v = idx.1 + 1 := by
  induction layers with
  | nil => exact Fin.elim0 idx
  | cons S rest ih =>
    obtain ⟨hdisj, hrest⟩ := List.pairwise_cons.mp hpw
    rcases idx with ⟨_ | i, hi⟩
    · exact layerDepth_cons_of_mem hv
    · have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      have hv_rest : v ∈ rest.get ⟨i, hi'⟩ := hv
      have hv_notS : v ∉ S :=
        Finset.disjoint_right.mp (hdisj _ (List.get_mem rest ⟨i, hi'⟩)) hv_rest
      rw [layerDepth_cons_of_notMem hv_notS,
        ite_eq_left ⟨rest.get ⟨i, hi'⟩, List.get_mem rest ⟨i, hi'⟩, hv_rest⟩,
        ih hrest ⟨i, hi'⟩ hv_rest]

/-- Every vertex in an ordered clique cover has positive layer depth at most `layers.length`. -/
theorem layerDepth_bounds_of_isOrderedCliqueCover {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {layers : List (Finset V)} (h : IsOrderedCliqueCover G layers) (v : V) :
    1 ≤ layerDepth layers v ∧ layerDepth layers v ≤ layers.length := by
  obtain ⟨S, hS, hvS⟩ := h.2.2.2 v
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
  have heq := layerDepth_eq_of_get_mem h.2.2.1 ⟨i, hi⟩ hvS
  omega

/-- Weighted depth sum $\sum_{i=1}^k i \cdot |V_i|$ corresponding to the graphical ATTD objective
over ordered layers $V_1, \dots, V_k$. -/
def weightedDepthSum {V : Type*} (layers : List (Finset V)) : ℕ :=
  ∑ idx : Fin layers.length, (idx.1 + 1) * (layers.get idx).card

lemma weightedDepthSum_def {V : Type*} (layers : List (Finset V)) :
    weightedDepthSum layers =
      ∑ idx : Fin layers.length, (idx.1 + 1) * (layers.get idx).card := rfl

@[simp, grind =]
theorem weightedDepthSum_nil {V : Type*} :
    weightedDepthSum ([] : List (Finset V)) = 0 := by
  simp [weightedDepthSum]

private lemma sum_fin_card_eq_map_sum {V : Type*} :
    ∀ (L : List (Finset V)), (∑ i : Fin L.length, L[i.1].card) = (L.map Finset.card).sum
  | [] => by simp
  | T :: ts => by
      have hc : (∑ i : Fin (T :: ts).length, (T :: ts)[i.1].card) =
          ∑ i : Fin (ts.length + 1), (T :: ts)[i.1].card := rfl
      rw [hc, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        List.map_cons, List.sum_cons]
      rw [sum_fin_card_eq_map_sum ts]

/-- Cons recurrence for `weightedDepthSum`: prepending head layer `S` shifts every remaining layer
depth by $1$, adding `S.card + (rest.map Finset.card).sum`. -/
theorem weightedDepthSum_cons {V : Type*} (S : Finset V) (rest : List (Finset V)) :
    weightedDepthSum (S :: rest) =
      S.card + (rest.map Finset.card).sum + weightedDepthSum rest := by
  have hcast : weightedDepthSum (S :: rest) =
      ∑ idx : Fin (rest.length + 1), (idx.1 + 1) * ((S :: rest).get idx).card := rfl
  rw [hcast, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, one_mul, List.get_eq_getElem, List.getElem_cons_zero,
    Fin.val_succ, List.getElem_cons_succ]
  have hsum : ∑ i : Fin rest.length, (i.1 + 1 + 1) * rest[i.1].card =
      (∑ i : Fin rest.length, rest[i.1].card) + weightedDepthSum rest := by
    rw [weightedDepthSum_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [List.get_eq_getElem]; ring
  rw [hsum, sum_fin_card_eq_map_sum rest, add_assoc]

/-- Summing the individual vehicle layer depths $\sum_{v \in V} d_v$ across all vertices of an
ordered clique cover equals the layer-weighted cardinality sum $\sum_{i=1}^k i \cdot |V_i|$. -/
theorem sum_layerDepth_eq_weightedDepthSum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {layers : List (Finset V)} (h : IsOrderedCliqueCover G layers) :
    (∑ v : V, layerDepth layers v) = weightedDepthSum layers := by
  have hU : layers.foldr (fun A B : Finset V ↦ A ∪ B) ∅ = Finset.univ := by
    ext v; simp [mem_foldr_union_iff, h.2.2.2 v]
  rw [← hU]
  suffices ∀ L : List (Finset V), L.Pairwise Disjoint →
      (∑ v ∈ L.foldr (fun A B : Finset V ↦ A ∪ B) ∅, layerDepth L v) = weightedDepthSum L from
    this layers h.2.2.1
  intro L hpw
  induction L with
  | nil => simp
  | cons S rest ih =>
    obtain ⟨hdisj, hrest⟩ := List.pairwise_cons.mp hpw
    let Urest := rest.foldr (fun A B : Finset V ↦ A ∪ B) ∅
    have hd : Disjoint S Urest := Finset.disjoint_left.mpr fun _ hxS hxU ↦
      let ⟨T, hT, hxT⟩ := mem_foldr_union_iff.mp hxU
      Finset.disjoint_left.mp (hdisj T hT) hxS hxT
    simp only [List.foldr_cons]
    rw [Finset.sum_union hd, weightedDepthSum_cons, ← ih hrest]
    have hS_sum : (∑ v ∈ S, layerDepth (S :: rest) v) = S.card := by
      rw [Finset.sum_congr rfl (fun v hv ↦ layerDepth_cons_of_mem hv),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hrest_sum : (∑ v ∈ Urest, layerDepth (S :: rest) v) =
        (rest.map Finset.card).sum + ∑ v ∈ Urest, layerDepth rest v := by
      have hcongr : ∀ v ∈ Urest, layerDepth (S :: rest) v = 1 + layerDepth rest v := fun v hv ↦ by
        rw [layerDepth_cons_of_notMem (Finset.disjoint_right.mp hd hv),
          ite_eq_left (mem_foldr_union_iff.mp hv), add_comm]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, card_disjiUnion_list rest hrest]
    rw [hS_sum, hrest_sum, add_assoc]

private def natWeightedSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + xs.sum + natWeightedSum xs

private lemma weightedDepthSum_eq_natWeightedSum_map {V : Type*} (layers : List (Finset V)) :
    weightedDepthSum layers = natWeightedSum (layers.map Finset.card) := by
  induction layers with
  | nil => simp [natWeightedSum]
  | cons S rest ih => rw [weightedDepthSum_cons, List.map_cons, natWeightedSum, ih]

private lemma natWeightedSum_orderedInsert_ge (a : ℕ) :
    ∀ (l : List ℕ), l.Pairwise (· ≥ ·) →
      natWeightedSum (l.orderedInsert (fun x y ↦ y ≤ x) a) ≤ a + l.sum + natWeightedSum l
  | [], _ => by simp [natWeightedSum]
  | b :: l, hpw => by
    simp only [List.orderedInsert_cons]
    split_ifs with hba
    · simp [natWeightedSum]
    · obtain ⟨_, hrest⟩ := List.pairwise_cons.mp hpw
      have ih := natWeightedSum_orderedInsert_ge a l hrest
      have hsum_eq : (List.orderedInsert (fun x y : ℕ ↦ y ≤ x) a l).sum = a + l.sum := by
        rw [(List.perm_orderedInsert (fun x y : ℕ ↦ y ≤ x) a l).sum_eq, List.sum_cons]
      simp only [natWeightedSum, hsum_eq, List.sum_cons]
      omega

private lemma natWeightedSum_insertionSort_le :
    ∀ (l : List ℕ), natWeightedSum (l.insertionSort (fun x y ↦ y ≤ x)) ≤ natWeightedSum l
  | [] => by simp
  | a :: l => by
    simp only [List.insertionSort_cons, natWeightedSum]
    have htot : Std.Total (fun x y : ℕ ↦ y ≤ x) := ⟨fun x y ↦ le_total y x⟩
    have htr : IsTrans ℕ (fun x y : ℕ ↦ y ≤ x) := ⟨fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩
    have hins := natWeightedSum_orderedInsert_ge a (l.insertionSort (fun x y ↦ y ≤ x))
      (List.pairwise_insertionSort (fun x y : ℕ ↦ y ≤ x) l)
    have hsum := (List.perm_insertionSort (fun x y ↦ y ≤ x) l).sum_eq
    have ih := natWeightedSum_insertionSort_le l
    omega

private lemma insertionSort_ge_eq_of_perm {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂) :
    l₁.insertionSort (fun x y ↦ y ≤ x) = l₂.insertionSort (fun x y ↦ y ≤ x) := by
  have htot : Std.Total (fun x y : ℕ ↦ y ≤ x) := ⟨fun x y ↦ le_total y x⟩
  have htr : IsTrans ℕ (fun x y : ℕ ↦ y ≤ x) := ⟨fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (List.pairwise_insertionSort (fun x y : ℕ ↦ y ≤ x) l₁)
    (List.pairwise_insertionSort (fun x y : ℕ ↦ y ≤ x) l₂)
    ((List.perm_insertionSort _ l₁).trans (hp.trans (List.perm_insertionSort _ l₂).symm))

/-- **Rearrangement optimality of descending clique ranking**: for any permutation `layers'` of
`layers`, ranking the layers in descending order of cardinality via `rankLayersDesc layers`
minimizes `weightedDepthSum`. -/
theorem weightedDepthSum_rankLayersDesc_le_of_perm {V : Type*}
    {layers layers' : List (Finset V)} (hp : List.Perm layers' layers) :
    weightedDepthSum (rankLayersDesc layers) ≤ weightedDepthSum layers' := by
  rw [weightedDepthSum_eq_natWeightedSum_map, weightedDepthSum_eq_natWeightedSum_map,
    rankLayersDesc_def]
  have hmap : (layers.insertionSort (fun A B ↦ B.card ≤ A.card)).map Finset.card =
      (layers.map Finset.card).insertionSort (fun x y ↦ y ≤ x) :=
    List.map_insertionSort _ _ Finset.card layers (fun _ _ _ _ ↦ Iff.rfl)
  rw [hmap, ← insertionSort_ge_eq_of_perm (hp.map Finset.card)]
  exact natWeightedSum_insertionSort_le (layers'.map Finset.card)

/-- Evacuation time $t_{\mathrm{evc}} = \max_{1 \le i \le N} t_i^{\mathrm{out}}$ of $N > 0$
vehicles, defined as the supremum of stop-line arrival times over `Fin N`. -/
def evacuationTime {N : ℕ} (hN : 0 < N) (tOut : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' (@Finset.univ_nonempty (Fin N) _ ⟨⟨0, hN⟩⟩) tOut

lemma evacuationTime_def {N : ℕ} (hN : 0 < N) (tOut : Fin N → ℝ) :
    evacuationTime hN tOut =
      Finset.univ.sup' (@Finset.univ_nonempty (Fin N) _ ⟨⟨0, hN⟩⟩) tOut := rfl

/-- Every vehicle's stop-line arrival time is at most `evacuationTime hN tOut`. -/
theorem le_evacuationTime {N : ℕ} (hN : 0 < N) (tOut : Fin N → ℝ) (i : Fin N) :
    tOut i ≤ evacuationTime hN tOut :=
  Finset.le_sup' tOut (Finset.mem_univ i)

@[simp, grind =]
theorem evacuationTime_le_iff {N : ℕ} (hN : 0 < N) (tOut : Fin N → ℝ) (c : ℝ) :
    evacuationTime hN tOut ≤ c ↔ ∀ i : Fin N, tOut i ≤ c := by
  simp [evacuationTime_def]

/-- Average travel time delay (ATTD)
$t_{\mathrm{ATTD}} = \frac{1}{N} \sum_{i=1}^N \left(t_i^{\mathrm{out}} - t_i^{\mathrm{in}} -
\frac{L_{\mathrm{ctrl}}}{v_{\max}}\right)$ across $N$ vehicles. -/
noncomputable def avgTravelTimeDelay {N : ℕ} (tIn tOut : Fin N → ℝ) (lCtrl vMax : ℝ) : ℝ :=
  (∑ i : Fin N, (tOut i - tIn i - lCtrl / vMax)) / N

lemma avgTravelTimeDelay_def {N : ℕ} (tIn tOut : Fin N → ℝ) (lCtrl vMax : ℝ) :
    avgTravelTimeDelay tIn tOut lCtrl vMax =
      (∑ i : Fin N, (tOut i - tIn i - lCtrl / vMax)) / N := rfl

/-- Virtual-platoon stop-line arrival time $t_i^{\mathrm{out}} = t_0 + \Delta t \cdot d_i$ induced
by spanning-tree layer depth `layerDepth layers i` with lead time $t_0$ and inter-layer headway
$\Delta t$. -/
def platoonArrivalTime {V : Type*} [DecidableEq V] (t0 dt : ℝ) (layers : List (Finset V))
    (v : V) : ℝ :=
  t0 + dt * (layerDepth layers v : ℝ)

lemma platoonArrivalTime_def {V : Type*} [DecidableEq V] (t0 dt : ℝ)
    (layers : List (Finset V)) (v : V) :
    platoonArrivalTime t0 dt layers v = t0 + dt * (layerDepth layers v : ℝ) := rfl

/-- Under a virtual-platoon arrival schedule with nonnegative inter-layer headway $\Delta t \ge 0$
on $N > 0$ vehicles, the evacuation time of an ordered clique cover `layers` equals
$t_0 + \Delta t \cdot k$, where $k = \text{layers.length}$. -/
theorem evacuationTime_platoonArrivalTime {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)}
    {layers : List (Finset (Fin N))} (hcov : IsOrderedCliqueCover G layers)
    (t0 : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    evacuationTime hN (platoonArrivalTime t0 dt layers) = t0 + dt * (layers.length : ℝ) := by
  have hlen_pos : 0 < layers.length := by
    obtain ⟨S, hS, -⟩ := hcov.2.2.2 ⟨0, hN⟩
    exact List.length_pos_of_mem hS
  refine le_antisymm (evacuationTime_le_iff hN _ _ |>.mpr fun i ↦ ?_) ?_
  · rw [platoonArrivalTime_def]
    have hbdR : (layerDepth layers i : ℝ) ≤ (layers.length : ℝ) := by
      exact_mod_cast (layerDepth_bounds_of_isOrderedCliqueCover hcov i).2
    nlinarith
  · let lastIdx : Fin layers.length := ⟨layers.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩
    obtain ⟨v, hv⟩ := hcov.1 (layers.get lastIdx) (List.get_mem layers lastIdx)
    have hdepth : layerDepth layers v = layers.length :=
      (layerDepth_eq_of_get_mem hcov.2.2.1 lastIdx hv).trans (Nat.sub_add_cancel hlen_pos)
    calc t0 + dt * (layers.length : ℝ)
      _ = platoonArrivalTime t0 dt layers v := by simp [platoonArrivalTime_def, hdepth]
      _ ≤ evacuationTime hN (platoonArrivalTime t0 dt layers) := le_evacuationTime hN _ v

/-- For $N > 0$ vehicles and positive inter-layer headway $\Delta t > 0$, an ordered clique cover
`layers` minimizes virtual-platoon evacuation time over all ordered clique covers of $G$ if and
only if `layers` is a minimum clique cover (`IsMinimumCliqueCover G layers`). -/
theorem evacuationTime_platoon_minimal_iff_isMinimumCliqueCover {N : ℕ} (hN : 0 < N)
    {G : SimpleGraph (Fin N)} {layers : List (Finset (Fin N))}
    (hcov : IsOrderedCliqueCover G layers) (t0 : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    (∀ layers' : List (Finset (Fin N)), IsOrderedCliqueCover G layers' →
      evacuationTime hN (platoonArrivalTime t0 dt layers) ≤
        evacuationTime hN (platoonArrivalTime t0 dt layers')) ↔
      IsMinimumCliqueCover G layers := by
  constructor
  · intro hmin
    refine ⟨hcov, le_antisymm ?_ (cliqueCoverNumber_le_length hcov)⟩
    obtain ⟨opt, hopt_cov, hopt_len⟩ := exists_isOrderedCliqueCover_length_eq_cliqueCoverNumber G
    have hle := hmin opt hopt_cov
    rw [evacuationTime_platoonArrivalTime hN hcov t0 hdt.le,
      evacuationTime_platoonArrivalTime hN hopt_cov t0 hdt.le, hopt_len] at hle
    have hleR : (layers.length : ℝ) ≤ (cliqueCoverNumber G : ℝ) := by nlinarith
    exact_mod_cast hleR
  · rintro ⟨_, hlen⟩ layers' hcov'
    rw [evacuationTime_platoonArrivalTime hN hcov t0 hdt.le,
      evacuationTime_platoonArrivalTime hN hcov' t0 hdt.le, hlen]
    have hle : (cliqueCoverNumber G : ℝ) ≤ (layers'.length : ℝ) := by
      exact_mod_cast cliqueCoverNumber_le_length hcov'
    nlinarith

/-- Explicit affine formula expressing `avgTravelTimeDelay` under a virtual-platoon arrival
schedule in terms of `weightedDepthSum layers`. -/
theorem avgTravelTimeDelay_platoonArrivalTime {N : ℕ} {G : SimpleGraph (Fin N)}
    {layers : List (Finset (Fin N))} (hcov : IsOrderedCliqueCover G layers)
    (tIn : Fin N → ℝ) (t0 dt lCtrl vMax : ℝ) :
    avgTravelTimeDelay tIn (platoonArrivalTime t0 dt layers) lCtrl vMax =
      ((N : ℝ) * (t0 - lCtrl / vMax) + dt * (weightedDepthSum layers : ℝ) -
        ∑ i : Fin N, tIn i) / N := by
  rw [avgTravelTimeDelay_def]
  congr 1
  have hsum_depth : (∑ i : Fin N, (layerDepth layers i : ℝ)) = (weightedDepthSum layers : ℝ) := by
    exact_mod_cast sum_layerDepth_eq_weightedDepthSum hcov
  have hsplit :
      (∑ i : Fin N, (platoonArrivalTime t0 dt layers i - tIn i - lCtrl / vMax)) =
        (∑ _i : Fin N, (t0 - lCtrl / vMax)) + dt * (∑ i : Fin N, (layerDepth layers i : ℝ)) -
          ∑ i : Fin N, tIn i := by
    rw [Finset.mul_sum]
    simp only [platoonArrivalTime_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hsum_depth, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Ranking the clique layers of an ordered clique cover in descending order of cardinality via
`rankLayersDesc layers` minimizes `avgTravelTimeDelay` among all permutations of `layers` when
$\Delta t \ge 0$. -/
theorem avgTravelTimeDelay_rankLayersDesc_le_of_perm {N : ℕ} {G : SimpleGraph (Fin N)}
    {layers layers' : List (Finset (Fin N))} (hcov : IsOrderedCliqueCover G layers)
    (hp : List.Perm layers' layers) (tIn : Fin N → ℝ) (t0 : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (lCtrl vMax : ℝ) :
    avgTravelTimeDelay tIn (platoonArrivalTime t0 dt (rankLayersDesc layers)) lCtrl vMax ≤
      avgTravelTimeDelay tIn (platoonArrivalTime t0 dt layers') lCtrl vMax := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avgTravelTimeDelay_def]
  · rw [avgTravelTimeDelay_platoonArrivalTime (isOrderedCliqueCover_rankLayersDesc hcov),
      avgTravelTimeDelay_platoonArrivalTime (isOrderedCliqueCover_of_perm hcov hp)]
    have hw : (weightedDepthSum (rankLayersDesc layers) : ℝ) ≤ (weightedDepthSum layers' : ℝ) := by
      exact_mod_cast weightedDepthSum_rankLayersDesc_le_of_perm hp
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    exact div_le_div_of_nonneg_right (by nlinarith) hNR.le

/-- Poisson arrival probability mass $P(X = k) = \frac{\lambda^k}{k!} e^{-\lambda}$ for arrival
count $k \in \mathbb{N}$ and rate parameter $\lambda \in \mathbb{R}$. -/
noncomputable def poissonArrivalProb (lam : ℝ) (k : ℕ) : ℝ :=
  lam ^ k / k.factorial * Real.exp (-lam)

lemma poissonArrivalProb_def (lam : ℝ) (k : ℕ) :
    poissonArrivalProb lam k = lam ^ k / k.factorial * Real.exp (-lam) := rfl

/-- For nonnegative rate $r \in \mathbb{R}_{\ge 0}$, `poissonArrivalProb r k` agrees with the
singleton probability mass `(ProbabilityTheory.poissonMeasure r).real {k}`. -/
theorem poissonArrivalProb_eq_poissonMeasure_real (r : ℝ≥0) (k : ℕ) :
    poissonArrivalProb (r : ℝ) k = (ProbabilityTheory.poissonMeasure r).real {k} := by
  rw [poissonArrivalProb_def, ProbabilityTheory.poissonMeasure_real_singleton]
  ring

/-- For $\lambda \ge 0$, every Poisson arrival probability mass is nonnegative. -/
theorem poissonArrivalProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ poissonArrivalProb lam k := by
  rw [poissonArrivalProb_def]; positivity

/-- Total probability normalization of the Poisson arrival distribution:
$\sum_{k=0}^{\infty} \frac{\lambda^k}{k!} e^{-\lambda} = 1$. -/
theorem hasSum_poissonArrivalProb (lam : ℝ) :
    HasSum (poissonArrivalProb lam) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp lam).mul_right (Real.exp (-lam)) using 1
  · rfl
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Mean of the Poisson arrival distribution:
$\sum_{k=0}^{\infty} k \cdot \frac{\lambda^k}{k!} e^{-\lambda} = \lambda$. -/
theorem hasSum_mean_poissonArrivalProb (lam : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * poissonArrivalProb lam k) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert (hasSum_poissonArrivalProb lam).mul_left lam using 1
  · ext k
    rw [poissonArrivalProb_def, poissonArrivalProb_def, Nat.factorial_succ, pow_succ']
    push_cast
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · ring

private lemma hasSum_descFactorial_two_poissonArrivalProb (lam : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * poissonArrivalProb lam k) (lam ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, sub_self, mul_zero, sub_zero]
  convert (hasSum_poissonArrivalProb lam).mul_left (lam ^ 2) using 1
  · ext k
    rw [poissonArrivalProb_def, poissonArrivalProb_def]
    have hfac_eq :
        ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hfac_eq, pow_add]
    push_cast
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · ring

/-- Variance of the Poisson arrival distribution:
$\sum_{k=0}^{\infty} (k - \lambda)^2 \frac{\lambda^k}{k!} e^{-\lambda} = \lambda$. -/
theorem hasSum_variance_poissonArrivalProb (lam : ℝ) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - lam) ^ 2 * poissonArrivalProb lam k) lam := by
  have h0 := (hasSum_poissonArrivalProb lam).mul_left (lam ^ 2)
  have h1 := (hasSum_mean_poissonArrivalProb lam).mul_left (1 - 2 * lam)
  have h2 := hasSum_descFactorial_two_poissonArrivalProb lam
  convert (h2.add h1).add h0 using 1
  · ext k; ring
  · ring

/-- Total cycle duration $4(t_{\mathrm{green}} + t_{\mathrm{clear}})$ of the four-phase dual-ring
constant signal phase and timing (ConstantSPAT) benchmark controller. -/
def constantSPATCycleTime (phaseGreen clearance : ℝ) : ℝ :=
  4 * (phaseGreen + clearance)

lemma constantSPATCycleTime_def (phaseGreen clearance : ℝ) :
    constantSPATCycleTime phaseGreen clearance = 4 * (phaseGreen + clearance) := rfl

/-- For the benchmark timing parameters $t_1 = t_2 = t_3 = t_4 = 35\,\mathrm{s}$ and $5\,\mathrm{s}$
clearance per phase, the ConstantSPAT cycle duration is $160\,\mathrm{s}$. -/
theorem constantSPATCycleTime_benchmark :
    constantSPATCycleTime 35 5 = 160 := by
  norm_num [constantSPATCycleTime_def]

/-! ### 5. Seven-Vehicle Benchmark, Precedence Feasibility, and Swap Analysis -/

/-- Precedence feasibility of an ordered schedule `layers` with respect to conflict specification
`conf`: every unidirectional conflict $(i, j) \in \mathcal{E}_N^u$ satisfies
`layerDepth layers i < layerDepth layers j`. -/
def IsPrecedenceFeasible {N : ℕ} (conf : IntersectionConflicts N)
    (layers : List (Finset (Fin N))) : Prop :=
  ∀ i j : Fin N, (i, j) ∈ unidirectionalEdges conf → layerDepth layers i < layerDepth layers j

lemma isPrecedenceFeasible_def {N : ℕ} (conf : IntersectionConflicts N)
    (layers : List (Finset (Fin N))) :
    IsPrecedenceFeasible conf layers =
      ∀ i j : Fin N, (i, j) ∈ unidirectionalEdges conf →
        layerDepth layers i < layerDepth layers j := rfl

@[simp, grind =]
theorem isPrecedenceFeasible_iff {N : ℕ} {conf : IntersectionConflicts N}
    {layers : List (Finset (Fin N))} :
    IsPrecedenceFeasible conf layers ↔
      ∀ i j : Fin N, (i, j) ∈ unidirectionalEdges conf →
        layerDepth layers i < layerDepth layers j := Iff.rfl

/-- Decidability of `IsPrecedenceFeasible conf layers`. -/
instance instDecidableIsPrecedenceFeasible {N : ℕ} (conf : IntersectionConflicts N)
    (layers : List (Finset (Fin N))) : Decidable (IsPrecedenceFeasible conf layers) :=
  decidable_of_iff
    (∀ j : Fin N, ∀ i ∈ conf.diverging j ∪ conf.reachability j,
      layerDepth layers i < layerDepth layers j)
    ⟨fun h i j hij ↦ h j i (mem_unidirectionalEdges.mp hij),
      fun h j i hij ↦ h i j (mem_unidirectionalEdges.mpr hij)⟩

/-- Concrete 7-vehicle conflict scenario (`0..6` indexing vehicles `1..7`), encoding diverging
conflict $(4, 5)$, reachability conflict $(0, 6)$, converging conflict $(0, 3)$, and crossing
conflicts whose complement coexisting graph has edges
$\{0, 1\}, \{0, 2\}, \{0, 4\}, \{0, 5\}, \{2, 4\}, \{2, 5\}, \{3, 6\}$. -/
def fig7Conflicts : IntersectionConflicts 7 where
  crossing | 2 => {1} | 3 => {1, 2} | 4 => {1, 3} | 5 => {1, 3} | 6 => {1, 2, 4, 5} | _ => ∅
  diverging | 5 => {4} | _ => ∅
  converging | 3 => {0} | _ => ∅
  reachability | 6 => {0} | _ => ∅

/-- `fig7Conflicts` satisfies the strict arrival-index ordering condition. -/
theorem isArrivalOrdered_fig7Conflicts : IsArrivalOrdered fig7Conflicts := by decide

/-- Exact adjacency characterization of the 7-vehicle coexisting undirected graph: its undirected
edges are precisely $\{0, 1\}, \{0, 2\}, \{0, 4\}, \{0, 5\}, \{2, 4\}, \{2, 5\}, \{3, 6\}$. -/
theorem coexistingGraph_fig7Conflicts_adj_iff (i j : Fin 7) :
    (coexistingGraph fig7Conflicts).Adj i j ↔ ({i, j} : Finset (Fin 7)) ∈
      ([{0, 1}, {0, 2}, {0, 4}, {0, 5}, {2, 4}, {2, 5}, {3, 6}] : List (Finset (Fin 7))) := by
  revert i j; decide

/-- First 4-clique cover `[{0, 2, 4}, {3, 6}, {1}, {5}]` of `coexistingGraph fig7Conflicts`. -/
def tableISol1 : List (Finset (Fin 7)) := [{0, 2, 4}, {3, 6}, {1}, {5}]

/-- Second 4-clique cover `[{0, 2, 5}, {3, 6}, {1}, {4}]` of `coexistingGraph fig7Conflicts`. -/
def tableISol2 : List (Finset (Fin 7)) := [{0, 2, 5}, {3, 6}, {1}, {4}]

/-- Third 4-clique cover `[{0, 1}, {2, 4}, {3, 6}, {5}]` of `coexistingGraph fig7Conflicts`. -/
def tableISol3 : List (Finset (Fin 7)) := [{0, 1}, {2, 4}, {3, 6}, {5}]

/-- Fourth 4-clique cover `[{0, 1}, {2, 5}, {3, 6}, {4}]` of `coexistingGraph fig7Conflicts`. -/
def tableISol4 : List (Finset (Fin 7)) := [{0, 1}, {2, 5}, {3, 6}, {4}]

/-- Fifth 4-clique cover `[{0, 4}, {2, 5}, {3, 6}, {1}]` of `coexistingGraph fig7Conflicts`. -/
def tableISol5 : List (Finset (Fin 7)) := [{0, 4}, {2, 5}, {3, 6}, {1}]

/-- Sixth 4-clique cover `[{0, 5}, {2, 4}, {3, 6}, {1}]` of `coexistingGraph fig7Conflicts`. -/
def tableISol6 : List (Finset (Fin 7)) := [{0, 5}, {2, 4}, {3, 6}, {1}]

/-- The minimum clique cover number of the 7-vehicle coexisting undirected graph equals $4$. -/
theorem cliqueCoverNumber_fig7CUG : cliqueCoverNumber (coexistingGraph fig7Conflicts) = 4 := by
  have hcov : IsOrderedCliqueCover (coexistingGraph fig7Conflicts) tableISol1 := by decide
  have hind : (coexistingGraph fig7Conflicts).IsIndepSet ({1, 3, 4, 5} : Finset (Fin 7)) := by
    decide
  exact le_antisymm (cliqueCoverNumber_le_length hcov)
    (card_le_cliqueCoverNumber_of_isIndepSet hind)

/-- All six benchmark clique partitions `tableISol1` through `tableISol6` are minimum clique covers
of `coexistingGraph fig7Conflicts`. -/
theorem isMinimumCliqueCover_tableISolutions :
    IsMinimumCliqueCover (coexistingGraph fig7Conflicts) tableISol1 ∧
    IsMinimumCliqueCover (coexistingGraph fig7Conflicts) tableISol2 ∧
    IsMinimumCliqueCover (coexistingGraph fig7Conflicts) tableISol3 ∧
    IsMinimumCliqueCover (coexistingGraph fig7Conflicts) tableISol4 ∧
    IsMinimumCliqueCover (coexistingGraph fig7Conflicts) tableISol5 ∧
    IsMinimumCliqueCover (coexistingGraph fig7Conflicts) tableISol6 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
    ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;>
    simp [cliqueCoverNumber_fig7CUG, tableISol1, tableISol2, tableISol3, tableISol4,
      tableISol5, tableISol6]

/-- Exact weighted depth sums on the six benchmark minimum clique covers: solutions 1 and 2 achieve
`weightedDepthSum = 14`, strictly lower than `16` for solutions 3 through 6. -/
theorem weightedDepthSum_tableISolutions :
    weightedDepthSum tableISol1 = 14 ∧ weightedDepthSum tableISol2 = 14 ∧
    weightedDepthSum tableISol3 = 16 ∧ weightedDepthSum tableISol4 = 16 ∧
    weightedDepthSum tableISol5 = 16 ∧ weightedDepthSum tableISol6 = 16 := by decide

/-- `tableISol1` satisfies all unidirectional precedence constraints of `fig7Conflicts`, whereas
`tableISol2` violates the same-lane diverging precedence between vehicles `4` and `5`. -/
theorem precedenceFeasibility_tableISol1_and_not_tableISol2 :
    IsPrecedenceFeasible fig7Conflicts tableISol1 ∧
    ¬ IsPrecedenceFeasible fig7Conflicts tableISol2 := by decide

/-- Exchange of vehicles $i$ and $j$ across all clique layers of an ordered schedule via the
transposition `Equiv.swap i j`. -/
def swapVehiclesInLayers {V : Type*} [DecidableEq V] (i j : V)
    (layers : List (Finset V)) : List (Finset V) :=
  layers.map (fun S ↦ S.map (Equiv.swap i j).toEmbedding)

lemma swapVehiclesInLayers_def {V : Type*} [DecidableEq V] (i j : V) (layers : List (Finset V)) :
    swapVehiclesInLayers i j layers = layers.map (fun S ↦ S.map (Equiv.swap i j).toEmbedding) := rfl

@[simp, grind =]
theorem length_swapVehiclesInLayers {V : Type*} [DecidableEq V] (i j : V)
    (layers : List (Finset V)) : (swapVehiclesInLayers i j layers).length = layers.length := by
  simp [swapVehiclesInLayers]

/-- Counterexample on `fig7Conflicts` showing that exchanging two vehicles linked by a violated
unidirectional conflict in a minimum clique cover need not preserve the clique-cover property. -/
theorem erratum_lemma1_fig7_counterexample :
    let layers : List (Finset (Fin 7)) := [{3, 6}, {0, 1}, {2, 4}, {5}]
    IsMinimumCliqueCover (coexistingGraph fig7Conflicts) layers ∧
    ((0 : Fin 7), (6 : Fin 7)) ∈ unidirectionalEdges fig7Conflicts ∧
    layerDepth layers 6 < layerDepth layers 0 ∧
    ¬ IsOrderedCliqueCover (coexistingGraph fig7Conflicts) (swapVehiclesInLayers 0 6 layers) :=
  ⟨⟨by decide, by simp [cliqueCoverNumber_fig7CUG]⟩, by decide, by decide, by decide⟩

/-- Arrival-ordered 4-vehicle conflict instance on two non-intersecting opposite straight lanes
(`{0, 3}` and `{1, 2}`): same-lane pairs have diverging conflicts (`1 ∈ diverging 2`,
`0 ∈ diverging 3`), route crossing/converging sets are empty, and reachability conflicts
(`0 ∈ reachability 2`, `0, 1 ∈ reachability 3`) yield CUG edges `{0, 1}` and `{2, 3}`. -/
def sameLaneCounterexampleConflicts : IntersectionConflicts 4 where
  crossing _ := ∅
  diverging | 2 => {1} | 3 => {0} | _ => ∅
  converging _ := ∅
  reachability | 2 => {0} | 3 => {0, 1} | _ => ∅

/-- Counterexample on an arrival-ordered 4-vehicle two-lane straight scenario with descending
clique sizes showing that exchanging two vehicles with a violated same-lane diverging conflict in a
minimum clique cover need not yield a clique cover. -/
theorem erratum_lemma1_sameLane_counterexample :
    let conf := sameLaneCounterexampleConflicts
    let layers : List (Finset (Fin 4)) := [{2, 3}, {0, 1}]
    IsArrivalOrdered conf ∧ (1 : Fin 4) ∈ conf.diverging 2 ∧ (0 : Fin 4) ∈ conf.diverging 3 ∧
    (0 : Fin 4) ∈ conf.reachability 2 ∧ (1 : Fin 4) ∈ conf.reachability 3 ∧
    layers.Pairwise (fun A B ↦ B.card ≤ A.card) ∧
    IsMinimumCliqueCover (coexistingGraph conf) layers ∧ layerDepth layers 2 < layerDepth layers 1 ∧
    ¬ IsOrderedCliqueCover (coexistingGraph conf) (swapVehiclesInLayers 1 2 layers) := by
  have hcov : IsOrderedCliqueCover (coexistingGraph sameLaneCounterexampleConflicts)
      ([{2, 3}, {0, 1}] : List (Finset (Fin 4))) := by decide
  have hind : (coexistingGraph sameLaneCounterexampleConflicts).IsIndepSet
      ({1, 2} : Finset (Fin 4)) := by decide
  have hcc : cliqueCoverNumber (coexistingGraph sameLaneCounterexampleConflicts) = 2 :=
    le_antisymm (cliqueCoverNumber_le_length hcov) (card_le_cliqueCoverNumber_of_isIndepSet hind)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ⟨hcov, ?_⟩,
    by decide, by decide⟩
  simp [hcc]

/-- Two vertices $i$ and $j$ are external twins in a simple graph $G$ if every vertex
$v \notin \{i, j\}$ is adjacent to $i$ if and only if it is adjacent to $j$. -/
def AreExternalTwins {V : Type*} (G : SimpleGraph V) (i j : V) : Prop :=
  ∀ v : V, v ≠ i → v ≠ j → (G.Adj i v ↔ G.Adj j v)

lemma areExternalTwins_def {V : Type*} (G : SimpleGraph V) (i j : V) :
    AreExternalTwins G i j = ∀ v : V, v ≠ i → v ≠ j → (G.Adj i v ↔ G.Adj j v) := rfl

@[simp, grind =]
theorem areExternalTwins_iff {V : Type*} {G : SimpleGraph V} {i j : V} :
    AreExternalTwins G i j ↔ ∀ v : V, v ≠ i → v ≠ j → (G.Adj i v ↔ G.Adj j v) := Iff.rfl

/-- Decidability of `AreExternalTwins G i j` on a finite decidable graph. -/
instance instDecidableAreExternalTwins {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : Decidable (AreExternalTwins G i j) :=
  inferInstanceAs <| Decidable (∀ v : V, v ≠ i → v ≠ j → (G.Adj i v ↔ G.Adj j v))

private lemma adj_swap_iff_of_areExternalTwins {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {i j : V} (htwins : AreExternalTwins G i j) (u v : V) :
    G.Adj (Equiv.swap i j u) (Equiv.swap i j v) ↔ G.Adj u v := by
  have hsingle : ∀ {x y : V}, y ≠ i → y ≠ j → G.Adj x y → G.Adj (Equiv.swap i j x) y := by
    intro x y hyi hyj hxy
    by_cases hxi : x = i
    · subst hxi; rw [Equiv.swap_apply_left]; exact (htwins y hyi hyj).mp hxy
    · by_cases hxj : x = j
      · subst hxj; rw [Equiv.swap_apply_right]; exact (htwins y hyi hyj).mpr hxy
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]; exact hxy
  suffices ∀ {a b : V}, G.Adj a b → G.Adj (Equiv.swap i j a) (Equiv.swap i j b) from
    ⟨fun h ↦ by simpa using this h, this⟩
  intro a b hab
  have hab_ne : a ≠ b := G.ne_of_adj hab
  by_cases hbi : b = i
  · subst hbi; rw [Equiv.swap_apply_left]
    by_cases haj : a = j
    · subst haj; rw [Equiv.swap_apply_right]; exact G.adj_symm hab
    · rw [Equiv.swap_apply_of_ne_of_ne hab_ne haj, G.adj_comm]
      exact (htwins a hab_ne haj).mp (G.adj_symm hab)
  · by_cases hbj : b = j
    · subst hbj; rw [Equiv.swap_apply_right]
      by_cases hai : a = i
      · subst hai; rw [Equiv.swap_apply_left]; exact G.adj_symm hab
      · rw [Equiv.swap_apply_of_ne_of_ne hai hab_ne, G.adj_comm]
        exact (htwins a hai hab_ne).mpr (G.adj_symm hab)
    · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]; exact hsingle hbi hbj hab

/-- Exchanging two external twins $i$ and $j$ of $G$ across all layers preserves ordered clique
covers of $G$. -/
theorem isOrderedCliqueCover_swapVehiclesInLayers_of_areExternalTwins {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {i j : V} (htwins : AreExternalTwins G i j)
    {layers : List (Finset V)} (hcov : IsOrderedCliqueCover G layers) :
    IsOrderedCliqueCover G (swapVehiclesInLayers i j layers) := by
  refine ⟨fun S hS ↦ ?_, fun S hS u hu v hv huv ↦ ?_, ?_, fun v ↦ ?_⟩
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    exact Finset.map_nonempty.mpr (hcov.1 T hT)
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact (adj_swap_iff_of_areExternalTwins htwins u' v').mpr
      (hcov.2.1 T hT hu' hv' fun heq ↦ huv (congrArg _ heq))
  · rw [swapVehiclesInLayers_def, List.pairwise_map]
    refine hcov.2.2.1.imp ?_; intro _ _ hdisj; exact (Finset.disjoint_map _).mpr hdisj
  · obtain ⟨T, hT, hvT⟩ := hcov.2.2.2 (Equiv.swap i j v)
    exact ⟨T.map (Equiv.swap i j).toEmbedding, List.mem_map_of_mem hT,
      Finset.mem_map.mpr ⟨Equiv.swap i j v, hvT, Equiv.swap_apply_self i j v⟩⟩

/-- Exchanging two external twins $i$ and $j$ of $G$ preserves minimum clique covers of $G$. -/
theorem isMinimumCliqueCover_swapVehiclesInLayers_of_areExternalTwins {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {i j : V} (htwins : AreExternalTwins G i j)
    {layers : List (Finset V)} (hmcc : IsMinimumCliqueCover G layers) :
    IsMinimumCliqueCover G (swapVehiclesInLayers i j layers) :=
  ⟨isOrderedCliqueCover_swapVehiclesInLayers_of_areExternalTwins htwins hmcc.1,
    (length_swapVehiclesInLayers i j layers).trans hmcc.2⟩

/-- Exchanging any two vehicles across layers leaves `weightedDepthSum` unchanged. -/
@[simp, grind =]
theorem weightedDepthSum_swapVehiclesInLayers {V : Type*} [DecidableEq V] (i j : V)
    (layers : List (Finset V)) :
    weightedDepthSum (swapVehiclesInLayers i j layers) = weightedDepthSum layers := by
  rw [weightedDepthSum_eq_natWeightedSum_map, weightedDepthSum_eq_natWeightedSum_map,
    swapVehiclesInLayers_def, List.map_map]
  congr 2; ext S; simp

/-- Layer-depth swap law: for any vehicle $v$, its depth in `swapVehiclesInLayers i j layers`
equals the depth of `Equiv.swap i j v` in `layers`. -/
@[simp, grind =]
theorem layerDepth_swapVehiclesInLayers {V : Type*} [DecidableEq V] (i j : V)
    (layers : List (Finset V)) (v : V) :
    layerDepth (swapVehiclesInLayers i j layers) v = layerDepth layers (Equiv.swap i j v) := by
  rw [layerDepth_def, layerDepth_def, swapVehiclesInLayers_def]
  have hfind : (layers.map (fun S ↦ S.map (Equiv.swap i j).toEmbedding)).findIdx?
      (fun S ↦ decide (v ∈ S)) = layers.findIdx? (fun S ↦ decide (Equiv.swap i j v ∈ S)) := by
    induction layers with
    | nil => rfl
    | cons _ _ ih => simp [List.findIdx?_cons, ih]
  rw [hfind]

/-- If `layerDepth layers j < layerDepth layers i`, exchanging $i$ and $j$ strictly reverses their
layer depths so that $i$ precedes $j$, while leaving all other vehicle depths unchanged. -/
theorem layerDepth_swapVehiclesInLayers_lt_of_lt {V : Type*} [DecidableEq V] {i j : V}
    {layers : List (Finset V)} (hlt : layerDepth layers j < layerDepth layers i) :
    layerDepth (swapVehiclesInLayers i j layers) i <
      layerDepth (swapVehiclesInLayers i j layers) j ∧
    ∀ v : V, v ≠ i → v ≠ j →
      layerDepth (swapVehiclesInLayers i j layers) v = layerDepth layers v :=
  ⟨by simpa [layerDepth_swapVehiclesInLayers] using hlt,
    fun v hvi hvj ↦ by simp [layerDepth_swapVehiclesInLayers, Equiv.swap_apply_of_ne_of_ne hvi hvj]⟩

/-- Vehicles `4` and `5` (`1`-indexed CAVs `5` and `6`) are external twins in the 7-vehicle
coexisting undirected graph `coexistingGraph fig7Conflicts`, and swapping them transforms
infeasible `tableISol2` into precedence-feasible `tableISol1`. -/
theorem areExternalTwins_fig7_four_five_and_swap_tableISol2 :
    AreExternalTwins (coexistingGraph fig7Conflicts) 4 5 ∧
    swapVehiclesInLayers 4 5 tableISol2 = tableISol1 := by decide

end Papers.arxiv_2109_14175

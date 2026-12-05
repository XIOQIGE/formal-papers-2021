module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Deviation estimates for
Eulerian edit numbers of random graphs", arXiv:2103.00770 (v1), https://arxiv.org/abs/2103.00770.
Original paper copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Trails

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Eulerian Circuits, Edit Numbers, and Random-Graph Events

This module establishes the graph-theoretic definitions, foundational bounds, and event sets for
Eulerian edit, extension, and reduction numbers on simple graphs (`SimpleGraph V`).

## Main declarations

- **Eulerian circuits and Eulerian graphs**: `Papers.arxiv_2103_00770.IsEulerianGraph`,
  `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit`,
  `Papers.arxiv_2103_00770.IsEulerianGraph.connected`,
  `Papers.arxiv_2103_00770.IsEulerianGraph.three_le_ncard_edgeSet`,
  `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit.even_ncard_neighborSet`,
  `Papers.arxiv_2103_00770.isEulerianGraph_iff_exists_isEulerian`,
  `Papers.arxiv_2103_00770.isEulerianGraph_iff_connected_and_even`,
  `Papers.arxiv_2103_00770.isEulerianGraph_iff_connected_and_even_degree`,
  `Papers.arxiv_2103_00770.isEulerianGraph_cycleGraph`,
  `Papers.arxiv_2103_00770.not_isEulerianGraph_bot`,
  `Papers.arxiv_2103_00770.fin_one_connected_even_not_eulerian`, and
  `Papers.arxiv_2103_00770.fin_four_edge_circuit_not_connected`.
- **Odd-degree vertex count**: `Papers.arxiv_2103_00770.oddDegreeCount`,
  `Papers.arxiv_2103_00770.oddDegreeCount_eq_card_filter`,
  `Papers.arxiv_2103_00770.oddDegreeCount_bot`,
  `Papers.arxiv_2103_00770.oddDegreeCount_eq_zero_of_even`, and
  `Papers.arxiv_2103_00770.even_oddDegreeCount`.
- **Edit operations and Eulerian edit numbers**: `Papers.arxiv_2103_00770.IsOneEditGraph`,
  `Papers.arxiv_2103_00770.isOneEditGraph_sup_edge`,
  `Papers.arxiv_2103_00770.isOneEditGraph_deleteEdges`,
  `Papers.arxiv_2103_00770.IsKEditGraph`,
  `Papers.arxiv_2103_00770.IsEulerianEditable`,
  `Papers.arxiv_2103_00770.eulerianEditNum`,
  `Papers.arxiv_2103_00770.IsEulerianExtendable`, `Papers.arxiv_2103_00770.eulerianExtNum`,
  `Papers.arxiv_2103_00770.IsEulerianReducible`,
  `Papers.arxiv_2103_00770.eulerianRedNum`, together with their
  edge-circuit companions (`Papers.arxiv_2103_00770.IsEdgeEulerianEditable`,
  `Papers.arxiv_2103_00770.edgeEulerianEditNum`,
  `Papers.arxiv_2103_00770.IsEdgeEulerianExtendable`,
  `Papers.arxiv_2103_00770.edgeEulerianExtNum`,
  `Papers.arxiv_2103_00770.IsEdgeEulerianReducible`,
  `Papers.arxiv_2103_00770.edgeEulerianRedNum`), well-definedness and the `m + n` upper bound
  (`Papers.arxiv_2103_00770.isEulerianEditable_of_three_le_card`,
  `Papers.arxiv_2103_00770.eulerianEditNum_le_ncard_edgeSet_add_card`), parity lower bounds
  (`Papers.arxiv_2103_00770.oddDegreeCount_le_two_mul_eulerianEditNum`,
  `Papers.arxiv_2103_00770.oddDegreeCount_le_two_mul_eulerianExtNum`,
  `Papers.arxiv_2103_00770.oddDegreeCount_le_two_mul_eulerianRedNum`), and boundary witnesses
  (`Papers.arxiv_2103_00770.not_isEulerianReducible_bot`,
  `Papers.arxiv_2103_00770.not_isEulerianExtendable_top_of_even_card`).
- **Random-graph events**: `Papers.arxiv_2103_00770.connectedEvent`,
  `Papers.arxiv_2103_00770.oddDegreeEvent`,
  `Papers.arxiv_2103_00770.commonNeighborEvent`,
  `Papers.arxiv_2103_00770.twoCommonNeighborsEvent`,
  `Papers.arxiv_2103_00770.cliqueBoundEvent`,
  `Papers.arxiv_2103_00770.eulerianEditOnlyEvent`,
  `Papers.arxiv_2103_00770.eulerianExtEvent`, `Papers.arxiv_2103_00770.eulerianRedEvent`,
  `Papers.arxiv_2103_00770.eulerianEditEvent`, and
  `Papers.arxiv_2103_00770.edgeEulerianEditEvent`, with inclusion
  lemmas and `@[simp, grind =]` membership characterizations.

## Source correspondence

- `intro` (`eul_edit`, `thm_eul_edit`): `Papers.arxiv_2103_00770.IsEulerianGraph`,
  `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit`,
  `Papers.arxiv_2103_00770.IsOneEditGraph`, `Papers.arxiv_2103_00770.IsKEditGraph`,
  `Papers.arxiv_2103_00770.eulerianEditNum`,
  `Papers.arxiv_2103_00770.eulerianExtNum`, `Papers.arxiv_2103_00770.eulerianRedNum`,
  `Papers.arxiv_2103_00770.isEulerianEditable_of_three_le_card`,
  `Papers.arxiv_2103_00770.eulerianEditNum_le_ncard_edgeSet_add_card`, and
  `Papers.arxiv_2103_00770.eulerianEditEvent`.
- `prelim` (`t_lem`): `Papers.arxiv_2103_00770.oddDegreeCount`,
  `Papers.arxiv_2103_00770.even_oddDegreeCount`,
  `Papers.arxiv_2103_00770.connectedEvent`,
  `Papers.arxiv_2103_00770.oddDegreeEvent`, `Papers.arxiv_2103_00770.commonNeighborEvent`,
  `Papers.arxiv_2103_00770.twoCommonNeighborsEvent`,
  `Papers.arxiv_2103_00770.cliqueBoundEvent`.
- `thm_proof` (`e_edit_def`, `e_ext_def`, `e_red_def`):
  `Papers.arxiv_2103_00770.isEulerianGraph_iff_connected_and_even`,
  `Papers.arxiv_2103_00770.oddDegreeCount_le_two_mul_eulerianEditNum`,
  `Papers.arxiv_2103_00770.oddDegreeCount_le_two_mul_eulerianExtNum`,
  `Papers.arxiv_2103_00770.oddDegreeCount_le_two_mul_eulerianRedNum`,
  `Papers.arxiv_2103_00770.eulerianEditOnlyEvent`,
  `Papers.arxiv_2103_00770.eulerianExtEvent`, `Papers.arxiv_2103_00770.eulerianRedEvent`,
  `Papers.arxiv_2103_00770.edgeEulerianEditEvent`.

## Formalization Notes

- In Section 1 (`eul_edit`, line 316), an Eulerian circuit is defined as a circuit of length at
  least `3` containing each edge of `G` once, followed immediately by the assertion that every
  Eulerian graph is connected (and in Section 3, line 503, characterized for `|V| ≥ 2` by
  connectedness and even vertex degrees, citing West (2001), p. 27). Without requiring the circuit
  to visit every vertex of `V`, adding an isolated vertex to a triangle produces a disconnected
  graph whose edges are still traversed once by a length-`3` circuit
  (`Papers.arxiv_2103_00770.fin_four_edge_circuit_not_connected`).
  `Papers.arxiv_2103_00770.IsEulerianGraph` includes full vertex support so that connectedness and
  the Section 3 even-degree characterization hold; the companion predicate
  `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit` tracks the unaugmented edge-only definition
  as well.
-/

@[expose] public section

namespace Papers.arxiv_2103_00770

open SimpleGraph

open scoped symmDiff

section EulerianGraphs

/-- A simple graph `G` is *Eulerian* if it admits a closed circuit visiting every vertex and
traversing every edge of `G` exactly once. -/
def IsEulerianGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCircuit ∧ p.edgeSet = G.edgeSet ∧ ∀ v : V, v ∈ p.support

/-- Definitional expansion of `Papers.arxiv_2103_00770.IsEulerianGraph`. -/
theorem isEulerianGraph_def {V : Type*} (G : SimpleGraph V) :
    IsEulerianGraph G =
      ∃ (u : V) (p : G.Walk u u), p.IsCircuit ∧ p.edgeSet = G.edgeSet ∧ ∀ v : V, v ∈ p.support :=
  rfl

/-- Logical characterization of `Papers.arxiv_2103_00770.IsEulerianGraph`. -/
@[simp, grind =]
theorem isEulerianGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsEulerianGraph G ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCircuit ∧ p.edgeSet = G.edgeSet ∧ ∀ v : V, v ∈ p.support :=
  Iff.rfl

/-- A simple graph `G` *has an edge-Eulerian circuit* if it admits a closed circuit traversing
every edge of `G` exactly once (without necessarily visiting isolated vertices). -/
def HasEdgeEulerianCircuit {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCircuit ∧ p.edgeSet = G.edgeSet

/-- Definitional expansion of `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit`. -/
theorem hasEdgeEulerianCircuit_def {V : Type*} (G : SimpleGraph V) :
    HasEdgeEulerianCircuit G =
      ∃ (u : V) (p : G.Walk u u), p.IsCircuit ∧ p.edgeSet = G.edgeSet :=
  rfl

/-- Logical characterization of `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit`. -/
@[simp, grind =]
theorem hasEdgeEulerianCircuit_iff {V : Type*} {G : SimpleGraph V} :
    HasEdgeEulerianCircuit G ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCircuit ∧ p.edgeSet = G.edgeSet :=
  Iff.rfl

/-- Every Eulerian graph has an edge-Eulerian circuit. -/
theorem IsEulerianGraph.hasEdgeEulerianCircuit {V : Type*} {G : SimpleGraph V}
    (h : IsEulerianGraph G) : HasEdgeEulerianCircuit G :=
  let ⟨u, p, hc, he, _⟩ := h
  ⟨u, p, hc, he⟩

/-- Every Eulerian graph is connected. -/
theorem IsEulerianGraph.connected {V : Type*} {G : SimpleGraph V} (h : IsEulerianGraph G) :
    G.Connected := by
  obtain ⟨u, p, _, _, hsupp⟩ := h
  exact { preconnected := fun a b ↦ Walk.reachable_of_mem_support (hsupp a) (hsupp b)
          nonempty := ⟨u⟩ }

/-- Every graph with an edge-Eulerian circuit has a finite edge set. -/
theorem HasEdgeEulerianCircuit.finite_edgeSet {V : Type*} {G : SimpleGraph V}
    (h : HasEdgeEulerianCircuit G) : G.edgeSet.Finite := by
  classical
  obtain ⟨u, p, _, hp⟩ := h
  rw [← hp, ← p.coe_edges_toFinset]
  exact Finset.finite_toSet _

/-- Every graph with an edge-Eulerian circuit contains at least three edges. -/
theorem HasEdgeEulerianCircuit.three_le_ncard_edgeSet {V : Type*} {G : SimpleGraph V}
    (h : HasEdgeEulerianCircuit G) : 3 ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨u, p, hp_circ, hp_edge⟩ := h
  rw [← hp_edge, ← p.coe_edges_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp_circ.isTrail.edges_nodup, Walk.length_edges]
  exact hp_circ.three_le_length

/-- Every graph with an edge-Eulerian circuit has a nonempty edge set. -/
theorem HasEdgeEulerianCircuit.nonempty_edgeSet {V : Type*} {G : SimpleGraph V}
    (h : HasEdgeEulerianCircuit G) : G.edgeSet.Nonempty := by
  have h3 := h.three_le_ncard_edgeSet
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- Every vertex in a finite graph with an edge-Eulerian circuit has an even number of neighbors. -/
theorem HasEdgeEulerianCircuit.even_ncard_neighborSet {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : HasEdgeEulerianCircuit G) : ∀ v : V, Even (G.neighborSet v).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨u, p, hp_circ, hp_edge⟩ := h
  have hp_eul : p.IsEulerian := hp_circ.isTrail.isEulerian_iff.mpr hp_edge
  intro v
  rw [G.ncard_neighborSet]
  exact (hp_eul.even_degree_iff (w := v)).mpr fun hne ↦ (hne rfl).elim

/-- Every Eulerian graph has a finite edge set. -/
theorem IsEulerianGraph.finite_edgeSet {V : Type*} {G : SimpleGraph V} (h : IsEulerianGraph G) :
    G.edgeSet.Finite :=
  h.hasEdgeEulerianCircuit.finite_edgeSet

/-- Every Eulerian graph contains at least three edges. -/
theorem IsEulerianGraph.three_le_ncard_edgeSet {V : Type*} {G : SimpleGraph V}
    (h : IsEulerianGraph G) : 3 ≤ G.edgeSet.ncard :=
  h.hasEdgeEulerianCircuit.three_le_ncard_edgeSet

/-- Every Eulerian graph has a nonempty edge set. -/
theorem IsEulerianGraph.nonempty_edgeSet {V : Type*} {G : SimpleGraph V}
    (h : IsEulerianGraph G) : G.edgeSet.Nonempty :=
  h.hasEdgeEulerianCircuit.nonempty_edgeSet

/-- Equivalence between `Papers.arxiv_2103_00770.IsEulerianGraph` and the existence of a closed
spanning walk satisfying `SimpleGraph.Walk.IsCircuit` and `SimpleGraph.Walk.IsEulerian`. -/
theorem isEulerianGraph_iff_exists_isEulerian {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsEulerianGraph G ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCircuit ∧ p.IsEulerian ∧ ∀ v : V, v ∈ p.support := by
  refine ⟨fun ⟨u, p, hc, he, hs⟩ ↦ ⟨u, p, hc, hc.isTrail.isEulerian_iff.mpr he, hs⟩, ?_⟩
  rintro ⟨u, p, hc, he, hs⟩
  exact ⟨u, p, hc, he.edgeSet_eq, hs⟩

/-- A finite simple graph on at least two vertices is Eulerian if and only if it is connected and
every vertex has an even number of neighbors. -/
theorem isEulerianGraph_iff_connected_and_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) :
    IsEulerianGraph G ↔ G.Connected ∧ ∀ v : V, Even (G.neighborSet v).ncard := by
  classical
  refine ⟨fun h ↦ ⟨h.connected, h.hasEdgeEulerianCircuit.even_ncard_neighborSet⟩, ?_⟩
  rintro ⟨hconn, heven⟩
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnoiso : ∀ v : V, ¬ G.IsIsolated v :=
    fun v ↦ @Preconnected.not_isIsolated _ hnt _ hconn.preconnected v
  have heven_deg : ∀ v : V, Even (G.degree v) :=
    fun v ↦ by simpa [G.ncard_neighborSet] using heven v
  obtain ⟨u, p, hp⟩ := (exists_vertex_closed_isEulerian_iff (G := G)).mpr
    ⟨hconn.nonempty, hconn.isActiveConnected, heven_deg⟩
  have hne_bot : G ≠ ⊥ := by
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨w, hvw⟩ := exists_adj_iff_not_isIsolated.mpr (hnoiso v)
    exact ne_bot_iff_exists_adj.mpr ⟨v, w, hvw⟩
  have hne_nil : p ≠ Walk.nil := fun hnil ↦ hne_bot (hp.nil_iff.mp (hnil ▸ Walk.Nil.nil))
  exact ⟨u, p, ⟨hp.isTrail, hne_nil⟩, hp.edgeSet_eq,
    fun v ↦ hp.mem_support_of_not_isIsolated (hnoiso v)⟩

/-- Decidable-degree form of `Papers.arxiv_2103_00770.isEulerianGraph_iff_connected_and_even`: a
finite simple graph on at least two vertices is Eulerian if and only if it is connected and every
vertex has even degree. -/
theorem isEulerianGraph_iff_connected_and_even_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    IsEulerianGraph G ↔ G.Connected ∧ ∀ v : V, Even (G.degree v) := by
  rw [isEulerianGraph_iff_connected_and_even hV]
  simp only [ncard_neighborSet]

private lemma iso_edgeSet_eq_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : H.edgeSet = Sym2.map φ '' G.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  obtain ⟨x₀, rfl⟩ := φ.surjective x
  obtain ⟨y₀, rfl⟩ := φ.surjective y
  rw [H.mem_edgeSet, φ.map_adj_iff, ← G.mem_edgeSet, ← Sym2.map_mk,
    (Sym2.map.injective φ.injective).mem_set_image]

private lemma isEulerianGraph_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : IsEulerianGraph G) : IsEulerianGraph H := by
  obtain ⟨u, p, hp_circ, hp_edge, hp_supp⟩ := hG
  refine ⟨φ u, p.map φ.toHom, (Walk.isCircuit_map_iff_of_injective φ.injective).mpr hp_circ, ?_, ?_⟩
  · rw [Walk.edgeSet_map, hp_edge]
    exact (iso_edgeSet_eq_image φ).symm
  · intro w
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [Walk.support_map, List.mem_map]
    exact ⟨v, hp_supp v, rfl⟩

private lemma hasEdgeEulerianCircuit_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : HasEdgeEulerianCircuit G) : HasEdgeEulerianCircuit H := by
  obtain ⟨u, p, hp_circ, hp_edge⟩ := hG
  refine ⟨φ u, p.map φ.toHom, (Walk.isCircuit_map_iff_of_injective φ.injective).mpr hp_circ, ?_⟩
  rw [Walk.edgeSet_map, hp_edge]
  exact (iso_edgeSet_eq_image φ).symm

/-- Graph isomorphisms preserve and reflect `Papers.arxiv_2103_00770.IsEulerianGraph`. -/
theorem iso_isEulerianGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : IsEulerianGraph G ↔ IsEulerianGraph H :=
  ⟨isEulerianGraph_map_iso φ, isEulerianGraph_map_iso φ.symm⟩

/-- Graph isomorphisms preserve and reflect `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit`. -/
theorem iso_hasEdgeEulerianCircuit_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : HasEdgeEulerianCircuit G ↔ HasEdgeEulerianCircuit H :=
  ⟨hasEdgeEulerianCircuit_map_iso φ, hasEdgeEulerianCircuit_map_iso φ.symm⟩

/-- Every cycle graph on `n ≥ 3` vertices is Eulerian. -/
theorem isEulerianGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsEulerianGraph (cycleGraph n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [isEulerianGraph_iff_connected_and_even_degree (by simp)]
  refine ⟨connected_cycleGraph_add_one (n := k + 2), fun v ↦ ?_⟩
  rw [cycleGraph_degree_three_le]
  exact even_two

/-- The edgeless graph `⊥` on any vertex type does not have an edge-Eulerian circuit. -/
theorem not_hasEdgeEulerianCircuit_bot (V : Type*) : ¬ HasEdgeEulerianCircuit (⊥ : SimpleGraph V) :=
  fun ⟨_, _, hc, _⟩ ↦ hc.ne_bot rfl

/-- The edgeless graph `⊥` on any vertex type is not Eulerian. -/
theorem not_isEulerianGraph_bot (V : Type*) : ¬ IsEulerianGraph (⊥ : SimpleGraph V) :=
  fun h ↦ not_hasEdgeEulerianCircuit_bot V h.hasEdgeEulerianCircuit

/-- The 1-vertex edgeless graph is connected and every vertex has even degree (`0`), yet it is
neither edge-Eulerian nor Eulerian because it has no edges. -/
theorem fin_one_connected_even_not_eulerian :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (∀ v : Fin 1, Even ((⊥ : SimpleGraph (Fin 1)).degree v)) ∧
      ¬ HasEdgeEulerianCircuit (⊥ : SimpleGraph (Fin 1)) ∧
      ¬ IsEulerianGraph (⊥ : SimpleGraph (Fin 1)) :=
  ⟨Connected.of_subsingleton, fun v ↦ by simp,
    not_hasEdgeEulerianCircuit_bot (Fin 1), not_isEulerianGraph_bot (Fin 1)⟩

/-- A triangle on `{0, 1, 2}` together with an isolated vertex `3` in `Fin 4` admits an
edge-Eulerian circuit, yet is neither connected nor Eulerian. -/
theorem fin_four_edge_circuit_not_connected :
    HasEdgeEulerianCircuit (SimpleGraph.fromRel fun a b : Fin 4 ↦ a.val < 3 ∧ b.val < 3) ∧
      ¬ (SimpleGraph.fromRel fun a b : Fin 4 ↦ a.val < 3 ∧ b.val < 3).Connected ∧
      ¬ IsEulerianGraph (SimpleGraph.fromRel fun a b : Fin 4 ↦ a.val < 3 ∧ b.val < 3) := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b ↦ a.val < 3 ∧ b.val < 3
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  let p : G.Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have hp_circ : p.IsCircuit := ⟨⟨by simp [p]⟩, nofun⟩
  have hp_edge : p.edgeSet = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    fin_cases x <;> fin_cases y <;> simp [p, G]
  have hnot_conn : ¬ G.Connected := by
    intro hconn
    have hns : G.neighborSet 3 = ∅ := by
      ext x
      fin_cases x <;> simp [G]
    exact not_reachable_of_neighborSet_right_eq_empty (by decide : (0 : Fin 4) ≠ 3) hns (hconn 0 3)
  exact ⟨⟨0, p, hp_circ, hp_edge⟩, hnot_conn, fun heul ↦ hnot_conn heul.connected⟩

end EulerianGraphs

section OddDegreeCount

/-- The number of odd-degree vertices of a simple graph `G`. -/
noncomputable def oddDegreeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {v : V | Odd (G.neighborSet v).ncard}.ncard

/-- Definitional expansion of `Papers.arxiv_2103_00770.oddDegreeCount`. -/
theorem oddDegreeCount_def {V : Type*} (G : SimpleGraph V) :
    oddDegreeCount G = {v : V | Odd (G.neighborSet v).ncard}.ncard :=
  rfl

/-- Finite computable formula for `Papers.arxiv_2103_00770.oddDegreeCount` via
`SimpleGraph.degree`. -/
@[simp]
theorem oddDegreeCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    oddDegreeCount G = (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).card := by
  rw [oddDegreeCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

/-- The edgeless graph `⊥` has zero odd-degree vertices. -/
@[simp]
theorem oddDegreeCount_bot {V : Type*} : oddDegreeCount (⊥ : SimpleGraph V) = 0 := by
  rw [oddDegreeCount_def]
  have hempty : {v : V | Odd ((⊥ : SimpleGraph V).neighborSet v).ncard} = ∅ := by
    ext v
    simp
  rw [hempty, Set.ncard_empty]

/-- In a finite graph, all vertices have even degree if and only if `oddDegreeCount` is `0`. -/
theorem oddDegreeCount_eq_zero_of_even {V : Type*} [Finite V] {G : SimpleGraph V} :
    (∀ v : V, Even (G.neighborSet v).ncard) ↔ oddDegreeCount G = 0 := by
  rw [oddDegreeCount_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp [Nat.not_odd_iff_even]

/-- **Handshaking parity**: every finite simple graph has an even number of odd-degree vertices. -/
theorem even_oddDegreeCount {V : Type*} [Finite V] (G : SimpleGraph V) :
    Even (oddDegreeCount G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [oddDegreeCount_eq_card_filter]
  exact G.even_card_odd_degree_vertices

end OddDegreeCount

section EditOperations

private lemma edgeSet_symmDiff {V : Type*} (G H : SimpleGraph V) :
    (G ∆ H).edgeSet = symmDiff G.edgeSet H.edgeSet := by
  rw [symmDiff_def, symmDiff_def, edgeSet_sup, edgeSet_sdiff, edgeSet_sdiff]

private lemma symmDiff_edge_adj {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (G ∆ SimpleGraph.edge u v).Adj x y ↔ Xor (G.Adj x y) ((SimpleGraph.edge u v).Adj x y) := by
  rw [symmDiff_def, sup_adj, sdiff_adj, sdiff_adj, Xor]

/-- A simple graph `H` is a *`1`-edit graph* of `G` if `H` is obtained from `G` by toggling
(adding or removing) a single edge `{u, v}` with `u ≠ v`. -/
def IsOneEditGraph {V : Type*} (G H : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ H = G ∆ SimpleGraph.edge u v

/-- Definitional expansion of `Papers.arxiv_2103_00770.IsOneEditGraph`. -/
theorem isOneEditGraph_def {V : Type*} (G H : SimpleGraph V) :
    IsOneEditGraph G H = ∃ u v : V, u ≠ v ∧ H = G ∆ SimpleGraph.edge u v :=
  rfl

/-- Logical characterization of `Papers.arxiv_2103_00770.IsOneEditGraph`. -/
@[simp, grind =]
theorem isOneEditGraph_iff {V : Type*} {G H : SimpleGraph V} :
    IsOneEditGraph G H ↔ ∃ u v : V, u ≠ v ∧ H = G ∆ SimpleGraph.edge u v :=
  Iff.rfl

/-- Being a `1`-edit graph is a symmetric relation. -/
theorem IsOneEditGraph.symm {V : Type*} {G H : SimpleGraph V} (h : IsOneEditGraph G H) :
    IsOneEditGraph H G := by
  obtain ⟨u, v, huv, rfl⟩ := h
  exact ⟨u, v, huv, by simp⟩

/-- A `1`-edit graph of `G` is equivalently obtained either by adding one non-edge or by deleting
one existing edge. -/
theorem isOneEditGraph_iff_sup_or_deleteEdges {V : Type*} {G H : SimpleGraph V} :
    IsOneEditGraph G H ↔
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ H = G ⊔ SimpleGraph.edge u v) ∨
        (∃ u v : V, G.Adj u v ∧ H = G.deleteEdges {s(u, v)}) := by
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    by_cases hadj : G.Adj u v
    · refine .inr ⟨u, v, hadj, ?_⟩
      apply edgeSet_injective
      rw [edgeSet_symmDiff, edgeSet_deleteEdges, edgeSet_edge_of_ne huv]
      ext e
      simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨he, hne⟩ | ⟨rfl, hn⟩)
        · exact ⟨he, hne⟩
        · exact (hn hadj).elim
      · rintro ⟨he, hne⟩
        exact .inl ⟨he, hne⟩
    · refine .inl ⟨u, v, huv, hadj, ?_⟩
      apply edgeSet_injective
      rw [edgeSet_symmDiff, edgeSet_sup, edgeSet_edge_of_ne huv]
      ext e
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (⟨he, _⟩ | ⟨rfl, _⟩)
        · exact .inl he
        · exact .inr rfl
      · rintro (he | rfl)
        · exact .inl ⟨he, fun h ↦ hadj (G.mem_edgeSet.mp (h ▸ he))⟩
        · exact .inr ⟨rfl, hadj⟩
  · rintro (⟨u, v, huv, hadj, rfl⟩ | ⟨u, v, hadj, rfl⟩)
    · refine ⟨u, v, huv, edgeSet_injective ?_⟩
      rw [edgeSet_symmDiff, edgeSet_sup, edgeSet_edge_of_ne huv]
      ext e
      simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_singleton_iff]
      constructor
      · rintro (he | rfl)
        · exact .inl ⟨he, fun h ↦ hadj (G.mem_edgeSet.mp (h ▸ he))⟩
        · exact .inr ⟨rfl, hadj⟩
      · rintro (⟨he, _⟩ | ⟨rfl, _⟩)
        · exact .inl he
        · exact .inr rfl
    · refine ⟨u, v, hadj.ne, edgeSet_injective ?_⟩
      rw [edgeSet_symmDiff, edgeSet_deleteEdges, edgeSet_edge_of_ne hadj.ne]
      ext e
      simp only [Set.mem_sdiff, Set.mem_symmDiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨he, hne⟩
        exact .inl ⟨he, hne⟩
      · rintro (⟨he, hne⟩ | ⟨rfl, hn⟩)
        · exact ⟨he, hne⟩
        · exact (hn hadj).elim

/-- Adding a non-edge `{u, v}` (`u ≠ v`) yields a `1`-edit graph. -/
theorem isOneEditGraph_sup_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    IsOneEditGraph G (G ⊔ SimpleGraph.edge u v) :=
  isOneEditGraph_iff_sup_or_deleteEdges.mpr (.inl ⟨u, v, huv, hadj, rfl⟩)

/-- Deleting an existing edge `{u, v}` yields a `1`-edit graph. -/
theorem isOneEditGraph_deleteEdges {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    IsOneEditGraph G (G.deleteEdges {s(u, v)}) :=
  isOneEditGraph_iff_sup_or_deleteEdges.mpr (.inr ⟨u, v, hadj, rfl⟩)

/-- Two graphs differing by one edge edit have symmetric-difference edge set of cardinality `1`. -/
theorem IsOneEditGraph.ncard_symmDiff_edgeSet {V : Type*} {G H : SimpleGraph V}
    (h : IsOneEditGraph G H) : (G ∆ H).edgeSet.ncard = 1 := by
  obtain ⟨u, v, huv, rfl⟩ := h
  rw [symmDiff_symmDiff_cancel_left, edgeSet_edge_of_ne huv, Set.ncard_singleton]

private lemma IsOneEditGraph.finite_symmDiff_edgeSet {V : Type*} {G H : SimpleGraph V}
    (h : IsOneEditGraph G H) : (G ∆ H).edgeSet.Finite := by
  obtain ⟨u, v, huv, rfl⟩ := h
  rw [symmDiff_symmDiff_cancel_left, edgeSet_edge_of_ne huv]
  exact Set.finite_singleton _

/-- Recursively, `H` is a *`k`-edit graph* of `G` if `H = G` when `k = 0`, or `H` is a `1`-edit
graph of some `k'`-edit graph of `G` when `k = k' + 1`. -/
def IsKEditGraph {V : Type*} (G : SimpleGraph V) : ℕ → SimpleGraph V → Prop
  | 0, H => H = G
  | k + 1, H => ∃ G' : SimpleGraph V, IsKEditGraph G k G' ∧ IsOneEditGraph G' H

/-- Base case (`k = 0`) for `Papers.arxiv_2103_00770.IsKEditGraph`. -/
@[simp]
theorem isKEditGraph_zero {V : Type*} (G H : SimpleGraph V) : IsKEditGraph G 0 H ↔ H = G :=
  Iff.rfl

/-- Inductive step (`k + 1`) for `Papers.arxiv_2103_00770.IsKEditGraph`. -/
theorem isKEditGraph_succ {V : Type*} (G H : SimpleGraph V) (k : ℕ) :
    IsKEditGraph G (k + 1) H ↔ ∃ G' : SimpleGraph V, IsKEditGraph G k G' ∧ IsOneEditGraph G' H :=
  Iff.rfl

/-- Any `k`-edit graph `H` of `G` differs from `G` in finitely many edges, and at most `k`
edges. -/
theorem IsKEditGraph.ncard_symmDiff_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {H : SimpleGraph V} (h : IsKEditGraph G k H) :
    (G ∆ H).edgeSet.Finite ∧ (G ∆ H).edgeSet.ncard ≤ k := by
  induction k generalizing H with
  | zero =>
    rw [isKEditGraph_zero] at h
    subst h
    simp
  | succ k ih =>
    obtain ⟨G', hG', h1⟩ := h
    obtain ⟨hfinG', hleG'⟩ := ih hG'
    have hfin1 := h1.finite_symmDiff_edgeSet
    have hncard1 := h1.ncard_symmDiff_edgeSet
    have hsub : (G ∆ H).edgeSet ⊆ (G ∆ G').edgeSet ∪ (G' ∆ H).edgeSet := by
      have heq : G ∆ H = (G ∆ G') ∆ (G' ∆ H) := by simp [symmDiff_assoc]
      rw [heq, edgeSet_symmDiff]
      intro e he
      rcases (Set.mem_symmDiff.mp he) with ⟨h, _⟩ | ⟨h, _⟩
      exacts [.inl h, .inr h]
    refine ⟨(hfinG'.union hfin1).subset hsub, ?_⟩
    calc
      (G ∆ H).edgeSet.ncard ≤ ((G ∆ G').edgeSet ∪ (G' ∆ H).edgeSet).ncard :=
        Set.ncard_le_ncard hsub (hfinG'.union hfin1)
      _ ≤ (G ∆ G').edgeSet.ncard + (G' ∆ H).edgeSet.ncard := Set.ncard_union_le _ _
      _ ≤ k + 1 := by omega

/-- Conversely, if `G ∆ H` has finitely many edges, then `H` is a `(G ∆ H).edgeSet.ncard`-edit
graph of `G`. -/
theorem isKEditGraph_of_ncard_symmDiff {V : Type*} {G H : SimpleGraph V}
    (hfin : (G ∆ H).edgeSet.Finite) : IsKEditGraph G (G ∆ H).edgeSet.ncard H := by
  have haux : ∀ (n : ℕ) (H : SimpleGraph V),
      (G ∆ H).edgeSet.Finite → (G ∆ H).edgeSet.ncard = n → IsKEditGraph G n H := by
    intro n
    induction n with
    | zero =>
      intro H hfinH h0
      rw [Set.ncard_eq_zero hfinH, edgeSet_eq_empty, symmDiff_eq_bot] at h0
      exact isKEditGraph_zero G H |>.mpr h0.symm
    | succ n ih =>
      intro H hfinH hcard
      have hne : (G ∆ H).edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := ((G ∆ H).mem_edgeSet.mp he).ne
      let G' : SimpleGraph V := H ∆ SimpleGraph.edge u v
      have hG'_one : IsOneEditGraph G' H := ⟨u, v, huv, by simp [G']⟩
      have hsymm_eq : (G ∆ G').edgeSet = (G ∆ H).edgeSet \ {s(u, v)} := by
        have h1 : G ∆ G' = (G ∆ H) ∆ SimpleGraph.edge u v := by
          simp [G', symmDiff_assoc]
        rw [h1, edgeSet_symmDiff, edgeSet_edge_of_ne huv]
        ext x
        simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hx, hne⟩ | ⟨rfl, hn⟩)
          · exact ⟨hx, hne⟩
          · exact (hn he).elim
        · rintro ⟨hx, hne⟩
          exact .inl ⟨hx, hne⟩
      have hfinG' : (G ∆ G').edgeSet.Finite := by
        rw [hsymm_eq]
        exact hfinH.sdiff
      have hcardG' : (G ∆ G').edgeSet.ncard = n := by
        rw [hsymm_eq]
        have hadd := Set.ncard_sdiff_singleton_add_one he hfinH
        omega
      exact ⟨G', ih G' hfinG' hcardG', hG'_one⟩
  exact haux (G ∆ H).edgeSet.ncard H hfin rfl

/-- A graph `G` is *Eulerian editable* if some `k`-edit graph of `G` is Eulerian. -/
def IsEulerianEditable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (H : SimpleGraph V), IsKEditGraph G k H ∧ IsEulerianGraph H

/-- The *Eulerian edit number* `eulerianEditNum G` is the minimum number of edge edits needed
to convert `G` into an Eulerian graph (returning `0` if `G` is not Eulerian editable). -/
noncomputable def eulerianEditNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, IsKEditGraph G k H ∧ IsEulerianGraph H}

/-- A graph `G` is *Eulerian extendable* if it can be converted into an Eulerian supergraph by
adding finitely many edges. -/
def IsEulerianExtendable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ (H.edgeSet \ G.edgeSet).Finite ∧ IsEulerianGraph H

/-- The *Eulerian extension number* `eulerianExtNum G` is the minimum number of edge additions
needed to extend `G` into an Eulerian graph. -/
noncomputable def eulerianExtNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V,
    G ≤ H ∧ (H.edgeSet \ G.edgeSet).Finite ∧ (H.edgeSet \ G.edgeSet).ncard = k ∧
      IsEulerianGraph H}

/-- A graph `G` is *Eulerian reducible* if it can be converted into a nonempty-edge Eulerian
subgraph by removing finitely many edges. -/
def IsEulerianReducible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V,
    H ≤ G ∧ H.edgeSet.Nonempty ∧ (G.edgeSet \ H.edgeSet).Finite ∧ IsEulerianGraph H

/-- The *Eulerian reduction number* `eulerianRedNum G` is the minimum number of edge removals
needed to reduce `G` to a nonempty-edge Eulerian subgraph. -/
noncomputable def eulerianRedNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V,
    H ≤ G ∧ H.edgeSet.Nonempty ∧ (G.edgeSet \ H.edgeSet).Finite ∧
      (G.edgeSet \ H.edgeSet).ncard = k ∧ IsEulerianGraph H}

/-- A graph `G` is *edge-Eulerian editable* if some `k`-edit graph of `G` has an edge-Eulerian
circuit. -/
def IsEdgeEulerianEditable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (H : SimpleGraph V), IsKEditGraph G k H ∧ HasEdgeEulerianCircuit H

/-- The *edge-Eulerian edit number* `edgeEulerianEditNum G` is the minimum number of edge edits
needed to convert `G` into a graph with an edge-Eulerian circuit. -/
noncomputable def edgeEulerianEditNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, IsKEditGraph G k H ∧ HasEdgeEulerianCircuit H}

/-- A graph `G` is *edge-Eulerian extendable* if it can be converted into a supergraph with an
edge-Eulerian circuit by adding finitely many edges. -/
def IsEdgeEulerianExtendable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ (H.edgeSet \ G.edgeSet).Finite ∧ HasEdgeEulerianCircuit H

/-- The *edge-Eulerian extension number* `edgeEulerianExtNum G` is the minimum number of edge
additions needed to extend `G` to a graph with an edge-Eulerian circuit. -/
noncomputable def edgeEulerianExtNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V,
    G ≤ H ∧ (H.edgeSet \ G.edgeSet).Finite ∧ (H.edgeSet \ G.edgeSet).ncard = k ∧
      HasEdgeEulerianCircuit H}

/-- A graph `G` is *edge-Eulerian reducible* if it can be converted into a nonempty-edge subgraph
with an edge-Eulerian circuit by removing finitely many edges. -/
def IsEdgeEulerianReducible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V,
    H ≤ G ∧ H.edgeSet.Nonempty ∧ (G.edgeSet \ H.edgeSet).Finite ∧ HasEdgeEulerianCircuit H

/-- The *edge-Eulerian reduction number* `edgeEulerianRedNum G` is the minimum number of edge
removals needed to reduce `G` to a nonempty-edge subgraph with an edge-Eulerian circuit. -/
noncomputable def edgeEulerianRedNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V,
    H ≤ G ∧ H.edgeSet.Nonempty ∧ (G.edgeSet \ H.edgeSet).Finite ∧
      (G.edgeSet \ H.edgeSet).ncard = k ∧ HasEdgeEulerianCircuit H}

/-- Attainment of `Papers.arxiv_2103_00770.eulerianEditNum`: if `G` is Eulerian editable, some
`eulerianEditNum G`-edit graph of `G` is Eulerian. -/
theorem eulerianEditNum_spec {V : Type*} {G : SimpleGraph V} (h : IsEulerianEditable G) :
    ∃ H : SimpleGraph V, IsKEditGraph G (eulerianEditNum G) H ∧ IsEulerianGraph H := by
  obtain ⟨k, H, hk, hH⟩ := h
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ H : SimpleGraph V, IsKEditGraph G k H ∧ IsEulerianGraph H}) ⟨k, H, hk, hH⟩

/-- Minimality of `Papers.arxiv_2103_00770.eulerianEditNum`. -/
theorem eulerianEditNum_le {V : Type*} {G : SimpleGraph V} {k : ℕ} {H : SimpleGraph V}
    (hk : IsKEditGraph G k H) (hH : IsEulerianGraph H) : eulerianEditNum G ≤ k :=
  Nat.sInf_le ⟨H, hk, hH⟩

/-- Attainment of `Papers.arxiv_2103_00770.eulerianExtNum`. -/
theorem eulerianExtNum_spec {V : Type*} {G : SimpleGraph V} (h : IsEulerianExtendable G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ (H.edgeSet \ G.edgeSet).Finite ∧
      (H.edgeSet \ G.edgeSet).ncard = eulerianExtNum G ∧ IsEulerianGraph H := by
  obtain ⟨H, hle, hfin, hH⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧
    (H.edgeSet \ G.edgeSet).Finite ∧ (H.edgeSet \ G.edgeSet).ncard = k ∧ IsEulerianGraph H})
    ⟨(H.edgeSet \ G.edgeSet).ncard, H, hle, hfin, rfl, hH⟩

/-- Minimality of `Papers.arxiv_2103_00770.eulerianExtNum`. -/
theorem eulerianExtNum_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hfin : (H.edgeSet \ G.edgeSet).Finite) (hH : IsEulerianGraph H) :
    eulerianExtNum G ≤ (H.edgeSet \ G.edgeSet).ncard :=
  Nat.sInf_le ⟨H, hle, hfin, rfl, hH⟩

/-- Attainment of `Papers.arxiv_2103_00770.eulerianRedNum`. -/
theorem eulerianRedNum_spec {V : Type*} {G : SimpleGraph V} (h : IsEulerianReducible G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.Nonempty ∧ (G.edgeSet \ H.edgeSet).Finite ∧
      (G.edgeSet \ H.edgeSet).ncard = eulerianRedNum G ∧ IsEulerianGraph H := by
  obtain ⟨H, hle, hne, hfin, hH⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.Nonempty ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard = k ∧ IsEulerianGraph H})
    ⟨(G.edgeSet \ H.edgeSet).ncard, H, hle, hne, hfin, rfl, hH⟩

/-- Minimality of `Papers.arxiv_2103_00770.eulerianRedNum`. -/
theorem eulerianRedNum_le {V : Type*} {G H : SimpleGraph V} (hle : H ≤ G)
    (hne : H.edgeSet.Nonempty) (hfin : (G.edgeSet \ H.edgeSet).Finite) (hH : IsEulerianGraph H) :
    eulerianRedNum G ≤ (G.edgeSet \ H.edgeSet).ncard :=
  Nat.sInf_le ⟨H, hle, hne, hfin, rfl, hH⟩

/-- Attainment of `Papers.arxiv_2103_00770.edgeEulerianEditNum`. -/
theorem edgeEulerianEditNum_spec {V : Type*} {G : SimpleGraph V} (h : IsEdgeEulerianEditable G) :
    ∃ H : SimpleGraph V, IsKEditGraph G (edgeEulerianEditNum G) H ∧ HasEdgeEulerianCircuit H := by
  obtain ⟨k, H, hk, hH⟩ := h
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ H : SimpleGraph V, IsKEditGraph G k H ∧ HasEdgeEulerianCircuit H})
    ⟨k, H, hk, hH⟩

/-- Minimality of `Papers.arxiv_2103_00770.edgeEulerianEditNum`. -/
theorem edgeEulerianEditNum_le {V : Type*} {G : SimpleGraph V} {k : ℕ} {H : SimpleGraph V}
    (hk : IsKEditGraph G k H) (hH : HasEdgeEulerianCircuit H) : edgeEulerianEditNum G ≤ k :=
  Nat.sInf_le ⟨H, hk, hH⟩

/-- Attainment of `Papers.arxiv_2103_00770.edgeEulerianExtNum`. -/
theorem edgeEulerianExtNum_spec {V : Type*} {G : SimpleGraph V} (h : IsEdgeEulerianExtendable G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ (H.edgeSet \ G.edgeSet).Finite ∧
      (H.edgeSet \ G.edgeSet).ncard = edgeEulerianExtNum G ∧ HasEdgeEulerianCircuit H := by
  obtain ⟨H, hle, hfin, hH⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧
    (H.edgeSet \ G.edgeSet).Finite ∧ (H.edgeSet \ G.edgeSet).ncard = k ∧
      HasEdgeEulerianCircuit H}) ⟨(H.edgeSet \ G.edgeSet).ncard, H, hle, hfin, rfl, hH⟩

/-- Minimality of `Papers.arxiv_2103_00770.edgeEulerianExtNum`. -/
theorem edgeEulerianExtNum_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hfin : (H.edgeSet \ G.edgeSet).Finite) (hH : HasEdgeEulerianCircuit H) :
    edgeEulerianExtNum G ≤ (H.edgeSet \ G.edgeSet).ncard :=
  Nat.sInf_le ⟨H, hle, hfin, rfl, hH⟩

/-- Attainment of `Papers.arxiv_2103_00770.edgeEulerianRedNum`. -/
theorem edgeEulerianRedNum_spec {V : Type*} {G : SimpleGraph V} (h : IsEdgeEulerianReducible G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.Nonempty ∧ (G.edgeSet \ H.edgeSet).Finite ∧
      (G.edgeSet \ H.edgeSet).ncard = edgeEulerianRedNum G ∧ HasEdgeEulerianCircuit H := by
  obtain ⟨H, hle, hne, hfin, hH⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.Nonempty ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard = k ∧
      HasEdgeEulerianCircuit H}) ⟨(G.edgeSet \ H.edgeSet).ncard, H, hle, hne, hfin, rfl, hH⟩

/-- Minimality of `Papers.arxiv_2103_00770.edgeEulerianRedNum`. -/
theorem edgeEulerianRedNum_le {V : Type*} {G H : SimpleGraph V} (hle : H ≤ G)
    (hne : H.edgeSet.Nonempty) (hfin : (G.edgeSet \ H.edgeSet).Finite)
    (hH : HasEdgeEulerianCircuit H) :
    edgeEulerianRedNum G ≤ (G.edgeSet \ H.edgeSet).ncard :=
  Nat.sInf_le ⟨H, hle, hne, hfin, rfl, hH⟩

/-- Every Eulerian-editable graph is edge-Eulerian editable. -/
theorem IsEulerianEditable.isEdgeEulerianEditable {V : Type*} {G : SimpleGraph V}
    (h : IsEulerianEditable G) : IsEdgeEulerianEditable G :=
  let ⟨k, H, hk, hH⟩ := h
  ⟨k, H, hk, hH.hasEdgeEulerianCircuit⟩

/-- Every Eulerian-extendable graph is edge-Eulerian extendable. -/
theorem IsEulerianExtendable.isEdgeEulerianExtendable {V : Type*} {G : SimpleGraph V}
    (h : IsEulerianExtendable G) : IsEdgeEulerianExtendable G :=
  let ⟨H, hle, hfin, hH⟩ := h
  ⟨H, hle, hfin, hH.hasEdgeEulerianCircuit⟩

/-- Every Eulerian-reducible graph is edge-Eulerian reducible. -/
theorem IsEulerianReducible.isEdgeEulerianReducible {V : Type*} {G : SimpleGraph V}
    (h : IsEulerianReducible G) : IsEdgeEulerianReducible G :=
  let ⟨H, hle, hne, hfin, hH⟩ := h
  ⟨H, hle, hne, hfin, hH.hasEdgeEulerianCircuit⟩

private lemma sInf_editNum_eq_sInf_symmDiff_aux {V : Type*} [Finite V] (G : SimpleGraph V)
    (P : SimpleGraph V → Prop) (hP : ∃ k H, IsKEditGraph G k H ∧ P H) :
    sInf {k : ℕ | ∃ H : SimpleGraph V, IsKEditGraph G k H ∧ P H} =
      sInf {(G ∆ H).edgeSet.ncard | (H : SimpleGraph V) (_ : P H)} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k₀, H₀, _, hPH₀⟩ := hP
    have hne : {(G ∆ H).edgeSet.ncard | (H : SimpleGraph V) (_ : P H)}.Nonempty :=
      ⟨(G ∆ H₀).edgeSet.ncard, H₀, hPH₀, rfl⟩
    obtain ⟨H, hPH, hcard⟩ := Nat.sInf_mem hne
    rw [← hcard]
    exact Nat.sInf_le ⟨H, isKEditGraph_of_ncard_symmDiff (Set.toFinite _), hPH⟩
  · obtain ⟨k₀, H₀, hk₀, hPH₀⟩ := hP
    obtain ⟨H, hk, hPH⟩ := Nat.sInf_mem
      (s := {k : ℕ | ∃ H : SimpleGraph V, IsKEditGraph G k H ∧ P H}) ⟨k₀, H₀, hk₀, hPH₀⟩
    exact le_trans (Nat.sInf_le ⟨H, hPH, rfl⟩) hk.ncard_symmDiff_le.2

/-- Symmetric-difference characterization of `Papers.arxiv_2103_00770.eulerianEditNum` on finite
vertex types: it equals the minimum of `(G ∆ H).edgeSet.ncard` over all Eulerian graphs `H`. -/
theorem eulerianEditNum_eq_sInf_symmDiff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsEulerianEditable G) :
    eulerianEditNum G =
      sInf {(G ∆ H).edgeSet.ncard | (H : SimpleGraph V) (_ : IsEulerianGraph H)} :=
  sInf_editNum_eq_sInf_symmDiff_aux G IsEulerianGraph hG

/-- Symmetric-difference characterization of `Papers.arxiv_2103_00770.edgeEulerianEditNum` on
finite vertex types. -/
theorem edgeEulerianEditNum_eq_sInf_symmDiff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsEdgeEulerianEditable G) :
    edgeEulerianEditNum G =
      sInf {(G ∆ H).edgeSet.ncard | (H : SimpleGraph V) (_ : HasEdgeEulerianCircuit H)} :=
  sInf_editNum_eq_sInf_symmDiff_aux G HasEdgeEulerianCircuit hG

private lemma cycleGraph_ncard_edgeSet {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (k + 3), (cycleGraph (k + 3)).degree v = 2 :=
    fun _ ↦ cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm (k + 3) 2] at hsum
  have hcard : (cycleGraph (k + 3)).edgeFinset.card = k + 3 := by omega
  rw [← coe_edgeFinset, Set.ncard_coe_finset, hcard]

private lemma exists_eulerian_ncard_edgeSet_eq_card {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) :
    ∃ C : SimpleGraph V, IsEulerianGraph C ∧ C.edgeSet.ncard = Fintype.card V := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let C : SimpleGraph V := (cycleGraph (Fintype.card V)).map e.toEmbedding
  have φ : cycleGraph (Fintype.card V) ≃g C := Iso.map e (cycleGraph (Fintype.card V))
  refine ⟨C, (iso_isEulerianGraph_iff φ).mp (isEulerianGraph_cycleGraph hV), ?_⟩
  rw [← cycleGraph_ncard_edgeSet hV]
  exact (Set.ncard_congr' φ.mapEdgeSet).symm

/-- Every finite simple graph on `n ≥ 3` vertices is Eulerian editable. -/
theorem isEulerianEditable_of_three_le_card {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) : IsEulerianEditable G := by
  obtain ⟨C, hC, _⟩ := exists_eulerian_ncard_edgeSet_eq_card (V := V) hV
  exact ⟨(G ∆ C).edgeSet.ncard, C, isKEditGraph_of_ncard_symmDiff (Set.toFinite _), hC⟩

/-- On a finite vertex type of cardinality `n ≥ 3`, the Eulerian edit number of `G` is at most
`G.edgeSet.ncard + Fintype.card V`. -/
theorem eulerianEditNum_le_ncard_edgeSet_add_card {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    eulerianEditNum G ≤ G.edgeSet.ncard + Fintype.card V := by
  obtain ⟨C, hC, hCcard⟩ := exists_eulerian_ncard_edgeSet_eq_card (V := V) hV
  have hle : eulerianEditNum G ≤ (G ∆ C).edgeSet.ncard :=
    eulerianEditNum_le (isKEditGraph_of_ncard_symmDiff (Set.toFinite _)) hC
  have hsub : (G ∆ C).edgeSet ⊆ G.edgeSet ∪ C.edgeSet := by
    rw [edgeSet_symmDiff]
    intro e he
    rcases Set.mem_symmDiff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    exacts [.inl h, .inr h]
  calc
    eulerianEditNum G ≤ (G ∆ C).edgeSet.ncard := hle
    _ ≤ (G.edgeSet ∪ C.edgeSet).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ G.edgeSet.ncard + C.edgeSet.ncard := Set.ncard_union_le _ _
    _ = G.edgeSet.ncard + Fintype.card V := by rw [hCcard]

/-- A single-edge edit changes the number of odd-degree vertices by at most `2`. -/
theorem oddDegreeCount_le_add_two_of_isOneEditGraph {V : Type*} [Finite V]
    {G H : SimpleGraph V} (h : IsOneEditGraph G H) :
    oddDegreeCount G ≤ oddDegreeCount H + 2 := by
  obtain ⟨u, v, huv, rfl⟩ := h
  let H' := G ∆ SimpleGraph.edge u v
  have hsub : {w : V | Odd (G.neighborSet w).ncard} ⊆
      {w : V | Odd (H'.neighborSet w).ncard} ∪ {u, v} := by
    intro w hw
    by_cases hwuv : w = u ∨ w = v
    · exact .inr (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hwuv)
    · refine .inl ?_
      have hne : H'.neighborSet w = G.neighborSet w := by
        ext x
        simp only [mem_neighborSet, H', symmDiff_edge_adj, edge_adj]
        have hnot : ¬ ((w = u ∧ x = v ∨ w = v ∧ x = u) ∧ w ≠ x) := by tauto
        simp [Xor, hnot]
      simpa [hne] using hw
  calc
    oddDegreeCount G
        ≤ ({w : V | Odd (H'.neighborSet w).ncard} ∪ {u, v}).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ oddDegreeCount H' + ({u, v} : Set V).ncard := Set.ncard_union_le _ _
    _ = oddDegreeCount H' + 2 := by rw [Set.ncard_pair huv]

/-- A `k`-edge edit changes the number of odd-degree vertices by at most `2 * k`. -/
theorem oddDegreeCount_le_add_two_mul_of_isKEditGraph {V : Type*} [Finite V]
    {G H : SimpleGraph V} {k : ℕ} (h : IsKEditGraph G k H) :
    oddDegreeCount G ≤ oddDegreeCount H + 2 * k := by
  induction k generalizing H with
  | zero =>
    rw [isKEditGraph_zero] at h
    subst h
    omega
  | succ k ih =>
    obtain ⟨G', hG', h1⟩ := h
    have h1' := oddDegreeCount_le_add_two_of_isOneEditGraph h1
    have hk' := ih hG'
    omega

private lemma oddDegreeCount_le_two_mul_of_kEdit_circuit {V : Type*} [Finite V]
    {G H : SimpleGraph V} {k : ℕ} (hk : IsKEditGraph G k H) (hH : HasEdgeEulerianCircuit H) :
    oddDegreeCount G ≤ 2 * k := by
  have hH0 : oddDegreeCount H = 0 := oddDegreeCount_eq_zero_of_even.mp hH.even_ncard_neighborSet
  have hle := oddDegreeCount_le_add_two_mul_of_isKEditGraph hk
  omega

/-- Lower bound: the odd-degree vertex count is at most twice `edgeEulerianEditNum`. -/
theorem oddDegreeCount_le_two_mul_edgeEulerianEditNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsEdgeEulerianEditable G) : oddDegreeCount G ≤ 2 * edgeEulerianEditNum G := by
  obtain ⟨H, hk, hH⟩ := edgeEulerianEditNum_spec h
  exact oddDegreeCount_le_two_mul_of_kEdit_circuit hk hH

/-- Lower bound: the odd-degree vertex count is at most twice `eulerianEditNum`. -/
theorem oddDegreeCount_le_two_mul_eulerianEditNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsEulerianEditable G) : oddDegreeCount G ≤ 2 * eulerianEditNum G := by
  obtain ⟨H, hk, hH⟩ := eulerianEditNum_spec h
  exact oddDegreeCount_le_two_mul_of_kEdit_circuit hk hH.hasEdgeEulerianCircuit

private lemma oddDegreeCount_le_two_mul_of_le_circuit {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hle : G ≤ H) (hfin : (H.edgeSet \ G.edgeSet).Finite)
    (hH : HasEdgeEulerianCircuit H) :
    oddDegreeCount G ≤ 2 * (H.edgeSet \ G.edgeSet).ncard := by
  have hsymm : (G ∆ H).edgeSet = H.edgeSet \ G.edgeSet := by
    rw [edgeSet_symmDiff]
    ext e
    simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨he, hn⟩ ↦ (hn (edgeSet_mono hle he)).elim) id, .inr⟩
  have hk : IsKEditGraph G (H.edgeSet \ G.edgeSet).ncard H := by
    rw [← hsymm]
    exact isKEditGraph_of_ncard_symmDiff (hsymm ▸ hfin)
  exact oddDegreeCount_le_two_mul_of_kEdit_circuit hk hH

private lemma oddDegreeCount_le_two_mul_of_ge_circuit {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hle : H ≤ G) (hfin : (G.edgeSet \ H.edgeSet).Finite)
    (hH : HasEdgeEulerianCircuit H) :
    oddDegreeCount G ≤ 2 * (G.edgeSet \ H.edgeSet).ncard := by
  have hsymm : (G ∆ H).edgeSet = G.edgeSet \ H.edgeSet := by
    rw [edgeSet_symmDiff]
    ext e
    simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim id (fun ⟨he, hn⟩ ↦ (hn (edgeSet_mono hle he)).elim), .inl⟩
  have hk : IsKEditGraph G (G.edgeSet \ H.edgeSet).ncard H := by
    rw [← hsymm]
    exact isKEditGraph_of_ncard_symmDiff (hsymm ▸ hfin)
  exact oddDegreeCount_le_two_mul_of_kEdit_circuit hk hH

/-- Lower bound: the odd-degree vertex count is at most twice `edgeEulerianExtNum`. -/
theorem oddDegreeCount_le_two_mul_edgeEulerianExtNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsEdgeEulerianExtendable G) : oddDegreeCount G ≤ 2 * edgeEulerianExtNum G := by
  obtain ⟨H, hle, hfin, hcard, hH⟩ := edgeEulerianExtNum_spec h
  rw [← hcard]
  exact oddDegreeCount_le_two_mul_of_le_circuit hle hfin hH

/-- Lower bound: the odd-degree vertex count is at most twice `eulerianExtNum`. -/
theorem oddDegreeCount_le_two_mul_eulerianExtNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsEulerianExtendable G) : oddDegreeCount G ≤ 2 * eulerianExtNum G := by
  obtain ⟨H, hle, hfin, hcard, hH⟩ := eulerianExtNum_spec h
  rw [← hcard]
  exact oddDegreeCount_le_two_mul_of_le_circuit hle hfin hH.hasEdgeEulerianCircuit

/-- Lower bound: the odd-degree vertex count is at most twice `edgeEulerianRedNum`. -/
theorem oddDegreeCount_le_two_mul_edgeEulerianRedNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsEdgeEulerianReducible G) : oddDegreeCount G ≤ 2 * edgeEulerianRedNum G := by
  obtain ⟨H, hle, _, hfin, hcard, hH⟩ := edgeEulerianRedNum_spec h
  rw [← hcard]
  exact oddDegreeCount_le_two_mul_of_ge_circuit hle hfin hH

/-- Lower bound: the odd-degree vertex count is at most twice `eulerianRedNum`. -/
theorem oddDegreeCount_le_two_mul_eulerianRedNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsEulerianReducible G) : oddDegreeCount G ≤ 2 * eulerianRedNum G := by
  obtain ⟨H, hle, _, hfin, hcard, hH⟩ := eulerianRedNum_spec h
  rw [← hcard]
  exact oddDegreeCount_le_two_mul_of_ge_circuit hle hfin hH.hasEdgeEulerianCircuit

private lemma eq_of_le_of_sdiff_ncard_eq_zero {V : Type*} {A B : SimpleGraph V} (hle : A ≤ B)
    (hfin : (B.edgeSet \ A.edgeSet).Finite) (h0 : (B.edgeSet \ A.edgeSet).ncard = 0) : A = B := by
  rw [Set.ncard_eq_zero hfin, Set.sdiff_eq_empty] at h0
  exact le_antisymm hle (edgeSet_subset_edgeSet.mp h0)

/-- An Eulerian-editable graph has `eulerianEditNum = 0` if and only if it is already Eulerian. -/
theorem eulerianEditNum_eq_zero_iff {V : Type*} {G : SimpleGraph V} (h : IsEulerianEditable G) :
    eulerianEditNum G = 0 ↔ IsEulerianGraph G := by
  refine ⟨fun h0 ↦ ?_, fun hG ↦ Nat.eq_zero_of_le_zero (eulerianEditNum_le (k := 0) rfl hG)⟩
  obtain ⟨H, hk, hH⟩ := eulerianEditNum_spec h
  rw [h0, isKEditGraph_zero] at hk
  exact hk ▸ hH

/-- An Eulerian-extendable graph has `eulerianExtNum = 0` if and only if it is already Eulerian. -/
theorem eulerianExtNum_eq_zero_iff {V : Type*} {G : SimpleGraph V} (h : IsEulerianExtendable G) :
    eulerianExtNum G = 0 ↔ IsEulerianGraph G := by
  refine ⟨fun h0 ↦ ?_, fun hG ↦ Nat.eq_zero_of_le_zero ?_⟩
  · obtain ⟨H, hle, hfin, hcard, hH⟩ := eulerianExtNum_spec h
    rw [eq_of_le_of_sdiff_ncard_eq_zero hle hfin (hcard.trans h0)]
    exact hH
  · have hle := eulerianExtNum_le (le_refl G) (by simp) hG
    simpa using hle

/-- An Eulerian-reducible graph has `eulerianRedNum = 0` if and only if it is already Eulerian. -/
theorem eulerianRedNum_eq_zero_iff {V : Type*} {G : SimpleGraph V} (h : IsEulerianReducible G) :
    eulerianRedNum G = 0 ↔ IsEulerianGraph G := by
  refine ⟨fun h0 ↦ ?_, fun hG ↦ Nat.eq_zero_of_le_zero ?_⟩
  · obtain ⟨H, hle, _, hfin, hcard, hH⟩ := eulerianRedNum_spec h
    rw [← eq_of_le_of_sdiff_ncard_eq_zero hle hfin (hcard.trans h0)]
    exact hH
  · have hle := eulerianRedNum_le (le_refl G) hG.nonempty_edgeSet (by simp) hG
    simpa using hle

/-- An edge-Eulerian-editable graph has `edgeEulerianEditNum = 0` if and only if it already has
an edge-Eulerian circuit. -/
theorem edgeEulerianEditNum_eq_zero_iff {V : Type*} {G : SimpleGraph V}
    (h : IsEdgeEulerianEditable G) :
    edgeEulerianEditNum G = 0 ↔ HasEdgeEulerianCircuit G := by
  refine ⟨fun h0 ↦ ?_, fun hG ↦ Nat.eq_zero_of_le_zero (edgeEulerianEditNum_le (k := 0) rfl hG)⟩
  obtain ⟨H, hk, hH⟩ := edgeEulerianEditNum_spec h
  rw [h0, isKEditGraph_zero] at hk
  exact hk ▸ hH

/-- An edge-Eulerian-extendable graph has `edgeEulerianExtNum = 0` if and only if it already has
an edge-Eulerian circuit. -/
theorem edgeEulerianExtNum_eq_zero_iff {V : Type*} {G : SimpleGraph V}
    (h : IsEdgeEulerianExtendable G) :
    edgeEulerianExtNum G = 0 ↔ HasEdgeEulerianCircuit G := by
  refine ⟨fun h0 ↦ ?_, fun hG ↦ Nat.eq_zero_of_le_zero ?_⟩
  · obtain ⟨H, hle, hfin, hcard, hH⟩ := edgeEulerianExtNum_spec h
    rw [eq_of_le_of_sdiff_ncard_eq_zero hle hfin (hcard.trans h0)]
    exact hH
  · have hle := edgeEulerianExtNum_le (le_refl G) (by simp) hG
    simpa using hle

/-- An edge-Eulerian-reducible graph has `edgeEulerianRedNum = 0` if and only if it already has
an edge-Eulerian circuit. -/
theorem edgeEulerianRedNum_eq_zero_iff {V : Type*} {G : SimpleGraph V}
    (h : IsEdgeEulerianReducible G) :
    edgeEulerianRedNum G = 0 ↔ HasEdgeEulerianCircuit G := by
  refine ⟨fun h0 ↦ ?_, fun hG ↦ Nat.eq_zero_of_le_zero ?_⟩
  · obtain ⟨H, hle, _, hfin, hcard, hH⟩ := edgeEulerianRedNum_spec h
    rw [← eq_of_le_of_sdiff_ncard_eq_zero hle hfin (hcard.trans h0)]
    exact hH
  · have hle := edgeEulerianRedNum_le (le_refl G) hG.nonempty_edgeSet (by simp) hG
    simpa using hle

/-- The edgeless graph `⊥` is not Eulerian reducible. -/
theorem not_isEulerianReducible_bot (V : Type*) : ¬ IsEulerianReducible (⊥ : SimpleGraph V) := by
  rintro ⟨H, hle, hne, _, _⟩
  rw [le_bot_iff.mp hle, edgeSet_bot] at hne
  exact Set.not_nonempty_empty hne

/-- The complete graph on an even number `n ≥ 2` of vertices is not Eulerian extendable. -/
theorem not_isEulerianExtendable_top_of_even_card {V : Type*} [Fintype V]
    (h2 : 2 ≤ Fintype.card V) (hev : Even (Fintype.card V)) :
    ¬ IsEulerianExtendable (⊤ : SimpleGraph V) := by
  classical
  rintro ⟨H, hle, _, hH⟩
  obtain rfl : H = ⊤ := top_le_iff.mp hle
  have hdeg := (isEulerianGraph_iff_connected_and_even_degree h2).mp hH |>.2
  have hv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hv
  have hv_even := hdeg v
  rw [complete_graph_degree] at hv_even
  obtain ⟨k, hk⟩ := hev
  obtain ⟨m, hm⟩ := hv_even
  omega

end EditOperations

section RandomGraphEvents

/-- The event that a graph on `V` is connected. -/
def connectedEvent (V : Type*) : Set (SimpleGraph V) :=
  {H : SimpleGraph V | H.Connected}

/-- Membership characterization for `Papers.arxiv_2103_00770.connectedEvent`. -/
@[simp, grind =]
theorem mem_connectedEvent_iff {V : Type*} {H : SimpleGraph V} :
    H ∈ connectedEvent V ↔ H.Connected :=
  Iff.rfl

/-- The event that the odd-degree vertex count of `H` lies within `|V|^(1/2 + ε)` of `|V| / 2`. -/
def oddDegreeEvent (V : Type*) [Fintype V] (ε : ℝ) : Set (SimpleGraph V) :=
  {H | (Fintype.card V : ℝ) / 2 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤
      (oddDegreeCount H : ℝ) ∧
    (oddDegreeCount H : ℝ) ≤
      (Fintype.card V : ℝ) / 2 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + ε)}

/-- Membership characterization for `Papers.arxiv_2103_00770.oddDegreeEvent`. -/
@[simp, grind =]
theorem mem_oddDegreeEvent_iff {V : Type*} [Fintype V] {ε : ℝ} {H : SimpleGraph V} :
    H ∈ oddDegreeEvent V ε ↔
      (Fintype.card V : ℝ) / 2 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤
          (oddDegreeCount H : ℝ) ∧
        (oddDegreeCount H : ℝ) ≤
          (Fintype.card V : ℝ) / 2 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  Iff.rfl

/-- The event that every pair of distinct vertices has at least one common neighbor. -/
def commonNeighborEvent (V : Type*) : Set (SimpleGraph V) :=
  {H | ∀ ⦃u v : V⦄, u ≠ v → ∃ z : V, H.Adj u z ∧ H.Adj v z}

/-- Membership characterization for `Papers.arxiv_2103_00770.commonNeighborEvent`. -/
@[simp, grind =]
theorem mem_commonNeighborEvent_iff {V : Type*} {H : SimpleGraph V} :
    H ∈ commonNeighborEvent V ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ z : V, H.Adj u z ∧ H.Adj v z :=
  Iff.rfl

/-- The event that every pair of distinct vertices has at least two common neighbors. -/
def twoCommonNeighborsEvent (V : Type*) : Set (SimpleGraph V) :=
  {H | ∀ ⦃u v : V⦄, u ≠ v → 2 ≤ {z : V | H.Adj u z ∧ H.Adj v z}.ncard}

/-- Membership characterization for `Papers.arxiv_2103_00770.twoCommonNeighborsEvent`. -/
@[simp, grind =]
theorem mem_twoCommonNeighborsEvent_iff {V : Type*} {H : SimpleGraph V} :
    H ∈ twoCommonNeighborsEvent V ↔
      ∀ ⦃u v : V⦄, u ≠ v → 2 ≤ {z : V | H.Adj u z ∧ H.Adj v z}.ncard :=
  Iff.rfl

/-- Having at least two common neighbors for every distinct pair implies having at least one. -/
theorem twoCommonNeighborsEvent_subset_commonNeighborEvent (V : Type*) :
    twoCommonNeighborsEvent V ⊆ commonNeighborEvent V := by
  intro H hH u v huv
  have h2 : 0 < {z : V | H.Adj u z ∧ H.Adj v z}.ncard :=
    Nat.lt_of_lt_of_le (by decide) (hH huv)
  exact Set.nonempty_of_ncard_ne_zero h2.ne'

/-- On a nontrivial vertex type, having a common neighbor for every distinct pair implies
connectedness. -/
theorem commonNeighborEvent_subset_connectedEvent (V : Type*) [Nontrivial V] :
    commonNeighborEvent V ⊆ connectedEvent V := by
  intro H hH
  refine { preconnected := fun u v ↦ ?_, nonempty := inferInstance }
  by_cases huv : u = v
  · exact huv ▸ .rfl
  · obtain ⟨z, huz, hvz⟩ := hH huv
    exact huz.reachable.trans hvz.symm.reachable

/-- The event that the clique number of `H` is at most `2 * √|V| * log |V|`. -/
def cliqueBoundEvent (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {H | (H.cliqueNum : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)}

/-- Membership characterization for `Papers.arxiv_2103_00770.cliqueBoundEvent`. -/
@[simp, grind =]
theorem mem_cliqueBoundEvent_iff {V : Type*} [Fintype V] {H : SimpleGraph V} :
    H ∈ cliqueBoundEvent V ↔
      (H.cliqueNum : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) :=
  Iff.rfl

/-- The event that `H` is Eulerian editable and its Eulerian edit number lies within
`|V|^(1/2 + η)` of `|V| / 4`. -/
def eulerianEditOnlyEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  {H | IsEulerianEditable H ∧
    (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
      (eulerianEditNum H : ℝ) ∧
    (eulerianEditNum H : ℝ) ≤
      (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η)}

/-- Membership characterization for `Papers.arxiv_2103_00770.eulerianEditOnlyEvent`. -/
@[simp, grind =]
theorem mem_eulerianEditOnlyEvent_iff {V : Type*} [Fintype V] {η : ℝ} {H : SimpleGraph V} :
    H ∈ eulerianEditOnlyEvent V η ↔
      IsEulerianEditable H ∧
        (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
          (eulerianEditNum H : ℝ) ∧
        (eulerianEditNum H : ℝ) ≤
          (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) :=
  Iff.rfl

/-- The event that `H` is Eulerian extendable and its Eulerian extension number lies within
`|V|^(1/2 + η)` of `|V| / 4`. -/
def eulerianExtEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  {H | IsEulerianExtendable H ∧
    (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
      (eulerianExtNum H : ℝ) ∧
    (eulerianExtNum H : ℝ) ≤
      (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η)}

/-- Membership characterization for `Papers.arxiv_2103_00770.eulerianExtEvent`. -/
@[simp, grind =]
theorem mem_eulerianExtEvent_iff {V : Type*} [Fintype V] {η : ℝ} {H : SimpleGraph V} :
    H ∈ eulerianExtEvent V η ↔
      IsEulerianExtendable H ∧
        (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
          (eulerianExtNum H : ℝ) ∧
        (eulerianExtNum H : ℝ) ≤
          (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) :=
  Iff.rfl

/-- The event that `H` is Eulerian reducible and its Eulerian reduction number lies within
`|V|^(1/2 + η)` of `|V| / 4`. -/
def eulerianRedEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  {H | IsEulerianReducible H ∧
    (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
      (eulerianRedNum H : ℝ) ∧
    (eulerianRedNum H : ℝ) ≤
      (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η)}

/-- Membership characterization for `Papers.arxiv_2103_00770.eulerianRedEvent`. -/
@[simp, grind =]
theorem mem_eulerianRedEvent_iff {V : Type*} [Fintype V] {η : ℝ} {H : SimpleGraph V} :
    H ∈ eulerianRedEvent V η ↔
      IsEulerianReducible H ∧
        (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
          (eulerianRedNum H : ℝ) ∧
        (eulerianRedNum H : ℝ) ≤
          (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) :=
  Iff.rfl

/-- The joint event that `H` satisfies the Eulerian edit, extension, and reduction bounds. -/
def eulerianEditEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  eulerianEditOnlyEvent V η ∩ eulerianExtEvent V η ∩ eulerianRedEvent V η

/-- Membership characterization for `Papers.arxiv_2103_00770.eulerianEditEvent`. -/
@[simp, grind =]
theorem mem_eulerianEditEvent_iff {V : Type*} [Fintype V] {η : ℝ} {H : SimpleGraph V} :
    H ∈ eulerianEditEvent V η ↔
      H ∈ eulerianEditOnlyEvent V η ∧ H ∈ eulerianExtEvent V η ∧ H ∈ eulerianRedEvent V η :=
  and_assoc

/-- The event that `H` is edge-Eulerian editable and its edge-Eulerian edit number lies within
`|V|^(1/2 + η)` of `|V| / 4`. -/
def edgeEulerianEditOnlyEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  {H | IsEdgeEulerianEditable H ∧
    (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
      (edgeEulerianEditNum H : ℝ) ∧
    (edgeEulerianEditNum H : ℝ) ≤
      (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η)}

/-- Membership characterization for `Papers.arxiv_2103_00770.edgeEulerianEditOnlyEvent`. -/
@[simp, grind =]
theorem mem_edgeEulerianEditOnlyEvent_iff {V : Type*} [Fintype V] {η : ℝ}
    {H : SimpleGraph V} :
    H ∈ edgeEulerianEditOnlyEvent V η ↔
      IsEdgeEulerianEditable H ∧
        (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
          (edgeEulerianEditNum H : ℝ) ∧
        (edgeEulerianEditNum H : ℝ) ≤
          (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) :=
  Iff.rfl

/-- The event that `H` is edge-Eulerian extendable and its edge-Eulerian extension number lies
within `|V|^(1/2 + η)` of `|V| / 4`. -/
def edgeEulerianExtEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  {H | IsEdgeEulerianExtendable H ∧
    (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
      (edgeEulerianExtNum H : ℝ) ∧
    (edgeEulerianExtNum H : ℝ) ≤
      (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η)}

/-- Membership characterization for `Papers.arxiv_2103_00770.edgeEulerianExtEvent`. -/
@[simp, grind =]
theorem mem_edgeEulerianExtEvent_iff {V : Type*} [Fintype V] {η : ℝ} {H : SimpleGraph V} :
    H ∈ edgeEulerianExtEvent V η ↔
      IsEdgeEulerianExtendable H ∧
        (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
          (edgeEulerianExtNum H : ℝ) ∧
        (edgeEulerianExtNum H : ℝ) ≤
          (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) :=
  Iff.rfl

/-- The event that `H` is edge-Eulerian reducible and its edge-Eulerian reduction number lies
within `|V|^(1/2 + η)` of `|V| / 4`. -/
def edgeEulerianRedEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  {H | IsEdgeEulerianReducible H ∧
    (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
      (edgeEulerianRedNum H : ℝ) ∧
    (edgeEulerianRedNum H : ℝ) ≤
      (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η)}

/-- Membership characterization for `Papers.arxiv_2103_00770.edgeEulerianRedEvent`. -/
@[simp, grind =]
theorem mem_edgeEulerianRedEvent_iff {V : Type*} [Fintype V] {η : ℝ} {H : SimpleGraph V} :
    H ∈ edgeEulerianRedEvent V η ↔
      IsEdgeEulerianReducible H ∧
        (Fintype.card V : ℝ) / 4 - (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
          (edgeEulerianRedNum H : ℝ) ∧
        (edgeEulerianRedNum H : ℝ) ≤
          (Fintype.card V : ℝ) / 4 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + η) :=
  Iff.rfl

/-- The joint event that `H` satisfies the edge-Eulerian edit, extension, and reduction
bounds. -/
def edgeEulerianEditEvent (V : Type*) [Fintype V] (η : ℝ) : Set (SimpleGraph V) :=
  edgeEulerianEditOnlyEvent V η ∩ edgeEulerianExtEvent V η ∩ edgeEulerianRedEvent V η

/-- Membership characterization for `Papers.arxiv_2103_00770.edgeEulerianEditEvent`. -/
@[simp, grind =]
theorem mem_edgeEulerianEditEvent_iff {V : Type*} [Fintype V] {η : ℝ} {H : SimpleGraph V} :
    H ∈ edgeEulerianEditEvent V η ↔
      H ∈ edgeEulerianEditOnlyEvent V η ∧
        H ∈ edgeEulerianExtEvent V η ∧ H ∈ edgeEulerianRedEvent V η :=
  and_assoc

end RandomGraphEvents

end Papers.arxiv_2103_00770

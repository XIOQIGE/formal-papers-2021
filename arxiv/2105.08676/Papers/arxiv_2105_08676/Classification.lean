module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Duffy, Todd Mullen, "An
   Analogue of Quasi-Transitivity for Edge-Coloured Graphs", arXiv:2105.08676,
   https://arxiv.org/abs/2105.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2105_08676.EdgePartition

/-!
# Classification of Properly and Uniquely Quasi-Transitively 2-Edge-Colourable Graphs

This module formalizes under standard Lean axioms Section 2 Part B (lines 435–845) of
Christopher Duffy and Todd Mullen, *An Analogue of Quasi-Transitivity for Edge-Coloured Graphs*
(`arXiv:2105.08676v1`): proper connected modules and containment of `S_e` in induced subgraphs,
strict vertex-set distinction for distinct equivalence classes, full classifications of properly
and uniquely quasi-transitively `2`-edge-colourable connected graphs, non-existence of a
forbidden-subgraph characterization, an infinite family of uniquely quasi-transitively
`2`-edge-colourable graphs, trivial colourability of each class subgraph `G[S_e]`, shortest-path
containment in a single equivalence class, and uniqueness of the class possessing an exclusive
vertex.

## Main declarations

- `IsProperConnectedModule`, `inducedEdges`, `minClosedEdges_subset_inducedEdges`
- `closedNhdEdgeSubgraph`, `avoidNhdGraph`, `edgeVertices_minClosedEdges_ne_of_ne`,
  `ssubset_edgeVertices_of_two_classes`
- `isProperlyQTColorable_iff_exists_isProperConnectedModule`,
  `exists_connected_isProperlyQTColorable_embedding`,
  `not_exists_forbiddenSubgraph_characterization`,
  `not_exists_forbiddenInducedSubgraph_characterization`,
  `exists_counterexample_literal_cor_noColouring`,
  `not_isProperlyQTColorable_iff`,
  `isUniquelyQTColorable_iff_existsUnique_isProperConnectedModule`
- `uniqueQTPathTriangle`, `isUniquelyQTColorable_uniqueQTPathTriangle`,
  `existsUnique_isProperConnectedModule_uniqueQTPathTriangle`
- `not_isProperlyQTColorable_edgeSubgraph_minClosedEdges`,
  `minClosedEdges_eq_of_mem_edges_of_length_eq_dist`, `classVertices`, `HasExclusiveVertex`,
  `subsingleton_hasExclusiveVertex_of_connected`

## Source correspondence

Corresponds to `QT2EC_Publication_ArXiV_May_18,_2021.tex`:
- Section 2, lines 437–464 (Lemma 2.10): `IsProperConnectedModule`, `inducedEdges`,
  `minClosedEdges_subset_inducedEdges_of_isModule`, `minClosedEdges_subset_inducedEdges`.
- Section 2, lines 468–642 (Lemma 2.11, Corollary 2.12, Figures 3 and 4):
  `closedNhdEdgeSubgraph`, `avoidNhdGraph`, `edgeVertices_minClosedEdges_ne_of_ne`,
  `ssubset_edgeVertices_of_two_classes`.
- Section 2, lines 646–705 (Theorem 2.13, Corollary 2.14):
  `isProperlyQTColorable_iff_exists_isProperConnectedModule`,
  `isProperlyQTColorable_iff_exists_connected_module_ncard`,
  `exists_connected_isProperlyQTColorable_embedding`,
  `exists_fin_connected_isProperlyQTColorable_embedding`,
  `not_exists_forbiddenSubgraph_characterization`,
  `not_exists_forbiddenInducedSubgraph_characterization`.
- Section 2, lines 718–783 (Corollary 2.15, Theorem 2.16):
  `exists_counterexample_literal_cor_noColouring`,
  `not_isProperlyQTColorable_iff`,
  `isUniquelyQTColorable_iff_existsUnique_isProperConnectedModule`,
  `isUniquelyQTColorable_iff_existsUnique_connected_module_ncard`.
- Section 2, lines 785–797 (infinite uniquely QT-colourable family): `uniqueQTPathTriangle`,
  `connected_uniqueQTPathTriangle`, `isUniquelyQTColorable_uniqueQTPathTriangle`,
  `existsUnique_isProperConnectedModule_uniqueQTPathTriangle`,
  `unique_properConnectedModule_uniqueQTPathTriangle_eq`.
- Section 2, lines 799–844 (Theorems 2.17, 2.18, Corollary 2.19):
  `not_isProperlyQTColorable_edgeSubgraph_minClosedEdges`,
  `minClosedEdges_eq_of_mem_edges_of_length_eq_dist`, `classVertices`, `HasExclusiveVertex`,
  `subsingleton_hasExclusiveVertex_of_connected`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted connectedness hypothesis in Corollary 2.15
(`QT2EC_Publication_ArXiV_May_18,_2021.tex`, lines 718–720), witnessed on `K₂ ⊔ K₁` by
`exists_counterexample_literal_cor_noColouring` and resolved by `not_isProperlyQTColorable_iff`.
-/

public section

namespace Papers.arxiv_2105_08676

/-! ### 1. Proper Connected Modules and Containment of `S_e` (`lem:ECHF1F2`) -/

section ProperConnectedModules

variable {V : Type*}

/-- A vertex subset `S : Set V` determines a *proper connected module* of `G` when `S ≠ Set.univ`,
`G.induce S` is connected, `S` has at least two vertices (`S.Nontrivial`), and `G.IsModule S`. -/
@[expose] def IsProperConnectedModule (G : SimpleGraph V) (S : Set V) : Prop :=
  S ≠ Set.univ ∧ (G.induce S).Connected ∧ S.Nontrivial ∧ G.IsModule S
/-- Definitional unfolding of `IsProperConnectedModule`. -/
lemma isProperConnectedModule_def (G : SimpleGraph V) (S : Set V) :
    IsProperConnectedModule G S =
      (S ≠ Set.univ ∧ (G.induce S).Connected ∧ S.Nontrivial ∧ G.IsModule S) := rfl
/-- Logical characterization of `IsProperConnectedModule`. -/
@[grind =] theorem isProperConnectedModule_iff {G : SimpleGraph V} {S : Set V} :
    IsProperConnectedModule G S ↔
      S ≠ Set.univ ∧ (G.induce S).Connected ∧ S.Nontrivial ∧ G.IsModule S := .rfl

namespace IsProperConnectedModule
/-- A proper connected module `S` is a proper subset of `Set.univ`. -/
theorem ne_univ {G : SimpleGraph V} {S : Set V} (h : IsProperConnectedModule G S) :
    S ≠ Set.univ := h.1
/-- The induced subgraph `G.induce S` on a proper connected module `S` is connected. -/
theorem connected {G : SimpleGraph V} {S : Set V} (h : IsProperConnectedModule G S) :
    (G.induce S).Connected := h.2.1
/-- A proper connected module `S` contains at least two distinct vertices. -/
theorem nontrivial {G : SimpleGraph V} {S : Set V} (h : IsProperConnectedModule G S) :
    S.Nontrivial := h.2.2.1
/-- A proper connected module `S` satisfies `G.IsModule S`. -/
theorem isModule {G : SimpleGraph V} {S : Set V} (h : IsProperConnectedModule G S) :
    G.IsModule S := h.2.2.2
/-- Every proper connected module `S` is nonempty. -/
theorem nonempty {G : SimpleGraph V} {S : Set V} (h : IsProperConnectedModule G S) :
    S.Nonempty := h.nontrivial.nonempty
end IsProperConnectedModule

/-- Finite-graph cardinality characterization of `IsProperConnectedModule`, matching the paper's
condition `2 ≤ |V(H)| ≤ n - 1` on finite vertex types. -/
theorem isProperConnectedModule_iff_finite_ncard [Finite V] {G : SimpleGraph V} {S : Set V} :
    IsProperConnectedModule G S ↔
      (G.induce S).Connected ∧ 2 ≤ S.ncard ∧ S.ncard ≤ Nat.card V - 1 ∧ G.IsModule S := by
  have hSfin : S.Finite := S.toFinite
  have hUfin : (Set.univ : Set V).Finite := Set.finite_univ
  have hcardU : (Set.univ : Set V).ncard = Nat.card V := Set.ncard_univ V
  have hnt_iff : S.Nontrivial ↔ 2 ≤ S.ncard := by
    refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ (Set.ncard_pair hab).symm.trans_le
      (Set.ncard_le_ncard (Set.pair_subset ha hb) hSfin), fun h2 ↦ ?_⟩
    by_contra hsub; rw [Set.not_nontrivial_iff] at hsub
    rcases hsub.eq_empty_or_singleton with rfl | ⟨a, rfl⟩ <;> simp at h2
  constructor
  · rintro ⟨hne, hconn, hnt, hmod⟩
    have hlt : S.ncard < Nat.card V := by
      rw [← hcardU]
      exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne (Set.subset_univ S) hne) hUfin
    exact ⟨hconn, hnt_iff.mp hnt, by omega, hmod⟩
  · rintro ⟨hconn, h2, hle, hmod⟩
    have hlt : S.ncard < (Set.univ : Set V).ncard := by rw [hcardU]; omega
    exact ⟨fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt, hconn, hnt_iff.mpr h2, hmod⟩

/-- `Fintype` variant of `isProperConnectedModule_iff_finite_ncard`. -/
theorem isProperConnectedModule_iff_ncard_fintype [Fintype V] {G : SimpleGraph V} {S : Set V} :
    IsProperConnectedModule G S ↔
      (G.induce S).Connected ∧ 2 ≤ S.ncard ∧ S.ncard ≤ Fintype.card V - 1 ∧ G.IsModule S := by
  rw [isProperConnectedModule_iff_finite_ncard, Nat.card_eq_fintype_card]

/-- The set `E(G[S])` of edges of `G` with both endpoints in `S : Set V`. -/
@[expose] def inducedEdges (G : SimpleGraph V) (S : Set V) : Set G.edgeSet :=
  {d : G.edgeSet | ∀ v ∈ (d : Sym2 V), v ∈ S}
/-- Definitional unfolding of `inducedEdges`. -/
lemma inducedEdges_def (G : SimpleGraph V) (S : Set V) :
    inducedEdges G S = {d : G.edgeSet | ∀ v ∈ (d : Sym2 V), v ∈ S} := rfl
/-- Membership characterization for `inducedEdges G S`. -/
@[simp, grind =] theorem mem_inducedEdges_iff {G : SimpleGraph V} {S : Set V} {d : G.edgeSet} :
    d ∈ inducedEdges G S ↔ ∀ v ∈ (d : Sym2 V), v ∈ S := .rfl
/-- Membership characterization of `⟨s(u, v), huv⟩` in `inducedEdges G S`. -/
theorem mem_inducedEdges_mk_iff {G : SimpleGraph V} {S : Set V} {u v : V}
    (huv : G.Adj u v) : ⟨s(u, v), huv⟩ ∈ inducedEdges G S ↔ u ∈ S ∧ v ∈ S := by
  simp [Sym2.mem_iff]

/-- Every endpoint of an edge in `inducedEdges G S` belongs to `S`. -/
theorem edgeVertices_inducedEdges_subset (G : SimpleGraph V) (S : Set V) :
    edgeVertices G (inducedEdges G S) ⊆ S := fun _ ⟨_, hd, hv⟩ ↦ hd _ hv

/-- When `G.induce S` is connected and `S` is nontrivial, `inducedEdges G S` is nonempty. -/
theorem inducedEdges_nonempty_of_connected {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (hnt : S.Nontrivial) : (inducedEdges G S).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ w _ hadj _ =>
    have hadjG : G.Adj x w.1 := hadj
    exact ⟨⟨s(x, w.1), hadjG⟩, (mem_inducedEdges_mk_iff (G := G) hadjG).mpr ⟨hx, w.2⟩⟩

/-- Every connected subgraph `(G.induce S).Connected` on a nontrivial vertex set `S` has
`edgeVertices G (inducedEdges G S) = S`. -/
theorem edgeVertices_inducedEdges_eq {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (hnt : S.Nontrivial) :
    edgeVertices G (inducedEdges G S) = S := by
  refine Set.Subset.antisymm (edgeVertices_inducedEdges_subset G S) fun v hv ↦ ?_
  have _ : Nontrivial S := hnt.coe_sort
  obtain ⟨w, hw⟩ := exists_ne (⟨v, hv⟩ : S)
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ z _ hadj _ =>
    have hadjG : G.Adj v z.1 := hadj
    exact mem_edgeVertices_left ((mem_inducedEdges_mk_iff (G := G) hadjG).mpr ⟨hv, z.2⟩)

/-- For a connected induced subgraph `G.induce S`, `(G.induce S).edgeSet.Nonempty` is
equivalent to `S.Nontrivial`. -/
theorem edgeSet_induce_nonempty_iff_nontrivial {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) : (G.induce S).edgeSet.Nonempty ↔ S.Nontrivial := by
  constructor
  · rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b => exact ⟨a.1, a.2, b.1, b.2, he.ne⟩
  · intro hnt; obtain ⟨e, hmem⟩ := inducedEdges_nonempty_of_connected hconn hnt
    rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := hz
    have hmem' := (mem_inducedEdges_mk_iff (G := G) hab).mp hmem
    exact ⟨s(⟨a, hmem'.1⟩, ⟨b, hmem'.2⟩), hab⟩

/-- If a connected graph `G` has a nonempty proper subset `S ≠ Set.univ`, then some edge of `G`
crosses between `S` and `Sᶜ`. -/
theorem exists_adj_mem_not_mem_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {S : Set V} (hne : S.Nonempty) (huniv : S ≠ Set.univ) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  obtain ⟨a, ha⟩ := hne
  have hex : ∃ b : V, b ∉ S := by
    by_contra h; push Not at h; exact huniv (Set.eq_univ_of_forall h)
  obtain ⟨b, hb⟩ := hex; obtain ⟨p⟩ := hG a b
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy _ ih => by_cases hy : y ∈ S <;> [exact ih hy hb; exact ⟨x, ha, y, hy, hxy⟩]

/-- In a connected graph `G`, if `S` is nonempty and `S ≠ Set.univ`, then `inducedEdges G S` is a
proper subset of `G.edgeSet`. -/
theorem inducedEdges_ne_univ_of_connected {G : SimpleGraph V} (hG : G.Connected) {S : Set V}
    (hne : S.Nonempty) (huniv : S ≠ Set.univ) : inducedEdges G S ≠ Set.univ := by
  obtain ⟨u, _, v, hv, huv⟩ := exists_adj_mem_not_mem_of_connected hG hne huniv
  intro heq
  have hmem : (⟨s(u, v), huv⟩ : G.edgeSet) ∈ inducedEdges G S := heq ▸ Set.mem_univ _
  exact hv ((mem_inducedEdges_mk_iff huv).mp hmem).2

/-- If `S` is a module of `G` and `e` has both endpoints in `S`, then `minClosedEdges G e` is
contained in `inducedEdges G S`. -/
theorem minClosedEdges_subset_inducedEdges_of_isModule {G : SimpleGraph V} {S : Set V}
    (hmod : G.IsModule S) {e : G.edgeSet} (he : e ∈ inducedEdges G S) :
    minClosedEdges G e ⊆ inducedEdges G S := by
  refine minClosedEdges_subset ⟨he, fun d hd s hs hp3 ↦ ?_⟩
  obtain ⟨x, y, z, _, hnadj, hxy, hyz, rfl, rfl⟩ := hp3
  have hy : y ∈ S := ((mem_inducedEdges_mk_iff hyz).mp hs).1
  have hz : z ∈ S := ((mem_inducedEdges_mk_iff hyz).mp hs).2
  have hx : x ∉ S := fun hxS ↦ hd ((mem_inducedEdges_mk_iff hxy).mpr ⟨hxS, hy⟩)
  exact hnadj ((hmod.adj_iff hx hy hz).mp hxy)

/-- If `S` is a proper connected module of `G`, then for every edge `e` with endpoints in `S`,
`minClosedEdges G e` is contained in `inducedEdges G S`. -/
theorem minClosedEdges_subset_inducedEdges {G : SimpleGraph V} {S : Set V}
    (hS : IsProperConnectedModule G S) {e : G.edgeSet} (he : e ∈ inducedEdges G S) :
    minClosedEdges G e ⊆ inducedEdges G S :=
  minClosedEdges_subset_inducedEdges_of_isModule hS.isModule he

/-- Finite-graph cardinality version of `minClosedEdges_subset_inducedEdges` for connected
proper nontrivial modules. -/
theorem minClosedEdges_subset_inducedEdges_ncard [Finite V] {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (h2 : 2 ≤ S.ncard) (hn : S.ncard ≤ Nat.card V - 1)
    (hmod : G.IsModule S) {e : G.edgeSet} (he : e ∈ inducedEdges G S) :
    minClosedEdges G e ⊆ inducedEdges G S :=
  minClosedEdges_subset_inducedEdges
    (isProperConnectedModule_iff_finite_ncard.mpr ⟨hconn, h2, hn, hmod⟩) he

end ProperConnectedModules

/-! ### 2. Closed Neighbourhoods, Component Decomposition, and Vertex Sets (`lem:noteveryec`,
`cor:subset`) -/

section DistinctClassVertexSets

variable {V : Type*}

/-- Closed neighbourhood `N_{G[S_e]}[u]` of `u` inside the edge subgraph `G[S_e]` (equal to
`∅` when `u ∉ V(S_e)`). -/
@[expose] def closedNhdEdgeSubgraph (G : SimpleGraph V) (e : G.edgeSet) (u : V) : Set V :=
  {w : V | (w = u ∧ u ∈ edgeVertices G (minClosedEdges G e)) ∨
    ∃ h : G.Adj u w, ⟨s(u, w), h⟩ ∈ minClosedEdges G e}
/-- Definitional unfolding of `closedNhdEdgeSubgraph`. -/
lemma closedNhdEdgeSubgraph_def (G : SimpleGraph V) (e : G.edgeSet) (u : V) :
    closedNhdEdgeSubgraph G e u =
      {w : V | (w = u ∧ u ∈ edgeVertices G (minClosedEdges G e)) ∨
        ∃ h : G.Adj u w, ⟨s(u, w), h⟩ ∈ minClosedEdges G e} := rfl
/-- Membership characterization for `closedNhdEdgeSubgraph`. -/
@[simp, grind =] theorem mem_closedNhdEdgeSubgraph_iff {G : SimpleGraph V} {e : G.edgeSet}
    {u w : V} :
    w ∈ closedNhdEdgeSubgraph G e u ↔
      (w = u ∧ u ∈ edgeVertices G (minClosedEdges G e)) ∨
        ∃ h : G.Adj u w, ⟨s(u, w), h⟩ ∈ minClosedEdges G e := .rfl

/-- Every vertex in `closedNhdEdgeSubgraph G e u` belongs to `edgeVertices G (minClosedEdges G e)`.
-/
theorem closedNhdEdgeSubgraph_subset_edgeVertices (G : SimpleGraph V) (e : G.edgeSet) (u : V) :
    closedNhdEdgeSubgraph G e u ⊆ edgeVertices G (minClosedEdges G e) := by
  rintro w (⟨rfl, hu⟩ | ⟨_, hmem⟩) <;> [exact hu; exact mem_edgeVertices_right hmem]

/-- When `u ∈ V(S_e)`, `u ∈ closedNhdEdgeSubgraph G e u`. -/
theorem self_mem_closedNhdEdgeSubgraph {G : SimpleGraph V} {e : G.edgeSet} {u : V}
    (hu : u ∈ edgeVertices G (minClosedEdges G e)) : u ∈ closedNhdEdgeSubgraph G e u :=
  Or.inl ⟨rfl, hu⟩

/-- The graph `G[S_e] - N_{G[S_e]}[u]` on `V` retaining edges of `S_e` whose endpoints avoid
`closedNhdEdgeSubgraph G e u`. -/
@[expose] def avoidNhdGraph (G : SimpleGraph V) (e : G.edgeSet) (u : V) : SimpleGraph V where
  Adj x y := x ∉ closedNhdEdgeSubgraph G e u ∧ y ∉ closedNhdEdgeSubgraph G e u ∧
    ∃ h : G.Adj x y, ⟨s(x, y), h⟩ ∈ minClosedEdges G e
  symm := ⟨fun _ _ ⟨hx, hy, hxy, hmem⟩ ↦
    ⟨hy, hx, hxy.symm, by convert hmem using 1; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun x ⟨_, _, hx, _⟩ ↦ G.loopless.irrefl x hx⟩
/-- Adjacency characterization in `avoidNhdGraph G e u`. -/
@[simp, grind =] theorem avoidNhdGraph_adj {G : SimpleGraph V} {e : G.edgeSet} {u x y : V} :
    (avoidNhdGraph G e u).Adj x y ↔
      x ∉ closedNhdEdgeSubgraph G e u ∧ y ∉ closedNhdEdgeSubgraph G e u ∧
        ∃ h : G.Adj x y, ⟨s(x, y), h⟩ ∈ minClosedEdges G e := .rfl

private theorem adj_of_avoidNhdGraph_walk {G : SimpleGraph V} {e : G.edgeSet} {u v b : V}
    (huv : G.Adj u v) (p : (avoidNhdGraph G e u).Walk v b) : G.Adj u b := by
  suffices ∀ {x y : V}, (avoidNhdGraph G e u).Adj x y → G.Adj u x → G.Adj u y by
    induction p with | nil => exact huv | @cons _ _ _ hxy _ ih => exact ih (this hxy huv)
  intro x y ⟨hx, _, hxy, hmem⟩ hux
  refine adj_of_minClosedEdges_ne hux hxy fun heq ↦ hx (Or.inr ⟨hux, ?_⟩)
  rw [← minClosedEdges_eq_iff_mem, heq, minClosedEdges_eq_iff_mem]; exact hmem

private theorem adj_of_avoidNhdGraph_walk_outside {G : SimpleGraph V} {e : G.edgeSet} {u v : V}
    {z b₀ b : V} (hz_not_comp : ¬ (avoidNhdGraph G e u).Reachable v z)
    (hz_not_nhd : z ∉ closedNhdEdgeSubgraph G e u) (hb₀ : (avoidNhdGraph G e u).Reachable v b₀)
    (hzb₀ : G.Adj z b₀) (q : (avoidNhdGraph G e u).Walk b₀ b) : G.Adj z b := by
  induction q with
  | nil => exact hzb₀
  | @cons x y _ hxy _ ih =>
    have hzx_not : ⟨s(z, x), hzb₀⟩ ∉ minClosedEdges G e := fun hmem ↦ by
      have hadj : (avoidNhdGraph G e u).Adj z x := ⟨hz_not_nhd, hxy.1, hzb₀, hmem⟩
      exact hz_not_comp (hb₀.trans hadj.symm.reachable)
    have hne : minClosedEdges G ⟨s(z, x), hzb₀⟩ ≠ minClosedEdges G ⟨s(x, y), hxy.2.2.1⟩ := by
      intro heq; apply hzx_not
      rw [← minClosedEdges_eq_iff_mem, heq, minClosedEdges_eq_iff_mem]; exact hxy.2.2.2
    exact ih (hb₀.trans hxy.reachable) (adj_of_minClosedEdges_ne hzb₀ hxy.2.2.1 hne)

private theorem not_mem_edgeVertices_eq_false_case1 {G : SimpleGraph V} {e f : G.edgeSet}
    (hne : minClosedEdges G e ≠ minClosedEdges G f)
    (hV : edgeVertices G (minClosedEdges G e) = edgeVertices G (minClosedEdges G f))
    {u v : V} (huv : G.Adj u v) (huvf : ⟨s(u, v), huv⟩ ∈ minClosedEdges G f)
    (hnt : ((avoidNhdGraph G e u).connectedComponentMk v).supp.Nontrivial) : False := by
  let B : Set V := ((avoidNhdGraph G e u).connectedComponentMk v).supp
  have hv_mem_e : v ∈ edgeVertices G (minClosedEdges G e) := hV ▸ mem_edgeVertices_right huvf
  have hu_mem_e : u ∈ edgeVertices G (minClosedEdges G e) := hV ▸ mem_edgeVertices_left huvf
  have hv_not_nhd : v ∉ closedNhdEdgeSubgraph G e u := by
    rintro (⟨rfl, _⟩ | ⟨_, hmem'⟩)
    · exact huv.ne rfl
    · exact Set.disjoint_left.mp ((minClosedEdges_eq_or_disjoint G e f).resolve_left hne)
        hmem' huvf
  have hB_walk_inv : ∀ {w b : V}, (avoidNhdGraph G e u).Walk w b →
      (w ∈ edgeVertices G (minClosedEdges G e) ∧ w ∉ closedNhdEdgeSubgraph G e u) →
      b ∈ edgeVertices G (minClosedEdges G e) ∧ b ∉ closedNhdEdgeSubgraph G e u := by
    intro w b p; induction p with
    | nil => exact id
    | @cons _ _ _ hadj _ ih => exact fun _ ↦ ih ⟨mem_edgeVertices_right hadj.2.2.2, hadj.2.1⟩
  have hB_inv : ∀ b ∈ B, b ∈ edgeVertices G (minClosedEdges G e) ∧
      b ∉ closedNhdEdgeSubgraph G e u := fun b hb ↦
    hB_walk_inv (SimpleGraph.ConnectedComponent.reachable_of_mem_supp _ rfl hb).some
      ⟨hv_mem_e, hv_not_nhd⟩
  have hB_adj_u : ∀ b ∈ B, G.Adj u b := fun b hb ↦ adj_of_avoidNhdGraph_walk huv
    (SimpleGraph.ConnectedComponent.reachable_of_mem_supp _ rfl hb).some
  have hB_mod : G.IsModule B := by
    rw [SimpleGraph.isModule_iff_forall_or_forall_not]
    intro z hz
    by_cases hz_e : z ∈ edgeVertices G (minClosedEdges G e)
    · by_cases hz_nhd : z ∈ closedNhdEdgeSubgraph G e u
      · refine Or.inl fun b hb ↦ ?_
        rcases hz_nhd with ⟨rfl, _⟩ | ⟨huz, huz_mem⟩
        · exact hB_adj_u b hb
        · have hub : G.Adj u b := hB_adj_u b hb
          refine adj_of_minClosedEdges_ne huz.symm hub fun heq ↦
            (hB_inv b hb).2 (Or.inr ⟨hub, ?_⟩)
          rw [← minClosedEdges_eq_iff_mem, ← heq, minClosedEdges_eq_iff_mem]
          convert huz_mem using 1; exact Subtype.ext Sym2.eq_swap
      · by_cases hex : ∃ b₀ ∈ B, G.Adj z b₀
        · obtain ⟨b₀, hb₀, hzb₀⟩ := hex
          refine Or.inl fun b hb ↦ adj_of_avoidNhdGraph_walk_outside
            (fun hr ↦ hz (SimpleGraph.ConnectedComponent.eq.mpr hr).symm) hz_nhd
            (SimpleGraph.ConnectedComponent.reachable_of_mem_supp _ rfl hb₀) hzb₀
            (SimpleGraph.ConnectedComponent.reachable_of_mem_supp _ hb₀ hb).some
        · push Not at hex; exact Or.inr hex
    · by_cases hex : ∃ b₀ ∈ B, G.Adj z b₀
      · obtain ⟨b₀, hb₀, hzb₀⟩ := hex
        exact Or.inl fun b hb ↦ adj_all_edgeVertices_minClosedEdges_of_not_mem hz_e
          (hB_inv b₀ hb₀).1 hzb₀ b (hB_inv b hb).1
      · push Not at hex; exact Or.inr hex
  obtain ⟨y, hyB, hyne⟩ := hnt.exists_ne v
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.reachable_of_mem_supp _ rfl hyB
  have hstep : ∃ x ∈ B, (avoidNhdGraph G e u).Adj v x := by
    cases p with
    | nil => exact (hyne rfl).elim
    | @cons _ x _ hadj _ =>
      exact ⟨x, SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _ rfl hadj, hadj⟩
  obtain ⟨x, hxB, _, _, hvx, hvx_mem⟩ := hstep
  have hSe_sub : minClosedEdges G e ⊆ inducedEdges G B := by
    rw [← minClosedEdges_eq_iff_mem.mpr hvx_mem]
    exact minClosedEdges_subset_inducedEdges_of_isModule hB_mod
      ((mem_inducedEdges_mk_iff hvx).mpr ⟨rfl, hxB⟩)
  exact (hB_inv u (edgeVertices_inducedEdges_subset G B (edgeVertices_mono hSe_sub hu_mem_e))).2
    (self_mem_closedNhdEdgeSubgraph hu_mem_e)

private theorem mem_closedNhd_of_subsingleton {G : SimpleGraph V} {a b : G.edgeSet} {u v : V}
    (hdisj : Disjoint (minClosedEdges G a) (minClosedEdges G b))
    (hsub : ((avoidNhdGraph G a u).connectedComponentMk v).supp.Subsingleton)
    {huv : G.Adj u v} (huvb : ⟨s(u, v), huv⟩ ∈ minClosedEdges G b)
    {x : V} (hvx : G.Adj v x) (hvxa : ⟨s(v, x), hvx⟩ ∈ minClosedEdges G a) :
    x ∈ closedNhdEdgeSubgraph G a u := by
  by_contra hx_not
  have hv_not : v ∉ closedNhdEdgeSubgraph G a u := by
    rintro (⟨rfl, _⟩ | ⟨_, hmem'⟩) <;>
      [exact huv.ne rfl; exact Set.disjoint_left.mp hdisj hmem' huvb]
  exact hvx.ne (hsub rfl (SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _ rfl
    ⟨hv_not, hx_not, hvx, hvxa⟩))

/-- Distinct equivalence classes `S_e ≠ S_f` cannot span the same set of endpoint vertices
(`V(S_e) ≠ V(S_f)`). -/
theorem edgeVertices_minClosedEdges_ne_of_ne {G : SimpleGraph V}
    {e f : G.edgeSet} (hne : minClosedEdges G e ≠ minClosedEdges G f) :
    edgeVertices G (minClosedEdges G e) ≠ edgeVertices G (minClosedEdges G f) := by
  intro hV
  have hsub_of : ∀ (a b : G.edgeSet), minClosedEdges G a ≠ minClosedEdges G b →
      edgeVertices G (minClosedEdges G a) = edgeVertices G (minClosedEdges G b) →
      ∀ {u v : V} (huv : G.Adj u v), ⟨s(u, v), huv⟩ ∈ minClosedEdges G b →
      ((avoidNhdGraph G a u).connectedComponentMk v).supp.Subsingleton := by
    intro a b hab hVab u v huv huvb; by_contra hnt; rw [Set.not_subsingleton_iff] at hnt
    exact not_mem_edgeVertices_eq_false_case1 hab hVab huv huvb hnt
  rcases f with ⟨zf, hzf⟩; induction zf using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := hzf
  let f₀ : G.edgeSet := ⟨s(u, v), huv⟩
  have hf₀_mem : f₀ ∈ minClosedEdges G f₀ := self_mem_minClosedEdges f₀
  obtain ⟨d, hd_mem, hv_d⟩ := hV ▸ mem_edgeVertices_right hf₀_mem
  rcases d with ⟨zd, hzd⟩; induction zd using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := hzd
  obtain ⟨x, hvx, hvx_mem⟩ : ∃ x : V, ∃ h : G.Adj v x, ⟨s(v, x), h⟩ ∈ minClosedEdges G e := by
    rcases Sym2.mem_iff.mp hv_d with rfl | rfl
    · exact ⟨b, hab, hd_mem⟩
    · exact ⟨a, hab.symm, by convert hd_mem using 1; exact Subtype.ext Sym2.eq_swap⟩
  have hdisj : Disjoint (minClosedEdges G e) (minClosedEdges G f₀) :=
    (minClosedEdges_eq_or_disjoint G e f₀).resolve_left hne
  have hxu : x ≠ u := by
    rintro rfl
    have heq : (⟨s(v, x), hvx⟩ : G.edgeSet) = f₀ := Subtype.ext Sym2.eq_swap
    exact Set.disjoint_left.mp hdisj hvx_mem (heq ▸ hf₀_mem)
  have hx_nhd_e := mem_closedNhd_of_subsingleton hdisj (hsub_of e f₀ hne hV huv hf₀_mem)
    hf₀_mem hvx hvx_mem
  obtain ⟨hux, hux_mem_e⟩ : ∃ hux : G.Adj u x, ⟨s(u, x), hux⟩ ∈ minClosedEdges G e := by
    rcases hx_nhd_e with ⟨rfl, _⟩ | ⟨hux, hux_mem⟩ <;> [exact (hxu rfl).elim; exact ⟨hux, hux_mem⟩]
  have hxv_mem : ⟨s(x, v), hvx.symm⟩ ∈ minClosedEdges G e := by
    convert hvx_mem using 1; exact Subtype.ext Sym2.eq_swap
  have hvu_mem : ⟨s(v, u), huv.symm⟩ ∈ minClosedEdges G f₀ := by
    convert hf₀_mem using 1; exact Subtype.ext Sym2.eq_swap
  have hu_nhd_f := mem_closedNhd_of_subsingleton hdisj.symm
    (hsub_of f₀ e hne.symm hV.symm hvx.symm hxv_mem) hxv_mem huv.symm hvu_mem
  rcases hu_nhd_f with ⟨rfl, _⟩ | ⟨hxu', hxu'_mem⟩
  · exact hxu rfl
  · have heq : (⟨s(x, u), hxu'⟩ : G.edgeSet) = ⟨s(u, x), hux⟩ := Subtype.ext Sym2.eq_swap
    exact Set.disjoint_left.mp hdisj hux_mem_e (heq ▸ hxu'_mem)

/-- In a connected graph covered by two equivalence classes `S_e` and `S_f`, the vertex sets
`V(S_e)` and `V(S_f)` cover `Set.univ`. -/
theorem edgeVertices_union_eq_univ_of_two_classes {G : SimpleGraph V} (hG : G.Connected)
    {e f : G.edgeSet} (hcover : minClosedEdges G e ∪ minClosedEdges G f = Set.univ) :
    edgeVertices G (minClosedEdges G e) ∪ edgeVertices G (minClosedEdges G f) = Set.univ := by
  have _ : Nontrivial V := by
    rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b => exact ⟨⟨a, b, hz.ne⟩⟩
  refine Set.eq_univ_of_forall fun v ↦ ?_
  obtain ⟨w, hvw⟩ := hG.preconnected.support_eq_univ ▸ Set.mem_univ v
  rcases hcover ▸ Set.mem_univ (⟨s(v, w), hvw⟩ : G.edgeSet) with he | hf
  · exact Or.inl (mem_edgeVertices_left he)
  · exact Or.inr (mem_edgeVertices_left hf)

/-- In a connected graph covered by two distinct equivalence classes `S_e` and `S_f`, at least
one of `V(S_e)` or `V(S_f)` equals `Set.univ`. -/
theorem edgeVertices_eq_univ_or_eq_univ_of_two_classes {G : SimpleGraph V} (hG : G.Connected)
    {e f : G.edgeSet} (hcover : minClosedEdges G e ∪ minClosedEdges G f = Set.univ) :
    edgeVertices G (minClosedEdges G e) = Set.univ ∨
      edgeVertices G (minClosedEdges G f) = Set.univ := by
  by_contra hneither; rw [not_or] at hneither; obtain ⟨hne_e, hne_f⟩ := hneither
  have hunion := edgeVertices_union_eq_univ_of_two_classes hG hcover
  have hex_y : ∃ y : V, y ∉ edgeVertices G (minClosedEdges G f) := by
    by_contra h; push Not at h; exact hne_f (Set.eq_univ_of_forall h)
  obtain ⟨y, hy⟩ := hex_y
  have hy_e : y ∈ edgeVertices G (minClosedEdges G e) :=
    (hunion ▸ Set.mem_univ y).resolve_right hy
  obtain ⟨z, hz, x', hx', hzx'⟩ := exists_adj_mem_not_mem_of_connected hG ⟨y, hy_e⟩ hne_e
  have hx'y : G.Adj x' y := (isModule_edgeVertices_minClosedEdges G e hx' hz hy_e).mp hzx'.symm
  rcases hcover ▸ Set.mem_univ (⟨s(x', y), hx'y⟩ : G.edgeSet) with he' | hf'
  · exact hx' (mem_edgeVertices_left he')
  · exact hy (mem_edgeVertices_right hf')

/-- If a connected graph `G` has exactly two equivalence classes `S_e` and `S_f`, then either
`V(S_e) ⊂ V(S_f)` or `V(S_f) ⊂ V(S_e)`. -/
theorem ssubset_edgeVertices_of_two_classes {G : SimpleGraph V} (hG : G.Connected)
    {e f : G.edgeSet} (hne : minClosedEdges G e ≠ minClosedEdges G f)
    (hcover : minClosedEdges G e ∪ minClosedEdges G f = Set.univ) :
    edgeVertices G (minClosedEdges G e) ⊂ edgeVertices G (minClosedEdges G f) ∨
      edgeVertices G (minClosedEdges G f) ⊂ edgeVertices G (minClosedEdges G e) := by
  have hVne := edgeVertices_minClosedEdges_ne_of_ne hne
  rcases edgeVertices_eq_univ_or_eq_univ_of_two_classes hG hcover with he_univ | hf_univ
  · exact Or.inr (ssubset_of_subset_of_ne (he_univ ▸ Set.subset_univ _) hVne.symm)
  · exact Or.inl (ssubset_of_subset_of_ne (hf_univ ▸ Set.subset_univ _) hVne)

end DistinctClassVertexSets

/-! ### 3. Classifications of Properly and Uniquely QT-Colourable Graphs -/

section Classifications

variable {V : Type*}

private lemma isProperConnectedModule_edgeVertices {G : SimpleGraph V} {e : G.edgeSet}
    (hne : edgeVertices G (minClosedEdges G e) ≠ Set.univ) :
    IsProperConnectedModule G (edgeVertices G (minClosedEdges G e)) :=
  ⟨hne, connected_induce_edgeVertices_minClosedEdges G e,
    by rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
       exact ⟨u, mem_edgeVertices_left (self_mem_minClosedEdges _),
         v, mem_edgeVertices_right (self_mem_minClosedEdges _), hz.ne⟩,
    isModule_edgeVertices_minClosedEdges G e⟩

/-- A connected graph `G` is properly quasi-transitively `2`-edge-colourable if and only if it
admits a proper connected module `S` (`IsProperConnectedModule G S`). -/
theorem isProperlyQTColorable_iff_exists_isProperConnectedModule {G : SimpleGraph V}
    (hG : G.Connected) :
    IsProperlyQTColorable G ↔ ∃ S : Set V, IsProperConnectedModule G S := by
  constructor
  · intro hprop
    obtain ⟨q₁, q₂, hqne⟩ := isProperlyQTColorable_iff_nontrivial_colorEquivClass.mp hprop
    induction q₁ using Quotient.inductionOn with | h e =>
    induction q₂ using Quotient.inductionOn with | h f =>
    have hVne := edgeVertices_minClosedEdges_ne_of_ne (G := G) fun heq ↦
      hqne (Quotient.sound (colorSameRel_iff_mem_minClosedEdges.mpr
        (heq ▸ self_mem_minClosedEdges f)))
    by_cases he_univ : edgeVertices G (minClosedEdges G e) = Set.univ
    · exact ⟨_, isProperConnectedModule_edgeVertices fun hf ↦ hVne (hf.trans he_univ.symm)⟩
    · exact ⟨_, isProperConnectedModule_edgeVertices he_univ⟩
  · rintro ⟨S, hS⟩
    obtain ⟨e, he⟩ := inducedEdges_nonempty_of_connected hS.connected hS.nontrivial
    have hex_f : ∃ f : G.edgeSet, f ∉ inducedEdges G S := by
      by_contra h; push Not at h
      exact inducedEdges_ne_univ_of_connected hG hS.nonempty hS.ne_univ (Set.eq_univ_of_forall h)
    obtain ⟨f, hf⟩ := hex_f
    refine isProperlyQTColorable_iff_nontrivial_colorEquivClass.mpr
      ⟨Quotient.mk (colorSameSetoid G) e, Quotient.mk (colorSameSetoid G) f, fun heq ↦ hf ?_⟩
    exact minClosedEdges_subset_inducedEdges hS he
      (colorSameRel_iff_mem_minClosedEdges.mp (Quotient.exact heq))

/-- Finite-graph cardinality version of `isProperlyQTColorable_iff_exists_isProperConnectedModule`,
with `2 ≤ S.ncard ≤ Nat.card V - 1`. -/
theorem isProperlyQTColorable_iff_exists_connected_module_ncard [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsProperlyQTColorable G ↔
      ∃ S : Set V, (G.induce S).Connected ∧ 2 ≤ S.ncard ∧ S.ncard ≤ Nat.card V - 1 ∧
        G.IsModule S := by
  rw [isProperlyQTColorable_iff_exists_isProperConnectedModule hG]
  simp only [isProperConnectedModule_iff_finite_ncard]

/-- Graph isomorphisms preserve and reflect `IsProperlyQTColorable`. -/
theorem iso_isProperlyQTColorable_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : IsProperlyQTColorable G ↔ IsProperlyQTColorable H := by
  let eEdge : G.edgeSet ≃ H.edgeSet :=
    { toFun := fun d ↦ ⟨d.1.map φ, by
        rcases d with ⟨z, hz⟩; induction z using Sym2.ind; exact φ.map_adj_iff.mpr hz⟩
      invFun := fun d ↦ ⟨d.1.map φ.symm, by
        rcases d with ⟨z, hz⟩; induction z using Sym2.ind; exact φ.symm.map_adj_iff.mpr hz⟩
      left_inv := fun d ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun d ↦ Subtype.ext (by simp [Sym2.map_map]) }
  constructor
  · rintro ⟨c, hc, hnt⟩
    refine ⟨fun d ↦ c (eEdge.symm d), fun x y z hxy hyz hne ↦ ?_, fun htriv ↦ hnt fun e f ↦ ?_⟩
    · exact φ.symm.map_adj_iff.mp (hc (φ.symm.map_adj_iff.mpr hxy)
        (φ.symm.map_adj_iff.mpr hyz) hne)
    · simpa [eEdge.left_inv] using htriv (eEdge e) (eEdge f)
  · rintro ⟨c, hc, hnt⟩
    refine ⟨fun d ↦ c (eEdge d), fun x y z hxy hyz hne ↦ ?_, fun htriv ↦ hnt fun e f ↦ ?_⟩
    · exact φ.map_adj_iff.mp (hc (φ.map_adj_iff.mpr hxy) (φ.map_adj_iff.mpr hyz) hne)
    · simpa [eEdge.right_inv] using htriv (eEdge.symm e) (eEdge.symm f)

private def embeddedProperQTGraph {W : Type*} (J : SimpleGraph W) :
    SimpleGraph ((W ⊕ Fin 2) ⊕ Unit) :=
  (J.join (⊤ : SimpleGraph (Fin 2))).join (⊤ : SimpleGraph Unit)

private theorem connected_embeddedProperQTGraph {W : Type*} (J : SimpleGraph W) :
    (embeddedProperQTGraph J).Connected :=
  SimpleGraph.Connected.of_isUniversal (v := Sum.inr ()) fun x hx ↦ by
    cases x with
    | inl _ => exact trivial
    | inr u => exact (hx (congrArg Sum.inr (Subsingleton.elim u ()))).elim

private theorem isProperlyQTColorable_embeddedProperQTGraph {W : Type*} (J : SimpleGraph W) :
    IsProperlyQTColorable (embeddedProperQTGraph J) := by
  let H : SimpleGraph (W ⊕ Fin 2) := J.join (⊤ : SimpleGraph (Fin 2))
  let G := embeddedProperQTGraph J
  have hH_conn : H.Connected := SimpleGraph.Connected.of_isUniversal (v := Sum.inr (0 : Fin 2))
    fun x hx ↦ by cases x with | inl _ => exact trivial | inr i => exact fun h ↦ hx (congrArg _ h)
  let S : Set ((W ⊕ Fin 2) ⊕ Unit) := Set.range Sum.inl
  have hS_ne_univ : S ≠ Set.univ := fun heq ↦ by
    have : Sum.inr () ∈ S := heq ▸ Set.mem_univ _; rcases this with ⟨_, h⟩; cases h
  have hS_iso : H ≃g G.induce S :=
    { toFun := fun x ↦ ⟨Sum.inl x, ⟨x, rfl⟩⟩
      invFun := fun y ↦ y.2.choose
      left_inv := fun x ↦ Sum.inl_injective ((⟨x, rfl⟩ : ∃ x', Sum.inl x' = Sum.inl x).choose_spec)
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec
      map_rel_iff' := fun {x y} ↦ by
        change (H.join (⊤ : SimpleGraph Unit)).Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y
        exact SimpleGraph.join_adj_inl }
  have hS_nt : S.Nontrivial := ⟨Sum.inl (Sum.inr 0), ⟨_, rfl⟩, Sum.inl (Sum.inr 1), ⟨_, rfl⟩,
    fun h ↦ by cases h⟩
  exact (isProperlyQTColorable_iff_exists_isProperConnectedModule
    (connected_embeddedProperQTGraph J)).mpr ⟨S, hS_ne_univ, hS_iso.connected_iff.mp hH_conn,
      hS_nt, SimpleGraph.isModule_join_range_inl H (⊤ : SimpleGraph Unit)⟩

section UnivEmbedding
universe u v
/-- Every simple graph `J` embeds as an induced subgraph into a connected properly
quasi-transitively `2`-edge-colourable graph `G`. -/
theorem exists_connected_isProperlyQTColorable_embedding {W : Type u} (J : SimpleGraph W) :
    ∃ (V : Type u) (G : SimpleGraph V),
      G.Connected ∧ IsProperlyQTColorable G ∧ Nonempty (J ↪g G) :=
  ⟨(W ⊕ Fin 2) ⊕ Unit, embeddedProperQTGraph J, connected_embeddedProperQTGraph J,
    isProperlyQTColorable_embeddedProperQTGraph J,
    ⟨SimpleGraph.Embedding.joinInl.comp SimpleGraph.Embedding.joinInl⟩⟩

private theorem connected_ulift_k2 : (⊤ : SimpleGraph (ULift.{v} (Fin 2))).Connected :=
  SimpleGraph.Connected.of_isUniversal (v := ULift.up 0) fun _ hx ↦ by simpa using hx

private theorem not_isProperlyQTColorable_ulift_k2 :
    ¬ IsProperlyQTColorable (⊤ : SimpleGraph (ULift.{v} (Fin 2))) := by
  rw [isProperlyQTColorable_iff_exists_isProperConnectedModule connected_ulift_k2]
  rintro ⟨S, hne, _, ⟨⟨x⟩, hx, ⟨y⟩, hy, hxy⟩, _⟩
  refine hne (Set.eq_univ_of_forall fun ⟨z⟩ ↦ ?_)
  fin_cases x <;> fin_cases y <;> fin_cases z
  all_goals first | exact (hxy rfl).elim | exact hx | exact hy

/-- The family of properly quasi-transitively `2`-edge-colourable graphs admits no forbidden
subgraph characterization (via injective graph homomorphisms `F i →g G`). -/
theorem not_exists_forbiddenSubgraph_characterization :
    ¬ ∃ (ι : Type u) (W : ι → Type v) (F : ∀ i, SimpleGraph (W i)),
      ∀ {V : Type v} (G : SimpleGraph V),
        IsProperlyQTColorable G ↔ ∀ i, ¬ ∃ f : F i →g G, Function.Injective f := by
  rintro ⟨ι, W, F, hchar⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨V, G, _, hQT, ⟨emb⟩⟩ := exists_connected_isProperlyQTColorable_embedding (F i₀)
    exact (hchar G).mp hQT i₀ ⟨emb.toHom, emb.injective⟩
  · exact not_isProperlyQTColorable_ulift_k2
      ((hchar (⊤ : SimpleGraph (ULift.{v} (Fin 2)))).mpr fun i ↦ (hι ⟨i⟩).elim)

/-- The family of properly quasi-transitively `2`-edge-colourable graphs admits no forbidden
induced subgraph characterization (via induced graph embeddings `F i ↪g G`). -/
theorem not_exists_forbiddenInducedSubgraph_characterization :
    ¬ ∃ (ι : Type u) (W : ι → Type v) (F : ∀ i, SimpleGraph (W i)),
      ∀ {V : Type v} (G : SimpleGraph V),
        IsProperlyQTColorable G ↔ ∀ i, IsEmpty (F i ↪g G) := by
  rintro ⟨ι, W, F, hchar⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨V, G, _, hQT, ⟨emb⟩⟩ := exists_connected_isProperlyQTColorable_embedding (F i₀)
    exact ((hchar G).mp hQT i₀).false emb
  · exact not_isProperlyQTColorable_ulift_k2
      ((hchar (⊤ : SimpleGraph (ULift.{v} (Fin 2)))).mpr fun i ↦ (hι ⟨i⟩).elim)
end UnivEmbedding

/-- Finite-vertex variant of `exists_connected_isProperlyQTColorable_embedding` on `Fin (m + 3)`.
-/
theorem exists_fin_connected_isProperlyQTColorable_embedding {m : ℕ}
    (J : SimpleGraph (Fin m)) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ IsProperlyQTColorable G ∧ Nonempty (J ↪g G) := by
  let eUnit : Unit ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ Fin.ext (by omega)⟩
  let eFin : (Fin m ⊕ Fin 2) ⊕ Unit ≃ Fin (m + 3) :=
    (finSumFinEquiv.sumCongr eUnit).trans finSumFinEquiv
  let G : SimpleGraph (Fin (m + 3)) := (embeddedProperQTGraph J).comap eFin.symm
  let φ : embeddedProperQTGraph J ≃g G :=
    { toEquiv := eFin, map_rel_iff' := fun {x y} ↦ by simp [G] }
  exact ⟨m + 3, G, φ.connected_iff.mp (connected_embeddedProperQTGraph J),
    (iso_isProperlyQTColorable_iff φ).mp (isProperlyQTColorable_embeddedProperQTGraph J),
    ⟨φ.toEmbedding.comp (SimpleGraph.Embedding.joinInl.comp SimpleGraph.Embedding.joinInl)⟩⟩

/-- Verified source discrepancy on the literal wording of Corollary 2.15
(`QT2EC_Publication_ArXiV_May_18,_2021.tex`, lines 718–720): without the connectedness hypothesis
`G.Connected`, the disconnected graph `K₂ ⊔ K₁` on `Fin 3` is not properly quasi-transitively
`2`-edge-colourable (it has only one edge), yet `S = {0, 1}` induces a proper connected subgraph
with nonempty edge set such that no vertex `u ∉ S` is adjacent to any vertex of `S`. -/
theorem exists_counterexample_literal_cor_noColouring :
    ∃ (G : SimpleGraph (Fin 3)),
      ¬ G.Connected ∧
      ¬ IsProperlyQTColorable G ∧
      ¬ (∀ S : Set (Fin 3), S ≠ Set.univ → (G.induce S).Connected →
          (G.induce S).edgeSet.Nonempty →
          ∃ u ∉ S, (∃ v ∈ S, G.Adj u v) ∧ (∃ w ∈ S, ¬ G.Adj u w)) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  have hadj01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hnot_conn : ¬ G.Connected := fun hconn ↦ by
    have hwalk : ∀ {x y : Fin 3}, G.Walk x y → (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) := by
      intro x y p hx
      induction p with
      | nil => exact hx
      | @cons a b c hab _ ih =>
        apply ih
        rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
    obtain ⟨p⟩ := hconn 0 2
    rcases hwalk p (Or.inl rfl) with h | h <;> simp at h
  have hnot_col : ¬ IsProperlyQTColorable G := by
    rintro ⟨c, _, hnt⟩; apply hnt; intro e f
    have heq : ∀ d : G.edgeSet, d = ⟨s(0, 1), hadj01⟩ := by
      rintro ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
      rcases (hz : G.Adj a b) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h0 : a = 0 := ha; have h1 : b = 1 := hb
        subst h0 h1; rfl
      · have h1 : a = 1 := ha; have h0 : b = 0 := hb
        subst h1 h0; exact Subtype.ext Sym2.eq_swap
    rw [heq e, heq f]
  refine ⟨G, hnot_conn, hnot_col, fun h ↦ ?_⟩
  let S : Set (Fin 3) := {0, 1}
  have hne : S ≠ Set.univ := fun heq ↦ by
    have h2 : (2 : Fin 3) ∈ S := heq ▸ Set.mem_univ 2
    rcases h2 with h2 | h2 <;> simp at h2
  have hconnS : (G.induce S).Connected := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have h01 : (G.induce S).Adj ⟨0, Or.inl rfl⟩ ⟨1, Or.inr rfl⟩ := hadj01
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hedgeS : (G.induce S).edgeSet.Nonempty :=
    ⟨s(⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩), hadj01⟩
  obtain ⟨u, huS, ⟨v, hvS, huv⟩, _⟩ := h S hne hconnS hedgeS
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huS (Or.inl rfl)
  · exact huS (Or.inr rfl)

/-- A connected graph `G` is not properly quasi-transitively `2`-edge-colourable if and only if
for every induced proper connected subgraph `G.induce S` with nonempty edge set, some vertex
`u ∉ S` is adjacent to at least one vertex in `S` and not adjacent to all vertices in `S`. -/
theorem not_isProperlyQTColorable_iff {G : SimpleGraph V} (hG : G.Connected) :
    ¬ IsProperlyQTColorable G ↔
      ∀ S : Set V, S ≠ Set.univ → (G.induce S).Connected → (G.induce S).edgeSet.Nonempty →
        ∃ u ∉ S, (∃ v ∈ S, G.Adj u v) ∧ (∃ w ∈ S, ¬ G.Adj u w) := by
  rw [isProperlyQTColorable_iff_exists_isProperConnectedModule hG]
  simp only [isProperConnectedModule_iff]; push Not
  constructor
  · intro h S hne hconn hedge
    have hnotmod := h S hne hconn ((edgeSet_induce_nonempty_iff_nontrivial hconn).mp hedge)
    rw [SimpleGraph.isModule_iff_forall_or_forall_not] at hnotmod; push Not at hnotmod
    obtain ⟨u, hu, ⟨w, hw, hnuw⟩, ⟨v, hv, huv⟩⟩ := hnotmod
    exact ⟨u, hu, ⟨v, hv, huv⟩, ⟨w, hw, hnuw⟩⟩
  · intro h S hne hconn hnt hmod
    obtain ⟨u, hu, ⟨v, hv, huv⟩, ⟨w, hw, hnuw⟩⟩ :=
      h S hne hconn ((edgeSet_induce_nonempty_iff_nontrivial hconn).mpr hnt)
    exact hnuw ((hmod.adj_iff hu hv hw).mp huv)

/-- Arbitrary-vertex-type equivalence characterizing `IsUniquelyQTColorable G` via
`Nat.card (ColorEquivClass G) = 2` (removing the `[Finite V]` restriction). -/
theorem isUniquelyQTColorable_iff_card_colorEquivClass_eq_two' {G : SimpleGraph V} :
    IsUniquelyQTColorable G ↔ Nat.card (ColorEquivClass G) = 2 := by
  by_cases hfin : Finite (ColorEquivClass G)
  · by_cases hne : Nonempty (ColorEquivClass G)
    · classical
      let _ : Fintype (ColorEquivClass G) := Fintype.ofFinite _
      let _ : Fintype (QuasiTransitiveColoring G) :=
        Fintype.ofEquiv _ (quasiTransitiveColoringEquivFun G).symm
      obtain ⟨q₀⟩ := hne; obtain ⟨e₀, rfl⟩ := Quotient.exists_rep q₀
      let heqv_nontriv :
          {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} ≃
            {c : QuasiTransitiveColoring G // ¬ IsTrivialColoring G c.coloring} :=
        ⟨fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩, fun c ↦ ⟨c.1.coloring, c.1.isQuasiTransitive, c.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      let heqv_triv : Bool ≃ {c : QuasiTransitiveColoring G // IsTrivialColoring G c.coloring} :=
        ⟨fun b ↦ ⟨QuasiTransitiveColoring.const G b,
            QuasiTransitiveColoring.isTrivialColoring_const G b⟩, fun c ↦ c.1 e₀, fun _ ↦ rfl,
          fun ⟨c, hc⟩ ↦ Subtype.ext (QuasiTransitiveColoring.ext (funext fun e ↦ hc e₀ e))⟩
      have htriv : Fintype.card
          {c : QuasiTransitiveColoring G // IsTrivialColoring G c.coloring} = 2 := by
        simpa using (Fintype.card_congr heqv_triv).symm
      have htot : Fintype.card (QuasiTransitiveColoring G) = 2 ^ Nat.card (ColorEquivClass G) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr (quasiTransitiveColoringEquivFun G),
          Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
      have hnontriv : Nat.card
          {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} =
          Fintype.card (QuasiTransitiveColoring G) - 2 := by
        rw [Nat.card_congr heqv_nontriv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          htriv]
      rw [isUniquelyQTColorable_iff, hnontriv]
      exact ⟨fun _ ↦ Nat.pow_right_injective le_rfl (by omega : 2 ^ _ = 2 ^ 2),
        fun hk ↦ by rw [hk] at htot; omega⟩
    · have _ : IsEmpty (ColorEquivClass G) := not_nonempty_iff.mp hne
      have hcard0 : Nat.card (ColorEquivClass G) = 0 := Nat.card_of_isEmpty
      refine ⟨fun hu ↦ ?_, fun _ ↦ by omega⟩
      obtain ⟨q₁, _, _⟩ :=
        isProperlyQTColorable_iff_nontrivial_colorEquivClass.mp hu.isProperlyQTColorable
      exact (‹IsEmpty (ColorEquivClass G)›.false q₁).elim
  · have hinf : Infinite (ColorEquivClass G) := not_finite_iff_infinite.mp hfin
    classical
    let inj : ColorEquivClass G →
        {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} :=
      fun q ↦
        let c := (quasiTransitiveColoringEquivFun G).symm (fun x ↦ decide (x = q))
        ⟨c.coloring, c.isQuasiTransitive, fun htriv ↦ by
          obtain ⟨q', hq'⟩ := exists_ne q
          have heq : c q.out = c q'.out := htriv q.out q'.out
          dsimp only [c] at heq
          rw [quasiTransitiveColoringEquivFun_symm_apply,
            quasiTransitiveColoringEquivFun_symm_apply,
            (Quotient.out_eq q : Quotient.mk (colorSameSetoid G) q.out = q),
            (Quotient.out_eq q' : Quotient.mk (colorSameSetoid G) q'.out = q'),
            decide_eq_decide] at heq
          exact hq' (heq.mp rfl)⟩
    have hinj : Function.Injective inj := fun q₁ q₂ heq ↦ by
      have hval : ((quasiTransitiveColoringEquivFun G).symm (fun x ↦ decide (x = q₁))) q₁.out =
          ((quasiTransitiveColoringEquivFun G).symm (fun x ↦ decide (x = q₂))) q₁.out :=
        congrFun (congrArg Subtype.val heq) q₁.out
      rw [quasiTransitiveColoringEquivFun_symm_apply,
        quasiTransitiveColoringEquivFun_symm_apply,
        (Quotient.out_eq q₁ : Quotient.mk (colorSameSetoid G) q₁.out = q₁),
        decide_eq_decide] at hval
      exact hval.mp rfl
    have : Infinite
        {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} :=
      Infinite.of_injective inj hinj
    rw [isUniquelyQTColorable_iff, Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

/-- A connected graph `G` is uniquely quasi-transitively `2`-edge-colourable if and only if it
admits a unique proper connected module `S` (`∃! S : Set V, IsProperConnectedModule G S`). -/
theorem isUniquelyQTColorable_iff_existsUnique_isProperConnectedModule {G : SimpleGraph V}
    (hG : G.Connected) :
    IsUniquelyQTColorable G ↔ ∃! S : Set V, IsProperConnectedModule G S := by
  rw [isUniquelyQTColorable_iff_card_colorEquivClass_eq_two']
  constructor
  · intro hcard
    have hfin : Finite (ColorEquivClass G) := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (ColorEquivClass G) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    let equivFin := Fintype.equivFinOfCardEq hcard
    obtain ⟨e, he⟩ := Quotient.exists_rep (equivFin.symm 0)
    obtain ⟨f, hf⟩ := Quotient.exists_rep (equivFin.symm 1)
    have hqne : Quotient.mk (colorSameSetoid G) e ≠ Quotient.mk (colorSameSetoid G) f := by
      rw [he, hf]; exact equivFin.symm.injective.ne (by decide)
    have hcov : ∀ q : ColorEquivClass G,
        q = Quotient.mk (colorSameSetoid G) e ∨ q = Quotient.mk (colorSameSetoid G) f := fun q ↦ by
      have : equivFin q = 0 ∨ equivFin q = 1 := by generalize equivFin q = i; fin_cases i <;> simp
      rcases this with h | h <;>
        [exact Or.inl (equivFin.injective (by simp [he, h]));
          exact Or.inr (equivFin.injective (by simp [hf, h]))]
    have hne : minClosedEdges G e ≠ minClosedEdges G f := fun heq ↦
      hqne (Quotient.sound (show ColorSameRel G e f from
        colorSameRel_iff_mem_minClosedEdges.mpr (heq ▸ self_mem_minClosedEdges f)))
    have hcover : minClosedEdges G e ∪ minClosedEdges G f = Set.univ :=
      Set.eq_univ_of_forall fun d ↦
        (hcov (Quotient.mk (colorSameSetoid G) d)).elim
          (fun h1 ↦ Or.inl (colorSameRel_iff_mem_minClosedEdges.mp (Quotient.exact h1.symm)))
          (fun h2 ↦ Or.inr (colorSameRel_iff_mem_minClosedEdges.mp (Quotient.exact h2.symm)))
    have aux : ∀ a b : G.edgeSet, minClosedEdges G a ∪ minClosedEdges G b = Set.univ →
        edgeVertices G (minClosedEdges G a) ⊂ edgeVertices G (minClosedEdges G b) →
        edgeVertices G (minClosedEdges G b) = Set.univ →
        ∃! S : Set V, IsProperConnectedModule G S := by
      intro a b hab hsub hb_univ
      refine ⟨edgeVertices G (minClosedEdges G a),
        isProperConnectedModule_edgeVertices (hsub.ne.trans_eq hb_univ), fun S' hS' ↦ ?_⟩
      have not_mem_b : ∀ d ∈ inducedEdges G S', d ∉ minClosedEdges G b := fun d hd hdb ↦
        hS'.ne_univ (Set.Subset.antisymm (Set.subset_univ S') (hb_univ ▸ (edgeVertices_mono
          ((minClosedEdges_eq_iff_mem.mpr hdb) ▸ minClosedEdges_subset_inducedEdges hS' hd)).trans
          (edgeVertices_inducedEdges_subset G S')))
      obtain ⟨h₀, hh₀⟩ := inducedEdges_nonempty_of_connected hS'.connected hS'.nontrivial
      have hh₀_a := (hab ▸ Set.mem_univ h₀).resolve_right (not_mem_b h₀ hh₀)
      have hind_eq : inducedEdges G S' = minClosedEdges G a := Set.Subset.antisymm
        (fun d hd ↦ (hab ▸ Set.mem_univ d).resolve_right (not_mem_b d hd))
        ((minClosedEdges_eq_iff_mem.mpr hh₀_a) ▸ minClosedEdges_subset_inducedEdges hS' hh₀)
      rw [← edgeVertices_inducedEdges_eq hS'.connected hS'.nontrivial, hind_eq]
    rcases ssubset_edgeVertices_of_two_classes hG hne hcover with hef | hfe
    · exact aux e f hcover hef ((edgeVertices_eq_univ_or_eq_univ_of_two_classes hG
        hcover).resolve_left fun he ↦ hef.not_subset (he.symm ▸ Set.subset_univ _))
    · exact aux f e (Set.union_comm _ _ ▸ hcover) hfe
        ((edgeVertices_eq_univ_or_eq_univ_of_two_classes hG hcover).resolve_right
          fun hf ↦ hfe.not_subset (hf.symm ▸ Set.subset_univ _))
  · rintro ⟨S₀, hS₀, huniq⟩
    obtain ⟨q₁, q₂, hqne⟩ := isProperlyQTColorable_iff_nontrivial_colorEquivClass.mp
      ((isProperlyQTColorable_iff_exists_isProperConnectedModule hG).mpr ⟨S₀, hS₀⟩)
    by_contra hcard_ne
    have hthree : ∃ q₃ : ColorEquivClass G, q₃ ≠ q₁ ∧ q₃ ≠ q₂ := by
      by_contra hnone; push Not at hnone
      let f : Bool → ColorEquivClass G := fun b ↦ if b then q₁ else q₂
      have hbij : Function.Bijective f :=
        ⟨fun a b hab ↦ by cases a <;> cases b <;> simp_all [f, hqne.symm],
          fun q ↦ by by_cases h1 : q = q₁ <;> [exact ⟨true, by simp [f, h1]⟩;
            exact ⟨false, by simp [f, hnone q h1]⟩]⟩
      exact hcard_ne ((Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (by simp))
    obtain ⟨q₃, hq31, hq32⟩ := hthree
    obtain ⟨e₀, he₀⟩ := inducedEdges_nonempty_of_connected hS₀.connected hS₀.nontrivial
    have hind_eq_S₀ : inducedEdges G S₀ = minClosedEdges G e₀ := by
      refine Set.Subset.antisymm (fun d hd ↦ ?_) (minClosedEdges_subset_inducedEdges hS₀ he₀)
      by_contra hd_not
      have hpcm : ∀ a ∈ inducedEdges G S₀,
          IsProperConnectedModule G (edgeVertices G (minClosedEdges G a)) := fun a ha ↦
        isProperConnectedModule_edgeVertices fun heq ↦ hS₀.ne_univ (Set.Subset.antisymm
          (Set.subset_univ _) (heq ▸ (edgeVertices_mono
            (minClosedEdges_subset_inducedEdges hS₀ ha)).trans
            (edgeVertices_inducedEdges_subset G S₀)))
      exact edgeVertices_minClosedEdges_ne_of_ne
        (fun heq ↦ hd_not (heq ▸ self_mem_minClosedEdges d))
        ((huniq _ (hpcm d hd)).trans (huniq _ (hpcm e₀ he₀)).symm)
    have hnot_in_ind : ∃ d₁ d₂ : G.edgeSet,
        minClosedEdges G d₁ ≠ minClosedEdges G d₂ ∧
          d₁ ∉ inducedEdges G S₀ ∧ d₂ ∉ inducedEdges G S₀ := by
      obtain ⟨a₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨a₂, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨a₃, rfl⟩ := Quotient.exists_rep q₃
      have mk_ne : ∀ {x y : G.edgeSet},
          Quotient.mk (colorSameSetoid G) x ≠ Quotient.mk (colorSameSetoid G) y →
          minClosedEdges G x ≠ minClosedEdges G y := fun {x y} hxy heq ↦
        hxy (Quotient.sound (show ColorSameRel G x y from
          colorSameRel_iff_mem_minClosedEdges.mpr (heq ▸ self_mem_minClosedEdges y)))
      have hne12 := mk_ne hqne; have hne31 := mk_ne hq31; have hne32 := mk_ne hq32
      by_cases ha1 : a₁ ∈ inducedEdges G S₀
      · have ha1_eq := minClosedEdges_eq_iff_mem.mpr (hind_eq_S₀ ▸ ha1)
        exact ⟨a₃, a₂, hne32,
          fun h ↦ hne31 (minClosedEdges_eq_iff_mem.mpr (ha1_eq ▸ hind_eq_S₀ ▸ h)),
          fun h ↦ hne12 (minClosedEdges_eq_iff_mem.mpr (ha1_eq ▸ hind_eq_S₀ ▸ h)).symm⟩
      · by_cases ha2 : a₂ ∈ inducedEdges G S₀
        · have ha2_eq := minClosedEdges_eq_iff_mem.mpr (hind_eq_S₀ ▸ ha2)
          exact ⟨a₃, a₁, hne31,
            fun h ↦ hne32 (minClosedEdges_eq_iff_mem.mpr (ha2_eq ▸ hind_eq_S₀ ▸ h)), ha1⟩
        · exact ⟨a₁, a₂, hne12, ha1, ha2⟩
    obtain ⟨d₁, d₂, hne12, hd1, hd2⟩ := hnot_in_ind
    have hex_d : ∃ d : G.edgeSet, d ∉ inducedEdges G S₀ ∧
        edgeVertices G (minClosedEdges G d) ≠ Set.univ := by
      by_cases hv1 : edgeVertices G (minClosedEdges G d₁) = Set.univ
      · exact ⟨d₂, hd2, fun hv2 ↦ edgeVertices_minClosedEdges_ne_of_ne hne12 (hv1.trans hv2.symm)⟩
      · exact ⟨d₁, hd1, hv1⟩
    obtain ⟨d, hd_not, hd_univ⟩ := hex_d
    have hV_eq := huniq _ (isProperConnectedModule_edgeVertices hd_univ)
    exact hd_not fun v hv ↦ hV_eq ▸ ⟨d, self_mem_minClosedEdges d, hv⟩

/-- Finite-graph cardinality version of
`isUniquelyQTColorable_iff_existsUnique_isProperConnectedModule`, with
`2 ≤ S.ncard ≤ Nat.card V - 1`. -/
theorem isUniquelyQTColorable_iff_existsUnique_connected_module_ncard [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    IsUniquelyQTColorable G ↔
      ∃! S : Set V, (G.induce S).Connected ∧ 2 ≤ S.ncard ∧ S.ncard ≤ Nat.card V - 1 ∧
        G.IsModule S := by
  rw [isUniquelyQTColorable_iff_existsUnique_isProperConnectedModule hG]
  simp only [isProperConnectedModule_iff_finite_ncard]

end Classifications

/-! ### 4. Infinite Family of Uniquely QT-Colourable Graphs (Lines 785–797) -/

section InfiniteUniqueFamily

/-- Graph on `Fin (k + 2)` formed by taking the path `P_k` on `0, ..., k - 1` (`w₀, ..., w_{k-1}`)
and adjoining vertices `u = k` and `v = k + 1` together with edges `uv`, `uw₀`, and `vw₀`. For
`2 ≤ k`, this graph is connected and uniquely quasi-transitively `2`-edge-colourable. -/
@[expose] def uniqueQTPathTriangle (k : ℕ) : SimpleGraph (Fin (k + 2)) where
  Adj a b :=
    (a.1 < k ∧ b.1 < k ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
    ((a.1 = k ∨ a.1 = k + 1) ∧ b.1 = 0 ∧ 0 < k) ∨
    ((b.1 = k ∨ b.1 = k + 1) ∧ a.1 = 0 ∧ 0 < k) ∨
    (a.1 = k ∧ b.1 = k + 1) ∨
    (a.1 = k + 1 ∧ b.1 = k)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hk⟩ | ⟨hb, ha, hk⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hk⟩))
    · exact Or.inr (Or.inl ⟨hb, ha, hk⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, ha⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩)))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

/-- Adjacency characterization in `uniqueQTPathTriangle k`. -/
@[simp, grind =] theorem uniqueQTPathTriangle_adj {k : ℕ} {a b : Fin (k + 2)} :
    (uniqueQTPathTriangle k).Adj a b ↔
      (a.1 < k ∧ b.1 < k ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      ((a.1 = k ∨ a.1 = k + 1) ∧ b.1 = 0 ∧ 0 < k) ∨
      ((b.1 = k ∨ b.1 = k + 1) ∧ a.1 = 0 ∧ 0 < k) ∨
      (a.1 = k ∧ b.1 = k + 1) ∨
      (a.1 = k + 1 ∧ b.1 = k) := .rfl

/-- Canonical vertex `u = k` in `uniqueQTPathTriangle k`. -/
@[expose] def uqtU (k : ℕ) : Fin (k + 2) := ⟨k, by omega⟩
/-- Canonical vertex `v = k + 1` in `uniqueQTPathTriangle k`. -/
@[expose] def uqtV (k : ℕ) : Fin (k + 2) := ⟨k + 1, by omega⟩
/-- Canonical path vertex `w_i` (`i < k`) in `uniqueQTPathTriangle k`. -/
@[expose] def uqtW (k i : ℕ) (hi : i < k) : Fin (k + 2) := ⟨i, by omega⟩

private lemma uqt_adj_uv (k : ℕ) : (uniqueQTPathTriangle k).Adj (uqtU k) (uqtV k) := by
  simp [uqtU, uqtV]
private lemma uqt_adj_u0 {k : ℕ} (hk : 1 ≤ k) :
    (uniqueQTPathTriangle k).Adj (uqtU k) (uqtW k 0 hk) := by
  have hk0 : 0 < k := hk; simp [uqtU, uqtW, hk0]
private lemma uqt_adj_v0 {k : ℕ} (hk : 1 ≤ k) :
    (uniqueQTPathTriangle k).Adj (uqtV k) (uqtW k 0 hk) := by
  have hk0 : 0 < k := hk; simp [uqtV, uqtW, hk0]
private lemma uqt_adj_succ {k i : ℕ} (hi : i + 1 < k) :
    (uniqueQTPathTriangle k).Adj (uqtW k i (by omega)) (uqtW k (i + 1) hi) := by
  simp [uqtW]; omega

/-- For `1 ≤ k`, `uniqueQTPathTriangle k` is connected. -/
theorem connected_uniqueQTPathTriangle {k : ℕ} (hk : 1 ≤ k) :
    (uniqueQTPathTriangle k).Connected := by
  let w0 : Fin (k + 2) := uqtW k 0 hk
  have hreach_w : ∀ (i : ℕ) (hi : i < k), (uniqueQTPathTriangle k).Reachable w0 (uqtW k i hi) := by
    intro i; induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl w0
    | succ i ih => intro hi; exact (ih (by omega)).trans (uqt_adj_succ hi).reachable
  have hreach_all : ∀ x : Fin (k + 2), (uniqueQTPathTriangle k).Reachable w0 x := by
    intro x; rcases Nat.lt_trichotomy x.1 k with hlt | heq | hgt
    · exact hreach_w x.1 hlt
    · exact (Fin.ext heq : x = uqtU k) ▸ (uqt_adj_u0 hk).symm.reachable
    · have hxv : x = uqtV k := Fin.ext (by have := x.isLt; simp [uqtV]; omega)
      exact hxv ▸ (uqt_adj_v0 hk).symm.reachable
  exact { preconnected := fun x y ↦ (hreach_all x).symm.trans (hreach_all y), nonempty := ⟨w0⟩ }

/-- The pair `{uqtU k, uqtV k}` (`{k, k + 1}`) is a proper connected module of
`uniqueQTPathTriangle k` for every `k ≥ 1`. -/
theorem isProperConnectedModule_uniqueQTPathTriangle_uv {k : ℕ} (hk : 1 ≤ k) :
    IsProperConnectedModule (uniqueQTPathTriangle k) {uqtU k, uqtV k} := by
  let S : Set (Fin (k + 2)) := {uqtU k, uqtV k}
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hw0 : uqtW k 0 hk ∈ S := by change uqtW k 0 hk ∈ {uqtU k, uqtV k}; rw [heq]; trivial
    rcases hw0 with h | h <;> simp [uqtW, uqtU, uqtV] at h; omega
  · refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨uqtU k, Set.mem_insert _ _⟩⟩ }
    have hreach : ∀ x : S, (uniqueQTPathTriangle k |>.induce S).Reachable
        ⟨uqtU k, Set.mem_insert _ _⟩ x := by
      rintro ⟨x, rfl | rfl⟩
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (G := uniqueQTPathTriangle k |>.induce S) (uqt_adj_uv k)
    exact (hreach a).symm.trans (hreach b)
  · exact ⟨uqtU k, Set.mem_insert _ _, uqtV k, Set.mem_insert_of_mem _ rfl,
      Fin.ne_of_val_ne (by simp [uqtU, uqtV])⟩
  · rw [SimpleGraph.isModule_iff_forall_or_forall_not]
    intro z hz
    have hzk : z.1 < k := by
      have := z.isLt; by_contra hge
      rcases (by omega : z.1 = k ∨ z.1 = k + 1) with h | h
      · exact hz (Or.inl (Fin.ext h))
      · exact hz (Or.inr (Fin.ext h))
    by_cases hz0 : z.1 = 0
    · refine Or.inl fun x hx ↦ ?_
      have hz_eq : z = uqtW k 0 hk := Fin.ext hz0
      rcases hx with rfl | rfl
      · exact hz_eq ▸ (uqt_adj_u0 hk).symm
      · exact hz_eq ▸ (uqt_adj_v0 hk).symm
    · refine Or.inr fun x hx hadj ↦ ?_
      rcases hx with rfl | rfl <;>
        simp only [uniqueQTPathTriangle_adj, uqtU, uqtV] at hadj <;> omega

/-- For every `k ≥ 2`, `uniqueQTPathTriangle k` has
`ColorEquivClass (uniqueQTPathTriangle k) ≃ Bool`. -/
def uniqueQTPathTriangleColorEquivBool {k : ℕ} (hk : 2 ≤ k) :
    ColorEquivClass (uniqueQTPathTriangle k) ≃ Bool := by
  let G := uniqueQTPathTriangle k
  let hk1 : 1 ≤ k := by omega
  let e_uv : G.edgeSet := ⟨s(uqtU k, uqtV k), uqt_adj_uv k⟩
  let e_u0 : G.edgeSet := ⟨s(uqtU k, uqtW k 0 hk1), uqt_adj_u0 hk1⟩
  have hS_uv_sub : minClosedEdges G e_uv ⊆ inducedEdges G {uqtU k, uqtV k} :=
    minClosedEdges_subset_inducedEdges_of_isModule
      (isProperConnectedModule_uniqueQTPathTriangle_uv hk1).isModule
      ((mem_inducedEdges_mk_iff _).mpr ⟨Or.inl rfl, Or.inr rfl⟩)
  have hS_uv_eq : minClosedEdges G e_uv = {e_uv} := by
    refine Set.Subset.antisymm (fun d hd ↦ ?_)
      (Set.singleton_subset_iff.mpr (self_mem_minClosedEdges _))
    rcases d with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
    obtain ⟨ha, hb⟩ := (mem_inducedEdges_mk_iff hz).mp (hS_uv_sub hd)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.loopless.irrefl _ hz).elim
    · rfl
    · exact Subtype.ext Sym2.eq_swap
    · exact (G.loopless.irrefl _ hz).elim
  have h01_adj : G.Adj (uqtW k 0 hk1) (uqtW k 1 hk) := uqt_adj_succ hk
  let e_01 : G.edgeSet := ⟨s(uqtW k 0 hk1, uqtW k 1 hk), h01_adj⟩
  have he_01_mem : e_01 ∈ minClosedEdges G e_u0 := by
    by_contra hnot
    exact (minClosedEdges_mem_closedEdgeFamily G e_u0).2 e_01 hnot e_u0
      (self_mem_minClosedEdges e_u0)
      (formsInducedP3_symm ((formsInducedP3_mk_iff (uqt_adj_u0 hk1) h01_adj).mpr
        ⟨Fin.ne_of_val_ne (by simp [uqtU, uqtW]; omega),
          by simp only [uniqueQTPathTriangle_adj, uqtU, uqtW]; omega⟩))
  have he_v0_mem : (⟨s(uqtV k, uqtW k 0 hk1), uqt_adj_v0 hk1⟩ : G.edgeSet) ∈
      minClosedEdges G e_u0 := by
    by_contra hnot
    exact (minClosedEdges_mem_closedEdgeFamily G e_u0).2 _ hnot e_01 he_01_mem
      ((formsInducedP3_mk_iff (uqt_adj_v0 hk1) h01_adj).mpr
        ⟨Fin.ne_of_val_ne (by simp [uqtV, uqtW]; omega),
          by simp only [uniqueQTPathTriangle_adj, uqtV, uqtW]; omega⟩)
  have hpath_mem : ∀ (i : ℕ) (hi : i + 1 < k),
      (⟨s(uqtW k i (by omega), uqtW k (i + 1) hi), uqt_adj_succ hi⟩ : G.edgeSet) ∈
        minClosedEdges G e_u0 := by
    intro i; induction i with
    | zero => intro _; exact he_01_mem
    | succ j ih =>
      intro hj; have hj1 : j + 1 < k := by omega
      by_contra hnot
      exact (minClosedEdges_mem_closedEdgeFamily G e_u0).2 _ hnot _ (ih hj1)
        (formsInducedP3_symm ((formsInducedP3_mk_iff (uqt_adj_succ hj1) (uqt_adj_succ hj)).mpr
          ⟨Fin.ne_of_val_ne (by simp [uqtW]; omega),
            by simp only [uniqueQTPathTriangle_adj, uqtW]; omega⟩))
  have mk_eq : ∀ {a b a' b' : Fin (k + 2)} {hab : G.Adj a b} {ha'b' : G.Adj a' b'},
      a.1 = a'.1 → b.1 = b'.1 → (⟨s(a, b), hab⟩ : G.edgeSet) = ⟨s(a', b'), ha'b'⟩ := by
    intro a b a' b' _ _ ha hb; obtain rfl := Fin.ext ha; obtain rfl := Fin.ext hb; rfl
  have mk_eq_swap : ∀ {a b a' b' : Fin (k + 2)} {hab : G.Adj a b} {ha'b' : G.Adj a' b'},
      a.1 = b'.1 → b.1 = a'.1 → (⟨s(a, b), hab⟩ : G.edgeSet) = ⟨s(a', b'), ha'b'⟩ := by
    intro a b a' b' _ _ ha hb; obtain rfl := Fin.ext ha; obtain rfl := Fin.ext hb
    exact Subtype.ext Sym2.eq_swap
  have hmem_all : ∀ d : G.edgeSet, d = e_uv ∨ d ∈ minClosedEdges G e_u0 := fun d ↦ by
    rcases d with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
    rcases (hz : G.Adj a b) with ⟨ha, hb, hstep⟩ | ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hstep with h1 | h2
      · exact Or.inr ((mk_eq (a' := uqtW k a.1 ha) (b' := uqtW k (a.1 + 1) (h1 ▸ hb)) rfl
          h1.symm) ▸ hpath_mem a.1 (h1 ▸ hb))
      · exact Or.inr ((mk_eq_swap (a' := uqtW k b.1 hb) (b' := uqtW k (b.1 + 1) (h2 ▸ ha)) h2.symm
          rfl) ▸ hpath_mem b.1 (h2 ▸ ha))
    · rcases ha with ha | ha <;>
        [exact Or.inr ((mk_eq (a' := uqtU k) (b' := uqtW k 0 hk1) ha hb) ▸
          self_mem_minClosedEdges e_u0);
         exact Or.inr ((mk_eq (a' := uqtV k) (b' := uqtW k 0 hk1) ha hb) ▸ he_v0_mem)]
    · rcases hb with hb | hb <;>
        [exact Or.inr ((mk_eq_swap (a' := uqtU k) (b' := uqtW k 0 hk1) ha hb) ▸
          self_mem_minClosedEdges e_u0);
         exact Or.inr ((mk_eq_swap (a' := uqtV k) (b' := uqtW k 0 hk1) ha hb) ▸ he_v0_mem)]
    · exact Or.inl (mk_eq ha hb)
    · exact Or.inl (mk_eq_swap ha hb)
  have he_uv_not_u0 : e_uv ∉ minClosedEdges G e_u0 := fun hmem ↦ by
    have he_u0_in : e_u0 ∈ minClosedEdges G e_uv :=
      (minClosedEdges_eq_iff_mem.mpr hmem) ▸ self_mem_minClosedEdges e_u0
    rw [hS_uv_eq, Set.mem_singleton_iff] at he_u0_in
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he_u0_in) with ⟨_, hwv⟩ | ⟨huv', _⟩
    · have : (0 : ℕ) = k + 1 := congrArg Fin.val hwv; omega
    · have : k = k + 1 := congrArg Fin.val huv'; omega
  refine
    { toFun := Quotient.lift (fun d ↦ decide (d = e_uv)) fun d₁ d₂ hrel ↦ ?_
      invFun := fun b ↦ if b then Quotient.mk (colorSameSetoid G) e_uv else
        Quotient.mk (colorSameSetoid G) e_u0
      left_inv := fun q ↦ ?_
      right_inv := fun b ↦ ?_ }
  · have hm : d₂ ∈ minClosedEdges G d₁ := colorSameRel_iff_mem_minClosedEdges.mp hrel
    rcases hmem_all d₁ with rfl | hd1 <;> rcases hmem_all d₂ with rfl | hd2
    · rfl
    · rw [hS_uv_eq, Set.mem_singleton_iff] at hm; exact (he_uv_not_u0 (hm ▸ hd2)).elim
    · have heq := (minClosedEdges_eq_iff_mem.mpr hm).trans (minClosedEdges_eq_iff_mem.mpr hd1)
      exact (he_uv_not_u0 (minClosedEdges_eq_iff_mem.mp heq)).elim
    · have heq1 : d₁ ≠ e_uv := fun heq ↦ he_uv_not_u0 (heq ▸ hd1)
      have heq2 : d₂ ≠ e_uv := fun heq ↦ he_uv_not_u0 (heq ▸ hd2)
      simp [heq1, heq2]
  · induction q using Quotient.inductionOn with | h d =>
    change (if decide (d = e_uv) then Quotient.mk (colorSameSetoid G) e_uv else
      Quotient.mk (colorSameSetoid G) e_u0) = Quotient.mk (colorSameSetoid G) d
    rcases hmem_all d with rfl | hd
    · simp
    · have hne : d ≠ e_uv := fun heq ↦ he_uv_not_u0 (heq ▸ hd)
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Quotient.sound
        (show ColorSameRel G e_u0 d from colorSameRel_iff_mem_minClosedEdges.mpr hd)
  · cases b
    · have hne : e_u0 ≠ e_uv := fun heq ↦ he_uv_not_u0 (heq ▸ self_mem_minClosedEdges e_u0)
      change Quotient.lift (fun d ↦ decide (d = e_uv)) _ (Quotient.mk (colorSameSetoid G) e_u0) =
        false
      rw [Quotient.lift_mk]; simp [hne]
    · change Quotient.lift (fun d ↦ decide (d = e_uv)) _ (Quotient.mk (colorSameSetoid G) e_uv) =
        true
      rw [Quotient.lift_mk]; simp

/-- For every `k ≥ 2`, `uniqueQTPathTriangle k` is uniquely quasi-transitively `2`-edge-colourable.
-/
theorem isUniquelyQTColorable_uniqueQTPathTriangle {k : ℕ} (hk : 2 ≤ k) :
    IsUniquelyQTColorable (uniqueQTPathTriangle k) := by
  rw [isUniquelyQTColorable_iff_card_colorEquivClass_eq_two,
    Nat.card_congr (uniqueQTPathTriangleColorEquivBool hk), Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- For every `k ≥ 2`, `uniqueQTPathTriangle k` admits a unique proper connected module. -/
theorem existsUnique_isProperConnectedModule_uniqueQTPathTriangle {k : ℕ} (hk : 2 ≤ k) :
    ∃! S : Set (Fin (k + 2)), IsProperConnectedModule (uniqueQTPathTriangle k) S :=
  (isUniquelyQTColorable_iff_existsUnique_isProperConnectedModule
    (connected_uniqueQTPathTriangle (by omega))).mp (isUniquelyQTColorable_uniqueQTPathTriangle hk)

/-- The unique proper connected module of `uniqueQTPathTriangle k` (`k ≥ 2`) is `{uqtU k, uqtV k}`.
-/
theorem unique_properConnectedModule_uniqueQTPathTriangle_eq {k : ℕ} (hk : 2 ≤ k)
    {S : Set (Fin (k + 2))} (hS : IsProperConnectedModule (uniqueQTPathTriangle k) S) :
    S = {uqtU k, uqtV k} :=
  (existsUnique_isProperConnectedModule_uniqueQTPathTriangle hk).unique hS
    (isProperConnectedModule_uniqueQTPathTriangle_uv (by omega))

end InfiniteUniqueFamily

/-! ### 5. Trivial Colourability of `G[S_e]`, Shortest Paths, and Exclusive Vertices
(`thm:ECnotcolourable`, `thm:pathsingleEC`, `cor:twopendants`) -/

section SubgraphsPathsAndExclusiveVertices

variable {V : Type*}

private def toEdgeSubgraphEdge {G : SimpleGraph V} {S : Set G.edgeSet}
    (d : G.edgeSet) (hd : d ∈ S) : (edgeSubgraph G S).edgeSet :=
  ⟨d.1.attachWith (fun v hv ↦ ⟨d, hd, hv⟩), by
    rcases d with ⟨z, hz⟩; induction z using Sym2.ind; exact ⟨hz, hd⟩⟩

private theorem formsInducedP3_toEdgeSubgraphEdge {G : SimpleGraph V} {e d s : G.edgeSet}
    (hd : d ∈ minClosedEdges G e) (hs : s ∈ minClosedEdges G e) (hp3 : FormsInducedP3 G d s) :
    FormsInducedP3 (edgeSubgraph G (minClosedEdges G e))
      (toEdgeSubgraphEdge d hd) (toEdgeSubgraphEdge s hs) := by
  obtain ⟨x, y, z, hxz, hnadj, hxy, hyz, rfl, rfl⟩ := hp3
  exact ⟨⟨x, mem_edgeVertices_left hd⟩, ⟨y, mem_edgeVertices_right hd⟩,
    ⟨z, mem_edgeVertices_right hs⟩, fun heq ↦ hxz (congrArg Subtype.val heq),
    fun ⟨hxz', _⟩ ↦ hnadj hxz', ⟨hxy, hd⟩, ⟨hyz, hs⟩, rfl, rfl⟩

/-- Induced `P₃` relations inside an equivalence class `S_e` transfer directly to the edge
subgraph `edgeSubgraph G (minClosedEdges G e)`. -/
theorem formsInducedP3_edgeSubgraph_minClosedEdges {G : SimpleGraph V} {e d s : G.edgeSet}
    (hd : d ∈ minClosedEdges G e) (hs : s ∈ minClosedEdges G e) (hp3 : FormsInducedP3 G d s) :
    ∃ (d' s' : (edgeSubgraph G (minClosedEdges G e)).edgeSet),
      d'.1.map Subtype.val = d.1 ∧ s'.1.map Subtype.val = s.1 ∧
        FormsInducedP3 (edgeSubgraph G (minClosedEdges G e)) d' s' :=
  ⟨toEdgeSubgraphEdge d hd, toEdgeSubgraphEdge s hs,
    by rcases d with ⟨z, _⟩; induction z using Sym2.ind; rfl,
    by rcases s with ⟨z, _⟩; induction z using Sym2.ind; rfl,
    formsInducedP3_toEdgeSubgraphEdge hd hs hp3⟩

/-- Every quasi-transitive `2`-edge-colouring of `G[S_e]` (`edgeSubgraph G (minClosedEdges G e)`)
is trivial (monochromatic). -/
theorem isTrivialColoring_edgeSubgraph_minClosedEdges {G : SimpleGraph V} (e : G.edgeSet)
    {c : (edgeSubgraph G (minClosedEdges G e)).EdgeLabeling Bool}
    (hc : IsQuasiTransitiveColoring (edgeSubgraph G (minClosedEdges G e)) c) :
    IsTrivialColoring (edgeSubgraph G (minClosedEdges G e)) c := by
  let H := edgeSubgraph G (minClosedEdges G e)
  let e' : H.edgeSet := toEdgeSubgraphEdge e (self_mem_minClosedEdges e)
  let S₁ : Set G.edgeSet :=
    {d : G.edgeSet | ∃ hd : d ∈ minClosedEdges G e, c (toEdgeSubgraphEdge d hd) = c e'}
  have hS₁ : S₁ ∈ closedEdgeFamily G e := by
    refine ⟨⟨self_mem_minClosedEdges e, rfl⟩, fun d hd s hs hp3 ↦ ?_⟩
    obtain ⟨hs_mem, hcs⟩ := hs
    have hd_mem : d ∈ minClosedEdges G e := by
      by_contra hd_not
      exact (minClosedEdges_mem_closedEdgeFamily G e).2 d hd_not s hs_mem hp3
    exact hd ⟨hd_mem,
      (hc.eq_of_formsInducedP3 (formsInducedP3_toEdgeSubgraphEdge hd_mem hs_mem hp3)).trans hcs⟩
  have hsub : minClosedEdges G e ⊆ S₁ := minClosedEdges_subset hS₁
  have hconst : ∀ d' : H.edgeSet, c d' = c e' := fun d' ↦ by
    rcases d' with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
    obtain ⟨_, hc_eq⟩ := hsub hz.2
    exact (congrArg c (rfl : (⟨s(a, b), hz⟩ : H.edgeSet) =
      toEdgeSubgraphEdge ⟨s(a.1, b.1), hz.1⟩ hz.2)).trans hc_eq
  intro d₁ d₂; exact (hconst d₁).trans (hconst d₂).symm

/-- For every equivalence class `S_e` of `G`, the edge-induced subgraph `G[S_e]`
(`edgeSubgraph G (minClosedEdges G e)`) is not properly quasi-transitively `2`-edge-colourable. -/
theorem not_isProperlyQTColorable_edgeSubgraph_minClosedEdges (G : SimpleGraph V) (e : G.edgeSet) :
    ¬ IsProperlyQTColorable (edgeSubgraph G (minClosedEdges G e)) := by
  rintro ⟨c, hc, hnt⟩; exact hnt (isTrivialColoring_edgeSubgraph_minClosedEdges e hc)

private theorem minClosedEdges_eq_of_mem_edges_of_forall_le {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y), (∀ q : G.Walk x y, p.length ≤ q.length) →
      ∀ ⦃d₁ d₂ : Sym2 V⦄ (hd₁ : d₁ ∈ p.edges) (hd₂ : d₂ ∈ p.edges),
        minClosedEdges G ⟨d₁, p.edges_subset_edgeSet hd₁⟩ =
          minClosedEdges G ⟨d₂, p.edges_subset_edgeSet hd₂⟩
  | _, _, .nil, _, _, _, hd₁, _ => by simp at hd₁
  | _, _, .cons huv .nil, _, d₁, d₂, hd₁, hd₂ => by
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hd₁ hd₂
    subst hd₁ hd₂; rfl
  | u, y, .cons (v := v) huv (.cons (v := w) hvw r), hmin, d₁, d₂, hd₁, hd₂ => by
    have htail_min : ∀ q : G.Walk v y, (SimpleGraph.Walk.cons hvw r).length ≤ q.length := fun q ↦ by
      have h := hmin (SimpleGraph.Walk.cons huv q); simp only [SimpleGraph.Walk.length_cons] at h ⊢
      omega
    have heq_first : minClosedEdges G ⟨s(u, v), huv⟩ = minClosedEdges G ⟨s(v, w), hvw⟩ := by
      by_contra hne
      have hshort := hmin (SimpleGraph.Walk.cons (adj_of_minClosedEdges_ne huv hvw hne) r)
      simp only [SimpleGraph.Walk.length_cons] at hshort; omega
    have ih := minClosedEdges_eq_of_mem_edges_of_forall_le (SimpleGraph.Walk.cons hvw r) htail_min
    have hall : ∀ ⦃d : Sym2 V⦄ (hd : d ∈ (SimpleGraph.Walk.cons huv
        (SimpleGraph.Walk.cons hvw r)).edges),
        minClosedEdges G ⟨d, (SimpleGraph.Walk.cons huv
          (SimpleGraph.Walk.cons hvw r)).edges_subset_edgeSet hd⟩ =
          minClosedEdges G ⟨s(v, w), hvw⟩ := fun d hd ↦ by
      rcases List.mem_cons.mp hd with rfl | hd_tail <;>
        [exact heq_first; exact ih hd_tail List.mem_cons_self]
    exact (hall hd₁).trans (hall hd₂).symm

/-- Every shortest walk (and in particular every shortest path) between `x` and `y` in `G` has all
of its edges in a single equivalence class of `\mathcal{C}_G`. -/
theorem minClosedEdges_eq_of_mem_edges_of_length_eq_dist {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.length = G.dist x y) ⦃d₁ d₂ : Sym2 V⦄
    (hd₁ : d₁ ∈ p.edges) (hd₂ : d₂ ∈ p.edges) :
    minClosedEdges G ⟨d₁, p.edges_subset_edgeSet hd₁⟩ =
      minClosedEdges G ⟨d₂, p.edges_subset_edgeSet hd₂⟩ :=
  minClosedEdges_eq_of_mem_edges_of_forall_le p (fun q ↦ hp ▸ SimpleGraph.dist_le q) hd₁ hd₂

/-- `ColorSameRel` phrasing of `minClosedEdges_eq_of_mem_edges_of_length_eq_dist` for shortest
walks and paths. -/
theorem colorSameRel_of_mem_edges_of_length_eq_dist {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.length = G.dist x y)
    ⦃d₁ d₂ : Sym2 V⦄ (hd₁ : d₁ ∈ p.edges) (hd₂ : d₂ ∈ p.edges) :
    ColorSameRel G ⟨d₁, p.edges_subset_edgeSet hd₁⟩ ⟨d₂, p.edges_subset_edgeSet hd₂⟩ := by
  rw [colorSameRel_iff_mem_minClosedEdges, minClosedEdges_eq_of_mem_edges_of_length_eq_dist p hp
    hd₁ hd₂]
  exact self_mem_minClosedEdges _

/-- The vertex set `V(S_e)` associated to a `\mathcal{C}_G`-equivalence class
`q : ColorEquivClass G`. -/
@[expose] def classVertices (G : SimpleGraph V) : ColorEquivClass G → Set V :=
  Quotient.lift (fun e ↦ edgeVertices G (minClosedEdges G e)) fun _ _ hef ↦ by
    rw [minClosedEdges_eq_iff_mem.mpr (colorSameRel_iff_mem_minClosedEdges.mp hef)]
/-- Evaluating `classVertices G` on `[e]` returns `edgeVertices G (minClosedEdges G e)`. -/
@[simp, grind =] theorem classVertices_mk (G : SimpleGraph V) (e : G.edgeSet) :
    classVertices G (Quotient.mk (colorSameSetoid G) e) =
      edgeVertices G (minClosedEdges G e) := rfl

/-- An equivalence class `q : ColorEquivClass G` *has an exclusive vertex* if some vertex `v` lies
in `classVertices G q` and in no other equivalence class's vertex set. -/
@[expose] def HasExclusiveVertex (G : SimpleGraph V) (q : ColorEquivClass G) : Prop :=
  ∃ v : V, v ∈ classVertices G q ∧ ∀ q' : ColorEquivClass G, v ∈ classVertices G q' → q' = q
/-- Definitional unfolding of `HasExclusiveVertex`. -/
lemma hasExclusiveVertex_def (G : SimpleGraph V) (q : ColorEquivClass G) :
    HasExclusiveVertex G q =
      (∃ v : V, v ∈ classVertices G q ∧
        ∀ q' : ColorEquivClass G, v ∈ classVertices G q' → q' = q) := rfl
/-- Logical characterization of `HasExclusiveVertex`. -/
@[grind =] theorem hasExclusiveVertex_iff {G : SimpleGraph V} {q : ColorEquivClass G} :
    HasExclusiveVertex G q ↔
      ∃ v : V, v ∈ classVertices G q ∧ ∀ q' : ColorEquivClass G, v ∈ classVertices G q' → q' = q :=
  .rfl

/-- In a connected graph `G`, at most one equivalence class of `\mathcal{C}_G` contains a vertex
that is not an endpoint of any edge in any other equivalence class. -/
theorem subsingleton_hasExclusiveVertex_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    {q : ColorEquivClass G | HasExclusiveVertex G q}.Subsingleton := by
  rintro q₁ ⟨v₁, hv₁_mem, hv₁_uniq⟩ q₂ ⟨v₂, hv₂_mem, hv₂_uniq⟩
  by_cases heq : v₁ = v₂
  · subst heq; exact (hv₁_uniq q₂ hv₂_mem).symm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v₁ v₂
    have hfirst : ∃ (w₁ : V) (_ : G.Adj v₁ w₁), s(v₁, w₁) ∈ p.edges := by
      cases p with
      | nil => exact (heq rfl).elim
      | @cons _ w₁ _ h₁ _ => exact ⟨w₁, h₁, List.mem_cons_self⟩
    have hlast : ∃ (w₂ : V) (_ : G.Adj v₂ w₂), s(v₂, w₂) ∈ p.edges := by
      have aux : ∀ (q : G.Walk v₂ v₁), q = p.reverse →
          ∃ (w₂ : V) (_ : G.Adj v₂ w₂), s(v₂, w₂) ∈ p.edges
        | .nil, _ => (heq rfl).elim
        | .cons (v := w₂) h₂ _, hq => ⟨w₂, h₂, by
            have hm : s(v₂, w₂) ∈ p.reverse.edges := by rw [← hq]; exact List.mem_cons_self
            simpa [SimpleGraph.Walk.edges_reverse] using hm⟩
      exact aux p.reverse rfl
    obtain ⟨w₁, _, hd₁⟩ := hfirst; obtain ⟨w₂, _, hd₂⟩ := hlast
    have hq₁ : Quotient.mk (colorSameSetoid G) ⟨s(v₁, w₁), p.edges_subset_edgeSet hd₁⟩ = q₁ :=
      hv₁_uniq _ (by rw [classVertices_mk]; exact mem_edgeVertices_left (self_mem_minClosedEdges _))
    have hq₂ : Quotient.mk (colorSameSetoid G) ⟨s(v₂, w₂), p.edges_subset_edgeSet hd₂⟩ = q₂ :=
      hv₂_uniq _ (by rw [classVertices_mk]; exact mem_edgeVertices_left (self_mem_minClosedEdges _))
    exact hq₁.symm.trans ((Quotient.sound
      (colorSameRel_of_mem_edges_of_length_eq_dist p hp hd₁ hd₂)).trans hq₂)

/-- Cardinality phrasing of `subsingleton_hasExclusiveVertex_of_connected`: at most one equivalence
class has an exclusive vertex. -/
theorem ncard_hasExclusiveVertex_le_one {G : SimpleGraph V} (hG : G.Connected) :
    {q : ColorEquivClass G | HasExclusiveVertex G q}.ncard ≤ 1 := by
  have hsub := subsingleton_hasExclusiveVertex_of_connected hG
  rcases hsub.eq_empty_or_singleton with h | ⟨a, h⟩ <;> simp [h]

end SubgraphsPathsAndExclusiveVertices

end Papers.arxiv_2105_08676

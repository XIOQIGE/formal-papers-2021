module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Saucan, "Hypernetworks: From Posets to
   Geometry", arXiv:2101.06429, https://arxiv.org/abs/2101.06429. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph

import Mathlib.Tactic.FinCases

/-!
# Hypernetworks, Hypernode Cliques, and Associated Clique Complexes

Formalization of Section 2.1 ("Hypernetworks") of Emil Saucan, *Hypernetworks: From Posets to
Geometry* (`arXiv:2101.06429`).

A hypernetwork is modeled on canonical `MultiHypergraph` and `Hypergraph` carriers: a finite base
vertex set `baseVerts : Finset α`, an edge-indexed connecting multi-hypergraph
`hypergraph : MultiHypergraph ι E` on hypernode indices `ι`, and a hypernode assignment
`nodeSet : ι → Finset α` sending each hypernode `i ∈ hypergraph.verts` to its subset of base
nodes inside `baseVerts`. We formalize the flattened base hypergraph, the complete-graph (`K_n`)
and standard-simplex view of each hypernode, the primal interaction graph and its Whitney clique
complex, and a concrete non-degenerate witness on `Fin 4`.

## Main declarations

- `Papers.arxiv_2101_06429.Hypernetwork`: hypernetwork carrier pairing base nodes, hypernode
  sets, and a connecting `MultiHypergraph`.
- `Papers.arxiv_2101_06429.Hypernetwork.toBaseHypergraph`: flattened `Hypergraph α` whose
  hyperedges comprise nonempty hypernodes and hyperedge unions.
- `Papers.arxiv_2101_06429.Hypernetwork.hypernodeGraph`,
  `Papers.arxiv_2101_06429.Hypernetwork.hypernodeSimplex`,
  `Papers.arxiv_2101_06429.Hypernetwork.hypernodeGraph_eq_oneSkeleton_hypernodeSimplex`:
  complete graph and `1`-skeleton simplex identification for each hypernode.
- `Papers.arxiv_2101_06429.Hypernetwork.primalGraph`,
  `Papers.arxiv_2101_06429.Hypernetwork.associatedComplex`,
  `Papers.arxiv_2101_06429.Hypernetwork.baseComplex`,
  `Papers.arxiv_2101_06429.Hypernetwork.supportedComplex`,
  `Papers.arxiv_2101_06429.Hypernetwork.hypernode_mem_associatedComplex`: primal graph,
  Whitney clique complex, finite vertex-restricted complex on `baseVerts`, and supported clique
  precomplex of a hypernetwork.
- `Papers.arxiv_2101_06429.Hypernetwork.sampleHypernetwork`: concrete non-degenerate hypernetwork
  on `Fin 4` with three hypernodes and two connecting hyperedges.

## Source correspondence

- `main.tex` (§2.1, lines 101–114):
  - Definition of hypernetwork (`\begin{defn}[Hypernetworks]`, lines 101–103):
    `Hypernetwork`, `Hypernetwork.toBaseHypergraph`, `Hypernetwork.primalGraph`,
    `Hypernetwork.associatedComplex`, `Hypernetwork.baseComplex`, `Hypernetwork.supportedComplex`.
  - Complete graph / 1-skeleton of standard simplex per hypernode (line 106):
    `Hypernetwork.hypernodeGraph`, `Hypernetwork.hypernodeSimplex`,
    `Hypernetwork.hypernodeGraph_eq_oneSkeleton_hypernodeSimplex`,
    `Hypernetwork.hypernodeGraph_eq_oneSkeleton_skeleton_one`,
    `Hypernetwork.hypernodeGraph_cliqueComplex`, `Hypernetwork.hypernode_mem_associatedComplex`.

## Formalization Notes

None (note: line 106 writes "standard $n$-simplex" for the full simplex on $n$ vertices, i.e.,
geometric dimension $n - 1$).
-/

@[expose] public section

namespace Papers.arxiv_2101_06429

open scoped Finset

/-- A finite *hypernetwork* over base nodes `α`, hypernode indices `ι`, and connecting hyperedge
indices `E`: a finite base vertex set `baseVerts`, a connecting `MultiHypergraph ι E`, and a
hypernode map `nodeSet : ι → Finset α` placing each active hypernode inside `baseVerts`. -/
@[ext]
structure Hypernetwork (α ι E : Type*) where
  /-- The ambient finite set of base nodes. -/
  baseVerts : Finset α
  /-- The connecting multi-hypergraph whose vertices are hypernodes and whose edges group
  hypernodes. -/
  hypergraph : MultiHypergraph ι E
  /-- The base-node set `V_i` belonging to each hypernode `i`. -/
  nodeSet : ι → Finset α
  /-- Every active hypernode's base-node set is contained in `baseVerts`. -/
  nodeSet_subset : ∀ ⦃i⦄, i ∈ hypergraph.verts → nodeSet i ⊆ baseVerts
  /-- Inactive hypernode indices carry no base nodes. -/
  nodeSet_eq_empty_of_notMem : ∀ ⦃i⦄, i ∉ hypergraph.verts → nodeSet i = ∅

namespace Hypernetwork

section Basic

variable {α ι E : Type*}

/-- The base-node set spanned by a connecting hyperedge `e : E` as the union of its incident
hypernode sets `V_i`. -/
noncomputable def edgeNodeFinset (H : Hypernetwork α ι E) (e : E) : Finset α := by
  classical exact (H.hypergraph.inc e).biUnion H.nodeSet

/-- Definitional unfolding of `edgeNodeFinset`. -/
lemma edgeNodeFinset_def (H : Hypernetwork α ι E) (e : E) :
    H.edgeNodeFinset e = by classical exact (H.hypergraph.inc e).biUnion H.nodeSet := rfl

/-- Membership characterization for `H.edgeNodeFinset e`. -/
@[simp, grind =]
theorem mem_edgeNodeFinset_iff (H : Hypernetwork α ι E) (e : E) (v : α) :
    v ∈ H.edgeNodeFinset e ↔ ∃ i ∈ H.hypergraph.inc e, v ∈ H.nodeSet i := by
  classical
  rw [edgeNodeFinset_def, Finset.mem_biUnion]

/-- Every base node in `H.edgeNodeFinset e` belongs to `H.baseVerts` when `e ∈ H.hypergraph.edges`.
-/
theorem edgeNodeFinset_subset_baseVerts {H : Hypernetwork α ι E} {e : E}
    (he : e ∈ H.hypergraph.edges) : H.edgeNodeFinset e ⊆ H.baseVerts := by
  intro v hv
  obtain ⟨i, hi, hvi⟩ := (mem_edgeNodeFinset_iff H e v).mp hv
  exact H.nodeSet_subset (H.hypergraph.inc_subset_verts he hi) hvi

/-- Flattens a hypernetwork `H` to a set-based `Hypergraph α` on `H.baseVerts`, whose hyperedges
are the nonempty hypernode sets `V_i` (`i ∈ H.hypergraph.verts`) together with the nonempty
hyperedge unions `edgeNodeFinset H e` (`e ∈ H.hypergraph.edges`). -/
def toBaseHypergraph (H : Hypernetwork α ι E) : Hypergraph α where
  vertexSet := (H.baseVerts : Set α)
  edgeSet :=
    {s : Set α | s.Nonempty ∧
      ((∃ i ∈ H.hypergraph.verts, (H.nodeSet i : Set α) = s) ∨
        ∃ e ∈ H.hypergraph.edges, (H.edgeNodeFinset e : Set α) = s)}
  subset_vertexSet_of_mem_edgeSet' s hs := by
    rcases hs.2 with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · exact Finset.coe_subset.mpr (H.nodeSet_subset hi)
    · exact Finset.coe_subset.mpr (H.edgeNodeFinset_subset_baseVerts he)

/-- Definitional unfolding of `H.toBaseHypergraph`. -/
lemma toBaseHypergraph_def (H : Hypernetwork α ι E) :
    H.toBaseHypergraph =
      { vertexSet := (H.baseVerts : Set α)
        edgeSet :=
          {s : Set α | s.Nonempty ∧
            ((∃ i ∈ H.hypergraph.verts, (H.nodeSet i : Set α) = s) ∨
              ∃ e ∈ H.hypergraph.edges, (H.edgeNodeFinset e : Set α) = s)}
        subset_vertexSet_of_mem_edgeSet' := by
          intro s hs
          rcases hs.2 with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
          · exact Finset.coe_subset.mpr (H.nodeSet_subset hi)
          · exact Finset.coe_subset.mpr (H.edgeNodeFinset_subset_baseVerts he) } := rfl

/-- The vertex set of `H.toBaseHypergraph` equals `(H.baseVerts : Set α)`. -/
@[simp, grind =]
theorem toBaseHypergraph_vertexSet (H : Hypernetwork α ι E) :
    H.toBaseHypergraph.vertexSet = (H.baseVerts : Set α) := rfl

/-- Membership characterization for hyperedges of `H.toBaseHypergraph`. -/
@[simp, grind =]
theorem mem_toBaseHypergraph_edgeSet_iff (H : Hypernetwork α ι E) (s : Set α) :
    s ∈ H.toBaseHypergraph.edgeSet ↔
      s.Nonempty ∧
        ((∃ i ∈ H.hypergraph.verts, (H.nodeSet i : Set α) = s) ∨
          ∃ e ∈ H.hypergraph.edges, (H.edgeNodeFinset e : Set α) = s) := Iff.rfl

/-- Every nonempty hypernode `H.nodeSet i` (`i ∈ H.hypergraph.verts`) is a hyperedge of
`H.toBaseHypergraph`. -/
theorem nodeSet_mem_toBaseHypergraph_edgeSet {H : Hypernetwork α ι E} {i : ι}
    (hi : i ∈ H.hypergraph.verts) (hne : (H.nodeSet i).Nonempty) :
    (H.nodeSet i : Set α) ∈ H.toBaseHypergraph.edgeSet :=
  ⟨Finset.coe_nonempty.mpr hne, Or.inl ⟨i, hi, rfl⟩⟩

/-- Every nonempty connecting hyperedge union `H.edgeNodeFinset e` (`e ∈ H.hypergraph.edges`) is
a hyperedge of `H.toBaseHypergraph`. -/
theorem edgeNodeFinset_mem_toBaseHypergraph_edgeSet {H : Hypernetwork α ι E} {e : E}
    (he : e ∈ H.hypergraph.edges) (hne : (H.edgeNodeFinset e).Nonempty) :
    (H.edgeNodeFinset e : Set α) ∈ H.toBaseHypergraph.edgeSet :=
  ⟨Finset.coe_nonempty.mpr hne, Or.inr ⟨e, he, rfl⟩⟩

/-- The complete graph `K_n` on the nodes of hypernode `i`. -/
def hypernodeGraph (H : Hypernetwork α ι E) (i : ι) : SimpleGraph (H.nodeSet i) := ⊤

/-- Definitional unfolding of `H.hypernodeGraph i`. -/
lemma hypernodeGraph_def (H : Hypernetwork α ι E) (i : ι) :
    H.hypernodeGraph i = (⊤ : SimpleGraph (H.nodeSet i)) := rfl

/-- The full abstract simplex on the nodes of hypernode `i`. -/
def hypernodeSimplex (H : Hypernetwork α ι E) (i : ι) :
    AbstractSimplicialComplex (H.nodeSet i) := ⊤

/-- Definitional unfolding of `H.hypernodeSimplex i`. -/
lemma hypernodeSimplex_def (H : Hypernetwork α ι E) (i : ι) :
    H.hypernodeSimplex i = (⊤ : AbstractSimplicialComplex (H.nodeSet i)) := rfl

/-- Each hypernode's complete graph equals the `1`-skeleton of its full simplex. -/
theorem hypernodeGraph_eq_oneSkeleton_hypernodeSimplex (H : Hypernetwork α ι E) (i : ι) :
    H.hypernodeGraph i = (H.hypernodeSimplex i).oneSkeleton := by
  rw [hypernodeGraph_def, hypernodeSimplex_def, AbstractSimplicialComplex.oneSkeleton_top]

/-- Each hypernode's complete graph equals the `1`-skeleton of the `1`-skeleton of its full
simplex (`1`-skeleton of the standard `(n - 1)`-simplex on `n = #(H.nodeSet i)` vertices). -/
theorem hypernodeGraph_eq_oneSkeleton_skeleton_one (H : Hypernetwork α ι E) (i : ι) :
    H.hypernodeGraph i = ((H.hypernodeSimplex i).skeleton 1).oneSkeleton := by
  rw [AbstractSimplicialComplex.oneSkeleton_skeleton _ (le_refl 1),
    hypernodeGraph_eq_oneSkeleton_hypernodeSimplex]

/-- The Whitney clique complex of each hypernode's complete graph recovers its full simplex. -/
@[simp]
theorem hypernodeGraph_cliqueComplex (H : Hypernetwork α ι E) (i : ι) :
    (H.hypernodeGraph i).cliqueComplex = H.hypernodeSimplex i := by
  rw [hypernodeGraph_def, hypernodeSimplex_def, SimpleGraph.cliqueComplex_top]

/-- The *primal graph* of `H`: its base-node Gaifman `2`-section `H.toBaseHypergraph.primalGraph`,
in which distinct base nodes are adjacent iff they lie in a common hypernode or hyperedge. -/
def primalGraph (H : Hypernetwork α ι E) : SimpleGraph α :=
  H.toBaseHypergraph.primalGraph

/-- Definitional unfolding of `H.primalGraph`. -/
lemma primalGraph_def (H : Hypernetwork α ι E) :
    H.primalGraph = H.toBaseHypergraph.primalGraph := rfl

/-- Adjacency in `H.primalGraph`. -/
@[simp, grind =]
theorem primalGraph_adj {H : Hypernetwork α ι E} {u v : α} :
    H.primalGraph.Adj u v ↔
      u ≠ v ∧ ∃ s ∈ H.toBaseHypergraph.edgeSet, u ∈ s ∧ v ∈ s := by
  rw [primalGraph_def, Hypergraph.primalGraph_adj]
  rfl

/-- The *associated simplicial complex* of `H`: the Whitney clique complex of `H.primalGraph`. -/
def associatedComplex (H : Hypernetwork α ι E) : AbstractSimplicialComplex α :=
  H.primalGraph.cliqueComplex

/-- Definitional unfolding of `H.associatedComplex`. -/
lemma associatedComplex_def (H : Hypernetwork α ι E) :
    H.associatedComplex = H.primalGraph.cliqueComplex := rfl

/-- The `1`-skeleton of `H.associatedComplex` recovers `H.primalGraph`. -/
@[simp]
theorem oneSkeleton_associatedComplex (H : Hypernetwork α ι E) :
    H.associatedComplex.oneSkeleton = H.primalGraph :=
  SimpleGraph.oneSkeleton_cliqueComplex H.primalGraph

/-- `H.associatedComplex` is a flag complex. -/
theorem isFlag_associatedComplex (H : Hypernetwork α ι E) : H.associatedComplex.IsFlag :=
  SimpleGraph.isFlag_cliqueComplex H.primalGraph

/-- Every nonempty subset of an active hypernode `H.nodeSet i` spans a simplex in
`H.associatedComplex`. -/
theorem hypernode_subset_mem_associatedComplex {H : Hypernetwork α ι E} {i : ι}
    (hi : i ∈ H.hypergraph.verts) {σ : Finset α} (hσne : σ.Nonempty)
    (hσ : σ ⊆ H.nodeSet i) : σ ∈ H.associatedComplex := by
  rw [associatedComplex_def, SimpleGraph.mem_cliqueComplex_iff]
  refine ⟨hσne, fun u hu v hv hne ↦ primalGraph_adj.mpr ⟨hne, (H.nodeSet i : Set α), ?_, ?_, ?_⟩⟩
  · exact nodeSet_mem_toBaseHypergraph_edgeSet hi
      ⟨u, Finset.mem_coe.mp (Finset.coe_subset.mpr hσ hu)⟩
  · exact Finset.coe_subset.mpr hσ hu
  · exact Finset.coe_subset.mpr hσ hv

/-- Every nonempty active hypernode `H.nodeSet i` is a face of `H.associatedComplex`. -/
theorem hypernode_mem_associatedComplex {H : Hypernetwork α ι E} {i : ι}
    (hi : i ∈ H.hypergraph.verts) (hne : (H.nodeSet i).Nonempty) :
    H.nodeSet i ∈ H.associatedComplex :=
  hypernode_subset_mem_associatedComplex hi hne Finset.Subset.rfl

/-- Every nonempty subset of an active connecting hyperedge union `H.edgeNodeFinset e` spans a
simplex in `H.associatedComplex`. -/
theorem edgeNodeFinset_subset_mem_associatedComplex {H : Hypernetwork α ι E} {e : E}
    (he : e ∈ H.hypergraph.edges) {σ : Finset α} (hσne : σ.Nonempty)
    (hσ : σ ⊆ H.edgeNodeFinset e) : σ ∈ H.associatedComplex := by
  rw [associatedComplex_def, SimpleGraph.mem_cliqueComplex_iff]
  refine ⟨hσne, fun u hu v hv hne ↦
    primalGraph_adj.mpr ⟨hne, (H.edgeNodeFinset e : Set α), ?_, ?_, ?_⟩⟩
  · exact edgeNodeFinset_mem_toBaseHypergraph_edgeSet he
      ⟨u, Finset.mem_coe.mp (Finset.coe_subset.mpr hσ hu)⟩
  · exact Finset.coe_subset.mpr hσ hu
  · exact Finset.coe_subset.mpr hσ hv

/-- The finite-vertex abstract simplicial complex of `H`, obtained by restricting
`H.associatedComplex` to the active base vertex subtype `H.baseVerts`. Even when `α` is infinite,
`H.baseComplex` is finite and excludes ambient vertices outside `H.baseVerts`. -/
def baseComplex (H : Hypernetwork α ι E) :
    AbstractSimplicialComplex (H.baseVerts : Set α) :=
  H.associatedComplex.restrict (H.baseVerts : Set α)

/-- Definitional unfolding of `H.baseComplex`. -/
lemma baseComplex_def (H : Hypernetwork α ι E) :
    H.baseComplex = H.associatedComplex.restrict (H.baseVerts : Set α) := rfl

/-- Membership characterization for `H.baseComplex` (without requiring `DecidableEq α`). -/
@[simp, grind =]
theorem mem_baseComplex_iff {H : Hypernetwork α ι E} {σ : Finset (H.baseVerts : Set α)} :
    σ ∈ H.baseComplex ↔
      σ.Nonempty ∧ H.primalGraph.IsClique (Subtype.val '' (σ : Set (H.baseVerts : Set α))) := by
  classical
  rw [baseComplex_def, AbstractSimplicialComplex.mem_restrict_iff, associatedComplex_def,
    SimpleGraph.mem_cliqueComplex_iff, Finset.image_nonempty, Finset.coe_image]

/-- `H.baseComplex` equals the Whitney clique complex of `H.primalGraph.induce H.baseVerts`. -/
theorem baseComplex_eq_induce_cliqueComplex (H : Hypernetwork α ι E) :
    H.baseComplex = (H.primalGraph.induce (H.baseVerts : Set α)).cliqueComplex := by
  rw [baseComplex_def, associatedComplex_def, SimpleGraph.restrict_cliqueComplex]

/-- `H.baseComplex` is always a flag complex. -/
theorem isFlag_baseComplex (H : Hypernetwork α ι E) : H.baseComplex.IsFlag := by
  rw [baseComplex_eq_induce_cliqueComplex]
  exact SimpleGraph.isFlag_cliqueComplex _

/-- `H.baseComplex` always has finitely many faces, regardless of whether `α` is finite. -/
theorem finite_faces_baseComplex (H : Hypernetwork α ι E) : H.baseComplex.faces.Finite := by
  classical
  have : Finite (H.baseVerts : Set α) := Finset.finite_toSet H.baseVerts
  exact Set.toFinite _

/-- The supported clique precomplex `H.supportedComplex` on `α`, retaining all nonempty cliques of
`H.primalGraph` whose vertices lie in `H.baseVerts`. -/
def supportedComplex (H : Hypernetwork α ι E) : PreAbstractSimplicialComplex α :=
  H.primalGraph.supportedCliqueComplex (H.baseVerts : Set α)

/-- Definitional unfolding of `H.supportedComplex`. -/
lemma supportedComplex_def (H : Hypernetwork α ι E) :
    H.supportedComplex = H.primalGraph.supportedCliqueComplex (H.baseVerts : Set α) := rfl

/-- Membership characterization for `H.supportedComplex`. -/
@[simp, grind =]
theorem mem_supportedComplex_iff {H : Hypernetwork α ι E} {σ : Finset α} :
    σ ∈ H.supportedComplex ↔
      σ.Nonempty ∧ (σ : Set α) ⊆ (H.baseVerts : Set α) ∧
        H.primalGraph.IsClique (σ : Set α) :=
  SimpleGraph.mem_supportedCliqueComplex_iff

/-- `H.supportedComplex` always has finitely many faces, regardless of whether `α` is finite. -/
theorem finite_faces_supportedComplex (H : Hypernetwork α ι E) :
    H.supportedComplex.faces.Finite := by
  have hsub : H.supportedComplex.faces ⊆ (H.baseVerts.powerset : Set (Finset α)) := by
    intro σ hσ
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr
      (Finset.coe_subset.mp (mem_supportedComplex_iff.mp hσ).2.1))
  exact (Finset.finite_toSet _).subset hsub

/-- Relabeling `H.baseComplex` into `α` via `Subtype.val` recovers `H.supportedComplex`. -/
theorem baseComplex_map_eq_supportedComplex [DecidableEq α] (H : Hypernetwork α ι E) :
    H.baseComplex.toPreAbstractSimplicialComplex.map Subtype.val = H.supportedComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_supportedComplex_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_baseComplex_iff] at hτ
    refine ⟨hτ.1.image _, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact y.2
    · simpa only [Finset.coe_image] using hτ.2
  · rintro ⟨hσne, hσS, hσcl⟩
    let τ : Finset (H.baseVerts : Set α) := σ.subtype fun x ↦ x ∈ (H.baseVerts : Set α)
    have himg : τ.image Subtype.val = σ := by
      simpa only [τ, Finset.map_eq_image, Function.Embedding.coe_subtype] using
        Finset.subtype_map_of_mem hσS
    refine ⟨τ, ?_, himg⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_baseComplex_iff,
      ← Finset.coe_image, himg]
    exact ⟨Finset.image_nonempty.mp (himg.symm ▸ hσne), hσcl⟩

end Basic

section Witness

/-- Concrete non-degenerate hypernetwork on `Fin 4` base nodes grouped into three overlapping
hypernodes `{0, 1}`, `{1, 2}`, `{2, 3}` with two connecting hyperedges `{0, 1}` and `{1, 2}`. -/
def sampleHypernetwork : Hypernetwork (Fin 4) (Fin 3) (Fin 2) where
  baseVerts := Finset.univ
  hypergraph :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun e ↦ if e = 0 then {0, 1} else {1, 2}
      inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
  nodeSet
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 3}
  nodeSet_subset := fun _ _ _ _ ↦ Finset.mem_univ _
  nodeSet_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _))

/-- The base vertices of `sampleHypernetwork` are all of `Finset.univ`. -/
theorem sampleHypernetwork_baseVerts : sampleHypernetwork.baseVerts = Finset.univ := rfl

/-- The hypernode vertices of `sampleHypernetwork` are all of `Finset.univ`. -/
theorem sampleHypernetwork_hypergraph_verts :
    sampleHypernetwork.hypergraph.verts = Finset.univ := rfl

/-- The connecting hyperedges of `sampleHypernetwork` are all of `Finset.univ`. -/
theorem sampleHypernetwork_hypergraph_edges :
    sampleHypernetwork.hypergraph.edges = Finset.univ := rfl

/-- Incidence set of connecting hyperedge `e` in `sampleHypernetwork`. -/
theorem sampleHypernetwork_hypergraph_inc (e : Fin 2) :
    sampleHypernetwork.hypergraph.inc e = if e = 0 then {0, 1} else {1, 2} := rfl

/-- Base-node set `V_i` of hypernode `i : Fin 3` in `sampleHypernetwork`. -/
theorem sampleHypernetwork_nodeSet (i : Fin 3) :
    sampleHypernetwork.nodeSet i =
      if i = 0 then {0, 1} else if i = 1 then {1, 2} else {2, 3} := by
  fin_cases i <;> rfl

/-- In `sampleHypernetwork`, the three base nodes `{0, 1, 2}` of connecting hyperedge `0` form a
`2`-simplex in `sampleHypernetwork.associatedComplex`. -/
theorem sampleHypernetwork_triangle_mem_associatedComplex :
    ({0, 1, 2} : Finset (Fin 4)) ∈ sampleHypernetwork.associatedComplex := by
  refine Hypernetwork.edgeNodeFinset_subset_mem_associatedComplex
    (e := (0 : Fin 2)) (Finset.mem_univ _) ⟨0, by simp⟩ fun x hx ↦ ?_
  rw [Hypernetwork.mem_edgeNodeFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨0, ?_, ?_⟩ <;> simp [sampleHypernetwork]
  · refine ⟨0, ?_, ?_⟩ <;> simp [sampleHypernetwork]
  · refine ⟨1, ?_, ?_⟩ <;> simp [sampleHypernetwork]

/-- In `sampleHypernetwork`, base nodes `0` and `3` are not adjacent in `primalGraph`, so
`Finset.univ` is not a face of `sampleHypernetwork.associatedComplex`. -/
theorem sampleHypernetwork_univ_notMem_associatedComplex :
    (Finset.univ : Finset (Fin 4)) ∉ sampleHypernetwork.associatedComplex := by
  intro hmem
  have hadj : sampleHypernetwork.primalGraph.Adj 0 3 :=
    (SimpleGraph.mem_cliqueComplex_iff.mp hmem).2 (Finset.mem_univ 0) (Finset.mem_univ 3)
      (by decide)
  obtain ⟨_, s, hs, h0, h3⟩ := Hypernetwork.primalGraph_adj.mp hadj
  rcases (Hypernetwork.mem_toBaseHypergraph_edgeSet_iff _ _).mp hs |>.2 with
    ⟨i, _, rfl⟩ | ⟨e, _, rfl⟩
  · fin_cases i <;> simp [sampleHypernetwork] at h0 h3
  · rw [Finset.mem_coe, Hypernetwork.mem_edgeNodeFinset_iff] at h0 h3
    fin_cases e
    · obtain ⟨i, hi, hi3⟩ := h3
      have hi01 : i = 0 ∨ i = 1 := by simpa [sampleHypernetwork] using hi
      rcases hi01 with rfl | rfl <;> simp [sampleHypernetwork] at hi3
    · obtain ⟨i, hi, hi0⟩ := h0
      have hi12 : i = 1 ∨ i = 2 := by simpa [sampleHypernetwork] using hi
      rcases hi12 with rfl | rfl <;> simp [sampleHypernetwork] at hi0

end Witness

end Hypernetwork

end Papers.arxiv_2101_06429

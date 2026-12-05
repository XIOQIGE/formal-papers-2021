module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cuconato, Jefferson de Barros Santos,
   Edward Hermann Haeusler, "A logical framework with a graph meta-language", arXiv:2106.13843,
   https://arxiv.org/abs/2106.13843. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Relation

/-!
# Labeled Property Graphs (LPGs)

Formalizes the abstract labeled property graph model presented in Section 2.2
(`sec:meta-language`, `main.tex:184-196`) of `arXiv:2106.13843`:

  G = (V, E, L, l_V, l_E, K, W, p_V, p_E)

where vertices `V` and directed edges `E` (with endpoints `src, tgt : E → V`, supporting parallel
labeled edges as required for proof graphs in Section 2.4) carry sets of scalar labels in `L` and
sets of key-value properties in `K × W`.

## Main definitions

* `Papers.arxiv_2106_13843.Property`: key-value property pair `K × W`.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph`: directed labeled property graph structure.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph.toDigraph`: underlying `Digraph V` via
  `Cslib.Multidigraph.toDigraph`.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph.IsAcyclic`: acyclicity (DAG) predicate.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph.ofDigraph` and `ofSimpleGraph`: canonical
  embeddings of directed and undirected simple graphs into the LPG model.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph.Hom`: structure-preserving LPG homomorphisms.

## Main results

* `Papers.arxiv_2106_13843.LabeledPropertyGraph.ofDigraph_toDigraph`: the LPG model faithfully
  extends `Digraph V`.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph.ofSimpleGraph_toDigraph_adj`: the LPG model
  faithfully extends `SimpleGraph V`.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph.isAcyclic_of_strictOrder`: strictly increasing
  vertex rankings certify acyclicity.
* `Papers.arxiv_2106_13843.LabeledPropertyGraph.Hom.isAcyclic_of_codomain`: acyclicity reflects
  along LPG homomorphisms.
-/

public section

namespace Papers.arxiv_2106_13843

/-- A property in a labeled property graph is a key-value pair `(k, v) ∈ K × W`
(`main.tex:194`). -/
abbrev Property (K W : Type*) := K × W

/-- A directed labeled property graph `G = (V, E, L, l_V, l_E, K, W, p_V, p_E)` as defined in
Section 2.2 (`main.tex:184-196`) of `arXiv:2106.13843`, with directed edge endpoints
`src, tgt : E → V` supporting parallel labeled edges as used in Section 2.4 proof graphs. -/
@[ext]
structure LabeledPropertyGraph (V E L K W : Type*) where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Target vertex of each directed edge. -/
  tgt : E → V
  /-- Vertex labeling function `l_V : V → P(L)` (`main.tex:191`). -/
  vertexLabels : V → Set L
  /-- Edge labeling function `l_E : E → P(L)` (`main.tex:191`). -/
  edgeLabels : E → Set L
  /-- Vertex property assignment `p_V : V → P(K × W)` (`main.tex:195`). -/
  vertexProps : V → Set (Property K W)
  /-- Edge property assignment `p_E : E → P(K × W)` (`main.tex:195`). -/
  edgeProps : E → Set (Property K W)

namespace LabeledPropertyGraph

section Basic

variable {V E L K W : Type*}

/-- The underlying directed graph of a labeled property graph, obtained via
`Cslib.Multidigraph.toDigraph`. -/
def toDigraph (G : LabeledPropertyGraph V E L K W) : Digraph V :=
  Cslib.Multidigraph.toDigraph G.src G.tgt

/-- Adjacency in `G.toDigraph` corresponds to the existence of a directed edge in `G`. -/
theorem toDigraph_adj (G : LabeledPropertyGraph V E L K W) (u v : V) :
    G.toDigraph.Adj u v ↔ ∃ e : E, G.src e = u ∧ G.tgt e = v :=
  Cslib.Multidigraph.toDigraph_adj

/-- The set of incoming edges of a vertex `v`. -/
def inEdges (G : LabeledPropertyGraph V E L K W) (v : V) : Set E :=
  {e : E | G.tgt e = v}

/-- The set of outgoing edges of a vertex `v`. -/
def outEdges (G : LabeledPropertyGraph V E L K W) (v : V) : Set E :=
  {e : E | G.src e = v}

/-- Membership characterization for incoming edges. -/
@[simp]
theorem mem_inEdges_iff (G : LabeledPropertyGraph V E L K W) (v : V) (e : E) :
    e ∈ G.inEdges v ↔ G.tgt e = v :=
  Iff.rfl

/-- Membership characterization for outgoing edges. -/
@[simp]
theorem mem_outEdges_iff (G : LabeledPropertyGraph V E L K W) (v : V) (e : E) :
    e ∈ G.outEdges v ↔ G.src e = v :=
  Iff.rfl

/-- A labeled property graph is loopless if no edge has equal source and target. -/
def IsLoopless (G : LabeledPropertyGraph V E L K W) : Prop :=
  ∀ e : E, G.src e ≠ G.tgt e

/-- A labeled property graph is acyclic (a DAG) if no vertex has a nonempty directed walk back
to itself. -/
def IsAcyclic (G : LabeledPropertyGraph V E L K W) : Prop :=
  ∀ v : V, ¬ Relation.TransGen G.toDigraph.Adj v v

/-- Every acyclic labeled property graph is loopless. -/
theorem IsAcyclic.isLoopless {G : LabeledPropertyGraph V E L K W} (hG : G.IsAcyclic) :
    G.IsLoopless := by
  intro e he
  exact hG (G.src e) (Relation.TransGen.single ((G.toDigraph_adj _ _).mpr ⟨e, rfl, he.symm⟩))

/-- Any strictly increasing vertex ranking into a preorder certifies acyclicity of an LPG. -/
theorem isAcyclic_of_strictOrder {α : Type*} [Preorder α]
    (G : LabeledPropertyGraph V E L K W) (rank : V → α)
    (hrank : ∀ e : E, rank (G.src e) < rank (G.tgt e)) : G.IsAcyclic := by
  have hwalk : ∀ {u v : V}, Relation.TransGen G.toDigraph.Adj u v → rank u < rank v := by
    intro u v h
    induction h with
    | single huv =>
      rcases (G.toDigraph_adj _ _).mp huv with ⟨e, rfl, rfl⟩
      exact hrank e
    | tail _ hbc ih =>
      rcases (G.toDigraph_adj _ _).mp hbc with ⟨e, rfl, rfl⟩
      exact lt_trans ih (hrank e)
  intro v hv
  exact lt_irrefl (rank v) (hwalk hv)

/-- Canonical embedding of a directed graph `D : Digraph V` into a labeled property graph with
empty label and property sets (`main.tex:182`). -/
@[expose]
def ofDigraph (D : Digraph V) (L K W : Type*) :
    LabeledPropertyGraph V (Cslib.Multidigraph.Arc D) L K W where
  src := Cslib.Multidigraph.arcSrc D
  tgt := Cslib.Multidigraph.arcTgt D
  vertexLabels _ := ∅
  edgeLabels _ := ∅
  vertexProps _ := ∅
  edgeProps _ := ∅

/-- Source map of `ofDigraph`. -/
@[simp]
theorem ofDigraph_src (D : Digraph V) (L K W : Type*) (e : Cslib.Multidigraph.Arc D) :
    (ofDigraph D L K W).src e = Cslib.Multidigraph.arcSrc D e := rfl

/-- Target map of `ofDigraph`. -/
@[simp]
theorem ofDigraph_tgt (D : Digraph V) (L K W : Type*) (e : Cslib.Multidigraph.Arc D) :
    (ofDigraph D L K W).tgt e = Cslib.Multidigraph.arcTgt D e := rfl

/-- Vertex labels of `ofDigraph` are empty. -/
@[simp]
theorem ofDigraph_vertexLabels (D : Digraph V) (L K W : Type*) (v : V) :
    (ofDigraph D L K W).vertexLabels v = ∅ := rfl

/-- Edge labels of `ofDigraph` are empty. -/
@[simp]
theorem ofDigraph_edgeLabels (D : Digraph V) (L K W : Type*) (e : Cslib.Multidigraph.Arc D) :
    (ofDigraph D L K W).edgeLabels e = ∅ := rfl

/-- Vertex properties of `ofDigraph` are empty. -/
@[simp]
theorem ofDigraph_vertexProps (D : Digraph V) (L K W : Type*) (v : V) :
    (ofDigraph D L K W).vertexProps v = ∅ := rfl

/-- Edge properties of `ofDigraph` are empty. -/
@[simp]
theorem ofDigraph_edgeProps (D : Digraph V) (L K W : Type*) (e : Cslib.Multidigraph.Arc D) :
    (ofDigraph D L K W).edgeProps e = ∅ := rfl

/-- Embedding a `Digraph V` into a labeled property graph and forgetting labels/properties
recovers the original directed graph exactly. -/
@[simp]
theorem ofDigraph_toDigraph (D : Digraph V) (L K W : Type*) :
    (ofDigraph D L K W).toDigraph = D :=
  Cslib.Multidigraph.toDigraph_arcSrc_arcTgt D

/-- Canonical embedding of an undirected simple graph `G : SimpleGraph V` into a labeled
property graph by orienting each adjacency in both directions with empty labels and properties
(`main.tex:182`). -/
@[expose]
def ofSimpleGraph (G : SimpleGraph V) (L K W : Type*) :
    LabeledPropertyGraph V {p : V × V // G.Adj p.1 p.2} L K W where
  src e := e.1.1
  tgt e := e.1.2
  vertexLabels _ := ∅
  edgeLabels _ := ∅
  vertexProps _ := ∅
  edgeProps _ := ∅

/-- Source map of `ofSimpleGraph`. -/
@[simp]
theorem ofSimpleGraph_src (G : SimpleGraph V) (L K W : Type*)
    (e : {p : V × V // G.Adj p.1 p.2}) :
    (ofSimpleGraph G L K W).src e = e.1.1 := rfl

/-- Target map of `ofSimpleGraph`. -/
@[simp]
theorem ofSimpleGraph_tgt (G : SimpleGraph V) (L K W : Type*)
    (e : {p : V × V // G.Adj p.1 p.2}) :
    (ofSimpleGraph G L K W).tgt e = e.1.2 := rfl

/-- Adjacency in the underlying directed graph of `ofSimpleGraph G` coincides with adjacency in
`G`. -/
theorem ofSimpleGraph_toDigraph_adj (G : SimpleGraph V) (L K W : Type*) (u v : V) :
    (ofSimpleGraph G L K W).toDigraph.Adj u v ↔ G.Adj u v := by
  rw [toDigraph_adj]
  constructor
  · rintro ⟨⟨⟨u', v'⟩, hadj⟩, h1, h2⟩
    dsimp [ofSimpleGraph] at h1 h2
    subst h1; subst h2
    exact hadj
  · intro hadj
    exact ⟨⟨(u, v), hadj⟩, rfl, rfl⟩

/-- Every simple graph embedding into LPGs is loopless. -/
theorem ofSimpleGraph_isLoopless (G : SimpleGraph V) (L K W : Type*) :
    (ofSimpleGraph G L K W).IsLoopless := by
  rintro ⟨⟨u, v⟩, hadj⟩ heq
  exact hadj.ne heq

end Basic

section Hom

variable {V₁ E₁ V₂ E₂ V₃ E₃ L K W : Type*}

/-- A homomorphism of labeled property graphs maps vertices and edges preserving incidence,
labels, and key-value properties. -/
@[ext]
structure Hom (G₁ : LabeledPropertyGraph V₁ E₁ L K W)
    (G₂ : LabeledPropertyGraph V₂ E₂ L K W) where
  /-- Map on vertices. -/
  toVertex : V₁ → V₂
  /-- Map on edges. -/
  toEdge : E₁ → E₂
  /-- Preservation of edge sources. -/
  map_src : ∀ e : E₁, G₂.src (toEdge e) = toVertex (G₁.src e)
  /-- Preservation of edge targets. -/
  map_tgt : ∀ e : E₁, G₂.tgt (toEdge e) = toVertex (G₁.tgt e)
  /-- Preservation of vertex labels. -/
  map_vertexLabels : ∀ v : V₁, G₁.vertexLabels v ⊆ G₂.vertexLabels (toVertex v)
  /-- Preservation of edge labels. -/
  map_edgeLabels : ∀ e : E₁, G₁.edgeLabels e ⊆ G₂.edgeLabels (toEdge e)
  /-- Preservation of vertex properties. -/
  map_vertexProps : ∀ v : V₁, G₁.vertexProps v ⊆ G₂.vertexProps (toVertex v)
  /-- Preservation of edge properties. -/
  map_edgeProps : ∀ e : E₁, G₁.edgeProps e ⊆ G₂.edgeProps (toEdge e)

/-- Identity homomorphism on a labeled property graph. -/
@[expose]
def Hom.id (G : LabeledPropertyGraph V₁ E₁ L K W) : Hom G G where
  toVertex := _root_.id
  toEdge := _root_.id
  map_src _ := rfl
  map_tgt _ := rfl
  map_vertexLabels _ := Set.Subset.rfl
  map_edgeLabels _ := Set.Subset.rfl
  map_vertexProps _ := Set.Subset.rfl
  map_edgeProps _ := Set.Subset.rfl

/-- Vertex map of the identity homomorphism. -/
@[simp]
theorem Hom.id_toVertex (G : LabeledPropertyGraph V₁ E₁ L K W) (v : V₁) :
    (Hom.id G).toVertex v = v := rfl

/-- Edge map of the identity homomorphism. -/
@[simp]
theorem Hom.id_toEdge (G : LabeledPropertyGraph V₁ E₁ L K W) (e : E₁) :
    (Hom.id G).toEdge e = e := rfl

/-- Composition of labeled property graph homomorphisms. -/
@[expose]
def Hom.comp {G₁ : LabeledPropertyGraph V₁ E₁ L K W}
    {G₂ : LabeledPropertyGraph V₂ E₂ L K W}
    {G₃ : LabeledPropertyGraph V₃ E₃ L K W}
    (g : Hom G₂ G₃) (f : Hom G₁ G₂) : Hom G₁ G₃ where
  toVertex := g.toVertex ∘ f.toVertex
  toEdge := g.toEdge ∘ f.toEdge
  map_src e := (g.map_src (f.toEdge e)).trans (congrArg g.toVertex (f.map_src e))
  map_tgt e := (g.map_tgt (f.toEdge e)).trans (congrArg g.toVertex (f.map_tgt e))
  map_vertexLabels v := (f.map_vertexLabels v).trans (g.map_vertexLabels (f.toVertex v))
  map_edgeLabels e := (f.map_edgeLabels e).trans (g.map_edgeLabels (f.toEdge e))
  map_vertexProps v := (f.map_vertexProps v).trans (g.map_vertexProps (f.toVertex v))
  map_edgeProps e := (f.map_edgeProps e).trans (g.map_edgeProps (f.toEdge e))

/-- Vertex map of a composite homomorphism. -/
@[simp]
theorem Hom.comp_toVertex {G₁ : LabeledPropertyGraph V₁ E₁ L K W}
    {G₂ : LabeledPropertyGraph V₂ E₂ L K W}
    {G₃ : LabeledPropertyGraph V₃ E₃ L K W}
    (g : Hom G₂ G₃) (f : Hom G₁ G₂) (v : V₁) :
    (g.comp f).toVertex v = g.toVertex (f.toVertex v) := rfl

/-- Edge map of a composite homomorphism. -/
@[simp]
theorem Hom.comp_toEdge {G₁ : LabeledPropertyGraph V₁ E₁ L K W}
    {G₂ : LabeledPropertyGraph V₂ E₂ L K W}
    {G₃ : LabeledPropertyGraph V₃ E₃ L K W}
    (g : Hom G₂ G₃) (f : Hom G₁ G₂) (e : E₁) :
    (g.comp f).toEdge e = g.toEdge (f.toEdge e) := rfl

/-- LPG homomorphisms preserve directed adjacency. -/
theorem Hom.map_adj {G₁ : LabeledPropertyGraph V₁ E₁ L K W}
    {G₂ : LabeledPropertyGraph V₂ E₂ L K W}
    (φ : Hom G₁ G₂) {u v : V₁} (h : G₁.toDigraph.Adj u v) :
    G₂.toDigraph.Adj (φ.toVertex u) (φ.toVertex v) := by
  rcases (G₁.toDigraph_adj _ _).mp h with ⟨e, rfl, rfl⟩
  exact (G₂.toDigraph_adj _ _).mpr ⟨φ.toEdge e, φ.map_src e, φ.map_tgt e⟩

/-- LPG homomorphisms preserve nonempty directed walks. -/
theorem Hom.map_transGen {G₁ : LabeledPropertyGraph V₁ E₁ L K W}
    {G₂ : LabeledPropertyGraph V₂ E₂ L K W}
    (φ : Hom G₁ G₂) {u v : V₁} (h : Relation.TransGen G₁.toDigraph.Adj u v) :
    Relation.TransGen G₂.toDigraph.Adj (φ.toVertex u) (φ.toVertex v) := by
  induction h with
  | single huv => exact Relation.TransGen.single (φ.map_adj huv)
  | tail _ hbc ih => exact ih.tail (φ.map_adj hbc)

/-- Acyclicity reflects along any LPG homomorphism: if the codomain is acyclic, so is the
domain. -/
theorem Hom.isAcyclic_of_codomain {G₁ : LabeledPropertyGraph V₁ E₁ L K W}
    {G₂ : LabeledPropertyGraph V₂ E₂ L K W}
    (φ : Hom G₁ G₂) (hG₂ : G₂.IsAcyclic) : G₁.IsAcyclic :=
  fun v hv ↦ hG₂ (φ.toVertex v) (φ.map_transGen hv)

end Hom

section Witness

/-- Concrete non-degenerate labeled property graph representing the compound formula `A ∧ B`
with two atomic subformula vertices (`0`, `1`), one conjunction vertex (`2`), and two directed
operand edges (`0 → 2`, `1 → 2`). -/
def exampleFormulaLPG : LabeledPropertyGraph (Fin 3) (Fin 2) String String ℕ where
  src e := if e = 0 then 0 else 1
  tgt _ := 2
  vertexLabels v :=
    if v = 0 then {"Formula", "Atom"}
    else if v = 1 then {"Formula", "Atom"}
    else {"Formula", "And"}
  edgeLabels _ := {"Operand"}
  vertexProps v :=
    if v = 0 then {("atomId", 0)}
    else if v = 1 then {("atomId", 1)}
    else {("arity", 2)}
  edgeProps e := if e = 0 then {("operand", 1)} else {("operand", 2)}

/-- Joint non-vacuity witness showing that `LabeledPropertyGraph` and `IsAcyclic` are inhabited
by a non-degenerate graph with distinct labeled vertices, distinct labeled edges, and key-value
properties. -/
theorem exampleFormulaLPG_nondegenerate :
    exampleFormulaLPG.IsAcyclic ∧
    exampleFormulaLPG.IsLoopless ∧
    "And" ∈ exampleFormulaLPG.vertexLabels 2 ∧
    ("operand", 1) ∈ exampleFormulaLPG.edgeProps 0 ∧
    ("operand", 2) ∈ exampleFormulaLPG.edgeProps 1 ∧
    exampleFormulaLPG.inEdges 0 = ∅ ∧
    (0 : Fin 2) ∈ exampleFormulaLPG.inEdges 2 ∧
    (1 : Fin 2) ∈ exampleFormulaLPG.inEdges 2 := by
  have hacyc : exampleFormulaLPG.IsAcyclic := by
    apply isAcyclic_of_strictOrder exampleFormulaLPG (fun v : Fin 3 ↦ v.val)
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [exampleFormulaLPG]
    | 1, _ => simp [exampleFormulaLPG]
  refine ⟨hacyc, hacyc.isLoopless, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [exampleFormulaLPG]
  · simp [exampleFormulaLPG]
  · simp [exampleFormulaLPG]
  · ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [exampleFormulaLPG]
    | 1, _ => simp [exampleFormulaLPG]
  · simp [exampleFormulaLPG]
  · simp [exampleFormulaLPG]

end Witness

end LabeledPropertyGraph

end Papers.arxiv_2106_13843

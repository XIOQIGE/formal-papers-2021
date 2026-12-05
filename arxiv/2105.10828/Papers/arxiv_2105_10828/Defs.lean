module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.MatrixTree.Directed

/-!
# Labelled Acyclic Directed Multigraphs, Subgraphs, and Isomorphisms

This module defines the foundational objects of Sections 2 and 4 of `arXiv:2105.10828`:
labelled directed multigraphs under the standing label-injectivity convention (distinct arcs
with the same tail and head carry distinct labels), bridges to canonical `Digraph` and
`DirectedMultigraph` carriers, degrees, sources and sinks, cuts, level decompositions,
weak connectivity, induced and arc-induced subgraphs, bipartite and semicomplete bipartite
subgraphs, and labelled graph isomorphisms.

## Main declarations

- `LabelledDigraph`, `toDigraph`, `toDirectedMultigraph`, `IsAcyclic`, `IsWeaklyConnected`,
  `componentCount`
- `inArcs`, `outArcs`, `inDegree`, `outDegree`, `sources`, `sinks`, `cutEdges`,
  `HasNoBackwardArcs`, `HasOnlyBackwardArcs`, `levelSet`
- `induce`, `arcInduce`, `IsBipartiteOn`, `IsCompleteBipartiteOn`, `IsTrivialBipartiteOn`,
  `IsSemicompleteBipartiteOn`
- `Iso`, `Iso.arcEquiv`, `isoOfArcIso`, `Iso.isAcyclic_iff`

## Source correspondence

- `threenewgraphdecomposition.tex`.

## Formalization Notes

None in this foundational module.
-/

@[expose] public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Core

universe u v

/-- A labelled directed multigraph on vertex type `V` and label type `L`, satisfying the standing
convention that distinct parallel arcs with the same tail and head carry distinct labels. -/
@[ext]
structure LabelledDigraph (V : Type u) (L : Type v) where
  /-- Predicate witnessing an arc from tail `u` to head `v` with label `l`. -/
  Adj : V → V → L → Prop

/-- Adjacency predicate ignoring arc labels: some arc runs from `u` to `v`. -/
def LabelledDigraph.HasEdge {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (u v : V) : Prop :=
  ∃ l : L, G.Adj u v l

lemma LabelledDigraph.hasEdge_def {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (u v : V) : G.HasEdge u v ↔ ∃ l : L, G.Adj u v l := Iff.rfl

@[simp, grind =]
lemma LabelledDigraph.hasEdge_iff {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (u v : V) : G.HasEdge u v ↔ ∃ l : L, G.Adj u v l := Iff.rfl

/-- Canonical underlying simple directed graph `Digraph V`. -/
def LabelledDigraph.toDigraph {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : Digraph V where
  Adj u v := G.HasEdge u v

@[simp, grind =]
lemma LabelledDigraph.toDigraph_adj {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (u v : V) : G.toDigraph.Adj u v ↔ ∃ l : L, G.Adj u v l := Iff.rfl

/-- Set of labelled arcs `(tail, head, label)` of `G`. -/
def LabelledDigraph.arcSet {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : Set (V × V × L) :=
  {e | G.Adj e.1 e.2.1 e.2.2}

@[simp, grind =]
lemma LabelledDigraph.mem_arcSet {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (e : V × V × L) : e ∈ G.arcSet ↔ G.Adj e.1 e.2.1 e.2.2 := Iff.rfl

/-- Canonical underlying `DirectedMultigraph` on vertex type `V` and edge type `G.arcSet`. -/
def LabelledDigraph.toDirectedMultigraph {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : DirectedMultigraph V G.arcSet where
  src e := e.1.1
  tgt e := e.1.2.1

@[simp, grind =]
lemma LabelledDigraph.toDirectedMultigraph_src {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) (e : G.arcSet) :
    G.toDirectedMultigraph.src e = e.1.1 := rfl

@[simp, grind =]
lemma LabelledDigraph.toDirectedMultigraph_tgt {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) (e : G.arcSet) :
    G.toDirectedMultigraph.tgt e = e.1.2.1 := rfl

/-- Label function on `G.arcSet`. -/
def LabelledDigraph.arcLabel {V : Type u} {L : Type v} (_G : LabelledDigraph V L)
    (e : _G.arcSet) : L :=
  e.1.2.2

@[simp, grind =]
lemma LabelledDigraph.arcLabel_apply {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) (e : G.arcSet) : G.arcLabel e = e.1.2.2 := rfl

/-- Set of labels occurring on at least one arc of `G`. -/
def LabelledDigraph.labels {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : Set L :=
  {l | ∃ u v : V, G.Adj u v l}

@[simp, grind =]
lemma LabelledDigraph.mem_labels {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (l : L) : l ∈ G.labels ↔ ∃ u v : V, G.Adj u v l := Iff.rfl

/-- A labelled directed multigraph is acyclic if its underlying `Digraph` is acyclic. -/
def LabelledDigraph.IsAcyclic {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : Prop :=
  G.toDigraph.IsAcyclic

lemma LabelledDigraph.isAcyclic_def {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : G.IsAcyclic ↔ G.toDigraph.IsAcyclic := Iff.rfl

@[simp, grind =]
lemma LabelledDigraph.isAcyclic_iff {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) :
    G.IsAcyclic ↔ ∀ v : V, ¬ TransGen G.toDigraph.Adj v v := Iff.rfl

/-- A labelled directed multigraph is weakly connected if its inclusive underlying simple graph is
connected (nonempty and preconnected). -/
def LabelledDigraph.IsWeaklyConnected {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : Prop :=
  G.toDigraph.toSimpleGraphInclusive.Connected

lemma LabelledDigraph.isWeaklyConnected_def {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) :
    G.IsWeaklyConnected ↔ G.toDigraph.toSimpleGraphInclusive.Connected := Iff.rfl

/-- Number of weakly connected components `ω(G)`. -/
noncomputable def LabelledDigraph.componentCount {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) : ℕ :=
  Nat.card G.toDigraph.WCC

lemma LabelledDigraph.componentCount_eq_one_of_isWeaklyConnected {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (h : G.IsWeaklyConnected) : G.componentCount = 1 := by
  have : Nonempty V := h.nonempty
  have : Subsingleton G.toDigraph.WCC :=
    ⟨fun a b ↦ a.ind fun u ↦ b.ind fun v ↦
      SimpleGraph.ConnectedComponent.sound (h.preconnected u v)⟩
  exact Nat.card_unique

end Core

section DegreesSourcesSinks

variable {V L : Type*}

/-- Set of incoming `(tail, label)` pairs at vertex `v`. -/
def LabelledDigraph.inArcs (G : LabelledDigraph V L) (v : V) : Set (V × L) :=
  {e | G.Adj e.1 v e.2}

/-- Set of outgoing `(head, label)` pairs at vertex `v`. -/
def LabelledDigraph.outArcs (G : LabelledDigraph V L) (v : V) : Set (V × L) :=
  {e | G.Adj v e.1 e.2}

@[simp, grind =]
lemma LabelledDigraph.mem_inArcs (G : LabelledDigraph V L) (v : V) (e : V × L) :
    e ∈ G.inArcs v ↔ G.Adj e.1 v e.2 := Iff.rfl

@[simp, grind =]
lemma LabelledDigraph.mem_outArcs (G : LabelledDigraph V L) (v : V) (e : V × L) :
    e ∈ G.outArcs v ↔ G.Adj v e.1 e.2 := Iff.rfl

/-- In-degree `d^-(v)` of `v` in `G` (well-defined whenever `G.inArcs v` is finite). -/
noncomputable def LabelledDigraph.inDegree (G : LabelledDigraph V L) (v : V) : ℕ :=
  (G.inArcs v).ncard

/-- Out-degree `d^+(v)` of `v` in `G` (well-defined whenever `G.outArcs v` is finite). -/
noncomputable def LabelledDigraph.outDegree (G : LabelledDigraph V L) (v : V) : ℕ :=
  (G.outArcs v).ncard

lemma LabelledDigraph.inDegree_def (G : LabelledDigraph V L) (v : V) :
    G.inDegree v = (G.inArcs v).ncard := rfl

lemma LabelledDigraph.outDegree_def (G : LabelledDigraph V L) (v : V) :
    G.outDegree v = (G.outArcs v).ncard := rfl

lemma LabelledDigraph.inDegree_eq_zero_iff {G : LabelledDigraph V L} {v : V}
    (hfin : (G.inArcs v).Finite) : G.inDegree v = 0 ↔ ∀ u l, ¬ G.Adj u v l := by
  rw [inDegree_def, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  simp [Prod.forall]

lemma LabelledDigraph.outDegree_eq_zero_iff {G : LabelledDigraph V L} {v : V}
    (hfin : (G.outArcs v).Finite) : G.outDegree v = 0 ↔ ∀ w l, ¬ G.Adj v w l := by
  rw [outDegree_def, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  simp [Prod.forall]

lemma LabelledDigraph.inDegree_pos_iff {G : LabelledDigraph V L} {v : V}
    (hfin : (G.inArcs v).Finite) : 0 < G.inDegree v ↔ ∃ u l, G.Adj u v l := by
  rw [Nat.pos_iff_ne_zero, ne_eq, G.inDegree_eq_zero_iff hfin]
  push Not
  rfl

lemma LabelledDigraph.outDegree_pos_iff {G : LabelledDigraph V L} {v : V}
    (hfin : (G.outArcs v).Finite) : 0 < G.outDegree v ↔ ∃ w l, G.Adj v w l := by
  rw [Nat.pos_iff_ne_zero, ne_eq, G.outDegree_eq_zero_iff hfin]
  push Not
  rfl

lemma LabelledDigraph.finite_inArcs_of_finite_arcSet {G : LabelledDigraph V L}
    (hfin : G.arcSet.Finite) (v : V) : (G.inArcs v).Finite := by
  have himg : (fun e : V × V × L ↦ (e.1, e.2.2)) '' G.arcSet ⊇ G.inArcs v := by
    rintro ⟨u, l⟩ hu
    exact ⟨(u, v, l), hu, rfl⟩
  exact (hfin.image _).subset himg

lemma LabelledDigraph.finite_outArcs_of_finite_arcSet {G : LabelledDigraph V L}
    (hfin : G.arcSet.Finite) (v : V) : (G.outArcs v).Finite := by
  have himg : (fun e : V × V × L ↦ (e.2.1, e.2.2)) '' G.arcSet ⊇ G.outArcs v := by
    rintro ⟨w, l⟩ hw
    exact ⟨(v, w, l), hw, rfl⟩
  exact (hfin.image _).subset himg

lemma LabelledDigraph.finite_arcSet_of_finite [Finite V] [Finite L]
    (G : LabelledDigraph V L) : G.arcSet.Finite :=
  Set.toFinite _

lemma LabelledDigraph.inDegree_eq_directedMultigraph_indeg
    (G : LabelledDigraph V L) [Fintype G.arcSet] [DecidableEq V] (v : V) :
    G.inDegree v = G.toDirectedMultigraph.indeg v := by
  classical
  have hfin : (G.inArcs v).Finite := G.finite_inArcs_of_finite_arcSet (Set.toFinite _) v
  rw [inDegree_def, Set.ncard_eq_toFinset_card _ hfin, DirectedMultigraph.indeg_def]
  refine Finset.card_bij (fun e he ↦ ⟨(e.1, v, e.2), (Set.Finite.mem_toFinset hfin).mp he⟩)
    ?_ ?_ ?_
  · intro e _
    simp [DirectedMultigraph.mem_inEdges]
  · rintro ⟨u₁, l₁⟩ _ ⟨u₂, l₂⟩ _ h
    cases h
    rfl
  · rintro ⟨⟨u, w, l⟩, hmem⟩ htgt
    simp only [DirectedMultigraph.mem_inEdges, LabelledDigraph.toDirectedMultigraph_tgt] at htgt
    subst htgt
    exact ⟨(u, l), (Set.Finite.mem_toFinset hfin).mpr hmem, rfl⟩

lemma LabelledDigraph.outDegree_eq_directedMultigraph_outdeg
    (G : LabelledDigraph V L) [Fintype G.arcSet] [DecidableEq V] (v : V) :
    G.outDegree v = G.toDirectedMultigraph.outdeg v := by
  classical
  have hfin : (G.outArcs v).Finite := G.finite_outArcs_of_finite_arcSet (Set.toFinite _) v
  rw [outDegree_def, Set.ncard_eq_toFinset_card _ hfin, DirectedMultigraph.outdeg_def]
  refine Finset.card_bij (fun e he ↦ ⟨(v, e.1, e.2), (Set.Finite.mem_toFinset hfin).mp he⟩)
    ?_ ?_ ?_
  · intro e _
    simp [DirectedMultigraph.mem_outEdges]
  · rintro ⟨u₁, l₁⟩ _ ⟨u₂, l₂⟩ _ h
    cases h
    rfl
  · rintro ⟨⟨u, w, l⟩, hmem⟩ hsrc
    simp only [DirectedMultigraph.mem_outEdges, LabelledDigraph.toDirectedMultigraph_src] at hsrc
    subst hsrc
    exact ⟨(w, l), (Set.Finite.mem_toFinset hfin).mpr hmem, rfl⟩

/-- The source set `S'(G)` of vertices with no incoming arcs. -/
def LabelledDigraph.sources (G : LabelledDigraph V L) : Set V :=
  {v | G.toDigraph.IsSource v}

/-- The sink set `S''(G)` of vertices with no outgoing arcs. -/
def LabelledDigraph.sinks (G : LabelledDigraph V L) : Set V :=
  {v | G.toDigraph.IsSink v}

@[simp, grind =]
lemma LabelledDigraph.mem_sources_iff (G : LabelledDigraph V L) (v : V) :
    v ∈ G.sources ↔ ∀ u l, ¬ G.Adj u v l := by
  simp [sources, Digraph.isSource_iff]

@[simp, grind =]
lemma LabelledDigraph.mem_sinks_iff (G : LabelledDigraph V L) (v : V) :
    v ∈ G.sinks ↔ ∀ w l, ¬ G.Adj v w l := by
  simp [sinks, Digraph.isSink_iff]

lemma LabelledDigraph.notMem_sources_iff (G : LabelledDigraph V L) (v : V) :
    v ∉ G.sources ↔ ∃ u l, G.Adj u v l := by
  rw [mem_sources_iff]
  push Not
  rfl

lemma LabelledDigraph.notMem_sinks_iff (G : LabelledDigraph V L) (v : V) :
    v ∉ G.sinks ↔ ∃ w l, G.Adj v w l := by
  rw [mem_sinks_iff]
  push Not
  rfl

lemma LabelledDigraph.mem_sources_iff_inDegree_eq_zero {G : LabelledDigraph V L} {v : V}
    (hfin : (G.inArcs v).Finite) : v ∈ G.sources ↔ G.inDegree v = 0 :=
  (G.mem_sources_iff v).trans (G.inDegree_eq_zero_iff hfin).symm

lemma LabelledDigraph.mem_sinks_iff_outDegree_eq_zero {G : LabelledDigraph V L} {v : V}
    (hfin : (G.outArcs v).Finite) : v ∈ G.sinks ↔ G.outDegree v = 0 :=
  (G.mem_sinks_iff v).trans (G.outDegree_eq_zero_iff hfin).symm

end DegreesSourcesSinks

section CutsLevelsSubgraphs

variable {V L : Type*}

/-- Cut `[X, Y]` of arcs with one end in `X` and the other in `Y`. -/
def LabelledDigraph.cutEdges (G : LabelledDigraph V L) (X Y : Set V) : Set (V × V × L) :=
  {e | G.Adj e.1 e.2.1 e.2.2 ∧ ((e.1 ∈ X ∧ e.2.1 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2.1 ∈ X))}

@[simp, grind =]
lemma LabelledDigraph.mem_cutEdges (G : LabelledDigraph V L) (X Y : Set V)
    (e : V × V × L) :
    e ∈ G.cutEdges X Y ↔
      G.Adj e.1 e.2.1 e.2.2 ∧ ((e.1 ∈ X ∧ e.2.1 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2.1 ∈ X)) :=
  Iff.rfl

/-- Label set occurring on arcs of the cut `[X, Y]`. -/
def LabelledDigraph.cutLabels (G : LabelledDigraph V L) (X Y : Set V) : Set L :=
  {l | ∃ u v : V, (u, v, l) ∈ G.cutEdges X Y}

@[simp, grind =]
lemma LabelledDigraph.mem_cutLabels (G : LabelledDigraph V L) (X Y : Set V) (l : L) :
    l ∈ G.cutLabels X Y ↔
      ∃ u v : V, G.Adj u v l ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) := Iff.rfl

/-- `[X, Y]` has no backward arcs (no arc from `Y` to `X`). -/
def LabelledDigraph.HasNoBackwardArcs (G : LabelledDigraph V L) (X Y : Set V) : Prop :=
  ∀ y ∈ Y, ∀ x ∈ X, ∀ l, ¬ G.Adj y x l

/-- `[X, Y]` has only backward arcs (no arc from `X` to `Y`). -/
def LabelledDigraph.HasOnlyBackwardArcs (G : LabelledDigraph V L) (X Y : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ l, ¬ G.Adj x y l

/-- Cumulative sets `⋃_{k < j} S^k(G)` in the level decomposition. -/
def LabelledDigraph.cumulativeLevels (G : LabelledDigraph V L) : ℕ → Set V
  | 0 => ∅
  | j + 1 => {v | ∀ u l, G.Adj u v l → u ∈ G.cumulativeLevels j}

/-- Level `S^j(G)` of vertices whose longest incoming directed chain has length `j`. -/
def LabelledDigraph.levelSet (G : LabelledDigraph V L) (j : ℕ) : Set V :=
  G.cumulativeLevels (j + 1) \ G.cumulativeLevels j

private lemma cumulativeLevels_le_succ (G : LabelledDigraph V L) (j : ℕ) :
    G.cumulativeLevels j ⊆ G.cumulativeLevels (j + 1) := by
  induction j with
  | zero => exact fun _ hv ↦ absurd hv (Set.notMem_empty _)
  | succ k ih => exact fun _ hv u l huv ↦ ih (hv u l huv)

lemma LabelledDigraph.cumulativeLevels_mono (G : LabelledDigraph V L) :
    Monotone G.cumulativeLevels := by
  intro m n hmn
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih => exact ih.trans (cumulativeLevels_le_succ G k)

lemma LabelledDigraph.levelSet_zero_eq_sources (G : LabelledDigraph V L) :
    G.levelSet 0 = G.sources := by
  ext v
  simp [levelSet, cumulativeLevels]

lemma LabelledDigraph.disjoint_levelSet (G : LabelledDigraph V L) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (G.levelSet i) (G.levelSet j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro v hvi hvj
  exact hvj.2 (G.cumulativeLevels_mono (Nat.succ_le_of_lt hlt) hvi.1)

lemma LabelledDigraph.level_lt_of_adj (G : LabelledDigraph V L) {u v : V} {l : L}
    {j₁ j₂ : ℕ} (huv : G.Adj u v l) (hu : u ∈ G.levelSet j₁) (hv : v ∈ G.levelSet j₂) :
    j₁ < j₂ := by
  by_contra hle
  have hle' : j₂ ≤ j₁ := not_lt.mp hle
  have hu' : u ∈ G.cumulativeLevels j₂ := hv.1 u l huv
  exact hu.2 (G.cumulativeLevels_mono hle' hu')

lemma LabelledDigraph.iUnion_levelSet_eq_univ [Finite V] {G : LabelledDigraph V L}
    (hacyc : G.IsAcyclic) : (⋃ j : ℕ, G.levelSet j) = Set.univ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hwf : WellFounded (fun u v : V ↦ G.HasEdge u v) := by
    have : IsTrans V (TransGen G.toDigraph.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
    have : Std.Irrefl (TransGen G.toDigraph.Adj) := ⟨hacyc⟩
    have hwf' := Finite.wellFounded_of_trans_of_irrefl (TransGen G.toDigraph.Adj)
    exact Subrelation.wf (fun h ↦ .single h) hwf'
  ext v
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨j, hj⟩ : ∃ j, v ∈ G.cumulativeLevels j := by
    induction hwf.apply v with
    | intro x _ ih =>
      let S : Finset V := Finset.univ.filter fun u ↦ G.HasEdge u x
      have hS : ∀ u ∈ S, ∃ j, u ∈ G.cumulativeLevels j :=
        fun u hu ↦ ih u (Finset.mem_filter.mp hu).2
      choose f hf using hS
      let M : ℕ := S.attach.sup fun u ↦ f u.1 u.2
      refine ⟨M + 1, fun u l huv ↦ ?_⟩
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, huv⟩⟩
      have hle : f u huS ≤ M := Finset.le_sup (f := fun p : S ↦ f p.1 p.2)
        (Finset.mem_attach S ⟨u, huS⟩)
      exact G.cumulativeLevels_mono hle (hf u huS)
  induction j with
  | zero => exact absurd hj (notMem_empty v)
  | succ k ih =>
    by_cases hk : v ∈ G.cumulativeLevels k
    · exact ih hk
    · exact ⟨k, ⟨hj, hk⟩⟩

/-- Induced subgraph `G[X]` on a subset `X ⊆ V`. -/
def LabelledDigraph.induce (G : LabelledDigraph V L) (X : Set V) : LabelledDigraph X L where
  Adj u v l := G.Adj u.1 v.1 l

@[simp, grind =]
lemma LabelledDigraph.induce_adj (G : LabelledDigraph V L) (X : Set V) (u v : X) (l : L) :
    (G.induce X).Adj u v l ↔ G.Adj u.1 v.1 l := Iff.rfl

lemma LabelledDigraph.IsAcyclic.induce {G : LabelledDigraph V L} (h : G.IsAcyclic)
    (X : Set V) : (G.induce X).IsAcyclic := by
  have hle : (G.induce X).toDigraph ≤ G.toDigraph.induce X := fun _ _ hadj ↦
    Digraph.induce_adj.mpr hadj
  exact (Digraph.IsAcyclic.induce h X).anti hle

/-- Endpoints of an arc set `X : Set (V × V × L)`. -/
def arcIncident (X : Set (V × V × L)) : Set V :=
  {v | ∃ e ∈ X, e.1 = v ∨ e.2.1 = v}

@[simp, grind =]
lemma mem_arcIncident (X : Set (V × V × L)) (v : V) :
    v ∈ arcIncident X ↔ ∃ e ∈ X, e.1 = v ∨ e.2.1 = v := Iff.rfl

/-- Subgraph `G{X}` arc-induced by a set of arcs `X ⊆ G.arcSet`. -/
def LabelledDigraph.arcInduce (G : LabelledDigraph V L) (X : Set (V × V × L)) :
    LabelledDigraph (arcIncident X) L where
  Adj u v l := (u.1, v.1, l) ∈ X ∧ G.Adj u.1 v.1 l

@[simp, grind =]
lemma LabelledDigraph.arcInduce_adj (G : LabelledDigraph V L) (X : Set (V × V × L))
    (u v : arcIncident X) (l : L) :
    (G.arcInduce X).Adj u v l ↔ (u.1, v.1, l) ∈ X ∧ G.Adj u.1 v.1 l := Iff.rfl

lemma LabelledDigraph.IsAcyclic.arcInduce {G : LabelledDigraph V L} (h : G.IsAcyclic)
    (X : Set (V × V × L)) : (G.arcInduce X).IsAcyclic := by
  have hle : (G.arcInduce X).toDigraph ≤ (G.induce (arcIncident X)).toDigraph :=
    fun _ _ ⟨l, hl⟩ ↦ ⟨l, hl.2⟩
  exact (h.induce (arcIncident X)).anti hle

/-- Bipartite subgraph predicate on `V₁, V₂ ⊆ V`: `V₁, V₂` form a nonempty disjoint partition of
`V` and every arc has its endpoints in different parts. -/
def LabelledDigraph.IsBipartiteOn (G : LabelledDigraph V L) (V₁ V₂ : Set V) : Prop :=
  V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
    ∀ u v l, G.Adj u v l → (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁)

/-- Complete bipartite predicate: `B(V₁, V₂)` is bipartite and every pair `(x, y) ∈ V₁ × V₂`
is joined by at least one arc in either direction. -/
def LabelledDigraph.IsCompleteBipartiteOn (G : LabelledDigraph V L) (V₁ V₂ : Set V) : Prop :=
  G.IsBipartiteOn V₁ V₂ ∧ ∀ x ∈ V₁, ∀ y ∈ V₂, ∃ l, G.Adj x y l ∨ G.Adj y x l

/-- Trivial bipartite predicate: `B(V₁, V₂)` has `|V₁| = 1` and `|V₂| = 1`. -/
def LabelledDigraph.IsTrivialBipartiteOn (G : LabelledDigraph V L) (V₁ V₂ : Set V) : Prop :=
  G.IsBipartiteOn V₁ V₂ ∧ V₁.ncard = 1 ∧ V₂.ncard = 1

/-- Semicomplete bipartite predicate (Section 2): either complete bipartite or edgeless. -/
def LabelledDigraph.IsSemicompleteBipartiteOn (G : LabelledDigraph V L)
    (V₁ V₂ : Set V) : Prop :=
  G.IsBipartiteOn V₁ V₂ ∧
    ((∀ x ∈ V₁, ∀ y ∈ V₂, ∃ l, G.Adj x y l ∨ G.Adj y x l) ∨
      ∀ x ∈ V₁, ∀ y ∈ V₂, ∀ l, ¬ G.Adj x y l ∧ ¬ G.Adj y x l)

lemma LabelledDigraph.IsCompleteBipartiteOn.isSemicompleteBipartiteOn
    {G : LabelledDigraph V L} {V₁ V₂ : Set V} (h : G.IsCompleteBipartiteOn V₁ V₂) :
    G.IsSemicompleteBipartiteOn V₁ V₂ :=
  ⟨h.1, Or.inl h.2⟩

end CutsLevelsSubgraphs

section MorphismsAndContractions

universe u₁ u₂ u₃ v

/-- Isomorphism of labelled directed multigraphs, characterized by a vertex bijection preserving
and reflecting labelled arcs (Section 4). -/
@[ext]
structure Iso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G : LabelledDigraph V₁ L) (H : LabelledDigraph V₂ L) where
  /-- Underlying bijection on vertex types. -/
  toEquiv : V₁ ≃ V₂
  /-- Bijection preserves and reflects labelled arcs. -/
  map_adj_iff : ∀ u v l, H.Adj (toEquiv u) (toEquiv v) l ↔ G.Adj u v l

/-- Identity isomorphism `G ≅ G`. -/
def Iso.refl {V : Type u₁} {L : Type v} (G : LabelledDigraph V L) : Iso G G where
  toEquiv := Equiv.refl V
  map_adj_iff _ _ _ := Iff.rfl

/-- Inverse isomorphism `H ≅ G` from `G ≅ H`. -/
def Iso.symm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) : Iso H G where
  toEquiv := φ.toEquiv.symm
  map_adj_iff u v l := by
    have h := (φ.map_adj_iff (φ.toEquiv.symm u) (φ.toEquiv.symm v) l).symm
    simpa using h

/-- Composition of labelled graph isomorphisms. -/
def Iso.trans {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} {K : LabelledDigraph V₃ L}
    (φ : Iso G H) (ψ : Iso H K) : Iso G K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_adj_iff u v l := (ψ.map_adj_iff (φ.toEquiv u) (φ.toEquiv v) l).trans (φ.map_adj_iff u v l)

/-- Induced bijection on arc sets `G.arcSet ≃ H.arcSet` preserving tail, head, and label. -/
def Iso.arcEquiv {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) :
    G.arcSet ≃ H.arcSet where
  toFun e := ⟨(φ.toEquiv e.1.1, φ.toEquiv e.1.2.1, e.1.2.2),
    (φ.map_adj_iff _ _ _).mpr e.2⟩
  invFun e := ⟨(φ.toEquiv.symm e.1.1, φ.toEquiv.symm e.1.2.1, e.1.2.2),
    (φ.symm.map_adj_iff _ _ _).mpr e.2⟩
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

/-- Construct an `Iso` from the explicit pair `(φ, ρ)` of vertex and arc bijections preserving
endpoints and labels (Section 4). -/
def isoOfArcIso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L}
    (φ : V₁ ≃ V₂) (ρ : G.arcSet ≃ H.arcSet)
    (hsrc : ∀ e : G.arcSet, (ρ e).1.1 = φ e.1.1)
    (htgt : ∀ e : G.arcSet, (ρ e).1.2.1 = φ e.1.2.1)
    (hlbl : ∀ e : G.arcSet, (ρ e).1.2.2 = e.1.2.2) :
    Iso G H where
  toEquiv := φ
  map_adj_iff u v l := by
    constructor
    · intro h
      let eH : H.arcSet := ⟨(φ u, φ v, l), h⟩
      let eG := ρ.symm eH
      have hρ : ρ eG = eH := ρ.apply_symm_apply eH
      have hu : φ eG.1.1 = φ u := by rw [← hsrc eG, hρ]
      have hv : φ eG.1.2.1 = φ v := by rw [← htgt eG, hρ]
      have hl : eG.1.2.2 = l := by rw [← hlbl eG, hρ]
      have h2 : G.Adj eG.1.1 eG.1.2.1 eG.1.2.2 := eG.2
      rw [φ.injective hu, φ.injective hv, hl] at h2
      exact h2
    · intro h
      let eG : G.arcSet := ⟨(u, v, l), h⟩
      have h2 : H.Adj (ρ eG).1.1 (ρ eG).1.2.1 (ρ eG).1.2.2 := (ρ eG).2
      rw [hsrc eG, htgt eG, hlbl eG] at h2
      exact h2

/-- Digraph isomorphism on `toDigraph` induced by `Iso G H`. -/
def Iso.toDigraphIso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) :
    G.toDigraph.Iso H.toDigraph where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp [φ.map_adj_iff]

lemma Iso.isAcyclic_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) :
    G.IsAcyclic ↔ H.IsAcyclic :=
  Digraph.Iso.isAcyclic_iff φ.toDigraphIso

end MorphismsAndContractions

end Papers.arxiv_2105_10828

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Šajna, Andrew Wagner, "Covering
   hypergraphs are eulerian", arXiv:2101.04561 (v1), https://arxiv.org/abs/2101.04561. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Hypergraph.Eulerian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Trails

import Mathlib.Data.Nat.Pairing

/-!
# Basic Definitions for Covering Hypergraphs, Euler Families, and Interchanging Cycles

This module formalizes the foundational notions of Section 2 (`Preliminaries`) and the
interchanging/diminishing cycle definitions from Section 4.1 (`The big tools`) of Mateja Šajna and
Andrew Wagner, "Covering hypergraphs are eulerian" (`arXiv:2101.04561v1`), using the canonical
`MultiHypergraph`, `MultiHypergraph.leviGraph`, and `PaperLib.Combinatorics.Hypergraph.Eulerian`
carriers and predicates.

## Main declarations

- `IsCovering`: covering `k`-hypergraphs (`k ≥ 3` and `(k - 1)`-covering `k`-uniform).
- `HyperWalk`, `HyperWalk.anchors`, `HyperWalk.edges`, `HyperWalk.IsTrail`,
  `HyperWalk.IsClosedTrail`, `HyperWalk.IsCycle`: strict alternating hypergraph walks, trails,
  closed trails (`length ≥ 2`), and cycles.
- `IsEulerTour`, `EulerFamily`, `IsEulerian`, `IsQuasiEulerian`, `IsMinimumEulerFamily`:
  Euler tours, anchor-disjoint and edge-disjoint Euler families, and minimum Euler families.
- `IsEulerIncidenceSubgraph`, `correspondingGraph`, `nonTrivialCompCount`,
  `walkGraph`, `graphSymmDiff`, `IsInterchangingCycle`, `IsDiminishingCycle`:
  incidence-graph characterization predicates, the subgraph `G_F` corresponding to an Euler family
  `F`, symmetric difference of simple graphs, and `F`-interchanging / `F`-diminishing cycles.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 2 (``, L73–98): `IsCovering`, `HyperWalk`,
    `HyperWalk.IsTrail`, `HyperWalk.IsClosedTrail`, `HyperWalk.IsCycle`, `IsEulerTour`,
    `EulerFamily`, `IsEulerian`, `IsQuasiEulerian`, `IsMinimumEulerFamily`.
  - Section 4.1 (``, L144–158): `correspondingGraph`, `graphSymmDiff`,
    `IsInterchangingCycle`, `IsDiminishingCycle`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04561

section CoveringHypergraph

variable {V E : Type*}

/-- A `MultiHypergraph V E` is a *covering `k`-hypergraph* (`k ≥ 3`) if it is a `(k - 1)`-covering
`k`-uniform hypergraph. -/
public abbrev IsCovering (H : MultiHypergraph V E) (k : ℕ) : Prop :=
  3 ≤ k ∧ H.IsLCovering (k - 1) k

/-- Definitional unfolding of `IsCovering`. -/
lemma isCovering_def (H : MultiHypergraph V E) (k : ℕ) :
    IsCovering H k ↔
      3 ≤ k ∧ H.verts.Nonempty ∧ H.edges.Nonempty ∧ H.IsUniform k ∧
        ∀ S : Finset V, S ⊆ H.verts → #S = k - 1 → ∃ e ∈ H.edges, S ⊆ H.inc e := by
  refine ⟨fun ⟨hk, hcov⟩ ↦ ⟨hk, hcov.verts_nonempty, hcov.edges_nonempty, hcov.isUniform,
    fun S hS hcard ↦ hcov.exists_edge_superset hS hcard⟩, ?_⟩
  rintro ⟨hk, _, hedges, hunif, hsup⟩
  exact ⟨hk, H.isLCovering_iff.mpr ⟨by omega, by omega, hedges, hunif, hsup⟩⟩

/-- Logical characterization of `IsCovering`. -/
@[simp] lemma isCovering_iff {H : MultiHypergraph V E} {k : ℕ} :
    IsCovering H k ↔
      3 ≤ k ∧ H.verts.Nonempty ∧ H.edges.Nonempty ∧ H.IsUniform k ∧
        ∀ S : Finset V, S ⊆ H.verts → #S = k - 1 → ∃ e ∈ H.edges, S ⊆ H.inc e :=
  isCovering_def H k

lemma IsCovering.three_le {H : MultiHypergraph V E} {k : ℕ} (h : IsCovering H k) : 3 ≤ k := h.1

lemma IsCovering.verts_nonempty {H : MultiHypergraph V E} {k : ℕ} (h : IsCovering H k) :
    H.verts.Nonempty := h.2.verts_nonempty

lemma IsCovering.edges_nonempty {H : MultiHypergraph V E} {k : ℕ} (h : IsCovering H k) :
    H.edges.Nonempty := h.2.edges_nonempty

lemma IsCovering.isUniform {H : MultiHypergraph V E} {k : ℕ} (h : IsCovering H k) :
    H.IsUniform k := h.2.isUniform

lemma IsCovering.exists_edge_superset {H : MultiHypergraph V E} {k : ℕ} (h : IsCovering H k)
    {S : Finset V} (hS : S ⊆ H.verts) (hcard : #S = k - 1) :
    ∃ e ∈ H.edges, S ⊆ H.inc e :=
  h.2.exists_edge_superset hS hcard

lemma IsCovering.le_card_verts {H : MultiHypergraph V E} {k : ℕ} (h : IsCovering H k) :
    k ≤ #H.verts :=
  h.2.card_inc_le_card_verts

/-- In a covering `3`-hypergraph, every pair of distinct vertices lies in at least one edge. -/
lemma IsCovering.exists_edge_pair {H : MultiHypergraph V E} (h : IsCovering H 3)
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) :
    ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e := by
  classical
  have hsub : ({u, v} : Finset V) ⊆ H.verts := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · exact (Finset.mem_singleton.mp hx) ▸ hv
  have hcard : #({u, v} : Finset V) = 3 - 1 := by
    rw [Finset.card_pair huv]
  obtain ⟨e, he, hinc⟩ := h.exists_edge_superset hsub hcard
  exact ⟨e, he, hinc (Finset.mem_insert_self u {v}),
    hinc (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩

/-- Any covering `3`-hypergraph on at least `4` vertices has at least `2` edges. -/
lemma IsCovering.two_le_card_edges_of_four_le_verts {H : MultiHypergraph V E}
    (h : IsCovering H 3) (hcard : 4 ≤ #H.verts) : 2 ≤ #H.edges := by
  classical
  obtain ⟨e₀, he₀⟩ := h.edges_nonempty
  have hsub : H.inc e₀ ⊆ H.verts := H.inc_subset_verts he₀
  have hne : (H.verts \ H.inc e₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub' : H.verts ⊆ H.inc e₀ := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub'
    rw [h.isUniform e₀ he₀] at hle
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hwV, hwne⟩ := Finset.mem_sdiff.mp hw
  have hinc_ne : (H.inc e₀).Nonempty := by
    rw [← Finset.card_pos, h.isUniform e₀ he₀]; omega
  obtain ⟨u, hu⟩ := hinc_ne
  obtain ⟨e₁, he₁, _, hw1⟩ := h.exists_edge_pair (H.inc_subset_verts he₀ hu) hwV
    (fun hEq ↦ hwne (hEq ▸ hu))
  have hene : e₀ ≠ e₁ := fun hEq ↦ hwne (hEq ▸ hw1)
  have hpair : ({e₀, e₁} : Finset E) ⊆ H.edges := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact he₀
    · exact (Finset.mem_singleton.mp he) ▸ he₁
  calc 2 = #({e₀, e₁} : Finset E) := (Finset.card_pair hene).symm
    _ ≤ #H.edges := Finset.card_le_card hpair

end CoveringHypergraph

section WalksAndTrails

variable {V E : Type*}

/-- A strict walk `v₀ e₁ v₁ ... e_k v_k` in a multi-hypergraph `H`: each step traverses an edge
`e ∈ H.edges` between two distinct vertices `u ≠ v` in `H.inc e`. -/
public abbrev HyperWalk (H : MultiHypergraph V E) : V → V → Type _ := H.Walk

namespace HyperWalk

variable {H : MultiHypergraph V E}

/-- The trivial zero-step walk at a vertex `u ∈ H.verts`. -/
public abbrev nil {u : V} (hu : u ∈ H.verts) : HyperWalk H u u :=
  MultiHypergraph.Walk.nil hu

/-- Prepend a step along `e ∈ H.edges` between distinct incident vertices `u ≠ v`. -/
public abbrev cons {u v w : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hv : v ∈ H.inc e) (hne : u ≠ v) (rest : HyperWalk H v w) : HyperWalk H u w :=
  MultiHypergraph.Walk.cons e he hu hv hne rest

/-- The starting vertex of any `HyperWalk` belongs to `H.verts`. -/
lemma start_mem {u v : V} (W : HyperWalk H u v) : u ∈ H.verts :=
  W.start_mem_verts

/-- The ending vertex of any `HyperWalk` belongs to `H.verts`. -/
lemma end_mem {u v : V} (W : HyperWalk H u v) : v ∈ H.verts :=
  W.end_mem_verts

/-- The list of anchor vertices `[v₀, v₁, ..., v_k]` of a `HyperWalk`. -/
public abbrev anchors {u v : V} (W : HyperWalk H u v) : List V :=
  MultiHypergraph.Walk.anchors W

lemma anchors_nil {u : V} (hu : u ∈ H.verts) : (nil (H := H) hu).anchors = [u] :=
  MultiHypergraph.Walk.anchors_nil hu

lemma anchors_cons {u v w : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hv : v ∈ H.inc e) (hne : u ≠ v) (rest : HyperWalk H v w) :
    (cons e he hu hv hne rest).anchors = u :: rest.anchors :=
  MultiHypergraph.Walk.anchors_cons e he hu hv hne rest

lemma start_mem_anchors {u v : V} (W : HyperWalk H u v) : u ∈ W.anchors :=
  MultiHypergraph.Walk.start_mem_anchors W

lemma end_mem_anchors {u v : V} (W : HyperWalk H u v) : v ∈ W.anchors :=
  MultiHypergraph.Walk.end_mem_anchors W

lemma mem_verts_of_mem_anchors {u v x : V} {W : HyperWalk H u v} (hx : x ∈ W.anchors) :
    x ∈ H.verts :=
  MultiHypergraph.Walk.mem_verts_of_mem_anchors W hx

/-- The list of hyperedges `[e₁, ..., e_k]` traversed by a `HyperWalk`. -/
public abbrev edges {u v : V} (W : HyperWalk H u v) : List E :=
  MultiHypergraph.Walk.edges W

lemma edges_nil {u : V} (hu : u ∈ H.verts) : (nil (H := H) hu).edges = [] :=
  MultiHypergraph.Walk.edges_nil hu

lemma edges_cons {u v w : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hv : v ∈ H.inc e) (hne : u ≠ v) (rest : HyperWalk H v w) :
    (cons e he hu hv hne rest).edges = e :: rest.edges :=
  MultiHypergraph.Walk.edges_cons e he hu hv hne rest

lemma mem_hyperedges_of_mem_edges {u v : V} {W : HyperWalk H u v} {e : E}
    (he : e ∈ W.edges) : e ∈ H.edges :=
  MultiHypergraph.Walk.mem_edges_of_mem_edges W he

/-- The number of edge steps in a `HyperWalk`. -/
public abbrev length {u v : V} (W : HyperWalk H u v) : ℕ :=
  MultiHypergraph.Walk.length W

lemma length_nil {u : V} (hu : u ∈ H.verts) : (nil (H := H) hu).length = 0 :=
  MultiHypergraph.Walk.length_nil hu

lemma length_cons {u v w : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hv : v ∈ H.inc e) (hne : u ≠ v) (rest : HyperWalk H v w) :
    (cons e he hu hv hne rest).length = rest.length + 1 :=
  MultiHypergraph.Walk.length_cons e he hu hv hne rest

lemma anchors_length {u v : V} (W : HyperWalk H u v) : W.anchors.length = W.length + 1 :=
  MultiHypergraph.Walk.length_anchors W

/-- The finite set of anchor vertices of a `HyperWalk`. -/
noncomputable def anchorFinset {u v : V} (W : HyperWalk H u v) : Finset V :=
  @List.toFinset V (Classical.decEq V) W.anchors

lemma anchorFinset_def {u v : V} (W : HyperWalk H u v) :
    W.anchorFinset = @List.toFinset V (Classical.decEq V) W.anchors := by rfl

@[simp] lemma mem_anchorFinset_iff {u v : V} {W : HyperWalk H u v} {x : V} :
    x ∈ W.anchorFinset ↔ x ∈ W.anchors :=
  @List.mem_toFinset V (Classical.decEq V) W.anchors x

/-- The finite set of hyperedges traversed by a `HyperWalk`. -/
noncomputable def edgeFinset {u v : V} (W : HyperWalk H u v) : Finset E :=
  @List.toFinset E (Classical.decEq E) W.edges

lemma edgeFinset_def {u v : V} (W : HyperWalk H u v) :
    W.edgeFinset = @List.toFinset E (Classical.decEq E) W.edges := by rfl

@[simp] lemma mem_edgeFinset_iff {u v : V} {W : HyperWalk H u v} {e : E} :
    e ∈ W.edgeFinset ↔ e ∈ W.edges :=
  @List.mem_toFinset E (Classical.decEq E) W.edges e

/-- A walk is a *trail* if it traverses no hyperedge more than once. -/
public abbrev IsTrail {u v : V} (W : HyperWalk H u v) : Prop :=
  MultiHypergraph.Walk.IsTrail W

lemma isTrail_iff {u v : V} {W : HyperWalk H u v} : W.IsTrail ↔ W.edges.Nodup :=
  MultiHypergraph.Walk.isTrail_iff

/-- A closed walk `u → u` is a *closed trail* if it is a trail of length at least `2`. -/
public abbrev IsClosedTrail {u : V} (W : HyperWalk H u u) : Prop :=
  MultiHypergraph.Walk.IsClosedTrail W

lemma isClosedTrail_iff {u : V} {W : HyperWalk H u u} :
    W.IsClosedTrail ↔ W.IsTrail ∧ 2 ≤ W.length :=
  MultiHypergraph.Walk.isClosedTrail_iff

/-- A closed trail `W` is a *cycle* if its anchor vertices before the final return are pairwise
distinct. -/
def IsCycle {u : V} (W : HyperWalk H u u) : Prop := W.IsClosedTrail ∧ W.anchors.dropLast.Nodup

@[simp] lemma isCycle_iff {u : V} {W : HyperWalk H u u} :
    W.IsCycle ↔ W.IsClosedTrail ∧ W.anchors.dropLast.Nodup := Iff.rfl

/-- Concatenation of `HyperWalk`s. -/
public abbrev append {u v w : V} (W₁ : HyperWalk H u v) (W₂ : HyperWalk H v w) :
    HyperWalk H u w :=
  MultiHypergraph.Walk.append W₁ W₂

lemma append_nil {u w : V} (hu : u ∈ H.verts) (W : HyperWalk H u w) :
    (nil (H := H) hu).append W = W :=
  MultiHypergraph.Walk.nil_append hu W

lemma append_cons {u v x w : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hv : v ∈ H.inc e) (hne : u ≠ v) (W₁ : HyperWalk H v x) (W₂ : HyperWalk H x w) :
    (cons e he hu hv hne W₁).append W₂ = cons e he hu hv hne (W₁.append W₂) :=
  MultiHypergraph.Walk.cons_append e he hu hv hne W₁ W₂

lemma edges_append {u v w : V} (W₁ : HyperWalk H u v) (W₂ : HyperWalk H v w) :
    (W₁.append W₂).edges = W₁.edges ++ W₂.edges :=
  MultiHypergraph.Walk.edges_append W₁ W₂

@[simp] lemma anchors_append {u v w : V} (W₁ : HyperWalk H u v) (W₂ : HyperWalk H v w) :
    (W₁.append W₂).anchors = W₁.anchors.dropLast ++ W₂.anchors := by
  induction W₁ with
  | nil _ => simp
  | cons e he hu hv hne rest ih =>
    have hne_nil : rest.anchors ≠ [] := by
      intro h; have := rest.length_anchors; rw [h] at this; simp at this
    simp [ih, List.dropLast_cons_of_ne_nil hne_nil]

lemma length_append {u v w : V} (W₁ : HyperWalk H u v) (W₂ : HyperWalk H v w) :
    (W₁.append W₂).length = W₁.length + W₂.length :=
  MultiHypergraph.Walk.length_append W₁ W₂

/-- Reversal of a `HyperWalk`. -/
public abbrev reverse {u v : V} (W : HyperWalk H u v) : HyperWalk H v u :=
  MultiHypergraph.Walk.reverse W

lemma edges_reverse {u v : V} (W : HyperWalk H u v) :
    W.reverse.edges = W.edges.reverse :=
  MultiHypergraph.Walk.edges_reverse W

lemma length_reverse {u v : V} (W : HyperWalk H u v) : W.reverse.length = W.length :=
  MultiHypergraph.Walk.length_reverse W

lemma isTrail_reverse_iff {u v : V} (W : HyperWalk H u v) :
    W.reverse.IsTrail ↔ W.IsTrail := by
  simp [MultiHypergraph.Walk.isTrail_iff]

end HyperWalk

end WalksAndTrails

section EulerianProperties

variable {V E : Type*}

/-- A closed trail `W` is an *Euler tour* of `H` if it traverses every edge of `H`. -/
public abbrev IsEulerTour (H : MultiHypergraph V E) {u : V} (W : HyperWalk H u u) : Prop :=
  W.IsEulerTour

lemma isEulerTour_def (H : MultiHypergraph V E) {u : V} (W : HyperWalk H u u) :
    IsEulerTour H W ↔ W.IsClosedTrail ∧ ∀ e ∈ H.edges, e ∈ W.edges :=
  MultiHypergraph.Walk.isEulerTour_iff

lemma isEulerTour_iff {H : MultiHypergraph V E} {u : V} {W : HyperWalk H u u} :
    IsEulerTour H W ↔ W.IsClosedTrail ∧ ∀ e ∈ H.edges, e ∈ W.edges :=
  MultiHypergraph.Walk.isEulerTour_iff

/-- An *Euler family* of a multi-hypergraph `H`: a finite collection of pairwise anchor-disjoint and
edge-disjoint closed trails that jointly traverse every edge of `H`. -/
structure EulerFamily (H : MultiHypergraph V E) where
  /-- The number of closed-trail components in the family. -/
  size : ℕ
  /-- The indexed closed trails (anchor base vertex and closed walk). -/
  comp : Fin size → Σ u : V, HyperWalk H u u
  /-- Every component is a closed trail of length at least `2`. -/
  isClosedTrail : ∀ i : Fin size, (comp i).2.IsClosedTrail
  /-- Distinct components have disjoint anchor vertex sets. -/
  pairwise_anchorDisjoint :
    Pairwise (fun i j ↦ Disjoint (comp i).2.anchorFinset (comp j).2.anchorFinset)
  /-- Distinct components traverse disjoint edge sets. -/
  pairwise_edgeDisjoint :
    Pairwise (fun i j ↦ Disjoint (comp i).2.edgeFinset (comp j).2.edgeFinset)
  /-- Every hyperedge of `H` is traversed by at least one component. -/
  covers_edges : ∀ e ∈ H.edges, ∃ i : Fin size, e ∈ (comp i).2.edges

/-- View a bundled `EulerFamily H` as an indexed family satisfying `H.IsEulerFamily`. -/
theorem EulerFamily.toIsEulerFamily {H : MultiHypergraph V E} (F : EulerFamily H) :
    H.IsEulerFamily (u := fun i ↦ (F.comp i).1) (fun i ↦ (F.comp i).2) :=
  H.isEulerFamily_iff.mpr
    ⟨F.isClosedTrail,
      fun _ _ hij _x hxi hxj ↦ Finset.disjoint_left.mp (F.pairwise_anchorDisjoint hij)
        (HyperWalk.mem_anchorFinset_iff.mpr hxi) (HyperWalk.mem_anchorFinset_iff.mpr hxj),
      fun _ _ hij _e hei hej ↦ Finset.disjoint_left.mp (F.pairwise_edgeDisjoint hij)
        (HyperWalk.mem_edgeFinset_iff.mpr hei) (HyperWalk.mem_edgeFinset_iff.mpr hej),
      F.covers_edges⟩

/-- Construct an `EulerFamily H` from an indexed family satisfying `H.IsEulerFamily`. -/
def EulerFamily.ofIsEulerFamily {H : MultiHypergraph V E} {m : ℕ} {u : Fin m → V}
    {F : ∀ i : Fin m, H.Walk (u i) (u i)} (hF : H.IsEulerFamily F) : EulerFamily H where
  size := m
  comp i := ⟨u i, F i⟩
  isClosedTrail := (H.isEulerFamily_iff.mp hF).1
  pairwise_anchorDisjoint _ _ hij := Finset.disjoint_left.mpr fun _ hxi hxj ↦
    (H.isEulerFamily_iff.mp hF).2.1 hij
      (HyperWalk.mem_anchorFinset_iff.mp hxi) (HyperWalk.mem_anchorFinset_iff.mp hxj)
  pairwise_edgeDisjoint _ _ hij := Finset.disjoint_left.mpr fun _ hei hej ↦
    (H.isEulerFamily_iff.mp hF).2.2.1 hij
      (HyperWalk.mem_edgeFinset_iff.mp hei) (HyperWalk.mem_edgeFinset_iff.mp hej)
  covers_edges := (H.isEulerFamily_iff.mp hF).2.2.2

/-- A multi-hypergraph `H` is *eulerian* if it is empty or admits an Euler tour. -/
public abbrev IsEulerian (H : MultiHypergraph V E) : Prop :=
  H.IsEulerian

lemma isEulerian_def (H : MultiHypergraph V E) :
    IsEulerian H ↔ H.edges = ∅ ∨ ∃ (u : V) (W : HyperWalk H u u), IsEulerTour H W :=
  H.isEulerian_iff.trans (or_congr Iff.rfl H.admitsEulerTour_iff)

lemma isEulerian_iff {H : MultiHypergraph V E} :
    IsEulerian H ↔ H.edges = ∅ ∨ ∃ (u : V) (W : HyperWalk H u u), IsEulerTour H W :=
  isEulerian_def H

/-- A multi-hypergraph `H` is *quasi-eulerian* if it is empty or admits an Euler family. -/
public abbrev IsQuasiEulerian (H : MultiHypergraph V E) : Prop :=
  H.IsQuasiEulerian

lemma isQuasiEulerian_def (H : MultiHypergraph V E) :
    IsQuasiEulerian H ↔ H.edges = ∅ ∨ Nonempty (EulerFamily H) :=
  calc IsQuasiEulerian H
    _ ↔ H.edges = ∅ ∨ H.AdmitsEulerFamily := H.isQuasiEulerian_iff
    _ ↔ H.edges = ∅ ∨ ∃ (m : ℕ) (u : Fin m → V) (F : ∀ i : Fin m, H.Walk (u i) (u i)),
          H.IsEulerFamily F := or_congr Iff.rfl H.admitsEulerFamily_iff
    _ ↔ H.edges = ∅ ∨ Nonempty (EulerFamily H) :=
        or_congr Iff.rfl
          ⟨fun ⟨_, _, _, hF⟩ ↦ ⟨EulerFamily.ofIsEulerFamily hF⟩,
            fun ⟨F⟩ ↦ ⟨F.size, fun i ↦ (F.comp i).1, fun i ↦ (F.comp i).2, F.toIsEulerFamily⟩⟩

lemma isQuasiEulerian_iff {H : MultiHypergraph V E} :
    IsQuasiEulerian H ↔ H.edges = ∅ ∨ Nonempty (EulerFamily H) :=
  isQuasiEulerian_def H

/-- An Euler family `F` of `H` is *minimum* if it has the smallest number of components among all
Euler families of `H`. -/
def IsMinimumEulerFamily (H : MultiHypergraph V E) (F : EulerFamily H) : Prop :=
  ∀ F' : EulerFamily H, F.size ≤ F'.size

lemma isMinimumEulerFamily_def (H : MultiHypergraph V E) (F : EulerFamily H) :
    IsMinimumEulerFamily H F ↔ ∀ F' : EulerFamily H, F.size ≤ F'.size := Iff.rfl

@[simp] lemma isMinimumEulerFamily_iff {H : MultiHypergraph V E} {F : EulerFamily H} :
    IsMinimumEulerFamily H F ↔ ∀ F' : EulerFamily H, F.size ≤ F'.size := Iff.rfl

/-- Every Euler tour of `H` yields a `1`-component Euler family of `H`. -/
def IsEulerTour.toEulerFamily {H : MultiHypergraph V E} {u : V} {W : HyperWalk H u u}
    (hW : IsEulerTour H W) : EulerFamily H where
  size := 1
  comp := fun _ ↦ ⟨u, W⟩
  isClosedTrail _ := (isEulerTour_iff.mp hW).1
  pairwise_anchorDisjoint i j hij := False.elim (hij (Subsingleton.elim i j))
  pairwise_edgeDisjoint i j hij := False.elim (hij (Subsingleton.elim i j))
  covers_edges e he := ⟨0, (isEulerTour_iff.mp hW).2 e he⟩

/-- Every Eulerian hypergraph is quasi-eulerian. -/
lemma IsEulerian.isQuasiEulerian {H : MultiHypergraph V E} (h : IsEulerian H) :
    IsQuasiEulerian H :=
  MultiHypergraph.IsEulerian.isQuasiEulerian h

/-- An Euler family of size `1` gives an Euler tour. -/
lemma EulerFamily.exists_eulerTour_of_size_one {H : MultiHypergraph V E} (F : EulerFamily H)
    (h1 : F.size = 1) : ∃ (u : V) (W : HyperWalk H u u), IsEulerTour H W := by
  let i0 : Fin F.size := ⟨0, by omega⟩
  refine ⟨(F.comp i0).1, (F.comp i0).2, isEulerTour_iff.mpr ⟨F.isClosedTrail i0, fun e he ↦ ?_⟩⟩
  obtain ⟨j, hj⟩ := F.covers_edges e he
  have hEq : j = i0 := Fin.ext (by omega)
  exact hEq ▸ hj

/-- Every nonempty Euler family of a nonempty-edge hypergraph has positive size. -/
lemma EulerFamily.pos_size_of_edges_nonempty {H : MultiHypergraph V E} (F : EulerFamily H)
    (hne : H.edges.Nonempty) : 0 < F.size := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨i, _⟩ := F.covers_edges e he
  exact i.pos

/-- A non-empty covering hypergraph with an Euler tour has at least two edges. -/
lemma IsEulerTour.two_le_card_edges {H : MultiHypergraph V E} {u : V} {W : HyperWalk H u u}
    (hW : IsEulerTour H W) : 2 ≤ #H.edges :=
  MultiHypergraph.Walk.IsEulerTour.two_le_card_edges hW

end EulerianProperties

section IncidenceSubgraphs

variable {V E : Type*}

/-- A spanning subgraph `G'` of `H.leviGraph` represents an Euler family if every e-vertex has
degree `2` and every v-vertex has even degree in `G'`. -/
public abbrev IsEulerIncidenceSubgraph (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) : Prop :=
  H.IsQuasiEulerianLeviSubgraph G'

lemma isEulerIncidenceSubgraph_def (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) :
    IsEulerIncidenceSubgraph H G' ↔
      G' ≤ H.leviGraph ∧
        (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
        (∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard) :=
  H.isQuasiEulerianLeviSubgraph_iff

lemma isEulerIncidenceSubgraph_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} :
    IsEulerIncidenceSubgraph H G' ↔
      G' ≤ H.leviGraph ∧
        (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
        (∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard) :=
  H.isQuasiEulerianLeviSubgraph_iff

/-- Number of non-trivial connected components of a simple graph `G'`. -/
noncomputable def nonTrivialCompCount {W : Type*} (G' : SimpleGraph W) : ℕ :=
  Nat.card { C : G'.ConnectedComponent // C.supp.Nontrivial }

lemma nonTrivialCompCount_def {W : Type*} (G' : SimpleGraph W) :
    nonTrivialCompCount G' = Nat.card { C : G'.ConnectedComponent // C.supp.Nontrivial } := by
  rfl

/-- Symmetric difference `G₁ Δ G₂` of two simple graphs on the same vertex type `W`. -/
def graphSymmDiff {W : Type*} (G₁ G₂ : SimpleGraph W) : SimpleGraph W where
  Adj x y := Xor (G₁.Adj x y) (G₂.Adj x y)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, fun k ↦ h2 k.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, fun k ↦ h2 k.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, _⟩ ↦ G₁.loopless.irrefl _ h1)
    (fun ⟨h1, _⟩ ↦ G₂.loopless.irrefl _ h1)⟩

@[simp] lemma graphSymmDiff_adj {W : Type*} {G₁ G₂ : SimpleGraph W} {x y : W} :
    (graphSymmDiff G₁ G₂).Adj x y ↔ Xor (G₁.Adj x y) (G₂.Adj x y) := Iff.rfl

/-- The simple graph on `W` formed by the edges of a walk `c`. -/
def walkGraph {W : Type*} {G : SimpleGraph W} {u v : W} (c : G.Walk u v) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet c.edgeSet

lemma walkGraph_def {W : Type*} {G : SimpleGraph W} {u v : W} (c : G.Walk u v) :
    walkGraph c = SimpleGraph.fromEdgeSet c.edgeSet := by rfl

@[simp] lemma walkGraph_adj {W : Type*} {G : SimpleGraph W} {u v : W} (c : G.Walk u v)
    {x y : W} : (walkGraph c).Adj x y ↔ s(x, y) ∈ c.edgeSet := by
  rw [walkGraph_def, SimpleGraph.fromEdgeSet_adj]
  exact ⟨And.left, fun h ↦ ⟨h, G.ne_of_adj (c.edgeSet_subset_edgeSet h)⟩⟩

lemma walkGraph_le {W : Type*} {G : SimpleGraph W} {u v : W} (c : G.Walk u v) :
    walkGraph c ≤ G := by
  intro x y hxy
  rw [walkGraph_adj] at hxy
  exact c.edgeSet_subset_edgeSet hxy

/-- The set of incidence-graph edges `(v, e)` appearing along a single `HyperWalk`. -/
def walkIncidencePairs {H : MultiHypergraph V E} : ∀ {u v : V}, HyperWalk H u v → Set (V × E)
  | _, _, .nil _ => ∅
  | u, _, .cons (v := v) e _ _ _ _ rest => {(u, e), (v, e)} ∪ walkIncidencePairs rest

@[simp] lemma walkIncidencePairs_nil {H : MultiHypergraph V E} {u : V} (hu : u ∈ H.verts) :
    walkIncidencePairs (HyperWalk.nil (H := H) hu) = ∅ := by rfl

@[simp] lemma walkIncidencePairs_cons {H : MultiHypergraph V E} {u v w : V} (e : E)
    (he : e ∈ H.edges) (hu : u ∈ H.inc e) (hv : v ∈ H.inc e) (hne : u ≠ v)
    (rest : HyperWalk H v w) :
    walkIncidencePairs (HyperWalk.cons e he hu hv hne rest) =
      {(u, e), (v, e)} ∪ walkIncidencePairs rest := by rfl

lemma mem_walkIncidencePairs_implies {H : MultiHypergraph V E} {u v : V}
    {W : HyperWalk H u v} {x : V} {e : E} (h : (x, e) ∈ walkIncidencePairs W) :
    e ∈ W.edges ∧ x ∈ W.anchors ∧ x ∈ H.inc e := by
  induction W with
  | nil _ => simp at h
  | cons e' he' hu' hv' hne' rest ih =>
    simp only [walkIncidencePairs_cons, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
    · exact ⟨by simp, by simp, hu'⟩
    · exact ⟨by simp, by simp [rest.start_mem_anchors], hv'⟩
    · obtain ⟨heW, hxW, hxinc⟩ := ih h
      exact ⟨by simp [heW], by simp [hxW], hxinc⟩

/-- The spanning subgraph `G_F` of `H.leviGraph` corresponding to an Euler family `F`. -/
def correspondingGraph (H : MultiHypergraph V E) (F : EulerFamily H) :
    SimpleGraph (H.verts ⊕ H.edges) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => ∃ i : Fin F.size, (v.1, e.1) ∈ walkIncidencePairs (F.comp i).2
    | Sum.inr e, Sum.inl v => ∃ i : Fin F.size, (v.1, e.1) ∈ walkIncidencePairs (F.comp i).2
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp] lemma correspondingGraph_adj_inl_inr (H : MultiHypergraph V E) (F : EulerFamily H)
    (v : H.verts) (e : H.edges) :
    (correspondingGraph H F).Adj (Sum.inl v) (Sum.inr e) ↔
      ∃ i : Fin F.size, (v.1, e.1) ∈ walkIncidencePairs (F.comp i).2 := Iff.rfl

@[simp] lemma correspondingGraph_adj_inr_inl (H : MultiHypergraph V E) (F : EulerFamily H)
    (e : H.edges) (v : H.verts) :
    (correspondingGraph H F).Adj (Sum.inr e) (Sum.inl v) ↔
      ∃ i : Fin F.size, (v.1, e.1) ∈ walkIncidencePairs (F.comp i).2 := Iff.rfl

@[simp] lemma not_correspondingGraph_adj_inl_inl (H : MultiHypergraph V E) (F : EulerFamily H)
    (v₁ v₂ : H.verts) : ¬ (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inl v₂) := id

@[simp] lemma not_correspondingGraph_adj_inr_inr (H : MultiHypergraph V E) (F : EulerFamily H)
    (e₁ e₂ : H.edges) : ¬ (correspondingGraph H F).Adj (Sum.inr e₁) (Sum.inr e₂) := id

lemma correspondingGraph_le_leviGraph (H : MultiHypergraph V E) (F : EulerFamily H) :
    correspondingGraph H F ≤ H.leviGraph := by
  intro x y hxy
  rcases x with v | e <;> rcases y with w | f
  · exact False.elim hxy
  · obtain ⟨i, hi⟩ := hxy
    exact (mem_walkIncidencePairs_implies hi).2.2
  · obtain ⟨i, hi⟩ := hxy
    exact (mem_walkIncidencePairs_implies hi).2.2
  · exact False.elim hxy

/-- A cycle `c` of `H.leviGraph` is `G'`-interchanging if every e-vertex on `c` meets exactly
one edge of `G' ⊓ walkGraph c`. -/
def IsInterchangingCycle (H : MultiHypergraph V E) (G' : SimpleGraph (H.verts ⊕ H.edges))
    {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ e : H.edges, Sum.inr e ∈ c.support →
    ((G' ⊓ walkGraph c).neighborSet (Sum.inr e)).ncard = 1

lemma isInterchangingCycle_def (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u) :
    IsInterchangingCycle H G' c ↔
      c.IsCycle ∧ ∀ e : H.edges, Sum.inr e ∈ c.support →
        ((G' ⊓ walkGraph c).neighborSet (Sum.inr e)).ncard = 1 := Iff.rfl

@[simp] lemma isInterchangingCycle_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} :
    IsInterchangingCycle H G' c ↔
      c.IsCycle ∧ ∀ e : H.edges, Sum.inr e ∈ c.support →
        ((G' ⊓ walkGraph c).neighborSet (Sum.inr e)).ncard = 1 := Iff.rfl

/-- An interchanging cycle `c` is `G'`-diminishing if `G' Δ walkGraph c` has strictly fewer
non-trivial connected components than `G'`. -/
def IsDiminishingCycle (H : MultiHypergraph V E) (G' : SimpleGraph (H.verts ⊕ H.edges))
    {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u) : Prop :=
  IsInterchangingCycle H G' c ∧
    nonTrivialCompCount (graphSymmDiff G' (walkGraph c)) < nonTrivialCompCount G'

lemma isDiminishingCycle_def (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u) :
    IsDiminishingCycle H G' c ↔
      IsInterchangingCycle H G' c ∧
        nonTrivialCompCount (graphSymmDiff G' (walkGraph c)) < nonTrivialCompCount G' := Iff.rfl

@[simp] lemma isDiminishingCycle_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} :
    IsDiminishingCycle H G' c ↔
      IsInterchangingCycle H G' c ∧
        nonTrivialCompCount (graphSymmDiff G' (walkGraph c)) < nonTrivialCompCount G' := Iff.rfl

end IncidenceSubgraphs

end Papers.arxiv_2101_04561

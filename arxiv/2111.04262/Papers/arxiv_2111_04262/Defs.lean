module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adam Buzzard, Nathan Shank,
"Vertex and Mixed $k$-Diameter Component Connectivity", arXiv:2111.04262 (v1),
https://arxiv.org/abs/2111.04262. Original paper copyright (c) 2021 Adam Buzzard, Nathan Shank,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Data.Finset.Powerset

/-!
# Background and Definitions for $k$-Diameter Component Connectivity

This module formalizes Section 2 ("Background and Definitions") of Adam Buzzard and Nathan Shank,
*Vertex and Mixed $k$-Diameter Component Connectivity* (`arXiv:2111.04262v1`).

In the $k$-diameter component connectivity model, a network modeled by a simple graph $G$ is
operational when at least one connected component of $G$ has diameter at least $k$, and is in a
failure state when every connected component has diameter strictly less than $k$. We formalize
$k$-neighbors, $k$-pairs, geodesic $k$-paths, families of pairwise vertex-disjoint $k$-paths,
operational and failure states, $k$-diameter component vertex and edge disconnecting sets, the
vertex connectivity parameter $CV_k(G)$, the edge connectivity parameter $CE_k(G)$, the mixed
connectivity function $CM_k(G, p)$, connectivity pairs, optimal $p$-sets, and the structural
characterization and disjoint-path lower bounds.

## Main declarations

* Distance and path predicates:
  `SimpleGraph.IsKNeighbor`, `SimpleGraph.HasKNeighbor`, `SimpleGraph.IsKPair`,
  `SimpleGraph.IsKPath`, `SimpleGraph.HasVertexDisjointKPaths`.
* Operational and failure states:
  `SimpleGraph.IsKDiameterOperational`, `SimpleGraph.IsKDiameterFailureState`,
  `SimpleGraph.isKDiameterFailureState_iff_not_exists_isKPair`.
* Single-deletion preservation of vertex-disjoint $k$-paths:
  `SimpleGraph.HasVertexDisjointKPaths.induce_compl_singleton`,
  `SimpleGraph.HasVertexDisjointKPaths.deleteEdges_singleton`.
* Vertex, edge, and mixed $k$-diameter component connectivity:
  `SimpleGraph.IsKDiameterVertexDisconnecting`, `SimpleGraph.cvConnectivity`,
  `SimpleGraph.IsKDiameterEdgeDisconnecting`, `SimpleGraph.ceConnectivity`,
  `SimpleGraph.cmConnectivity`, `SimpleGraph.IsKDiameterConnectivityPair`,
  `SimpleGraph.IsOptimalPSet`.
* Disjoint $k$-path lower bounds:
  `SimpleGraph.HasVertexDisjointKPaths.le_cvConnectivity`,
  `SimpleGraph.HasVertexDisjointKPaths.le_ceConnectivity`,
  `SimpleGraph.HasVertexDisjointKPaths.le_add_of_cmConnectivity_eq`.

## Source correspondence

* Section 2, distance and network-state terminology (lines 82–85):
  `SimpleGraph.IsKNeighbor`, `SimpleGraph.HasKNeighbor`, `SimpleGraph.IsKPair`,
  `SimpleGraph.IsKPath`, `SimpleGraph.HasVertexDisjointKPaths`,
  `SimpleGraph.IsKDiameterOperational`, `SimpleGraph.IsKDiameterFailureState`.
* Lemma 2.1 (`\label{ifandonly}`, lines 88–91):
  `SimpleGraph.isKDiameterFailureState_iff_not_exists_isKPair`.
* Lemma 2.2 (`\label{firsttheorem}`, lines 95–103):
  `SimpleGraph.HasVertexDisjointKPaths.induce_compl_singleton`,
  `SimpleGraph.HasVertexDisjointKPaths.deleteEdges_singleton`.
* Definitions 2.1–2.4 (lines 108–137):
  `SimpleGraph.IsKDiameterVertexDisconnecting`, `SimpleGraph.cvConnectivity`,
  `SimpleGraph.IsKDiameterEdgeDisconnecting`, `SimpleGraph.ceConnectivity`.
* Definition 2.5 (`\label{minedge}`, lines 140–143):
  `SimpleGraph.cmConnectivity`.
* Definitions 2.6–2.7 and connectivity-pair remarks (lines 147–158):
  `SimpleGraph.IsKDiameterConnectivityPair`,
  `SimpleGraph.isKDiameterConnectivityPair_zero`,
  `SimpleGraph.isKDiameterConnectivityPair_cvConnectivity`,
  `SimpleGraph.existsUnique_isKDiameterConnectivityPair`,
  `SimpleGraph.IsOptimalPSet`, `SimpleGraph.exists_isOptimalPSet`.
* Lemma 2.3 (`\label{lowerbound}`, lines 164–173):
  `SimpleGraph.HasVertexDisjointKPaths.le_cvConnectivity`,
  `SimpleGraph.HasVertexDisjointKPaths.le_ceConnectivity`,
  `SimpleGraph.HasVertexDisjointKPaths.le_add_of_cmConnectivity_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_04262

open SimpleGraph

/-! ### 1. Distance-based concepts: $k$-neighbors, $k$-pairs, and $k$-paths -/

section DistanceConcepts

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Vertex `u` is a $k$-neighbor of `v` in `G` (equivalently, `u` and `v` are at distance `k`) if
the shortest-path extended distance `G.edist u v` equals `k`. -/
def IsKNeighbor (G : SimpleGraph V) (k : ℕ) (u v : V) : Prop :=
  G.edist u v = k

theorem isKNeighbor_def (G : SimpleGraph V) (k : ℕ) (u v : V) :
    IsKNeighbor G k u v = (G.edist u v = k) := rfl

@[simp, grind =]
theorem isKNeighbor_iff {k : ℕ} {u v : V} : IsKNeighbor G k u v ↔ G.edist u v = k := Iff.rfl

/-- Being $k$-neighbors in `G` is symmetric. -/
theorem IsKNeighbor.symm {k : ℕ} {u v : V} (h : IsKNeighbor G k u v) : IsKNeighbor G k v u := by
  rw [isKNeighbor_iff, edist_comm]; exact h

/-- Symmetry equivalence for `IsKNeighbor`. -/
theorem isKNeighbor_comm {k : ℕ} {u v : V} : IsKNeighbor G k u v ↔ IsKNeighbor G k v u :=
  ⟨IsKNeighbor.symm, IsKNeighbor.symm⟩

/-- For positive `k`, `u` and `v` are $k$-neighbors if and only if the `ℕ`-valued distance
`G.dist u v` equals `k`. -/
theorem isKNeighbor_iff_dist {k : ℕ} (hk : 0 < k) {u v : V} :
    IsKNeighbor G k u v ↔ G.dist u v = k := by
  rw [isKNeighbor_iff]
  refine ⟨fun h ↦ by simp [dist, h], fun h ↦ ?_⟩
  have hne : G.dist u v ≠ 0 := by omega
  rw [← (Reachable.of_dist_ne_zero hne).coe_dist_eq_edist, h]

/-- A vertex `u` has a $k$-neighbor in `G` if there exists a vertex at extended distance `k` from
`u`. -/
def HasKNeighbor (G : SimpleGraph V) (k : ℕ) (u : V) : Prop :=
  ∃ x : V, IsKNeighbor G k u x

theorem hasKNeighbor_def (G : SimpleGraph V) (k : ℕ) (u : V) :
    HasKNeighbor G k u = (∃ x : V, IsKNeighbor G k u x) := rfl

@[simp, grind =]
theorem hasKNeighbor_iff {k : ℕ} {u : V} :
    HasKNeighbor G k u ↔ ∃ x : V, IsKNeighbor G k u x := Iff.rfl

/-- An unordered pair `p : Sym2 V` is a $k$-pair in `G` if its two vertices are at extended
distance `k` in `G`. -/
def IsKPair (G : SimpleGraph V) (k : ℕ) (p : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ IsKNeighbor G k u v, fun _ _ ↦ propext isKNeighbor_comm⟩ p

theorem isKPair_def (G : SimpleGraph V) (k : ℕ) (p : Sym2 V) :
    IsKPair G k p =
      Sym2.lift ⟨fun u v ↦ IsKNeighbor G k u v, fun _ _ ↦ propext isKNeighbor_comm⟩ p := rfl

@[simp, grind =]
theorem isKPair_mk {k : ℕ} {u v : V} : IsKPair G k s(u, v) ↔ IsKNeighbor G k u v := Iff.rfl

/-- A graph contains a $k$-pair if and only if some pair of vertices are $k$-neighbors. -/
theorem exists_isKPair_iff {k : ℕ} :
    (∃ p : Sym2 V, IsKPair G k p) ↔ ∃ u v : V, IsKNeighbor G k u v := by
  rw [Sym2.exists]; rfl

/-- A walk `p : G.Walk u v` is a $k$-path in `G` if `p` is a path of length `k` between vertices
at shortest-path extended distance `k` (that is, a geodesic of length `k`). -/
def IsKPath (G : SimpleGraph V) (k : ℕ) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ p.length = k ∧ G.edist u v = k

theorem isKPath_def (G : SimpleGraph V) (k : ℕ) {u v : V} (p : G.Walk u v) :
    IsKPath G k p = (p.IsPath ∧ p.length = k ∧ G.edist u v = k) := rfl

@[simp, grind =]
theorem isKPath_iff {k : ℕ} {u v : V} {p : G.Walk u v} :
    IsKPath G k p ↔ p.IsPath ∧ p.length = k ∧ G.edist u v = k := Iff.rfl

/-- Any walk of length `k` between vertices at extended distance `k` is automatically a simple
path, so `IsKPath G k p` is equivalent to `p.length = k ∧ G.edist u v = k`. -/
theorem isKPath_iff_length_and_edist {k : ℕ} {u v : V} {p : G.Walk u v} :
    IsKPath G k p ↔ p.length = k ∧ G.edist u v = k := by
  refine ⟨fun ⟨_, hl, hd⟩ ↦ ⟨hl, hd⟩, fun ⟨hl, hd⟩ ↦ ⟨?_, hl, hd⟩⟩
  apply Walk.isPath_of_length_eq_dist
  simp [dist, hd, hl]

/-- Every $k$-path is a simple path. -/
theorem IsKPath.isPath {k : ℕ} {u v : V} {p : G.Walk u v} (h : IsKPath G k p) : p.IsPath := h.1

/-- The length of a $k$-path equals `k`. -/
theorem IsKPath.length_eq {k : ℕ} {u v : V} {p : G.Walk u v} (h : IsKPath G k p) : p.length = k :=
  h.2.1

/-- The endpoints of a $k$-path are at extended distance `k`. -/
theorem IsKPath.edist_eq {k : ℕ} {u v : V} {p : G.Walk u v} (h : IsKPath G k p) :
    G.edist u v = k := h.2.2

/-- The endpoints of a $k$-path are $k$-neighbors. -/
theorem IsKPath.isKNeighbor {k : ℕ} {u v : V} {p : G.Walk u v} (h : IsKPath G k p) :
    IsKNeighbor G k u v := h.2.2

/-- A simple graph `G` contains `m` pairwise vertex-disjoint $k$-paths if there exist `m` walks
indexed by `Fin m`, each a $k$-path in `G`, whose vertex supports are pairwise disjoint. -/
def HasVertexDisjointKPaths (G : SimpleGraph V) (k m : ℕ) : Prop :=
  ∃ (u v : Fin m → V) (p : ∀ i, G.Walk (u i) (v i)),
    (∀ i, IsKPath G k (p i)) ∧ Pairwise fun i j ↦ List.Disjoint (p i).support (p j).support

theorem hasVertexDisjointKPaths_def (G : SimpleGraph V) (k m : ℕ) :
    HasVertexDisjointKPaths G k m =
      (∃ (u v : Fin m → V) (p : ∀ i, G.Walk (u i) (v i)),
        (∀ i, IsKPath G k (p i)) ∧
          Pairwise fun i j ↦ List.Disjoint (p i).support (p j).support) := rfl

@[simp]
theorem hasVertexDisjointKPaths_zero (G : SimpleGraph V) (k : ℕ) :
    HasVertexDisjointKPaths G k 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Having `m` pairwise vertex-disjoint $k$-paths is downward-closed in `m`. -/
theorem HasVertexDisjointKPaths.mono {k m m' : ℕ} (hle : m' ≤ m)
    (h : HasVertexDisjointKPaths G k m) : HasVertexDisjointKPaths G k m' := by
  obtain ⟨u, v, p, hp, hdisj⟩ := h
  refine ⟨fun i ↦ u (Fin.castLE hle i), fun i ↦ v (Fin.castLE hle i),
    fun i ↦ p (Fin.castLE hle i), fun i ↦ hp (Fin.castLE hle i),
    fun _ _ hij ↦ hdisj ((Fin.castLE_injective hle).ne hij)⟩

/-- If `G` contains `m` pairwise vertex-disjoint $k$-paths on a finite vertex type `V`, then
`m * (k + 1) ≤ Fintype.card V`. -/
theorem HasVertexDisjointKPaths.mul_le_card [Fintype V] {k m : ℕ}
    (h : HasVertexDisjointKPaths G k m) : m * (k + 1) ≤ Fintype.card V := by
  classical
  obtain ⟨u, v, p, hp, hdisj⟩ := h
  let S : Fin m → Finset V := fun i ↦ (p i).support.toFinset
  have hcard : ∀ i : Fin m, (S i).card = k + 1 := fun i ↦ by
    rw [List.toFinset_card_of_nodup (hp i).isPath.support_nodup, Walk.length_support,
      (hp i).length_eq]
  have hpair : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)),
      i ≠ j → Disjoint (S i) (S j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hdisj hij (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)
  calc
    m * (k + 1) = ∑ i : Fin m, (S i).card := by simp [hcard]
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hpair).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

private lemma Iso.hasVertexDisjointKPaths_map (f : G ≃g G') {k m : ℕ}
    (h : HasVertexDisjointKPaths G k m) : HasVertexDisjointKPaths G' k m := by
  obtain ⟨u, v, p, hp, hdisj⟩ := h
  refine ⟨fun i ↦ f (u i), fun i ↦ f (v i), fun i ↦ (p i).map f.toHom, fun i ↦ ?_, ?_⟩
  · rw [isKPath_iff_length_and_edist, Walk.length_map, f.edist_eq]
    exact ⟨(hp i).length_eq, (hp i).edist_eq⟩
  · intro i j hij x hxi hxj
    rw [Walk.support_map, List.mem_map] at hxi hxj
    obtain ⟨a, ha, rfl⟩ := hxi
    obtain ⟨b, hb, hfab⟩ := hxj
    have hab : b = a := f.injective hfab
    exact hdisj hij ha (hab ▸ hb)

/-- Graph isomorphisms preserve the existence of `m` pairwise vertex-disjoint $k$-paths. -/
theorem Iso.hasVertexDisjointKPaths_iff (e : G ≃g G') {k m : ℕ} :
    HasVertexDisjointKPaths G k m ↔ HasVertexDisjointKPaths G' k m :=
  ⟨Iso.hasVertexDisjointKPaths_map e, Iso.hasVertexDisjointKPaths_map (e.symm : G' ≃g G)⟩

end DistanceConcepts

/-! ### 2. Operational and failure states and the $k$-pair characterization -/

section OperationalAndFailureState

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A simple graph `G` is operational in the $k$-diameter component connectivity model if at least
one connected component of `G` has induced extended diameter at least `k`. -/
def IsKDiameterOperational (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.ConnectedComponent, (k : ℕ∞) ≤ (G.induce c.supp).ediam

theorem isKDiameterOperational_def (G : SimpleGraph V) (k : ℕ) :
    IsKDiameterOperational G k =
      (∃ c : G.ConnectedComponent, (k : ℕ∞) ≤ (G.induce c.supp).ediam) := rfl

theorem isKDiameterOperational_iff {k : ℕ} :
    IsKDiameterOperational G k ↔
      ∃ c : G.ConnectedComponent, (k : ℕ∞) ≤ (G.induce c.supp).ediam := Iff.rfl

/-- A simple graph `G` is in a failure state in the $k$-diameter component connectivity model if
every connected component of `G` has induced extended diameter strictly less than `k`. -/
def IsKDiameterFailureState (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ c : G.ConnectedComponent, (G.induce c.supp).ediam < (k : ℕ∞)

theorem isKDiameterFailureState_def (G : SimpleGraph V) (k : ℕ) :
    IsKDiameterFailureState G k =
      (∀ c : G.ConnectedComponent, (G.induce c.supp).ediam < (k : ℕ∞)) := rfl

theorem isKDiameterFailureState_iff {k : ℕ} :
    IsKDiameterFailureState G k ↔
      ∀ c : G.ConnectedComponent, (G.induce c.supp).ediam < (k : ℕ∞) := Iff.rfl

@[simp]
theorem isKDiameterFailureState_iff_not_operational {k : ℕ} :
    IsKDiameterFailureState G k ↔ ¬ IsKDiameterOperational G k := by
  simp [IsKDiameterFailureState, IsKDiameterOperational]

private lemma mem_supp_of_walk {c : G.ConnectedComponent} {u v : V} (hu : u ∈ c.supp)
    (w : G.Walk u v) : ∀ z ∈ w.support, z ∈ c.supp := by
  induction w with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | cons hadj p ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ hu) (ih (c.mem_supp_of_adj_mem_supp hu hadj) z)

/-- The induced subgraph on a connected component `c` preserves shortest-path extended distances
from `G`. -/
@[simp]
theorem ConnectedComponent.edist_induce_supp (c : G.ConnectedComponent) (u v : c.supp) :
    (G.induce c.supp).edist u v = G.edist u.1 v.1 := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := (c.reachable_of_mem_supp u.2 v.2).exists_walk_length_eq_edist
    let w' : (G.induce c.supp).Walk u v := w.induce c.supp (mem_supp_of_walk u.2 w)
    have hlen : w'.length = w.length := by
      have hl := congrArg Walk.length (Walk.map_induce (s := c.supp) w (mem_supp_of_walk u.2 w))
      rwa [Walk.length_map] at hl
    calc
      (G.induce c.supp).edist u v ≤ w'.length := edist_le w'
      _ = G.edist u.1 v.1 := by rw [hlen, hw]
  · exact (Embedding.induce (G := G) c.supp).toHom.edist_le u v

/-- The induced subgraph on a connected component `c` preserves `ℕ`-valued shortest-path distances
from `G`. -/
@[simp]
theorem ConnectedComponent.dist_induce_supp (c : G.ConnectedComponent) (u v : c.supp) :
    (G.induce c.supp).dist u v = G.dist u.1 v.1 :=
  congrArg ENat.toNat (ConnectedComponent.edist_induce_supp c u v)

private lemma coe_diam_induce_supp [Finite V] (c : G.ConnectedComponent) :
    ((G.induce c.supp).diam : ℕ∞) = (G.induce c.supp).ediam := by
  have hconn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  have hne : Nonempty c.supp := hconn.nonempty
  exact (G.induce c.supp).natCast_diam_eq_ediam_iff.mpr
    ((G.induce c.supp).connected_iff_ediam_ne_top.mp hconn)

/-- On a finite graph, `G` is operational in the $k$-diameter component connectivity model if and
only if some connected component has `ℕ`-valued diameter at least `k`. -/
theorem isKDiameterOperational_iff_diam [Finite V] {k : ℕ} :
    IsKDiameterOperational G k ↔ ∃ c : G.ConnectedComponent, k ≤ (G.induce c.supp).diam := by
  rw [isKDiameterOperational_iff]
  exact exists_congr fun c ↦ by rw [← coe_diam_induce_supp c, Nat.cast_le]

/-- On a finite graph, `G` is in a failure state in the $k$-diameter component connectivity model
if and only if every connected component has `ℕ`-valued diameter strictly less than `k`. -/
theorem isKDiameterFailureState_iff_diam [Finite V] {k : ℕ} :
    IsKDiameterFailureState G k ↔ ∀ c : G.ConnectedComponent, (G.induce c.supp).diam < k := by
  rw [isKDiameterFailureState_iff]
  exact forall_congr' fun c ↦ by rw [← coe_diam_induce_supp c, Nat.cast_lt]

private lemma ediam_induce_supp_lt_iff (c : G.ConnectedComponent) (k : ℕ) :
    (G.induce c.supp).ediam < (k : ℕ∞) ↔
      ∀ u v : c.supp, (G.induce c.supp).edist u v < (k : ℕ∞) := by
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact ⟨fun h ↦ (not_lt_zero h).elim, fun h ↦ (not_lt_zero (h ⟨x, hx⟩ ⟨x, hx⟩)).elim⟩
  | succ m =>
    have hlt : ∀ x : ℕ∞, x < ((m + 1 : ℕ) : ℕ∞) ↔ x ≤ (m : ℕ∞) := fun x ↦ by
      cases x with
      | top => simp
      | coe n => norm_cast; omega
    rw [hlt, ediam_le_iff]
    exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ (hlt _).symm

/-- A simple graph `G` is in a $k$-diameter failure state if and only if every pair of mutually
reachable vertices in `G` has extended distance strictly less than `k`. -/
theorem isKDiameterFailureState_iff_forall_edist_lt {k : ℕ} :
    IsKDiameterFailureState G k ↔ ∀ u v : V, G.Reachable u v → G.edist u v < k := by
  rw [isKDiameterFailureState_iff]
  constructor
  · intro h u v hreach
    let c : G.ConnectedComponent := G.connectedComponentMk u
    have hu : u ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
    have hv : v ∈ c.supp := (ConnectedComponent.sound hreach).symm
    have hlt := (ediam_induce_supp_lt_iff c k).mp (h c) ⟨u, hu⟩ ⟨v, hv⟩
    rwa [ConnectedComponent.edist_induce_supp c] at hlt
  · intro h c
    rw [ediam_induce_supp_lt_iff]
    intro u v
    rw [ConnectedComponent.edist_induce_supp c]
    exact h u.1 v.1 (c.reachable_of_mem_supp u.2 v.2)

/-- A simple graph `G` is in a $k$-diameter failure state if and only if `G` contains no
$k$-pair. -/
theorem isKDiameterFailureState_iff_not_exists_isKPair (G : SimpleGraph V) (k : ℕ) :
    IsKDiameterFailureState G k ↔ ¬ ∃ p : Sym2 V, IsKPair G k p := by
  rw [isKDiameterFailureState_iff_forall_edist_lt, exists_isKPair_iff]
  constructor
  · rintro h ⟨u, v, huv⟩
    rw [isKNeighbor_iff] at huv
    have hreach : G.Reachable u v :=
      reachable_of_edist_ne_top (by rw [huv]; exact ENat.natCast_ne_top k)
    exact (h u v hreach).ne huv
  · intro h u v hreach
    by_contra! hge
    have hkle : k ≤ G.dist u v := Nat.cast_le.mp (hge.trans_eq hreach.coe_dist_eq_edist.symm)
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    have htake_dist : (w.take k).length = G.dist u (w.getVert k) :=
      length_eq_dist_of_subwalk hw (w.isSubwalk_take k)
    have htake_len : (w.take k).length = k := by
      rw [Walk.take_length, hw]; exact Nat.min_eq_left hkle
    have hed_k : G.edist u (w.getVert k) = k := by
      rw [← (w.take k).reachable.coe_dist_eq_edist, ← htake_dist, htake_len]
    exact h ⟨u, w.getVert k, hed_k⟩

/-- A simple graph `G` is in a $k$-diameter failure state if and only if no vertex in `G` has a
$k$-neighbor. -/
theorem isKDiameterFailureState_iff_forall_not_hasKNeighbor {k : ℕ} :
    IsKDiameterFailureState G k ↔ ∀ u : V, ¬ HasKNeighbor G k u := by
  rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff]
  simp only [hasKNeighbor_iff, not_exists]

/-- A simple graph `G` is in a $k$-diameter failure state if and only if every pair of mutually
reachable vertices has `ℕ`-valued distance strictly less than `k`. -/
theorem isKDiameterFailureState_iff_forall_dist_lt {k : ℕ} :
    IsKDiameterFailureState G k ↔ ∀ u v : V, G.Reachable u v → G.dist u v < k := by
  rw [isKDiameterFailureState_iff_forall_edist_lt]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun hr ↦ ?_
  rw [← hr.coe_dist_eq_edist, Nat.cast_lt]

/-- If the extended diameter of `G` is strictly less than `k`, then `G` is in a $k$-diameter
failure state. -/
theorem isKDiameterFailureState_of_ediam_lt {k : ℕ} (h : G.ediam < k) :
    IsKDiameterFailureState G k :=
  isKDiameterFailureState_iff_forall_edist_lt.mpr fun _ _ _ ↦ edist_le_ediam.trans_lt h

/-- A finite connected graph `G` is in a $k$-diameter failure state if and only if `G.diam < k`. -/
theorem Connected.isKDiameterFailureState_iff_diam_lt [Finite V] {k : ℕ} (hG : G.Connected) :
    IsKDiameterFailureState G k ↔ G.diam < k := by
  have hne : Nonempty V := hG.nonempty
  have hdiam : (G.diam : ℕ∞) = G.ediam :=
    G.natCast_diam_eq_ediam_iff.mpr (G.connected_iff_ediam_ne_top.mp hG)
  rw [isKDiameterFailureState_iff_forall_edist_lt, ← Nat.cast_lt (α := ℕ∞), hdiam]
  refine ⟨fun h ↦ ?_, fun h _ _ _ ↦ edist_le_ediam.trans_lt h⟩
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  exact huv ▸ h u v (hG u v)

/-- If a finite graph has at most `k` vertices, then it is in a $k$-diameter failure state. -/
theorem isKDiameterFailureState_of_card_le [Fintype V] {k : ℕ} (h : Fintype.card V ≤ k) :
    IsKDiameterFailureState G k := by
  rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff]
  rintro ⟨u, v, huv⟩
  rw [isKNeighbor_iff] at huv
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe huv
  have hkpath : IsKPath G k p := isKPath_iff_length_and_edist.mpr ⟨hp, huv⟩
  have hsingle : HasVertexDisjointKPaths G k 1 :=
    ⟨fun _ ↦ u, fun _ ↦ v, fun _ ↦ p, fun _ ↦ hkpath,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hmul := hsingle.mul_le_card
  omega

/-- If every connected component of a finite graph `G` has cardinality `Nat.card c.supp ≤ k`, then
`G` is in a $k$-diameter failure state. -/
theorem isKDiameterFailureState_of_component_card_le [Finite V] {k : ℕ}
    (h : ∀ c : G.ConnectedComponent, Nat.card c.supp ≤ k) :
    IsKDiameterFailureState G k := by
  rw [isKDiameterFailureState_iff]
  intro c
  cases nonempty_fintype c.supp
  have hcard : Fintype.card c.supp ≤ k := Nat.card_eq_fintype_card (α := c.supp) ▸ h c
  have hfail : IsKDiameterFailureState (G.induce c.supp) k :=
    isKDiameterFailureState_of_card_le hcard
  have hdiam_lt : (G.induce c.supp).diam < k :=
    (Connected.isKDiameterFailureState_iff_diam_lt c.connected_toSimpleGraph).mp hfail
  rwa [← coe_diam_induce_supp c, Nat.cast_lt]

/-- Graph isomorphisms preserve the $k$-diameter failure state property. -/
theorem Iso.isKDiameterFailureState_iff (e : G ≃g G') {k : ℕ} :
    IsKDiameterFailureState G k ↔ IsKDiameterFailureState G' k := by
  rw [isKDiameterFailureState_iff_not_exists_isKPair,
    isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff, exists_isKPair_iff]
  refine not_iff_not.mpr ⟨?_, ?_⟩
  · rintro ⟨u, v, huv⟩; exact ⟨e u, e v, by simpa [isKNeighbor_iff] using huv⟩
  · rintro ⟨u', v', huv'⟩; exact ⟨e.symm u', e.symm v', by simpa [isKNeighbor_iff] using huv'⟩

/-- Graph isomorphisms preserve the $k$-diameter operational property. -/
theorem Iso.isKDiameterOperational_iff (e : G ≃g G') {k : ℕ} :
    IsKDiameterOperational G k ↔ IsKDiameterOperational G' k := by
  simpa [isKDiameterFailureState_iff_not_operational] using
    (Iso.isKDiameterFailureState_iff e (k := k)).not

end OperationalAndFailureState

/-! ### 3. Single-vertex and single-edge deletions on vertex-disjoint $k$-paths -/

section DeletionPreservation

private lemma exists_fin_embedding_avoiding {m : ℕ} {P : Fin m → Prop}
    (hP : ∀ i j, P i → P j → i = j) :
    ∃ f : Fin (m - 1) ↪ Fin m, ∀ x, ¬ P (f x) := by
  cases m with
  | zero => exact ⟨⟨Fin.elim0, fun x ↦ x.elim0⟩, fun x ↦ x.elim0⟩
  | succ n =>
    classical
    by_cases hex : ∃ i₀ : Fin (n + 1), P i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      exact ⟨⟨i₀.succAbove, Fin.succAbove_right_injective⟩,
        fun x hx ↦ Fin.succAbove_ne i₀ x (hP _ _ hx hi₀)⟩
    · push Not at hex
      exact ⟨⟨Fin.castSucc, Fin.castSucc_injective n⟩, fun x ↦ hex (Fin.castSucc x)⟩

private def induceTransIso {V : Type*} (G : SimpleGraph V) (s : Set V) (t : Set s)
    (u : Set V) (hu : ∀ x : V, x ∈ u ↔ ∃ hx : x ∈ s, (⟨x, hx⟩ : s) ∈ t) :
    (G.induce s).induce t ≃g G.induce u where
  toFun z := ⟨z.1.1, (hu z.1.1).mpr ⟨z.1.2, z.2⟩⟩
  invFun w := ⟨⟨w.1, ((hu w.1).mp w.2).1⟩, ((hu w.1).mp w.2).2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Deleting a single vertex `v` from `G` leaves at least `m - 1` pairwise vertex-disjoint
$k$-paths whenever `G` contains `m` pairwise vertex-disjoint $k$-paths. -/
theorem HasVertexDisjointKPaths.induce_compl_singleton {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (h : HasVertexDisjointKPaths G k m) (v : V) :
    HasVertexDisjointKPaths (G.induce ({v}ᶜ : Set V)) k (m - 1) := by
  obtain ⟨u, w, p, hp, hdisj⟩ := h
  obtain ⟨f, hf⟩ := exists_fin_embedding_avoiding (P := fun i ↦ v ∈ (p i).support)
    (fun i j hi hj ↦ by by_contra hij; exact hdisj hij hi hj)
  have hmem : ∀ (x : Fin (m - 1)) (z : V), z ∈ (p (f x)).support → z ∈ ({v}ᶜ : Set V) :=
    fun x z hz hzv ↦ hf x (hzv ▸ hz)
  let u' : Fin (m - 1) → ({v}ᶜ : Set V) :=
    fun x ↦ ⟨u (f x), hmem x _ (Walk.start_mem_support _)⟩
  let w' : Fin (m - 1) → ({v}ᶜ : Set V) :=
    fun x ↦ ⟨w (f x), hmem x _ (Walk.end_mem_support _)⟩
  let q : ∀ x, (G.induce ({v}ᶜ : Set V)).Walk (u' x) (w' x) :=
    fun x ↦ (p (f x)).induce ({v}ᶜ : Set V) (hmem x)
  have hmap : ∀ x, (q x).map (Embedding.induce (G := G) ({v}ᶜ : Set V)).toHom = p (f x) :=
    fun x ↦ Walk.map_induce (s := ({v}ᶜ : Set V)) (p (f x)) (hmem x)
  refine ⟨u', w', q, fun x ↦ ?_, ?_⟩
  · rw [isKPath_iff_length_and_edist]
    have hlen : (q x).length = k := by
      have hl := congrArg Walk.length (hmap x)
      rw [Walk.length_map] at hl
      exact hl.trans (hp (f x)).length_eq
    refine ⟨hlen, le_antisymm (by simpa [hlen] using edist_le (q x)) ?_⟩
    have hle := (Embedding.induce (G := G) ({v}ᶜ : Set V)).toHom.edist_le (u' x) (w' x)
    simpa [u', w', (hp (f x)).edist_eq] using hle
  · intro x y hxy z hzx hzy
    have hsupp : ∀ a, z ∈ (q a).support → z.1 ∈ (p (f a)).support := by
      intro a hza
      have hm := congrArg Walk.support (hmap a)
      rw [Walk.support_map] at hm
      exact hm ▸ List.mem_map_of_mem hza
    exact hdisj (f.injective.ne hxy) (hsupp x hzx) (hsupp y hzy)

/-- Deleting a single unordered pair `e` from the edge set of `G` leaves at least `m - 1` pairwise
vertex-disjoint $k$-paths whenever `G` contains `m` pairwise vertex-disjoint $k$-paths. -/
theorem HasVertexDisjointKPaths.deleteEdges_singleton {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (h : HasVertexDisjointKPaths G k m) (e : Sym2 V) :
    HasVertexDisjointKPaths (G.deleteEdges ({e} : Set (Sym2 V))) k (m - 1) := by
  obtain ⟨u, w, p, hp, hdisj⟩ := h
  have huniq : ∀ i j : Fin m, e ∈ (p i).edges → e ∈ (p j).edges → i = j := by
    refine Sym2.ind (fun a b i j hi hj ↦ ?_) e
    by_contra hij
    exact hdisj hij (Walk.mem_support_of_mem_edges hi (Sym2.mem_mk_left a b))
      (Walk.mem_support_of_mem_edges hj (Sym2.mem_mk_left a b))
  obtain ⟨f, hf⟩ := exists_fin_embedding_avoiding huniq
  let q : ∀ x, (G.deleteEdges ({e} : Set (Sym2 V))).Walk (u (f x)) (w (f x)) :=
    fun x ↦ (p (f x)).toDeleteEdge e (hf x)
  refine ⟨fun x ↦ u (f x), fun x ↦ w (f x), q, fun x ↦ ?_, ?_⟩
  · rw [isKPath_iff_length_and_edist]
    have hlen : (q x).length = k := by simpa [q] using (hp (f x)).length_eq
    refine ⟨hlen, le_antisymm (by simpa [hlen] using edist_le (q x)) ?_⟩
    have hle := edist_anti (u := u (f x)) (v := w (f x)) (G.deleteEdges_le ({e} : Set (Sym2 V)))
    simpa [(hp (f x)).edist_eq] using hle
  · intro x y hxy z hzx hzy
    simp only [q, Walk.toDeleteEdge, Walk.toDeleteEdges, Walk.support_transfer] at hzx hzy
    exact hdisj (f.injective.ne hxy) hzx hzy

/-- Deleting any finite vertex set `V'` from `G` leaves at least `m - V'.card` pairwise
vertex-disjoint $k$-paths. -/
theorem HasVertexDisjointKPaths.induce_compl_finset {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (h : HasVertexDisjointKPaths G k m) (V' : Finset V) :
    HasVertexDisjointKPaths (G.induce {x : V | x ∉ V'}) k (m - V'.card) := by
  classical
  induction V' using Finset.induction with
  | empty =>
    have huniv : {x : V | x ∉ (∅ : Finset V)} = Set.univ := by ext; simp
    rw [huniv, Finset.card_empty, Nat.sub_zero]
    exact (Iso.hasVertexDisjointKPaths_iff (G.induceUnivIso.symm : G ≃g G.induce Set.univ)).mp h
  | @insert v s hvs ih =>
    have hiso :
        (G.induce {x : V | x ∉ s}).induce ({(⟨v, hvs⟩ : {x : V | x ∉ s})}ᶜ : Set _) ≃g
          G.induce {x : V | x ∉ insert v s} :=
      induceTransIso G {x : V | x ∉ s} ({(⟨v, hvs⟩ : {x : V | x ∉ s})}ᶜ : Set _)
        {x : V | x ∉ insert v s} (fun x ↦ by
          simp only [Set.mem_ofPred_eq, Finset.mem_insert, not_or, Set.mem_compl_iff,
            Set.mem_singleton_iff, Subtype.mk.injEq]
          tauto)
    rw [Finset.card_insert_of_notMem hvs, ← Nat.sub_sub]
    exact (Iso.hasVertexDisjointKPaths_iff hiso).mp (ih.induce_compl_singleton ⟨v, hvs⟩)

/-- Deleting any finite set `E'` of unordered vertex pairs from `G` leaves at least `m - E'.card`
pairwise vertex-disjoint $k$-paths. -/
theorem HasVertexDisjointKPaths.deleteEdges_finset {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (h : HasVertexDisjointKPaths G k m) (E' : Finset (Sym2 V)) :
    HasVertexDisjointKPaths (G.deleteEdges (E' : Set (Sym2 V))) k (m - E'.card) := by
  classical
  induction E' using Finset.induction with
  | empty => simpa [deleteEdges_empty] using h
  | @insert e s hes ih =>
    have heq : (G.deleteEdges (s : Set (Sym2 V))).deleteEdges ({e} : Set (Sym2 V)) =
        G.deleteEdges (↑(insert e s) : Set (Sym2 V)) := by
      rw [deleteEdges_deleteEdges, Finset.coe_insert, Set.insert_eq, Set.union_comm]
    rw [Finset.card_insert_of_notMem hes, ← Nat.sub_sub, ← heq]
    exact ih.deleteEdges_singleton e

end DeletionPreservation

/-! ### 4. Vertex, edge, and mixed $k$-diameter component connectivity parameters -/

section ConnectivityParameters

variable {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}

private lemma bijOn_compl_map {U₁ U₂ : Type*} (f : U₁ ≃ U₂) (V₁ : Finset U₁) :
    Set.BijOn f {x : U₁ | x ∉ V₁} {y : U₂ | y ∉ V₁.map f.toEmbedding} := by
  refine ⟨fun x hx hmem ↦ hx ?_, f.injective.injOn, fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp hmem
    exact (f.injective hfa) ▸ ha
  · refine ⟨f.symm y, fun hmem ↦ hy ?_, f.apply_symm_apply y⟩
    exact Finset.mem_map.mpr ⟨f.symm y, hmem, f.apply_symm_apply y⟩

private lemma notMem_map_subtype_compl (v : V) (W' : Finset ({v}ᶜ : Set V)) :
    v ∉ W'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  intro hmem
  obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hmem
  exact y.2 hy

private def induceInsertComplIso [DecidableEq V] (G : SimpleGraph V) (v : V)
    (W' : Finset ({v}ᶜ : Set V)) :
    (G.induce ({v}ᶜ : Set V)).induce {y : ({v}ᶜ : Set V) | y ∉ W'} ≃g
      G.induce {x : V | x ∉ insert v (W'.map ⟨Subtype.val, Subtype.val_injective⟩)} :=
  induceTransIso G ({v}ᶜ : Set V) {y : ({v}ᶜ : Set V) | y ∉ W'}
    {x : V | x ∉ insert v (W'.map ⟨Subtype.val, Subtype.val_injective⟩)} (fun x ↦ by
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk, not_or, not_exists, not_and, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hxv, hxW⟩ ↦ ⟨hxv, fun hy ↦ hxW ⟨x, hxv⟩ hy rfl⟩,
        fun ⟨hxv, hxW⟩ ↦ ⟨hxv, fun y hy hyx ↦ ?_⟩⟩
      have hy_eq : y = ⟨x, hxv⟩ := Subtype.ext hyx
      exact hxW (hy_eq ▸ hy))

private def induceEraseComplIso [DecidableEq V] (G : SimpleGraph V) {V' : Finset V} {v : V}
    (hv : v ∈ V') :
    (G.induce ({v}ᶜ : Set V)).induce
        {y : ({v}ᶜ : Set V) | y ∉ V'.subtype fun x ↦ x ∈ ({v}ᶜ : Set V)} ≃g
      G.induce {x : V | x ∉ V'} :=
  induceTransIso G ({v}ᶜ : Set V)
    {y : ({v}ᶜ : Set V) | y ∉ V'.subtype fun x ↦ x ∈ ({v}ᶜ : Set V)}
    {x : V | x ∉ V'} (fun x ↦ by
      simp only [Set.mem_ofPred_eq, Finset.mem_subtype, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun hxV' ↦ ⟨fun hxv ↦ hxV' (hxv ▸ hv), hxV'⟩, fun ⟨_, hxV'⟩ ↦ hxV'⟩)

private lemma card_subtype_compl_add_one [DecidableEq V] {V' : Finset V} {v : V} (hv : v ∈ V') :
    (V'.subtype fun x ↦ x ∈ ({v}ᶜ : Set V)).card + 1 = V'.card := by
  have hmap :
      (V'.subtype fun x ↦ x ∈ ({v}ᶜ : Set V)).map ⟨Subtype.val, Subtype.val_injective⟩ =
        V'.erase v := by
    ext x; simp [Finset.mem_erase, and_comm]
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map] at hc
  rw [hc, Finset.card_erase_add_one hv]

/-- A finite vertex subset `V'` of `G` is a $k$-diameter component vertex disconnecting set if no
vertex of the induced subgraph `G - V'` has a $k$-neighbor. -/
def IsKDiameterVertexDisconnecting (G : SimpleGraph V) (k : ℕ) (V' : Finset V) : Prop :=
  ∀ u : {x : V // x ∉ V'}, ¬ HasKNeighbor (G.induce {x : V | x ∉ V'}) k u

theorem isKDiameterVertexDisconnecting_def (G : SimpleGraph V) (k : ℕ) (V' : Finset V) :
    IsKDiameterVertexDisconnecting G k V' =
      (∀ u : {x : V // x ∉ V'}, ¬ HasKNeighbor (G.induce {x : V | x ∉ V'}) k u) := rfl

@[simp]
theorem isKDiameterVertexDisconnecting_iff_failureState {k : ℕ} {V' : Finset V} :
    IsKDiameterVertexDisconnecting G k V' ↔
      IsKDiameterFailureState (G.induce {x : V | x ∉ V'}) k :=
  (isKDiameterFailureState_iff_forall_not_hasKNeighbor (G := G.induce {x : V | x ∉ V'})).symm

/-- The empty vertex set is $k$-diameter vertex disconnecting if and only if `G` is already in a
failure state. -/
theorem isKDiameterVertexDisconnecting_empty {k : ℕ} :
    IsKDiameterVertexDisconnecting G k ∅ ↔ IsKDiameterFailureState G k := by
  rw [isKDiameterVertexDisconnecting_iff_failureState]
  have huniv : {x : V | x ∉ (∅ : Finset V)} = Set.univ := by ext; simp
  rw [huniv]
  exact Iso.isKDiameterFailureState_iff G.induceUnivIso

/-- Deleting all vertices of a finite graph always produces a $k$-diameter vertex disconnecting
set. -/
theorem isKDiameterVertexDisconnecting_univ [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKDiameterVertexDisconnecting G k Finset.univ :=
  fun u ↦ False.elim (u.2 (Finset.mem_univ u.1))

/-- The $k$-diameter component vertex connectivity parameter $CV_k(G)$ of a simple graph `G` is
the minimum cardinality of a finite $k$-diameter component vertex disconnecting set. -/
noncomputable def cvConnectivity (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ V' : Finset V, V'.card = m ∧ IsKDiameterVertexDisconnecting G k V'}

theorem cvConnectivity_def (G : SimpleGraph V) (k : ℕ) :
    cvConnectivity G k =
      sInf {m : ℕ | ∃ V' : Finset V, V'.card = m ∧ IsKDiameterVertexDisconnecting G k V'} := rfl

/-- Every finite graph admits a $k$-diameter component vertex disconnecting set of cardinality
`cvConnectivity G k`. -/
theorem exists_isKDiameterVertexDisconnecting_card_eq_cvConnectivity [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ V' : Finset V, V'.card = cvConnectivity G k ∧ IsKDiameterVertexDisconnecting G k V' := by
  cases nonempty_fintype V
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ V' : Finset V, V'.card = m ∧ IsKDiameterVertexDisconnecting G k V'})
    ⟨Finset.univ.card, Finset.univ, rfl, isKDiameterVertexDisconnecting_univ G k⟩

/-- The cardinality of any $k$-diameter component vertex disconnecting set is at least
`cvConnectivity G k`. -/
theorem cvConnectivity_le_card {k : ℕ} (V' : Finset V)
    (h : IsKDiameterVertexDisconnecting G k V') : cvConnectivity G k ≤ V'.card :=
  Nat.sInf_le ⟨V', rfl, h⟩

/-- If `G - V'` is in a $k$-diameter failure state, then `cvConnectivity G k ≤ V'.card`. -/
theorem cvConnectivity_le_card_of_induce_failureState {k : ℕ} (V' : Finset V)
    (h : IsKDiameterFailureState (G.induce {x : V | x ∉ V'}) k) :
    cvConnectivity G k ≤ V'.card :=
  cvConnectivity_le_card V' (isKDiameterVertexDisconnecting_iff_failureState.mpr h)

/-- For any finite graph `G`, `cvConnectivity G k ≤ Fintype.card V`. -/
theorem cvConnectivity_le_card_univ [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    cvConnectivity G k ≤ Fintype.card V := by
  simpa using cvConnectivity_le_card Finset.univ (isKDiameterVertexDisconnecting_univ G k)

@[simp]
theorem cvConnectivity_eq_zero_iff [Finite V] {k : ℕ} :
    cvConnectivity G k = 0 ↔ IsKDiameterFailureState G k := by
  constructor
  · intro h
    obtain ⟨V', hcard, hV'⟩ := exists_isKDiameterVertexDisconnecting_card_eq_cvConnectivity G k
    rw [h, Finset.card_eq_zero] at hcard
    subst hcard
    exact isKDiameterVertexDisconnecting_empty.mp hV'
  · intro h
    exact Nat.eq_zero_of_le_zero
      (cvConnectivity_le_card ∅ (isKDiameterVertexDisconnecting_empty.mpr h))

private lemma Iso.mem_cvConnectivity_set (f : G ≃g G') {k m : ℕ}
    (h : ∃ V₁ : Finset V, V₁.card = m ∧ IsKDiameterVertexDisconnecting G k V₁) :
    ∃ V₂ : Finset V', V₂.card = m ∧ IsKDiameterVertexDisconnecting G' k V₂ := by
  obtain ⟨V₁, rfl, hV₁⟩ := h
  refine ⟨V₁.map f.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
  rw [isKDiameterVertexDisconnecting_iff_failureState] at hV₁ ⊢
  exact (Iso.isKDiameterFailureState_iff (f.induce (bijOn_compl_map f.toEquiv V₁))).mp hV₁

/-- Graph isomorphisms preserve the $k$-diameter component vertex connectivity parameter. -/
theorem Iso.cvConnectivity_eq (e : G ≃g G') (k : ℕ) :
    cvConnectivity G k = cvConnectivity G' k := by
  rw [cvConnectivity_def, cvConnectivity_def]
  congr 1
  ext m
  exact ⟨Iso.mem_cvConnectivity_set e, Iso.mem_cvConnectivity_set (e.symm : G' ≃g G)⟩

/-- Deleting one vertex `v` decreases `cvConnectivity` by at most `1`:
`cvConnectivity G k ≤ cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1`. -/
theorem cvConnectivity_le_induce_compl_singleton_add_one [Finite V] (G : SimpleGraph V) (k : ℕ)
    (v : V) :
    cvConnectivity G k ≤ cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1 := by
  classical
  obtain ⟨W', hW'card, hW'⟩ :=
    exists_isKDiameterVertexDisconnecting_card_eq_cvConnectivity (G.induce ({v}ᶜ : Set V)) k
  let V' : Finset V := insert v (W'.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hcard : V'.card = cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1 := by
    rw [Finset.card_insert_of_notMem (notMem_map_subtype_compl v W'), Finset.card_map, hW'card]
  rw [← hcard]
  apply cvConnectivity_le_card_of_induce_failureState
  rw [isKDiameterVertexDisconnecting_iff_failureState] at hW'
  exact (Iso.isKDiameterFailureState_iff (induceInsertComplIso G v W')).mp hW'

/-- If `V'` is a $k$-diameter vertex disconnecting set containing `v`, then
`cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1 ≤ V'.card`. -/
theorem cvConnectivity_induce_compl_singleton_add_one_le_card {k : ℕ} {V' : Finset V}
    {v : V} (hV' : IsKDiameterVertexDisconnecting G k V') (hv : v ∈ V') :
    cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1 ≤ V'.card := by
  classical
  rw [← card_subtype_compl_add_one hv]
  refine Nat.add_le_add_right ?_ 1
  apply cvConnectivity_le_card_of_induce_failureState
  rw [isKDiameterVertexDisconnecting_iff_failureState] at hV'
  exact (Iso.isKDiameterFailureState_iff (induceEraseComplIso G hv).symm).mp hV'

/-- When `G` is not already in a $k$-diameter failure state, some single-vertex deletion satisfies
`cvConnectivity G k = cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1`. -/
theorem exists_cvConnectivity_eq_induce_compl_singleton_add_one [Finite V] {k : ℕ}
    (hfail : ¬ IsKDiameterFailureState G k) :
    ∃ v : V, cvConnectivity G k = cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1 := by
  obtain ⟨V', hcard, hV'⟩ := exists_isKDiameterVertexDisconnecting_card_eq_cvConnectivity G k
  have hne : V'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hfail (isKDiameterVertexDisconnecting_empty.mp hV')
  obtain ⟨v, hv⟩ := hne
  refine ⟨v, le_antisymm (cvConnectivity_le_induce_compl_singleton_add_one G k v) ?_⟩
  rw [← hcard]
  exact cvConnectivity_induce_compl_singleton_add_one_le_card hV' hv

/-- When `G` is not in a $k$-diameter failure state and all single-vertex deletions have the same
`cvConnectivity` as `G - {v}`,
`cvConnectivity G k = cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1`. -/
theorem cvConnectivity_induce_compl_singleton_add_one [Finite V] {k : ℕ}
    (hfail : ¬ IsKDiameterFailureState G k) (v : V)
    (hEq : ∀ u : V,
      cvConnectivity (G.induce ({u}ᶜ : Set V)) k = cvConnectivity (G.induce ({v}ᶜ : Set V)) k) :
    cvConnectivity G k = cvConnectivity (G.induce ({v}ᶜ : Set V)) k + 1 := by
  obtain ⟨u, hu⟩ := exists_cvConnectivity_eq_induce_compl_singleton_add_one hfail
  rw [hu, hEq u]

/-- When `G` is not in a $k$-diameter failure state and every single-vertex deletion `G - {v}` is
isomorphic to `H`, `cvConnectivity G k = cvConnectivity H k + 1`. -/
theorem cvConnectivity_eq_add_one_of_forall_induce_iso [Finite V] {k : ℕ}
    (hfail : ¬ IsKDiameterFailureState G k)
    (hiso : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H)) :
    cvConnectivity G k = cvConnectivity H k + 1 := by
  obtain ⟨v, hv⟩ := exists_cvConnectivity_eq_induce_compl_singleton_add_one hfail
  obtain ⟨e⟩ := hiso v
  rw [hv, Iso.cvConnectivity_eq e k]

/-- A finite set `E'` of unordered vertex pairs is a $k$-diameter component edge disconnecting set
of `G` if `E'` is a subset of `G.edgeSet` and no vertex of `G - E'` has a $k$-neighbor. -/
def IsKDiameterEdgeDisconnecting (G : SimpleGraph V) (k : ℕ) (E' : Finset (Sym2 V)) : Prop :=
  (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ u : V, ¬ HasKNeighbor (G.deleteEdges (E' : Set (Sym2 V))) k u

theorem isKDiameterEdgeDisconnecting_def (G : SimpleGraph V) (k : ℕ) (E' : Finset (Sym2 V)) :
    IsKDiameterEdgeDisconnecting G k E' =
      ((E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ∀ u : V, ¬ HasKNeighbor (G.deleteEdges (E' : Set (Sym2 V))) k u) := rfl

@[simp]
theorem isKDiameterEdgeDisconnecting_iff_failureState {k : ℕ} {E' : Finset (Sym2 V)} :
    IsKDiameterEdgeDisconnecting G k E' ↔
      (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
        IsKDiameterFailureState (G.deleteEdges (E' : Set (Sym2 V))) k :=
  and_congr_right'
    (isKDiameterFailureState_iff_forall_not_hasKNeighbor
      (G := G.deleteEdges (E' : Set (Sym2 V)))).symm

/-- The $k$-diameter component edge connectivity parameter $CE_k(G)$ of a simple graph `G` is the
minimum cardinality of a finite $k$-diameter component edge disconnecting set. -/
noncomputable def ceConnectivity (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ E' : Finset (Sym2 V), E'.card = m ∧ IsKDiameterEdgeDisconnecting G k E'}

theorem ceConnectivity_def (G : SimpleGraph V) (k : ℕ) :
    ceConnectivity G k =
      sInf {m : ℕ | ∃ E' : Finset (Sym2 V), E'.card = m ∧ IsKDiameterEdgeDisconnecting G k E'} :=
  rfl

private lemma bot_isKDiameterFailureState {k : ℕ} (hk : 0 < k) :
    IsKDiameterFailureState (⊥ : SimpleGraph V) k := by
  rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff]
  rintro ⟨u, v, huv⟩
  rw [isKNeighbor_iff] at huv
  by_cases heq : u = v
  · subst heq
    rw [edist_self] at huv
    have hk0 : 0 = k := Nat.cast_injective huv
    omega
  · rw [edist_bot_of_ne heq] at huv
    exact ENat.top_ne_natCast k huv

/-- For positive `k`, every finite graph admits a $k$-diameter component edge disconnecting set of
cardinality `ceConnectivity G k`. -/
theorem exists_isKDiameterEdgeDisconnecting_card_eq_ceConnectivity [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) :
    ∃ E' : Finset (Sym2 V), E'.card = ceConnectivity G k ∧ IsKDiameterEdgeDisconnecting G k E' := by
  classical
  cases nonempty_fintype V
  have hdisc : IsKDiameterEdgeDisconnecting G k G.edgeFinset := by
    rw [isKDiameterEdgeDisconnecting_iff_failureState, coe_edgeFinset]
    refine ⟨Set.Subset.rfl, ?_⟩
    rw [deleteEdges_eq_bot.mpr Set.Subset.rfl]
    exact bot_isKDiameterFailureState hk
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ E' : Finset (Sym2 V), E'.card = m ∧ IsKDiameterEdgeDisconnecting G k E'})
    ⟨G.edgeFinset.card, G.edgeFinset, rfl, hdisc⟩

/-- The cardinality of any $k$-diameter component edge disconnecting set is at least
`ceConnectivity G k`. -/
theorem ceConnectivity_le_card {k : ℕ} (E' : Finset (Sym2 V))
    (h : IsKDiameterEdgeDisconnecting G k E') : ceConnectivity G k ≤ E'.card :=
  Nat.sInf_le ⟨E', rfl, h⟩

/-- If deleting an arbitrary finite set `E'` of vertex pairs (not necessarily all edges of `G`)
renders `G` into a $k$-diameter failure state, then `ceConnectivity G k ≤ E'.card`. -/
theorem ceConnectivity_le_card_of_deleteEdges_failureState [Finite V] {k : ℕ}
    (E' : Finset (Sym2 V)) (h : IsKDiameterFailureState (G.deleteEdges (E' : Set (Sym2 V))) k) :
    ceConnectivity G k ≤ E'.card := by
  classical
  cases nonempty_fintype V
  let E'' : Finset (Sym2 V) := E' ∩ G.edgeFinset
  have hsub : (E'' : Set (Sym2 V)) ⊆ G.edgeSet := by simp [E'']
  have hdel : G.deleteEdges (E'' : Set (Sym2 V)) = G.deleteEdges (E' : Set (Sym2 V)) := by
    simp only [E'', Finset.coe_inter, coe_edgeFinset]
    exact (G.deleteEdges_eq_inter_edgeSet (E' : Set (Sym2 V))).symm
  have hdisc : IsKDiameterEdgeDisconnecting G k E'' :=
    isKDiameterEdgeDisconnecting_iff_failureState.mpr ⟨hsub, hdel ▸ h⟩
  exact (ceConnectivity_le_card E'' hdisc).trans (Finset.card_le_card Finset.inter_subset_left)

/-- If `G` is already in a $k$-diameter failure state, then `ceConnectivity G k = 0`. -/
theorem ceConnectivity_eq_zero_of_isKDiameterFailureState {k : ℕ}
    (h : IsKDiameterFailureState G k) : ceConnectivity G k = 0 := by
  have hdisc : IsKDiameterEdgeDisconnecting G k ∅ := by
    rw [isKDiameterEdgeDisconnecting_iff_failureState, Finset.coe_empty, deleteEdges_empty]
    exact ⟨Set.empty_subset _, h⟩
  exact Nat.eq_zero_of_le_zero (ceConnectivity_le_card ∅ hdisc)

@[simp]
theorem ceConnectivity_eq_zero_iff [Finite V] {k : ℕ} (hk : 0 < k) :
    ceConnectivity G k = 0 ↔ IsKDiameterFailureState G k := by
  refine ⟨fun h ↦ ?_, ceConnectivity_eq_zero_of_isKDiameterFailureState⟩
  obtain ⟨E', hcard, hE'⟩ := exists_isKDiameterEdgeDisconnecting_card_eq_ceConnectivity G hk
  rw [h, Finset.card_eq_zero] at hcard
  subst hcard
  rw [isKDiameterEdgeDisconnecting_iff_failureState, Finset.coe_empty, deleteEdges_empty] at hE'
  exact hE'.2

private def isoDeleteEdges (e : G ≃g G') (s : Set (Sym2 V)) :
    G.deleteEdges s ≃g G'.deleteEdges (Sym2.map e '' s) where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, e.map_adj_iff]
    refine and_congr_right' (not_iff_not.mpr ?_)
    constructor
    · rintro ⟨z, hz, hzeq⟩
      have hzv : z = s(u, v) := (Sym2.map.injective e.injective) (by simpa using hzeq)
      exact hzv ▸ hz
    · exact fun huv ↦ ⟨s(u, v), huv, rfl⟩

private lemma Iso.mem_ceConnectivity_set (f : G ≃g G') {k m : ℕ}
    (h : ∃ E₁ : Finset (Sym2 V), E₁.card = m ∧ IsKDiameterEdgeDisconnecting G k E₁) :
    ∃ E₂ : Finset (Sym2 V'), E₂.card = m ∧ IsKDiameterEdgeDisconnecting G' k E₂ := by
  obtain ⟨E₁, rfl, hE₁⟩ := h
  let emb : Sym2 V ↪ Sym2 V' := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  let E₂ : Finset (Sym2 V') := E₁.map emb
  refine ⟨E₂, Finset.card_map _, ?_⟩
  rw [isKDiameterEdgeDisconnecting_iff_failureState] at hE₁ ⊢
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [E₂, emb, Finset.coe_map, Set.mem_image, Function.Embedding.coeFn_mk] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact f.map_mem_edgeSet_iff.mpr (hE₁.1 hw)
  · have hcoe : (E₂ : Set (Sym2 V')) = Sym2.map f '' (E₁ : Set (Sym2 V)) := by simp [E₂, emb]
    rw [hcoe]
    exact (Iso.isKDiameterFailureState_iff (isoDeleteEdges f (E₁ : Set (Sym2 V)))).mp hE₁.2

/-- Graph isomorphisms preserve the $k$-diameter component edge connectivity parameter. -/
theorem Iso.ceConnectivity_eq (e : G ≃g G') (k : ℕ) :
    ceConnectivity G k = ceConnectivity G' k := by
  rw [ceConnectivity_def, ceConnectivity_def]
  congr 1
  ext m
  exact ⟨Iso.mem_ceConnectivity_set e, Iso.mem_ceConnectivity_set (e.symm : G' ≃g G)⟩

/-- The $k$-diameter component connectivity function $CM_k(G, p)$ of a simple graph `G`, defined as
the minimum of `ceConnectivity (G.induce {x : V | x ∉ V'}) k` over all finite vertex subsets `V'`
of cardinality `p`. -/
noncomputable def cmConnectivity (G : SimpleGraph V) (k p : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ V' : Finset V, V'.card = p ∧ ceConnectivity (G.induce {x : V | x ∉ V'}) k = q}

theorem cmConnectivity_def (G : SimpleGraph V) (k p : ℕ) :
    cmConnectivity G k p =
      sInf {q : ℕ |
        ∃ V' : Finset V, V'.card = p ∧ ceConnectivity (G.induce {x : V | x ∉ V'}) k = q} := rfl

/-- An ordered pair `(p, q)` is a $k$-diameter component connectivity pair of `G` if
`p ≤ cvConnectivity G k` and `cmConnectivity G k p = q`. -/
def IsKDiameterConnectivityPair (G : SimpleGraph V) (k : ℕ) (pair : ℕ × ℕ) : Prop :=
  pair.1 ≤ cvConnectivity G k ∧ cmConnectivity G k pair.1 = pair.2

theorem isKDiameterConnectivityPair_def (G : SimpleGraph V) (k : ℕ) (pair : ℕ × ℕ) :
    IsKDiameterConnectivityPair G k pair =
      (pair.1 ≤ cvConnectivity G k ∧ cmConnectivity G k pair.1 = pair.2) := rfl

@[simp, grind =]
theorem isKDiameterConnectivityPair_iff {k : ℕ} {pair : ℕ × ℕ} :
    IsKDiameterConnectivityPair G k pair ↔
      pair.1 ≤ cvConnectivity G k ∧ cmConnectivity G k pair.1 = pair.2 := Iff.rfl

/-- A finite vertex subset `V'` of cardinality `p` is an optimal $p$-set of `G` if removing `V'`
realizes `cmConnectivity G k p = ceConnectivity (G.induce {x : V | x ∉ V'}) k`. -/
def IsOptimalPSet (G : SimpleGraph V) (k p : ℕ) (V' : Finset V) : Prop :=
  V'.card = p ∧ cmConnectivity G k p = ceConnectivity (G.induce {x : V | x ∉ V'}) k

theorem isOptimalPSet_def (G : SimpleGraph V) (k p : ℕ) (V' : Finset V) :
    IsOptimalPSet G k p V' =
      (V'.card = p ∧ cmConnectivity G k p = ceConnectivity (G.induce {x : V | x ∉ V'}) k) := rfl

@[simp, grind =]
theorem isOptimalPSet_iff {k p : ℕ} {V' : Finset V} :
    IsOptimalPSet G k p V' ↔
      V'.card = p ∧ cmConnectivity G k p = ceConnectivity (G.induce {x : V | x ∉ V'}) k := Iff.rfl

/-- For every finite vertex subset `V'`, `cmConnectivity G k V'.card` is bounded above by
`ceConnectivity (G.induce {x : V | x ∉ V'}) k`. -/
theorem cmConnectivity_le_ceConnectivity_induce (G : SimpleGraph V) (k : ℕ) (V' : Finset V) :
    cmConnectivity G k V'.card ≤ ceConnectivity (G.induce {x : V | x ∉ V'}) k :=
  Nat.sInf_le ⟨V', rfl, rfl⟩

/-- If `V'.card = p`, then `cmConnectivity G k p ≤ ceConnectivity (G.induce {x : V | x ∉ V'}) k`. -/
theorem cmConnectivity_le_ceConnectivity_induce_of_card_eq {k p : ℕ} {V' : Finset V}
    (hp : V'.card = p) :
    cmConnectivity G k p ≤ ceConnectivity (G.induce {x : V | x ∉ V'}) k :=
  hp ▸ cmConnectivity_le_ceConnectivity_induce G k V'

/-- For every `p ≤ Fintype.card V`, there exists an optimal $p$-set of `G`. -/
theorem exists_isOptimalPSet [Fintype V] (G : SimpleGraph V) (k : ℕ) {p : ℕ}
    (hp : p ≤ Fintype.card V) :
    ∃ V' : Finset V, IsOptimalPSet G k p V' := by
  have hp' : p ≤ (Finset.univ : Finset V).card := by simpa using hp
  obtain ⟨V₀, -, hV₀⟩ := Finset.exists_subset_card_eq hp'
  obtain ⟨V', hcard, hce⟩ := Nat.sInf_mem
    (s := {q : ℕ | ∃ V' : Finset V, V'.card = p ∧ ceConnectivity (G.induce {x : V | x ∉ V'}) k = q})
    ⟨ceConnectivity (G.induce {x : V | x ∉ V₀}) k, V₀, hV₀, rfl⟩
  exact ⟨V', hcard, hce.symm⟩

/-- For every `p ≤ cvConnectivity G k` on a finite graph `G`, there exists an optimal $p$-set of
`G`. -/
theorem exists_isOptimalPSet_of_le_cvConnectivity [Finite V] (G : SimpleGraph V) (k : ℕ) {p : ℕ}
    (hp : p ≤ cvConnectivity G k) :
    ∃ V' : Finset V, IsOptimalPSet G k p V' := by
  cases nonempty_fintype V
  exact exists_isOptimalPSet G k (hp.trans (cvConnectivity_le_card_univ G k))

private lemma Iso.mem_cmConnectivity_set (f : G ≃g G') {k p q : ℕ}
    (h : ∃ V₁ : Finset V, V₁.card = p ∧ ceConnectivity (G.induce {x : V | x ∉ V₁}) k = q) :
    ∃ V₂ : Finset V', V₂.card = p ∧ ceConnectivity (G'.induce {y : V' | y ∉ V₂}) k = q := by
  obtain ⟨V₁, rfl, rfl⟩ := h
  exact ⟨V₁.map f.toEquiv.toEmbedding, Finset.card_map _,
    (Iso.ceConnectivity_eq (f.induce (bijOn_compl_map f.toEquiv V₁)) k).symm⟩

/-- Graph isomorphisms preserve the mixed $k$-diameter component connectivity function. -/
theorem Iso.cmConnectivity_eq (e : G ≃g G') (k p : ℕ) :
    cmConnectivity G k p = cmConnectivity G' k p := by
  rw [cmConnectivity_def, cmConnectivity_def]
  congr 1
  ext q
  exact ⟨Iso.mem_cmConnectivity_set e, Iso.mem_cmConnectivity_set (e.symm : G' ≃g G)⟩

@[simp]
theorem cmConnectivity_zero (G : SimpleGraph V) (k : ℕ) :
    cmConnectivity G k 0 = ceConnectivity G k := by
  have hset :
      {q : ℕ | ∃ V' : Finset V, V'.card = 0 ∧ ceConnectivity (G.induce {x : V | x ∉ V'}) k = q} =
        {ceConnectivity G k} := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.card_eq_zero, exists_eq_left, Set.mem_singleton_iff]
    have huniv : {x : V | x ∉ (∅ : Finset V)} = Set.univ := by ext; simp
    rw [huniv, Iso.ceConnectivity_eq G.induceUnivIso k, eq_comm]
  rw [cmConnectivity_def, hset, csInf_singleton]

/-- If `G` admits a $k$-diameter vertex disconnecting set of cardinality `p`, then
`cmConnectivity G k p = 0`. -/
theorem cmConnectivity_eq_zero_of_exists_isKDiameterVertexDisconnecting {k p : ℕ}
    (h : ∃ V' : Finset V, V'.card = p ∧ IsKDiameterVertexDisconnecting G k V') :
    cmConnectivity G k p = 0 := by
  obtain ⟨V', hcard, hV'⟩ := h
  rw [isKDiameterVertexDisconnecting_iff_failureState] at hV'
  refine Nat.eq_zero_of_le_zero ?_
  calc
    cmConnectivity G k p ≤ ceConnectivity (G.induce {x : V | x ∉ V'}) k :=
      cmConnectivity_le_ceConnectivity_induce_of_card_eq hcard
    _ = 0 := ceConnectivity_eq_zero_of_isKDiameterFailureState hV'

/-- For positive `k` and `p ≤ Fintype.card V`, `cmConnectivity G k p = 0` if and only if `G` has a
$k$-diameter component vertex disconnecting set of cardinality `p`. -/
theorem cmConnectivity_eq_zero_iff [Fintype V] {k p : ℕ} (hk : 0 < k)
    (hp : p ≤ Fintype.card V) :
    cmConnectivity G k p = 0 ↔
      ∃ V' : Finset V, V'.card = p ∧ IsKDiameterVertexDisconnecting G k V' := by
  refine ⟨fun hzero ↦ ?_, cmConnectivity_eq_zero_of_exists_isKDiameterVertexDisconnecting⟩
  obtain ⟨V', hcard, hopt⟩ := exists_isOptimalPSet G k hp
  rw [hzero, eq_comm, ceConnectivity_eq_zero_iff hk,
    ← isKDiameterVertexDisconnecting_iff_failureState] at hopt
  exact ⟨V', hcard, hopt⟩

@[simp]
theorem cmConnectivity_cvConnectivity [Finite V] (G : SimpleGraph V) (k : ℕ) :
    cmConnectivity G k (cvConnectivity G k) = 0 :=
  cmConnectivity_eq_zero_of_exists_isKDiameterVertexDisconnecting
    (exists_isKDiameterVertexDisconnecting_card_eq_cvConnectivity G k)

/-- If `V` is nonempty and every single-vertex deletion `G - {v}` is isomorphic to `H`, then
`cmConnectivity G k (p + 1) = cmConnectivity H k p`. -/
theorem cmConnectivity_succ_of_forall_induce_iso [Nonempty V] {k p : ℕ}
    (hiso : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H)) :
    cmConnectivity G k (p + 1) = cmConnectivity H k p := by
  classical
  rw [cmConnectivity_def, cmConnectivity_def]
  congr 1
  ext q
  constructor
  · rintro ⟨V', hcard, rfl⟩
    obtain ⟨v, hv⟩ : V'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e⟩ := hiso v
    let W₀ : Finset ({v}ᶜ : Set V) := V'.subtype fun x ↦ x ∈ ({v}ᶜ : Set V)
    have hW₀ : W₀.card = p := by
      have hc : W₀.card + 1 = V'.card := card_subtype_compl_add_one hv
      omega
    refine ⟨W₀.map e.toEquiv.toEmbedding, by rw [Finset.card_map, hW₀], ?_⟩
    rw [← Iso.ceConnectivity_eq (e.induce (bijOn_compl_map e.toEquiv W₀)) k,
      Iso.ceConnectivity_eq (induceEraseComplIso G hv) k]
  · rintro ⟨W', hW'card, rfl⟩
    let v : V := Classical.arbitrary V
    obtain ⟨e⟩ := hiso v
    let W₀ : Finset ({v}ᶜ : Set V) := W'.map e.symm.toEquiv.toEmbedding
    let V' : Finset V := insert v (W₀.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hV'card : V'.card = p + 1 := by
      rw [Finset.card_insert_of_notMem (notMem_map_subtype_compl v W₀), Finset.card_map,
        Finset.card_map, hW'card]
    refine ⟨V', hV'card, ?_⟩
    rw [← Iso.ceConnectivity_eq (induceInsertComplIso G v W₀) k,
      Iso.ceConnectivity_eq ((e.symm : H ≃g G.induce ({v}ᶜ : Set V)).induce
        (bijOn_compl_map e.symm.toEquiv W')) k]

/-- `(0, ceConnectivity G k)` is a $k$-diameter component connectivity pair of `G`. -/
theorem isKDiameterConnectivityPair_zero (G : SimpleGraph V) (k : ℕ) :
    IsKDiameterConnectivityPair G k (0, ceConnectivity G k) :=
  ⟨Nat.zero_le _, cmConnectivity_zero G k⟩

/-- `(cvConnectivity G k, 0)` is a $k$-diameter component connectivity pair of a finite graph
`G`. -/
theorem isKDiameterConnectivityPair_cvConnectivity [Finite V] (G : SimpleGraph V) (k : ℕ) :
    IsKDiameterConnectivityPair G k (cvConnectivity G k, 0) :=
  ⟨le_rfl, cmConnectivity_cvConnectivity G k⟩

/-- For every `p ≤ cvConnectivity G k`, there is a unique `q` such that `(p, q)` is a $k$-diameter
component connectivity pair of `G`. -/
theorem existsUnique_isKDiameterConnectivityPair (G : SimpleGraph V) (k : ℕ) {p : ℕ}
    (hp : p ≤ cvConnectivity G k) :
    ∃! q : ℕ, IsKDiameterConnectivityPair G k (p, q) :=
  ⟨cmConnectivity G k p, ⟨hp, rfl⟩, fun _ ⟨_, hq⟩ ↦ hq.symm⟩

/-- Two $k$-diameter component connectivity pairs of `G` with the same first coordinate are
equal. -/
theorem IsKDiameterConnectivityPair.eq_of_fst_eq {k : ℕ} {pair₁ pair₂ : ℕ × ℕ}
    (h₁ : IsKDiameterConnectivityPair G k pair₁) (h₂ : IsKDiameterConnectivityPair G k pair₂)
    (hp : pair₁.1 = pair₂.1) : pair₁ = pair₂ := by
  ext
  · exact hp
  · rw [← h₁.2, ← h₂.2, hp]

end ConnectivityParameters

/-! ### 5. Disjoint $k$-path lower bounds for $CV_k(G)$, $CE_k(G)$, and $CM_k(G, p)$ -/

section LowerBounds

variable {V : Type*} [Finite V] {G : SimpleGraph V}

private lemma not_isKDiameterFailureState_of_hasVertexDisjointKPaths_pos {U : Type*}
    {H : SimpleGraph U} {k m : ℕ} (hm : 0 < m) (h : HasVertexDisjointKPaths H k m) :
    ¬ IsKDiameterFailureState H k := by
  obtain ⟨u, v, p, hp, -⟩ := h.mono hm
  rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff]
  push Not
  exact ⟨u 0, v 0, (hp 0).isKNeighbor⟩

/-- If a finite graph `G` contains `M` pairwise vertex-disjoint $k$-paths, then
`M ≤ cvConnectivity G k`. -/
theorem HasVertexDisjointKPaths.le_cvConnectivity {k M : ℕ}
    (h : HasVertexDisjointKPaths G k M) : M ≤ cvConnectivity G k := by
  obtain ⟨V', hcard, hV'⟩ := exists_isKDiameterVertexDisconnecting_card_eq_cvConnectivity G k
  rw [isKDiameterVertexDisconnecting_iff_failureState] at hV'
  have hrem := h.induce_compl_finset V'
  by_contra! hlt
  rw [← hcard] at hlt
  exact not_isKDiameterFailureState_of_hasVertexDisjointKPaths_pos (Nat.sub_pos_of_lt hlt) hrem hV'

/-- For positive `k`, if a finite graph `G` contains `M` pairwise vertex-disjoint $k$-paths, then
`M ≤ ceConnectivity G k`. -/
theorem HasVertexDisjointKPaths.le_ceConnectivity {k M : ℕ} (hk : 0 < k)
    (h : HasVertexDisjointKPaths G k M) : M ≤ ceConnectivity G k := by
  obtain ⟨E', hcard, hE'⟩ := exists_isKDiameterEdgeDisconnecting_card_eq_ceConnectivity G hk
  rw [isKDiameterEdgeDisconnecting_iff_failureState] at hE'
  have hrem := h.deleteEdges_finset E'
  by_contra! hlt
  rw [← hcard] at hlt
  exact not_isKDiameterFailureState_of_hasVertexDisjointKPaths_pos
    (Nat.sub_pos_of_lt hlt) hrem hE'.2

/-- For positive `k`, if a finite graph `G` contains `M` pairwise vertex-disjoint $k$-paths and
`cmConnectivity G k p = q`, then `M ≤ p + q`. -/
theorem HasVertexDisjointKPaths.le_add_of_cmConnectivity_eq {k M p q : ℕ} (hk : 0 < k)
    (h : HasVertexDisjointKPaths G k M) (hq : cmConnectivity G k p = q) :
    M ≤ p + q := by
  cases nonempty_fintype V
  by_cases hp : p ≤ Fintype.card V
  · obtain ⟨V', hV'card, hopt⟩ := exists_isOptimalPSet G k hp
    have hrem : HasVertexDisjointKPaths (G.induce {x : V | x ∉ V'}) k (M - p) := by
      rw [← hV'card]
      exact h.induce_compl_finset V'
    have hle_ce : M - p ≤ ceConnectivity (G.induce {x : V | x ∉ V'}) k :=
      hrem.le_ceConnectivity hk
    rw [← hopt, hq] at hle_ce
    omega
  · have hmul : M * (k + 1) ≤ Fintype.card V := h.mul_le_card
    have hMle : M ≤ M * (k + 1) := Nat.le_mul_of_pos_right M (by omega)
    omega

end LowerBounds

end Papers.arxiv_2111_04262

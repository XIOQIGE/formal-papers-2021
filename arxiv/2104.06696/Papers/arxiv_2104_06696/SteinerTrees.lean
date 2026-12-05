module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06696.Defs
public import CslibFrontier.Algorithms.Lean.SteinerTree.Graph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Properties of Minimal Steiner Trees

This module establishes the graph-theoretic foundations of Yuya Sasaki's paper
*Cost-constrained Minimal Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`):

- **Section 2.1 (`main.tex:374-389`)**:
  - `isSteinerTree_imp_isSteinerSubgraph` and `minSteinerCost_eq_graphSteinerOpt`: equivalence with
    `Cslib.Algorithms.Lean.SteinerTree.IsSteinerSubgraph` and `graphSteinerOpt`.
  - `isMinimalSteinerTree_iff_leaves_subset_terminals` (`main.tex:385`): for `2 ≤ T.card`, a
    Steiner tree is minimal if and only if every degree-1 vertex (leaf) belongs to `T`.
- **Section 3 (`main.tex:466-467`)**:
  - `minimalSteinerTreePairEquivIsPath`: for distinct terminals `s ≠ t`, minimal Steiner trees
    spanning `{s, t}` are in exact bijection with simple `s`-`t` paths in `G`.
-/

public section

namespace Papers.arxiv_2104_06696

open SimpleGraph

/-! ### Private Walk and Tree Helpers -/

private lemma walk_map_induce_eq {V : Type*} {H : SimpleGraph V} {s : Set V} {u v : V}
    (w : H.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).map (SimpleGraph.Embedding.induce (G := H) s).toHom = w := by
  induction w with
  | nil => rfl
  | cons hab p ih =>
    simp only [Walk.induce_cons, Walk.map_cons]
    exact congrArg (Walk.cons hab) (ih _)

private lemma walk_map_transfer_eq {V : Type*} {G H : SimpleGraph V} (hHG : H ≤ G) {u v : V}
    (w : G.Walk u v) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (w.transfer H hw).map (SimpleGraph.Hom.ofLE hHG) = w := by
  induction w with
  | nil => rfl
  | cons hab p ih =>
    change Walk.cons hab ((p.transfer H _).map (SimpleGraph.Hom.ofLE hHG)) = Walk.cons hab p
    exact congrArg (Walk.cons hab) (ih _)

private lemma walk_support_transfer {V : Type*} {G H : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (w.transfer H hw).support = w.support := by
  induction w with
  | nil => rfl
  | cons hab p ih =>
    change _ :: (p.transfer H _).support = _ :: p.support
    exact congrArg (_ :: ·) (ih _)

private lemma walk_getElem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {k : ℕ} (hk : k < p.edges.length) :
    p.edges[k]'hk = s(p.getVert k, p.getVert (k + 1)) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons hab q ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih (by simpa using hk)

private lemma exists_mem_edges_of_mem_support_of_not_nil {V : Type*} {H : SimpleGraph V}
    {u v : V} (w : H.Walk u v) (hne : ¬ w.Nil) {z : V} (hz : z ∈ w.support) :
    ∃ e ∈ w.edges, z ∈ e := by
  induction w with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons u' b _ hab p ih =>
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact ⟨s(z, b), by simp, by simp⟩
    · cases p with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hrest
        exact ⟨s(u', b), by simp, hrest ▸ by simp⟩
      | cons hbd q =>
        obtain ⟨e, he, hze⟩ := ih (by simp) hrest
        exact ⟨e, List.mem_cons_of_mem _ he, hze⟩

/-- A finite connected graph with `|E| + 1 = |V|` is a tree. -/
theorem isTree_of_connected_of_ncard_edgeSet {α : Type*} [Finite α]
    {K : SimpleGraph α} (hconn : K.Connected) (hcard : K.edgeSet.ncard + 1 = Nat.card α) :
    K.IsTree := by
  obtain ⟨T₀, hT₀le, hT₀tree⟩ := hconn.exists_isTree_le
  have hT₀card : T₀.edgeSet.ncard + 1 = Nat.card α := hT₀tree.ncard_edgeSet_add_one
  have hsub : T₀.edgeSet ⊆ K.edgeSet := SimpleGraph.edgeSet_mono hT₀le
  have hfin : K.edgeSet.Finite := Set.toFinite _
  have heq_set : T₀.edgeSet = K.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) hfin
  have heq : T₀ = K := by
    ext u v
    change s(u, v) ∈ T₀.edgeSet ↔ s(u, v) ∈ K.edgeSet
    rw [heq_set]
  exact heq ▸ hT₀tree

section BasicGraphLemmas

variable {V : Type*} {G : SimpleGraph V}

private theorem not_isDiag_of_subset_edgeSet {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) {e : Sym2 V} (he : e ∈ S) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (hS he)

/-- Adjacency in `fromEdgeSet S` when `S ⊆ G.edgeSet` is simply membership `s(u, v) ∈ S`. -/
theorem fromEdgeSet_adj_iff_of_subset {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V} :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj u v ↔ s(u, v) ∈ S := by
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hnd := not_isDiag_of_subset_edgeSet hS h
  simpa [Sym2.mk_isDiag_iff] using hnd

/-- Edge set of `fromEdgeSet S` equals `S` when `S ⊆ G.edgeSet`. -/
theorem fromEdgeSet_edgeSet_eq_of_subset {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet = (S : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    change (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj u v ↔ s(u, v) ∈ S
    exact fromEdgeSet_adj_iff_of_subset hS

/-- `fromEdgeSet S` is a spanning subgraph of `G` when `S ⊆ G.edgeSet`. -/
theorem fromEdgeSet_le_of_subset {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) :
    SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ G := by
  intro u v huv
  exact hS ((fromEdgeSet_adj_iff_of_subset hS).mp huv)

/-- `treeVerts T S` is always finite. -/
theorem finite_treeVerts (T : Finset V) (S : Finset (Sym2 V)) :
    (treeVerts T S).Finite := by
  classical
  have hsub : treeVerts T S = ((T ∪ edgeVerts S : Finset V) : Set V) := by
    ext v
    simp [mem_treeVerts_iff, mem_edgeVerts]
  rw [hsub]
  exact Finset.finite_toSet _

/-- Every vertex incident to an edge of `S` belongs to `treeVerts T S`. -/
theorem mem_treeVerts_of_mem_edge {T : Finset V} {S : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ S) {v : V} (hv : v ∈ e) : v ∈ treeVerts T S :=
  Or.inr ⟨e, he, hv⟩

/-- Any terminal belongs to `treeVerts T S`. -/
theorem mem_treeVerts_of_mem_terminals {T : Finset V} {S : Finset (Sym2 V)} {t : V}
    (ht : t ∈ T) : t ∈ treeVerts T S :=
  Or.inl ht

/-- The edge count of `(fromEdgeSet S).induce (treeVerts T S)` equals `S.card`. -/
theorem ncard_edgeSet_induce_treeVerts (T : Finset V) {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) :
    ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)).edgeSet.ncard =
      S.card := by
  classical
  let K := (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)
  have hfin : (treeVerts T S).Finite := finite_treeVerts T S
  let _ : Fintype (treeVerts T S) := hfin.fintype
  let _ : Fintype K.edgeSet := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card' K.edgeSet]
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      change (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj u.1 v.1 at he
      simpa using (fromEdgeSet_adj_iff_of_subset hS).mp he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e heS
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ treeVerts T S := mem_treeVerts_of_mem_edge heS (by simp)
      have hv : v ∈ treeVerts T S := mem_treeVerts_of_mem_edge heS (by simp)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
      rw [Set.mem_toFinset]
      change (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj u v
      exact (fromEdgeSet_adj_iff_of_subset hS).mpr heS

/-- `fromEdgeSet S` is acyclic iff its restriction to `treeVerts T S` is acyclic. -/
theorem isAcyclic_fromEdgeSet_iff_induce_treeVerts (T : Finset V) {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsAcyclic ↔
      ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)).IsAcyclic := by
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  constructor
  · intro h
    exact h.induce (treeVerts T S)
  · intro hind v c hc
    have hmem : ∀ w ∈ c.support, w ∈ treeVerts T S := by
      intro w hw
      obtain ⟨e, he, hwe⟩ := exists_mem_edges_of_mem_support_of_not_nil c hc.not_nil hw
      have heS : e ∈ S := by
        have := Walk.edges_subset_edgeSet _ he
        rwa [fromEdgeSet_edgeSet_eq_of_subset hS] at this
      exact mem_treeVerts_of_mem_edge heS hwe
    let c' : (H.induce (treeVerts T S)).Walk
        ⟨v, hmem v c.start_mem_support⟩ ⟨v, hmem v c.start_mem_support⟩ :=
      c.induce (treeVerts T S) hmem
    have hmap : c'.map (SimpleGraph.Embedding.induce (G := H) (treeVerts T S)).toHom = c :=
      walk_map_induce_eq c hmem
    have hc' : c'.IsCycle := by
      let f := (SimpleGraph.Embedding.induce (G := H) (treeVerts T S)).toHom
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have hnd := hc.edges_nodup
        have hed : List.map (Sym2.map f) c'.edges = c.edges :=
          (Walk.edges_map f c').symm.trans (congrArg Walk.edges hmap)
        rw [← hed] at hnd
        exact hnd.of_map _
      · intro hnil
        apply hc.not_nil
        rw [hnil, Walk.map_nil] at hmap
        rw [← hmap]
        exact Walk.Nil.nil
      · have hnd := hc.support_nodup
        have hsp : List.map f c'.support.tail = c.support.tail := by
          have h1 : (c'.map f).support = List.map f c'.support := Walk.support_map f c'
          have h2 : (c'.map f).support.tail = c.support.tail :=
            congrArg (fun w ↦ w.support.tail) hmap
          rw [h1, ← List.map_tail] at h2
          exact h2
        rw [← hsp] at hnd
        exact hnd.of_map _
    exact hind c' hc'

/-- For `S ⊆ G.edgeSet`, `incidentCount S v` equals the number of neighbors of `v` in
`fromEdgeSet S`. -/
theorem incidentCount_eq_card_adj [DecidableEq V] {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) (v : V) :
    incidentCount S v =
      ((edgeVerts S).filter fun u ↦ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj v u).card := by
  rw [incidentCount_eq_card_filter]
  refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he
    obtain ⟨heS, hve⟩ := Finset.mem_filter.mp he
    rw [Finset.mem_filter]
    refine ⟨mem_edgeVerts.mpr ⟨e, heS, Sym2.other_mem hve⟩, ?_⟩
    rw [fromEdgeSet_adj_iff_of_subset hS, Sym2.other_spec hve]
    exact heS
  · intro e₁ he₁ e₂ he₂ h
    have hv₁ := (Finset.mem_filter.mp he₁).2
    have hv₂ := (Finset.mem_filter.mp he₂).2
    rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, h]
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hsu : s(v, u) ∈ S := (fromEdgeSet_adj_iff_of_subset hS).mp hu.2
    refine ⟨s(v, u), Finset.mem_filter.mpr ⟨hsu, by simp⟩, ?_⟩
    have hspec : s(v, Sym2.Mem.other (by simp : v ∈ s(v, u))) = s(v, u) :=
      Sym2.other_spec (by simp : v ∈ s(v, u))
    exact Sym2.congr_right.mp hspec

/-- On the induced graph `H = (fromEdgeSet S).induce (treeVerts T S)`, the degree of a vertex
`v` equals `incidentCount S v.1`. -/
theorem degree_induce_treeVerts_eq_incidentCount [DecidableEq V] {T : Finset V}
    {S : Finset (Sym2 V)} (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) (v : treeVerts T S)
    [Fintype
      (((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)).neighborSet v)] :
    ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)).degree v =
      incidentCount S v.1 := by
  classical
  rw [incidentCount_eq_card_adj hS v.1, SimpleGraph.degree]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have hsu : s(v.1, u.1) ∈ S := (fromEdgeSet_adj_iff_of_subset hS).mp hu
    exact Finset.mem_filter.mpr ⟨mem_edgeVerts.mpr ⟨s(v.1, u.1), hsu, by simp⟩, hu⟩
  · intro u₁ _ u₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hsw : s(v.1, w) ∈ S := (fromEdgeSet_adj_iff_of_subset hS).mp hw.2
    refine ⟨⟨w, mem_treeVerts_of_mem_edge hsw (by simp)⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hw.2

/-- Deleting an edge `e` from `fromEdgeSet S` equals `fromEdgeSet (S.erase e)`. -/
theorem fromEdgeSet_erase_eq_deleteEdges [DecidableEq V] {S : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) (e : Sym2 V) :
    SimpleGraph.fromEdgeSet ((S.erase e : Finset (Sym2 V)) : Set (Sym2 V)) =
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).deleteEdges {e} := by
  ext u v
  have hSe : ((S.erase e : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet :=
    (Finset.coe_subset.mpr (Finset.erase_subset e S)).trans hS
  rw [fromEdgeSet_adj_iff_of_subset hSe, SimpleGraph.deleteEdges_adj,
    fromEdgeSet_adj_iff_of_subset hS, Finset.mem_erase, Set.mem_singleton_iff]
  tauto

end BasicGraphLemmas

/-! ### Bridge to `Cslib.Algorithms.Lean.SteinerTree` -/

section CslibBridge

variable {V : Type*} {G : SimpleGraph V}

/-- Every `IsSteinerTree G T S` is a `Cslib.Algorithms.Lean.SteinerTree.IsSteinerSubgraph`. -/
theorem isSteinerTree_imp_isSteinerSubgraph {T : Finset V} {S : Finset (Sym2 V)}
    (h : IsSteinerTree G T S) :
    Cslib.Algorithms.Lean.SteinerTree.IsSteinerSubgraph G T.toList S := by
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  refine ⟨h.subset_edgeSet, fun a ha b hb ↦ ?_⟩
  have ha' : a ∈ treeVerts T S := mem_treeVerts_of_mem_terminals (Finset.mem_toList.mp ha)
  have hb' : b ∈ treeVerts T S := mem_treeVerts_of_mem_terminals (Finset.mem_toList.mp hb)
  obtain ⟨w⟩ := h.isTree.connected ⟨a, ha'⟩ ⟨b, hb'⟩
  exact ⟨w.map (SimpleGraph.Embedding.induce (G := H) (treeVerts T S)).toHom⟩

/-- Every Steiner subgraph on a nonempty terminal set contains a Steiner tree (subset of edges)
of no greater cost. -/
theorem exists_isSteinerTree_subset_of_isSteinerSubgraph {T : Finset V} (hT : T.Nonempty)
    {F : Finset (Sym2 V)}
    (hF : Cslib.Algorithms.Lean.SteinerTree.IsSteinerSubgraph G T.toList F) :
    ∃ S ⊆ F, IsSteinerTree G T S := by
  classical
  obtain ⟨t₀, ht₀⟩ := hT
  let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let C : Set V := {v | H.Reachable t₀ v}
  have hTC : (T : Set V) ⊆ C := fun t ht ↦
    hF.2 t₀ (Finset.mem_toList.mpr ht₀) t (Finset.mem_toList.mpr ht)
  have hCne : Nonempty C := ⟨⟨t₀, hTC ht₀⟩⟩
  have hconn : (H.induce C).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have htu : H.Reachable t₀ u.1 := u.2
    have htv : H.Reachable t₀ v.1 := v.2
    obtain ⟨w⟩ := htu.symm.trans htv
    have hsupp : ∀ x ∈ w.support, x ∈ C := fun x hx ↦
      htu.trans (w.takeUntil x hx).reachable
    exact ⟨w.induce C hsupp⟩
  obtain ⟨K, hKle, hKtree⟩ := hconn.exists_isTree_le
  let embC : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset (Sym2 V) := F.filter fun e ↦ e ∈ (K.map embC).edgeSet
  have hSF : S ⊆ F := Finset.filter_subset _ _
  have hSG : (S : Set (Sym2 V)) ⊆ G.edgeSet := (Finset.coe_subset.mpr hSF).trans hF.1
  have hKadj : ∀ x y : C, K.Adj x y ↔ s(x.1, y.1) ∈ S := by
    intro x y
    constructor
    · intro hxy
      have hHxy : H.Adj x.1 y.1 := hKle hxy
      have hFxy : s(x.1, y.1) ∈ F := (fromEdgeSet_adj_iff_of_subset hF.1).mp hHxy
      refine Finset.mem_filter.mpr ⟨hFxy, ?_⟩
      change (K.map embC).Adj x.1 y.1
      rw [SimpleGraph.map_adj]
      exact ⟨x, y, hxy, rfl, rfl⟩
    · intro hs
      have hmem := (Finset.mem_filter.mp hs).2
      change (K.map embC).Adj x.1 y.1 at hmem
      rw [SimpleGraph.map_adj] at hmem
      obtain ⟨x', y', hxy', hx', hy'⟩ := hmem
      have hx : x' = x := Subtype.ext hx'
      have hy : y' = y := Subtype.ext hy'
      rwa [hx, hy] at hxy'
  have hVeq : treeVerts T S = C := by
    ext v
    constructor
    · rintro (hvT | ⟨e, heS, hve⟩)
      · exact hTC hvT
      · have hmem := (Finset.mem_filter.mp heS).2
        induction e using Sym2.ind with
        | _ a b =>
          change (K.map embC).Adj a b at hmem
          rw [SimpleGraph.map_adj] at hmem
          obtain ⟨x', y', _, hx', hy'⟩ := hmem
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact hx' ▸ x'.2
          · exact hy' ▸ y'.2
    · intro hvC
      by_cases hvt : v = t₀
      · exact hvt ▸ Or.inl ht₀
      · obtain ⟨w⟩ := hKtree.connected ⟨t₀, hTC ht₀⟩ ⟨v, hvC⟩
        cases w with
        | nil => exact absurd rfl hvt
        | cons hab p =>
          have hne : ¬ (Walk.cons hab p).Nil := by simp
          have hlast := (Walk.cons hab p).adj_penultimate hne
          have hs : s(((Walk.cons hab p).penultimate).1, v) ∈ S := (hKadj _ _).mp hlast
          exact Or.inr ⟨_, hs, by simp⟩
  refine ⟨S, hSF, ⟨hSG, ?_⟩⟩
  let iso : K ≃g (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S) :=
    { toFun := fun x ↦ ⟨x.1, by rw [hVeq]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by rw [← hVeq]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        change (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj x.1 y.1 ↔ K.Adj x y
        rw [fromEdgeSet_adj_iff_of_subset hSG, hKadj] }
  exact iso.isTree_iff.mp hKtree

/-- Definition 3 equivalence (`main.tex:387-389`): on any preconnected graph and nonempty
terminal set `T`, the minimum Steiner tree cost equals
`Cslib.Algorithms.Lean.SteinerTree.graphSteinerOpt`. -/
theorem minSteinerCost_eq_graphSteinerOpt (hG : G.Preconnected) {T : Finset V} (hT : T.Nonempty)
    (c : Sym2 V → ℕ) :
    minSteinerCost G T c =
      Cslib.Algorithms.Lean.SteinerTree.graphSteinerOpt c G T.toList := by
  classical
  rw [minSteinerCost_eq_sInf]
  obtain ⟨P, _⟩ := Cslib.Algorithms.Lean.SteinerTree.exists_isShortestWalkOracle c hG
  obtain ⟨F₀, hF₀, hF₀cost⟩ :=
    Cslib.Algorithms.Lean.SteinerTree.exists_isSteinerSubgraph_sum_eq_graphSteinerOpt
      (w := c) P T.toList
  obtain ⟨S₀, hS₀F₀, hS₀⟩ := exists_isSteinerTree_subset_of_isSteinerSubgraph hT hF₀
  apply le_antisymm
  · calc sInf {w | ∃ S, IsSteinerTree G T S ∧ steinerCost c S = w}
        ≤ steinerCost c S₀ := Nat.sInf_le ⟨S₀, hS₀, rfl⟩
      _ ≤ F₀.sum c := Finset.sum_le_sum_of_subset hS₀F₀
      _ = Cslib.Algorithms.Lean.SteinerTree.graphSteinerOpt c G T.toList := hF₀cost
  · obtain ⟨S, hS, hScost⟩ := Nat.sInf_mem
      (s := {w | ∃ S, IsSteinerTree G T S ∧ steinerCost c S = w}) ⟨steinerCost c S₀, S₀, hS₀, rfl⟩
    rw [← hScost]
    exact Cslib.Algorithms.Lean.SteinerTree.graphSteinerOpt_le (w := c)
      (isSteinerTree_imp_isSteinerSubgraph hS)

end CslibBridge

/-! ### Leaf Characterization of Minimal Steiner Trees (`main.tex:385`) -/

section LeafCharacterization

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Every vertex in a Steiner tree on `≥ 2` terminals has positive incident degree. -/
theorem incidentCount_pos_of_isSteinerTree {T : Finset V} (hT : 2 ≤ T.card)
    {S : Finset (Sym2 V)} (hS : IsSteinerTree G T S) {v : V} (hv : v ∈ treeVerts T S) :
    0 < incidentCount S v := by
  have hTnt : (T : Set V).Nontrivial := Finset.one_lt_card.mp (by omega)
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hTnt
  have hnt : Nontrivial (treeVerts T S) :=
    ⟨⟨t₁, mem_treeVerts_of_mem_terminals ht₁⟩, ⟨t₂, mem_treeVerts_of_mem_terminals ht₂⟩,
      fun h ↦ hne (congrArg Subtype.val h)⟩
  obtain ⟨u, huv⟩ := exists_ne (⟨v, hv⟩ : treeVerts T S)
  obtain ⟨w⟩ := hS.isTree.connected ⟨v, hv⟩ u
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hab _ =>
    have he : s(v, b.1) ∈ S := (fromEdgeSet_adj_iff_of_subset hS.subset_edgeSet).mp hab
    exact incidentCount_pos_iff.mpr ⟨s(v, b.1), he, by simp⟩

/-- Deleting a non-terminal leaf `v` (and its unique incident edge `e`) from a Steiner tree
with `2 ≤ T.card` yields a strictly smaller Steiner tree. -/
theorem isSteinerTree_erase_of_nonterminal_leaf {T : Finset V} (hT : 2 ≤ T.card)
    {S : Finset (Sym2 V)} (hS : IsSteinerTree G T S) {v : V} (hvT : v ∉ T)
    (hdeg : incidentCount S v = 1) :
    ∃ e ∈ S, v ∈ e ∧ IsSteinerTree G T (S.erase e) := by
  classical
  have hpos : 0 < incidentCount S v := by omega
  obtain ⟨e, heS, hve⟩ := incidentCount_pos_iff.mp hpos
  have heuniq : ∀ e' ∈ S, v ∈ e' → e' = e := by
    intro e' he' hve'
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdeg
    have h1 : e ∈ ({x} : Finset (Sym2 V)) := hx ▸ Finset.mem_filter.mpr ⟨heS, hve⟩
    have h2 : e' ∈ ({x} : Finset (Sym2 V)) := hx ▸ Finset.mem_filter.mpr ⟨he', hve'⟩
    rw [Finset.mem_singleton] at h1 h2
    exact h2.trans h1.symm
  refine ⟨e, heS, hve, ⟨(Finset.coe_subset.mpr (Finset.erase_subset e S)).trans hS.subset_edgeSet,
    ?_⟩⟩
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  let H' := SimpleGraph.fromEdgeSet ((S.erase e : Finset (Sym2 V)) : Set (Sym2 V))
  have hv_in : v ∈ treeVerts T S := mem_treeVerts_of_mem_edge heS hve
  have hVsub : treeVerts T (S.erase e) = treeVerts T S \ {v} := by
    ext x
    constructor
    · rintro (hxT | ⟨e', he', hxe'⟩)
      · exact ⟨Or.inl hxT, fun hxv ↦ hvT (hxv ▸ hxT)⟩
      · obtain ⟨hne, he'S⟩ := Finset.mem_erase.mp he'
        refine ⟨Or.inr ⟨e', he'S, hxe'⟩, fun hxv ↦ hne (heuniq e' he'S (hxv ▸ hxe'))⟩
    · rintro ⟨hxT | ⟨e', he'S, hxe'⟩, hxv⟩
      · exact Or.inl hxT
      · by_cases hee : e' = e
        · subst hee
          have hx_in : x ∈ treeVerts T S := mem_treeVerts_of_mem_edge he'S hxe'
          by_cases hxT : x ∈ T
          · exact Or.inl hxT
          · have hTnt : (T : Set V).Nontrivial := Finset.one_lt_card.mp (by omega)
            obtain ⟨t₁, ht₁, _, _, _⟩ := hTnt
            have htx : t₁ ≠ x := fun h ↦ hxT (h ▸ ht₁)
            have htv : t₁ ≠ v := fun h ↦ hvT (h ▸ ht₁)
            obtain ⟨w⟩ := hS.isTree.connected ⟨x, hx_in⟩
              ⟨t₁, mem_treeVerts_of_mem_terminals ht₁⟩
            obtain ⟨p, hp⟩ := w.toPath
            cases p with
            | nil => exact absurd rfl htx.symm
            | @cons _ b _ hab q =>
              have hne_bv : b.1 ≠ v := by
                intro hbv
                cases q with
                | nil => exact htv (by simpa using hbv)
                | @cons _ d' _ hbd q' =>
                  have he1 : s(x, v) ∈ S :=
                    hbv ▸ (fromEdgeSet_adj_iff_of_subset hS.subset_edgeSet).mp hab
                  have he2 : s(v, d'.1) ∈ S :=
                    hbv ▸ (fromEdgeSet_adj_iff_of_subset hS.subset_edgeSet).mp hbd
                  have h12 : s(x, v) = s(v, d'.1) :=
                    (heuniq _ he1 (by simp)).trans (heuniq _ he2 (by simp)).symm
                  have hdx : d'.1 = x := by
                    rcases Sym2.eq_iff.mp h12 with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact absurd h1 hxv
                    · exact h1.symm
                  have hnd := hp.support_nodup
                  rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  have hd' : d' = ⟨x, hx_in⟩ := Subtype.ext hdx
                  exact hnd.1 (Or.inr (hd' ▸ Walk.start_mem_support q'))
              have he1 : s(x, b.1) ∈ S := (fromEdgeSet_adj_iff_of_subset hS.subset_edgeSet).mp hab
              have hne_e : s(x, b.1) ≠ e' := by
                intro hEq
                have hv_in_ab : v ∈ s(x, b.1) := hEq ▸ hve
                rcases Sym2.mem_iff.mp hv_in_ab with hva | hvb
                · exact hxv hva.symm
                · exact hne_bv hvb.symm
              exact Or.inr ⟨s(x, b.1), Finset.mem_erase.mpr ⟨hne_e, he1⟩, by simp⟩
        · exact Or.inr ⟨e', Finset.mem_erase.mpr ⟨hee, he'S⟩, hxe'⟩
  let _ : Fintype (treeVerts T S) := (finite_treeVerts T S).fintype
  have hdeg_ind : (H.induce (treeVerts T S)).degree ⟨v, hv_in⟩ = 1 := by
    rw [degree_induce_treeVerts_eq_incidentCount hS.subset_edgeSet]
    exact hdeg
  have hconn_compl : ((H.induce (treeVerts T S)).induce {⟨v, hv_in⟩}ᶜ).Connected :=
    hS.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg_ind
  have htree_compl : ((H.induce (treeVerts T S)).induce {⟨v, hv_in⟩}ᶜ).IsTree :=
    ⟨hconn_compl, hS.isTree.isAcyclic.induce _⟩
  let iso :
      ((H.induce (treeVerts T S)).induce {⟨v, hv_in⟩}ᶜ) ≃g H'.induce (treeVerts T (S.erase e)) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [hVsub]
        exact ⟨x.1.2, fun hxv ↦ x.2 (Subtype.ext hxv)⟩⟩
      invFun := fun x ↦
        have hx : x.1 ∈ treeVerts T S \ {v} := by rw [← hVsub]; exact x.2
        ⟨⟨x.1, hx.1⟩, fun hxv ↦ hx.2 (congrArg Subtype.val hxv)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        change H'.Adj x.1.1 y.1.1 ↔ H.Adj x.1.1 y.1.1
        have hSe : ((S.erase e : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet :=
          (Finset.coe_subset.mpr (Finset.erase_subset e S)).trans hS.subset_edgeSet
        rw [fromEdgeSet_adj_iff_of_subset hSe, fromEdgeSet_adj_iff_of_subset hS.subset_edgeSet,
          Finset.mem_erase]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hEq ↦ ?_, h⟩⟩
        have hv_mem : v ∈ s(x.1.1, y.1.1) := hEq ▸ hve
        rcases Sym2.mem_iff.mp hv_mem with hvx | hvy
        · exact x.2 (Subtype.ext hvx.symm)
        · exact y.2 (Subtype.ext hvy.symm) }
  exact iso.isTree_iff.mp htree_compl

/-- In any finite tree `K` with an edge `s(u, v)`, the connected component of `u` after
deleting `s(u, v)` contains at least one vertex `x` whose degree in `K` is `1`. -/
theorem exists_leaf_in_bridge_side {α : Type*} [Fintype α] {K : SimpleGraph α}
    (hK : K.IsTree) {u v : α} (huv : K.Adj u v) :
    ∃ x : α, (K.deleteEdges {s(u, v)}).Reachable u x ∧
      (let _ := Classical.decRel K.Adj; K.degree x = 1) := by
  classical
  let K' := K.deleteEdges {s(u, v)}
  let C : Set α := {x | K'.Reachable u x}
  have huC : u ∈ C := Reachable.refl u
  have hCne : Nonempty C := ⟨⟨u, huC⟩⟩
  have hvC : v ∉ C := by
    have hbr : K.IsBridge s(u, v) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hK.isAcyclic) huv
    exact SimpleGraph.isBridge_iff.mp hbr
  have hK'le : K' ≤ K := SimpleGraph.deleteEdges_le _
  have hCtree : (K'.induce C).IsTree := by
    refine ⟨⟨fun a b ↦ ?_⟩, (hK.isAcyclic.anti hK'le).induce C⟩
    obtain ⟨w⟩ := a.2.symm.trans b.2
    exact ⟨w.induce C fun x hx ↦ a.2.trans (w.takeUntil x hx).reachable⟩
  have hdeg_eq : ∀ x : C, x.1 ≠ u → (K'.induce C).degree x = K.degree x.1 := by
    intro x hxu
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hK'le hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hne : s(x.1, w) ≠ s(u, v) := by
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxu h1
        · exact hvC (h1 ▸ x.2)
      have hadj' : K'.Adj x.1 w := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hw, hne⟩
      refine ⟨⟨w, x.2.trans hadj'.reachable⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj'
  by_cases hsub : Subsingleton C
  · refine ⟨u, Reachable.refl u, ?_⟩
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨v, huv, fun w huw ↦ ?_⟩
    by_contra hne
    have hne_e : s(u, w) ≠ s(u, v) := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2
      · exact huv.ne h1
    have hadj' : K'.Adj u w := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huw, hne_e⟩
    have hwC : w ∈ C := hadj'.reachable
    have : (⟨w, hwC⟩ : C) = ⟨u, huC⟩ := Subsingleton.elim _ _
    exact huw.ne (congrArg Subtype.val this).symm
  · have : Nontrivial C := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨a, b, hab, hda, hdb⟩ := hCtree.exists_ne_and_degree_eq_one
    by_cases hau : a.1 = u
    · have hbu : b.1 ≠ u := fun h ↦ hab (Subtype.ext (hau.trans h.symm))
      exact ⟨b.1, b.2, (hdeg_eq b hbu).symm.trans hdb⟩
    · exact ⟨a.1, a.2, (hdeg_eq a hau).symm.trans hda⟩

/-- Remark (`main.tex:385`): for `2 ≤ T.card`, a Steiner tree `S` is minimal if and only if
every leaf (vertex with `incidentCount S v = 1`) is a terminal in `T`. -/
theorem isMinimalSteinerTree_iff_leaves_subset_terminals {T : Finset V} (hT : 2 ≤ T.card)
    {S : Finset (Sym2 V)} (hS : IsSteinerTree G T S) :
    IsMinimalSteinerTree G T S ↔ ∀ v, incidentCount S v = 1 → v ∈ T := by
  classical
  constructor
  · intro hmin v hdeg
    by_contra hvT
    obtain ⟨e, heS, _, hSe⟩ := isSteinerTree_erase_of_nonterminal_leaf hT hS hvT hdeg
    exact hmin.not_erase e heS hSe
  · intro hleaves
    refine ⟨hS, fun e heS hSe ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
      let K := H.induce (treeVerts T S)
      have hu : u ∈ treeVerts T S := mem_treeVerts_of_mem_edge heS (by simp)
      have hv : v ∈ treeVerts T S := mem_treeVerts_of_mem_edge heS (by simp)
      have huv : K.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        (fromEdgeSet_adj_iff_of_subset hS.subset_edgeSet).mpr heS
      let _ : Fintype (treeVerts T S) := (finite_treeVerts T S).fintype
      obtain ⟨x, hxreach, hxdeg⟩ := exists_leaf_in_bridge_side hS.isTree huv
      obtain ⟨y, hyreach, hydeg⟩ := exists_leaf_in_bridge_side hS.isTree huv.symm
      have hyreach' : (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨v, hv⟩ y := by
        simpa only [Sym2.eq_swap] using hyreach
      have hxT : x.1 ∈ T := hleaves x.1 (by
        rw [← degree_induce_treeVerts_eq_incidentCount hS.subset_edgeSet x]
        convert hxdeg)
      have hyT : y.1 ∈ T := hleaves y.1 (by
        rw [← degree_induce_treeVerts_eq_incidentCount hS.subset_edgeSet y]
        convert hydeg)
      let H' := SimpleGraph.fromEdgeSet ((S.erase s(u, v) : Finset (Sym2 V)) : Set (Sym2 V))
      have hxy : H'.Reachable x.1 y.1 := by
        obtain ⟨w⟩ := hSe.isTree.connected ⟨x.1, mem_treeVerts_of_mem_terminals hxT⟩
          ⟨y.1, mem_treeVerts_of_mem_terminals hyT⟩
        exact ⟨w.map (SimpleGraph.Embedding.induce (G := H') (treeVerts T (S.erase s(u, v)))).toHom⟩
      have hxy' : (H.deleteEdges {s(u, v)}).Reachable x.1 y.1 := by
        rwa [← fromEdgeSet_erase_eq_deleteEdges hS.subset_edgeSet]
      have hxyK : (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable x y := by
        obtain ⟨w⟩ := hxy'
        have hsupp : ∀ z ∈ w.support, z ∈ treeVerts T S := by
          intro z hz
          by_cases hnil : w.Nil
          · have hxz : z = x.1 := by
              rw [Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hz
              exact hz
            exact hxz ▸ x.2
          · obtain ⟨e', he', hze'⟩ := exists_mem_edges_of_mem_support_of_not_nil w hnil hz
            have he'H : e' ∈ H.edgeSet :=
              SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)
                (Walk.edges_subset_edgeSet _ he')
            rw [fromEdgeSet_edgeSet_eq_of_subset hS.subset_edgeSet, Finset.mem_coe] at he'H
            exact mem_treeVerts_of_mem_edge he'H hze'
        refine ⟨(w.induce (treeVerts T S) hsupp).transfer
          (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}) ?_⟩
        intro e' he'
        have h1 : e' ∈ ((H.deleteEdges {s(u, v)}).induce (treeVerts T S)).edgeSet :=
          Walk.edges_subset_edgeSet _ he'
        induction e' using Sym2.ind with
        | _ p₁ p₂ =>
          change (H.deleteEdges {s(u, v)}).Adj p₁.1 p₂.1 at h1
          rw [SimpleGraph.deleteEdges_adj] at h1
          change (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Adj p₁ p₂
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨h1.1, fun hEq ↦ h1.2 ?_⟩
          have := congrArg (Sym2.map Subtype.val) hEq
          simpa using this
      have huv_reach : (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
        hxreach.trans (hxyK.trans hyreach'.symm)
      have hbr : K.IsBridge s(⟨u, hu⟩, ⟨v, hv⟩) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hS.isTree.isAcyclic) huv
      exact SimpleGraph.isBridge_iff.mp hbr huv_reach

end LeafCharacterization

/-! ### Minimal Steiner Trees for `{s, t}` vs. Simple `s`-`t` Paths (`main.tex:466-467`) -/

section PairTerminals

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Every simple path `p : G.Walk s t` between distinct vertices `s ≠ t` yields a minimal
Steiner tree `p.edges.toFinset` for terminal set `{s, t}`. -/
theorem isMinimalSteinerTree_pair_of_isPath {s t : V} (hst : s ≠ t)
    {p : G.Walk s t} (hp : p.IsPath) :
    IsMinimalSteinerTree G {s, t} p.edges.toFinset := by
  classical
  have hsub : (p.edges.toFinset : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rw [Finset.mem_coe, List.mem_toFinset] at he
    exact p.edges_subset_edgeSet he
  have hp_not_nil : ¬ p.Nil := fun h ↦ hst h.eq
  have hVeq : treeVerts {s, t} p.edges.toFinset = {v | v ∈ p.support} := by
    ext v
    simp only [treeVerts_eq_union, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_ofPred_eq, List.mem_toFinset]
    constructor
    · rintro ((rfl | rfl) | ⟨e, he, hve⟩)
      · exact p.start_mem_support
      · exact p.end_mem_support
      · exact Walk.mem_support_of_mem_edges he hve
    · intro hv
      obtain ⟨e, he, hve⟩ := exists_mem_edges_of_mem_support_of_not_nil p hp_not_nil hv
      exact Or.inr ⟨e, he, hve⟩
  let H := SimpleGraph.fromEdgeSet (p.edges.toFinset : Set (Sym2 V))
  have hget_inj : ∀ a b, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b := by
    intro a b ha hb hab
    have hnd := hp.support_nodup
    have ha' : a < p.support.length := by rw [Walk.length_support]; omega
    have hb' : b < p.support.length := by rw [Walk.length_support]; omega
    rw [Walk.getVert_eq_support_getElem p ha, Walk.getVert_eq_support_getElem p hb] at hab
    exact (hnd.getElem_inj_iff (i := a) (j := b)).mp hab
  have htree : (H.induce (treeVerts {s, t} p.edges.toFinset)).IsTree := by
    rw [hVeq]
    let eIso : pathGraph (p.length + 1) ≃g H.induce {v | v ∈ p.support} :=
      { toFun := fun i ↦ ⟨p.getVert i.1, Walk.getVert_mem_support p i.1⟩
        invFun := fun x ↦ ⟨p.support.idxOf x.1, by
          have := List.idxOf_lt_length_iff.mpr x.2
          rwa [Walk.length_support] at this⟩
        left_inv := fun i ↦ by
          ext
          dsimp only
          have hnd := hp.support_nodup
          have hi : i.1 < p.support.length := by rw [Walk.length_support]; exact i.2
          have hget : p.support[i.1]'hi = p.getVert i.1 :=
            (Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp i.2)).symm
          rw [← hget]
          exact hnd.idxOf_getElem i.1 hi
        right_inv := fun x ↦ by
          ext
          dsimp only
          have hi : p.support.idxOf x.1 < p.support.length := List.idxOf_lt_length_iff.mpr x.2
          have hle : p.support.idxOf x.1 ≤ p.length := by
            rw [Walk.length_support] at hi; omega
          rw [Walk.getVert_eq_support_getElem p hle]
          exact List.getElem_idxOf hi
        map_rel_iff' := by
          intro i j
          change H.Adj (p.getVert i.1) (p.getVert j.1) ↔ (pathGraph (p.length + 1)).Adj i j
          rw [fromEdgeSet_adj_iff_of_subset hsub, List.mem_toFinset, SimpleGraph.pathGraph_adj]
          constructor
          · intro hmem
            obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
            have hklen : k < p.length := by simpa using hk
            have hek : p.edges[k]'hk = s(p.getVert k, p.getVert (k + 1)) :=
              walk_getElem_edges p hk
            rw [hek] at hke
            rcases Sym2.eq_iff.mp hke with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hi := hget_inj k i.1 hklen.le (Nat.lt_succ_iff.mp i.2) h1
              have hj := hget_inj (k + 1) j.1 hklen (Nat.lt_succ_iff.mp j.2) h2
              left; omega
            · have hi := hget_inj (k + 1) i.1 hklen (Nat.lt_succ_iff.mp i.2) h2
              have hj := hget_inj k j.1 hklen.le (Nat.lt_succ_iff.mp j.2) h1
              right; omega
          · rintro (h | h)
            · have hi : i.1 < p.edges.length := by rw [Walk.length_edges]; omega
              have hje : j.1 = i.1 + 1 := by omega
              rw [hje, ← walk_getElem_edges p hi]
              exact List.getElem_mem _
            · have hj : j.1 < p.edges.length := by rw [Walk.length_edges]; omega
              have hie : i.1 = j.1 + 1 := by omega
              rw [hie, Sym2.eq_swap, ← walk_getElem_edges p hj]
              exact List.getElem_mem _ }
    exact eIso.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one p.length)
  have hstTree : IsSteinerTree G {s, t} p.edges.toFinset := ⟨hsub, htree⟩
  have hcard : 2 ≤ ({s, t} : Finset V).card := by rw [Finset.card_pair hst]
  rw [isMinimalSteinerTree_iff_leaves_subset_terminals hcard hstTree]
  intro v hdeg
  obtain ⟨e, he, hve⟩ := incidentCount_pos_iff.mp (by omega : 0 < incidentCount p.edges.toFinset v)
  have hv_supp : v ∈ p.support := Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hve
  by_contra hvst
  have hvs : v ≠ s := fun h ↦ hvst (by simp [h])
  have hvt : v ≠ t := fun h ↦ hvst (by simp [h])
  let k := p.support.idxOf v
  have hk_lt : k < p.support.length := List.idxOf_lt_length_iff.mpr hv_supp
  have hk_le : k ≤ p.length := by rw [Walk.length_support] at hk_lt; omega
  have hkv : p.getVert k = v := by
    rw [Walk.getVert_eq_support_getElem p hk_le]
    exact List.getElem_idxOf hk_lt
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, Walk.getVert_zero] at hkv
    exact hvs hkv.symm
  have hk_lt_len : k < p.length := by
    by_contra hklen
    have : k = p.length := by omega
    rw [this, Walk.getVert_length] at hkv
    exact hvt hkv.symm
  let e₁ := s(p.getVert (k - 1), p.getVert k)
  let e₂ := s(p.getVert k, p.getVert (k + 1))
  have he₁ : e₁ ∈ p.edges.toFinset.filter (v ∈ ·) := by
    rw [Finset.mem_filter, List.mem_toFinset]
    refine ⟨?_, by simp [e₁, hkv]⟩
    have h1 : k - 1 < p.edges.length := by rw [Walk.length_edges]; omega
    have h2 : k - 1 + 1 = k := by omega
    have := List.getElem_mem (l := p.edges) (n := k - 1) h1
    rwa [walk_getElem_edges p h1, h2] at this
  have he₂ : e₂ ∈ p.edges.toFinset.filter (v ∈ ·) := by
    rw [Finset.mem_filter, List.mem_toFinset]
    refine ⟨?_, by simp [e₂, hkv]⟩
    have h1 : k < p.edges.length := by rw [Walk.length_edges]; exact hk_lt_len
    have := List.getElem_mem (l := p.edges) (n := k) h1
    rwa [walk_getElem_edges p h1] at this
  have hne : e₁ ≠ e₂ := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := hget_inj (k - 1) k (by omega) hk_le h1; omega
    · have := hget_inj (k - 1) (k + 1) (by omega) (by omega) h1; omega
  have h2le : 2 ≤ (p.edges.toFinset.filter (v ∈ ·)).card := by
    have hsub2 : ({e₁, e₂} : Finset (Sym2 V)) ⊆ p.edges.toFinset.filter (v ∈ ·) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact he₁
      · exact (Finset.mem_singleton.mp hx) ▸ he₂
    calc 2 = ({e₁, e₂} : Finset (Sym2 V)).card := (Finset.card_pair hne).symm
      _ ≤ (p.edges.toFinset.filter (v ∈ ·)).card := Finset.card_le_card hsub2
  change (p.edges.toFinset.filter (v ∈ ·)).card = 1 at hdeg
  omega

/-- Every minimal Steiner tree for `{s, t}` (`s ≠ t`) is the edge set of a unique simple
`s`-`t` path in `G`. -/
theorem existsUnique_isPath_of_isMinimalSteinerTree_pair {s t : V} (hst : s ≠ t)
    {S : Finset (Sym2 V)} (hS : IsMinimalSteinerTree G {s, t} S) :
    ∃! p : G.Walk s t, p.IsPath ∧ p.edges.toFinset = S := by
  classical
  have hs : s ∈ treeVerts {s, t} S := mem_treeVerts_of_mem_terminals (by simp)
  have ht : t ∈ treeVerts {s, t} S := mem_treeVerts_of_mem_terminals (by simp)
  obtain ⟨q, hq_path, hq_uniq⟩ := hS.isSteinerTree.isTree.existsUnique_path ⟨s, hs⟩ ⟨t, ht⟩
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hHle : H ≤ G := fromEdgeSet_le_of_subset hS.isSteinerTree.subset_edgeSet
  let hom : H.induce (treeVerts {s, t} S) →g G := ⟨Subtype.val, fun h ↦ hHle h⟩
  have hhom_inj : Function.Injective hom := Subtype.val_injective
  let p : G.Walk s t := q.map hom
  have hp_path : p.IsPath := hq_path.map hhom_inj
  have hp_sub : p.edges.toFinset ⊆ S := by
    intro e he
    rw [List.mem_toFinset] at he
    have he' :
        e ∈ (q.map (SimpleGraph.Embedding.induce (G := H) (treeVerts {s, t} S)).toHom).edges := by
      rw [Walk.edges_map] at he ⊢
      exact he
    have := Walk.edges_subset_edgeSet _ he'
    rwa [fromEdgeSet_edgeSet_eq_of_subset hS.isSteinerTree.subset_edgeSet, Finset.mem_coe] at this
  have hp_eq : p.edges.toFinset = S := by
    by_contra hne
    have hssub : p.edges.toFinset ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hp_sub, hne⟩
    obtain ⟨e, heS, hep⟩ := Finset.exists_of_ssubset hssub
    induction e using Sym2.ind with
    | _ u v =>
      let K := H.induce (treeVerts {s, t} S)
      have hu : u ∈ treeVerts {s, t} S := mem_treeVerts_of_mem_edge heS (by simp)
      have hv : v ∈ treeVerts {s, t} S := mem_treeVerts_of_mem_edge heS (by simp)
      have huv : K.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        (fromEdgeSet_adj_iff_of_subset hS.isSteinerTree.subset_edgeSet).mpr heS
      have hcard : 2 ≤ ({s, t} : Finset V).card := by rw [Finset.card_pair hst]
      have hleaves :=
        (isMinimalSteinerTree_iff_leaves_subset_terminals hcard hS.isSteinerTree).mp hS
      let _ : Fintype (treeVerts {s, t} S) := (finite_treeVerts {s, t} S).fintype
      obtain ⟨x, hxreach, hxdeg⟩ := exists_leaf_in_bridge_side hS.isSteinerTree.isTree huv
      obtain ⟨y, hyreach, hydeg⟩ := exists_leaf_in_bridge_side hS.isSteinerTree.isTree huv.symm
      have hyreach' : (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨v, hv⟩ y := by
        simpa only [Sym2.eq_swap] using hyreach
      have hxT : x.1 ∈ ({s, t} : Finset V) := hleaves x.1 (by
        rw [← degree_induce_treeVerts_eq_incidentCount hS.isSteinerTree.subset_edgeSet x]
        convert hxdeg)
      have hyT : y.1 ∈ ({s, t} : Finset V) := hleaves y.1 (by
        rw [← degree_induce_treeVerts_eq_incidentCount hS.isSteinerTree.subset_edgeSet y]
        convert hydeg)
      have hst_reach : (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
        refine ⟨q.transfer (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}) ?_⟩
        intro e' he'
        have h1 : e' ∈ K.edgeSet := Walk.edges_subset_edgeSet _ he'
        induction e' using Sym2.ind with
        | _ a b =>
          change (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Adj a b
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨h1, fun hEq ↦ hep ?_⟩
          rw [List.mem_toFinset]
          have hmap_e : Sym2.map hom s(a, b) ∈ p.edges := by
            rw [Walk.edges_map]
            exact List.mem_map.mpr ⟨s(a, b), he', rfl⟩
          have hval : Sym2.map hom s(a, b) = s(u, v) := by
            have := congrArg (Sym2.map Subtype.val) hEq
            simpa [hom] using this
          rwa [hval] at hmap_e
      have hxy_reach : (K.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable x y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
        rcases hxT with hxs | hxt <;> rcases hyT with hys | hyt
        · have : x = y := Subtype.ext (hxs.trans hys.symm)
          rw [this]
        · have hx' : x = ⟨s, hs⟩ := Subtype.ext hxs
          have hy' : y = ⟨t, ht⟩ := Subtype.ext hyt
          rw [hx', hy']; exact hst_reach
        · have hx' : x = ⟨t, ht⟩ := Subtype.ext hxt
          have hy' : y = ⟨s, hs⟩ := Subtype.ext hys
          rw [hx', hy']; exact hst_reach.symm
        · have : x = y := Subtype.ext (hxt.trans hyt.symm)
          rw [this]
      have huv_reach := hxreach.trans (hxy_reach.trans hyreach'.symm)
      have hbr : K.IsBridge s(⟨u, hu⟩, ⟨v, hv⟩) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hS.isSteinerTree.isTree.isAcyclic) huv
      exact SimpleGraph.isBridge_iff.mp hbr huv_reach
  refine ⟨p, ⟨hp_path, hp_eq⟩, fun p' ⟨hp'_path, hp'_eq⟩ ↦ ?_⟩
  have hp'_edges : ∀ e ∈ p'.edges, e ∈ H.edgeSet := by
    intro e he
    rw [fromEdgeSet_edgeSet_eq_of_subset hS.isSteinerTree.subset_edgeSet, Finset.mem_coe, ← hp'_eq,
      List.mem_toFinset]
    exact he
  let p'H : H.Walk s t := p'.transfer H hp'_edges
  have hp'_not_nil : ¬ p'.Nil := fun h ↦ hst h.eq
  have hp'_supp : ∀ z ∈ p'H.support, z ∈ treeVerts {s, t} S := by
    intro z hz
    have hz' : z ∈ p'.support := by rwa [walk_support_transfer p' hp'_edges] at hz
    obtain ⟨e, he, hze⟩ := exists_mem_edges_of_mem_support_of_not_nil p' hp'_not_nil hz'
    exact mem_treeVerts_of_mem_edge (hp'_eq ▸ List.mem_toFinset.mpr he) hze
  let q' : (H.induce (treeVerts {s, t} S)).Walk ⟨s, hs⟩ ⟨t, ht⟩ :=
    p'H.induce (treeVerts {s, t} S) hp'_supp
  have hq'_map : q'.map hom = p' := by
    have h1 : (q'.map (SimpleGraph.Embedding.induce (G := H) (treeVerts {s, t} S)).toHom).map
        (Hom.ofLE hHle) = p'H.map (Hom.ofLE hHle) :=
      congrArg (Walk.map (Hom.ofLE hHle)) (walk_map_induce_eq p'H hp'_supp)
    have h2 : q'.map hom =
        (q'.map (SimpleGraph.Embedding.induce (G := H) (treeVerts {s, t} S)).toHom).map
          (Hom.ofLE hHle) := by
      rw [Walk.map_map]; rfl
    rw [h2, h1]
    exact walk_map_transfer_eq hHle p' hp'_edges
  have hq'_path : q'.IsPath := by
    have hnd : (q'.map hom).support.Nodup := hq'_map ▸ hp'_path.support_nodup
    rw [Walk.support_map] at hnd
    exact Walk.IsPath.mk' (hnd.of_map hom)
  have hqq' : q' = q := hq_uniq q' hq'_path
  rw [← hq'_map, hqq']

/-- Exact bijection (`main.tex:466-467`) between minimal Steiner trees for `{s, t}` (`s ≠ t`)
and simple `s`-`t` paths in `G`. -/
noncomputable def minimalSteinerTreePairEquivIsPath {s t : V} (hst : s ≠ t) :
    {S : Finset (Sym2 V) // IsMinimalSteinerTree G {s, t} S} ≃ {p : G.Walk s t // p.IsPath} :=
  Equiv.symm
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.edges.toFinset, isMinimalSteinerTree_pair_of_isPath hst hp⟩
      invFun := fun ⟨S, hS⟩ ↦
        ⟨(existsUnique_isPath_of_isMinimalSteinerTree_pair hst hS).choose,
          (existsUnique_isPath_of_isMinimalSteinerTree_pair hst hS).choose_spec.1.1⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        apply Subtype.ext
        have hu := existsUnique_isPath_of_isMinimalSteinerTree_pair hst
          (isMinimalSteinerTree_pair_of_isPath hst hp)
        exact (hu.choose_spec.2 p ⟨hp, rfl⟩).symm
      right_inv := fun ⟨S, hS⟩ ↦ by
        apply Subtype.ext
        exact (existsUnique_isPath_of_isMinimalSteinerTree_pair hst hS).choose_spec.1.2 }

end PairTerminals

end Papers.arxiv_2104_06696

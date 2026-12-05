/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtěch Dvořák, "Waiter–Client
   triangle-factor game on the edges of the complete graph", arXiv:2103.00066,
   https://arxiv.org/abs/2103.00066, DOI: https://doi.org/10.1016/j.ejc.2021.103356. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00066.Defs

import Mathlib.Data.Finset.Card

/-!
# Connected Component Infrastructure and Single-Edge Addition

This module provides finite connected-component vertex and edge finsets (`componentVerts` and
`componentEdges`), edge-addition combinators (`Papers.«arxiv-2103.00066».addEdge`),
  bridge-triangle-factor
decomposition lemmas, and partition sums over `G.ConnectedComponent`, bridging `SimpleGraph`
operations cleanly to `PaperLib.Combinatorics.SimpleGraph.TriangleFactor` and
`Papers.«arxiv-2103.00066».clientGraph`.

## Main declarations

* `Papers.«arxiv-2103.00066».componentVerts`: the `Finset V` of vertices reachable from `v` in
  `G`, with
  `componentVerts_def`, `mem_componentVerts_iff`, `componentVerts_eq_of_reachable`,
  `componentVerts_disjoint_of_not_reachable`, `componentVerts_mono`, and
  `sum_connectedComponent_card_componentVerts`.
* `Papers.«arxiv-2103.00066».componentEdges`: the `Finset (Sym2 V)` of edges of `G` lying in the
  connected
  component of `v`, with `componentEdges_def`, `mem_componentEdges_iff`,
  `card_componentEdges_eq_ncard_edgeSet`, `sum_connectedComponent_card_componentEdges`, and
  `four_mul_card_componentVerts_le_three_mul_card_componentEdges_add_three`.
* `Papers.«arxiv-2103.00066».addEdge`: adjoining a single edge `e : Sym2 V` to `G`, with
  `addEdge_def`,
  `addEdge_adj`, `reachable_addEdge_mk_iff`, component splitting/merging formulas, component
  triangle-factor preservation, `hasTriangleFactor_addEdge_bridge_components`, and
  `Papers.«arxiv-2103.00066».clientGraph_insert_eq_addEdge`.

## Source correspondence

Supports Sections 2 and 3 of `finalversion.tex`
(connected-component analysis in Definition 2.2, Observation 2.3,
Lemma 3.5, and Lemma 3.7).
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

/-! ### Connected Component Vertex and Edge Finsets -/

section ComponentSets

variable {V : Type*}

/-- The finite set of vertices in the connected component of `v` in `G`. -/
noncomputable def componentVerts [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  by classical exact Finset.univ.filter fun u ↦ G.Reachable v u

/-- Definitional expansion of `Papers.«arxiv-2103.00066».componentVerts`. -/
theorem componentVerts_def [Fintype V] (G : SimpleGraph V) (v : V) :
    componentVerts G v =
      @Finset.filter V (fun u ↦ G.Reachable v u) (Classical.decPred _) Finset.univ := by
  classical
  rfl

/-- Membership characterization for `Papers.«arxiv-2103.00066».componentVerts`. -/
@[simp, grind =]
theorem mem_componentVerts_iff [Fintype V] (G : SimpleGraph V) (v u : V) :
    u ∈ componentVerts G v ↔ G.Reachable v u := by
  classical
  simp [componentVerts]

/-- Every vertex lies in its own connected component vertex set. -/
theorem mem_componentVerts_self [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ componentVerts G v := by
  simp

/-- Connected component vertex sets are nonempty. -/
theorem componentVerts_nonempty [Fintype V] (G : SimpleGraph V) (v : V) :
    (componentVerts G v).Nonempty :=
  ⟨v, mem_componentVerts_self G v⟩

/-- Reachable vertices determine the same `componentVerts`. -/
theorem componentVerts_eq_of_reachable [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) : componentVerts G u = componentVerts G v := by
  ext w
  simp only [mem_componentVerts_iff]
  exact ⟨fun huw ↦ h.symm.trans huw, fun hvw ↦ h.trans hvw⟩

/-- Equality of `componentVerts` characterizes reachability. -/
theorem componentVerts_eq_iff_reachable [Fintype V] (G : SimpleGraph V) (u v : V) :
    componentVerts G u = componentVerts G v ↔ G.Reachable u v :=
  ⟨fun h ↦ (mem_componentVerts_iff G u v).mp (h ▸ mem_componentVerts_self G v),
    componentVerts_eq_of_reachable⟩

/-- Unreachable vertices have disjoint connected component vertex sets. -/
theorem componentVerts_disjoint_of_not_reachable [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : ¬G.Reachable u v) : Disjoint (componentVerts G u) (componentVerts G v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_componentVerts_iff] at hwu hwv
  exact h (hwu.trans hwv.symm)

/-- Subgraphs have smaller connected component vertex sets. -/
theorem componentVerts_mono [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) (v : V) :
    componentVerts G v ⊆ componentVerts H v := by
  intro u hu
  rw [mem_componentVerts_iff] at hu ⊢
  exact hu.mono hle

/-- Coerced `componentVerts` equals `(G.connectedComponentMk v).supp`. -/
theorem coe_componentVerts_eq_supp [Fintype V] (G : SimpleGraph V) (v : V) :
    (componentVerts G v : Set V) = (G.connectedComponentMk v).supp := by
  ext u
  rw [Finset.mem_coe, mem_componentVerts_iff, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Coerced `componentVerts c.out` equals `c.supp` for any connected component `c`. -/
theorem coe_componentVerts_out_eq_supp [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    (componentVerts G c.out : Set V) = c.supp := by
  have hc : G.connectedComponentMk c.out = c := (c.mem_supp_iff c.out).mp c.out_eq
  rw [coe_componentVerts_eq_supp, hc]

/-- `(componentVerts G v).card` equals `(G.connectedComponentMk v).supp.ncard`. -/
theorem card_componentVerts_eq_ncard_supp [Fintype V] (G : SimpleGraph V) (v : V) :
    (componentVerts G v).card = (G.connectedComponentMk v).supp.ncard := by
  rw [← Set.ncard_coe_finset, coe_componentVerts_eq_supp]

/-- `(componentVerts G c.out).card` equals `c.supp.ncard`. -/
theorem card_componentVerts_out_eq_ncard_supp [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    (componentVerts G c.out).card = c.supp.ncard := by
  rw [← Set.ncard_coe_finset, coe_componentVerts_out_eq_supp]

/-- The vertex counts of connected components sum to `Fintype.card V`. -/
theorem sum_connectedComponent_card_componentVerts [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, (componentVerts G c.out).card = Fintype.card V := by
  have hsum : ∑ c : G.ConnectedComponent, c.supp.ncard = Nat.card V :=
    G.sum_connectedComponent_ncard_supp
  rw [Nat.card_eq_fintype_card] at hsum
  calc
    ∑ c : G.ConnectedComponent, (componentVerts G c.out).card
        = ∑ c : G.ConnectedComponent, c.supp.ncard :=
      Finset.sum_congr rfl fun c _ ↦ card_componentVerts_out_eq_ncard_supp G c
    _ = Fintype.card V := hsum

/-- The finite set of edges of `G` lying in the connected component of `v`. -/
noncomputable def componentEdges [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (v : V) :
    Finset (Sym2 V) :=
  by classical exact G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ componentVerts G v

/-- Definitional expansion of `Papers.«arxiv-2103.00066».componentEdges`. -/
theorem componentEdges_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (v : V) :
    componentEdges G v =
      @Finset.filter (Sym2 V) (fun e ↦ ∀ w ∈ e, w ∈ componentVerts G v)
        (Classical.decPred _) G.edgeFinset := by
  ext e
  simp [componentEdges]

/-- Membership characterization for `Papers.«arxiv-2103.00066».componentEdges`. -/
@[simp, grind =]
theorem mem_componentEdges_iff [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (v : V)
    (e : Sym2 V) :
    e ∈ componentEdges G v ↔ e ∈ G.edgeFinset ∧ ∀ w ∈ e, w ∈ componentVerts G v := by
  classical
  simp [componentEdges]

/-- Membership of `s(x, y)` in `componentEdges G v`. -/
theorem mem_componentEdges_mk_iff [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (v x y : V) :
    s(x, y) ∈ componentEdges G v ↔ G.Adj x y ∧ x ∈ componentVerts G v := by
  rw [mem_componentEdges_iff, mem_edgeFinset]
  refine ⟨fun ⟨hadj, hall⟩ ↦ ⟨hadj, hall x (Sym2.mem_mk_left x y)⟩, fun ⟨hadj, hx⟩ ↦ ?_⟩
  refine ⟨hadj, fun w hw ↦ ?_⟩
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact hx
  · rw [mem_componentVerts_iff] at hx ⊢
    exact hx.trans hadj.reachable

/-- `componentEdges G v` is a subset of `G.edgeFinset`. -/
theorem componentEdges_subset_edgeFinset [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (v : V) : componentEdges G v ⊆ G.edgeFinset := fun _ he ↦
  (mem_componentEdges_iff G v _).mp he |>.1

/-- Reachable vertices determine the same `componentEdges`. -/
theorem componentEdges_eq_of_reachable [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {u v : V} (h : G.Reachable u v) : componentEdges G u = componentEdges G v := by
  ext e
  simp only [mem_componentEdges_iff, componentVerts_eq_of_reachable h]

/-- Edges in distinct connected components are disjoint. -/
theorem componentEdges_disjoint_of_not_reachable [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {u v : V} (h : ¬G.Reachable u v) : Disjoint (componentEdges G u) (componentEdges G v) := by
  rw [Finset.disjoint_left]
  intro e heu hev
  induction e using Sym2.ind with | _ x y =>
  rw [mem_componentEdges_mk_iff] at heu hev
  exact Finset.disjoint_left.mp (componentVerts_disjoint_of_not_reachable h) heu.2 hev.2

/-- Subgraphs have smaller connected component edge sets. -/
theorem componentEdges_mono [Fintype V] {G H : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype H.edgeSet] (hle : G ≤ H) (v : V) : componentEdges G v ⊆ componentEdges H v := by
  intro e he
  rw [mem_componentEdges_iff] at he ⊢
  refine ⟨mem_edgeFinset.mpr ?_, fun w hw ↦ componentVerts_mono hle v (he.2 w hw)⟩
  induction e using Sym2.ind with | _ x y =>
  exact hle (mem_edgeFinset.mp he.1)

private noncomputable def componentEdgeEquivMk [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (v : V) :
    (G.connectedComponentMk v).toSimpleGraph.edgeSet ≃ (componentEdges G v : Set (Sym2 V)) := by
  classical
  let f : V → G.connectedComponentMk v := fun w ↦
    if hw : w ∈ (G.connectedComponentMk v).supp then ⟨w, hw⟩
    else ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  have hfw : ∀ {w : V} (hw : w ∈ (G.connectedComponentMk v).supp), f w = ⟨w, hw⟩ :=
    fun hw ↦ by dsimp only [f]; split_ifs; rfl
  refine
    { toFun := fun e ↦ ⟨Sym2.map Subtype.val e.1, ?_⟩
      invFun := fun e ↦ ⟨Sym2.map f e.1, ?_⟩
      left_inv := fun e ↦ ?_
      right_inv := fun e ↦ ?_ }
  · induction h : e.1 using Sym2.ind with | _ x y =>
    have hadj : (G.connectedComponentMk v).toSimpleGraph.Adj x y := by
      simpa [h] using e.2
    have hadjG : G.Adj x.1 y.1 := ((G.connectedComponentMk v).toSimpleGraph_adj x.2 y.2).mp hadj
    have hx : x.1 ∈ componentVerts G v := by
      rw [← Finset.mem_coe, coe_componentVerts_eq_supp]
      exact x.2
    change s(x.1, y.1) ∈ (componentEdges G v : Set (Sym2 V))
    rw [Finset.mem_coe, mem_componentEdges_mk_iff]
    exact ⟨hadjG, hx⟩
  · have he := e.2
    rw [Finset.mem_coe] at he
    induction h : e.1 using Sym2.ind with | _ x y =>
    rw [h, mem_componentEdges_mk_iff] at he
    have hx : x ∈ (G.connectedComponentMk v).supp := by
      rw [← coe_componentVerts_eq_supp]
      exact he.2
    have hy : y ∈ (G.connectedComponentMk v).supp :=
      (G.connectedComponentMk v).mem_supp_of_adj_mem_supp hx he.1
    change (s(f x, f y) : Sym2 (G.connectedComponentMk v)) ∈
      (G.connectedComponentMk v).toSimpleGraph.edgeSet
    rw [hfw hx, hfw hy]
    exact ((G.connectedComponentMk v).toSimpleGraph_adj hx hy).mpr he.1
  · apply Subtype.ext
    dsimp only
    induction h : e.1 using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, Sym2.map_mk, hfw x.2, hfw y.2]
  · apply Subtype.ext
    dsimp only
    have he := e.2
    rw [Finset.mem_coe] at he
    induction h : e.1 using Sym2.ind with | _ x y =>
    rw [h, mem_componentEdges_mk_iff] at he
    have hx : x ∈ (G.connectedComponentMk v).supp := by
      rw [← coe_componentVerts_eq_supp]
      exact he.2
    have hy : y ∈ (G.connectedComponentMk v).supp :=
      (G.connectedComponentMk v).mem_supp_of_adj_mem_supp hx he.1
    rw [Sym2.map_mk, Sym2.map_mk, hfw hx, hfw hy]

/-- `(componentEdges G v).card` equals `(G.connectedComponentMk v).toSimpleGraph.edgeSet.ncard`. -/
theorem card_componentEdges_eq_ncard_edgeSet [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (v : V) :
    (componentEdges G v).card = (G.connectedComponentMk v).toSimpleGraph.edgeSet.ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  exact (Nat.card_congr (componentEdgeEquivMk G v)).symm

/-- `(componentEdges G c.out).card` equals `c.toSimpleGraph.edgeSet.ncard`. -/
theorem card_componentEdges_out_eq_ncard_edgeSet [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (c : G.ConnectedComponent) :
    (componentEdges G c.out).card = c.toSimpleGraph.edgeSet.ncard := by
  have hc : G.connectedComponentMk c.out = c := (c.mem_supp_iff c.out).mp c.out_eq
  rw [card_componentEdges_eq_ncard_edgeSet, hc]

/-- The edge counts of connected components sum to `G.edgeFinset.card`. -/
theorem sum_connectedComponent_card_componentEdges [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, (componentEdges G c.out).card = G.edgeFinset.card := by
  have hsum : ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = G.edgeSet.ncard :=
    G.sum_connectedComponent_ncard_edgeSet
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hsum
  calc
    ∑ c : G.ConnectedComponent, (componentEdges G c.out).card
        = ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard :=
      Finset.sum_congr rfl fun c _ ↦ card_componentEdges_out_eq_ncard_edgeSet G c
    _ = G.edgeFinset.card := hsum

/-- Any connected component of `G` whose induced graph has a triangle factor has vertex count
divisible by `3` and satisfies `4 * |V(C)| ≤ 3 * |E(C)| + 3`. -/
theorem four_mul_card_componentVerts_le_three_mul_card_componentEdges_add_three [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {v : V}
    (hFac : (G.connectedComponentMk v).toSimpleGraph.HasTriangleFactor) :
    4 * (componentVerts G v).card ≤ 3 * (componentEdges G v).card + 3 ∧
      3 ∣ (componentVerts G v).card := by
  classical
  have hconn := (G.connectedComponentMk v).connected_toSimpleGraph
  have hbound := (triangleFactor_minEdges_and_cycles hconn hFac).1
  have hdvd : 3 ∣ Fintype.card (G.connectedComponentMk v) := hFac.three_dvd_card
  rw [← Nat.card_eq_fintype_card, edgeFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ← card_componentEdges_eq_ncard_edgeSet] at hbound
  have hcardV : Nat.card (G.connectedComponentMk v) = (componentVerts G v).card := by
    rw [← ConnectedComponent.ncard_supp, ← card_componentVerts_eq_ncard_supp]
  rw [hcardV] at hbound
  rw [← Nat.card_eq_fintype_card, hcardV] at hdvd
  exact ⟨hbound, hdvd⟩

/-- A graph isomorphism between two connected components whose supports coincide and on which
`G` and `H` have identical adjacency. -/
def connectedComponentIsoOfEq {G H : SimpleGraph V} {u v : V}
    (hV : (G.connectedComponentMk u).supp = (H.connectedComponentMk v).supp)
    (hAdj : ∀ x ∈ (G.connectedComponentMk u).supp,
      ∀ y ∈ (G.connectedComponentMk u).supp, G.Adj x y ↔ H.Adj x y) :
    (G.connectedComponentMk u).toSimpleGraph ≃g (H.connectedComponentMk v).toSimpleGraph where
  toFun x := ⟨x.1, by
    change x.1 ∈ (H.connectedComponentMk v).supp
    rw [← hV]
    exact x.2⟩
  invFun y := ⟨y.1, by
    change y.1 ∈ (G.connectedComponentMk u).supp
    rw [hV]
    exact y.2⟩
  left_inv x := Subtype.ext rfl
  right_inv y := Subtype.ext rfl
  map_rel_iff' {x y} := by
    rw [(H.connectedComponentMk v).toSimpleGraph_adj _ _,
      (G.connectedComponentMk u).toSimpleGraph_adj x.2 y.2]
    exact (hAdj x.1 x.2 y.1 y.2).symm

/-- Every `3`-clique of `G` containing `v` corresponds to a `3`-clique in
`(G.connectedComponentMk v).toSimpleGraph`. -/
theorem exists_threeClique_iff_component_toSimpleGraph {G : SimpleGraph V} {v : V} :
    (∃ t : Finset V, G.IsNClique 3 t ∧ v ∈ t) ↔
      ∃ tC : Finset (G.connectedComponentMk v),
        (G.connectedComponentMk v).toSimpleGraph.IsNClique 3 tC ∧
          ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ ∈ tC := by
  classical
  constructor
  · rintro ⟨t, ht, hvt⟩
    have hsub : ∀ w ∈ t, w ∈ G.connectedComponentMk v := by
      intro w hw
      by_cases hwv : w = v
      · rw [hwv]
        exact ConnectedComponent.connectedComponentMk_mem
      · exact (G.connectedComponentMk v).mem_supp_of_adj_mem_supp
          ConnectedComponent.connectedComponentMk_mem (ht.isClique hvt hw (Ne.symm hwv))
    refine ⟨t.subtype (· ∈ G.connectedComponentMk v), ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [(G.connectedComponentMk v).toSimpleGraph_adj x.2 y.2]
      exact ht.isClique (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
        (Subtype.coe_ne_coe.mpr hxy)
    · have hmap :
          (t.subtype (· ∈ G.connectedComponentMk v)).map ⟨Subtype.val, Subtype.val_injective⟩ =
            t := by
        ext w
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype]
        exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ hx, fun hw ↦ ⟨⟨w, hsub w hw⟩, hw, rfl⟩⟩
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
      exact ht.card_eq
    · exact Finset.mem_subtype.mpr hvt
  · rintro ⟨tC, htC, hvt⟩
    refine ⟨tC.map ⟨Subtype.val, Subtype.val_injective⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.coe_map, Set.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h ↦ hxy (congrArg Subtype.val h)
      exact ((G.connectedComponentMk v).toSimpleGraph_adj a.2 b.2).mp (htC.isClique ha hb hab)
    · rw [Finset.card_map]
      exact htC.card_eq
    · exact Finset.mem_map.mpr ⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩, hvt, rfl⟩

end ComponentSets

/-! ### Single-Edge Addition on Simple Graphs -/

section AddEdge

variable {V : Type*}

/-- Adjoin a single unordered pair `e : Sym2 V` as an edge to `G` (no-op if `e` is diagonal). -/
def addEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))

/-- Definitional expansion of `Papers.«arxiv-2103.00066».addEdge`. -/
theorem addEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    addEdge G e = G ⊔ SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V)) := rfl

/-- Adjacency characterization for `Papers.«arxiv-2103.00066».addEdge`. -/
@[simp, grind =]
theorem addEdge_adj (G : SimpleGraph V) (e : Sym2 V) (u v : V) :
    (addEdge G e).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ s(u, v) = e) := by
  simp only [addEdge_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  tauto

/-- `G` is a spanning subgraph of `addEdge G e`. -/
theorem le_addEdge (G : SimpleGraph V) (e : Sym2 V) : G ≤ addEdge G e :=
  le_sup_left

/-- Adjoining an existing edge leaves `G` unchanged. -/
theorem addEdge_eq_self {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    addEdge G e = G := by
  ext u v
  rw [addEdge_adj]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, huv⟩)
  · exact h
  · rwa [← huv] at he

/-- Edge finset membership in `addEdge G e` when `¬e.IsDiag`. -/
theorem mem_edgeFinset_addEdge_iff {G : SimpleGraph V} {e : Sym2 V} [Fintype G.edgeSet]
    [Fintype (addEdge G e).edgeSet] (hnd : ¬e.IsDiag) (e' : Sym2 V) :
    e' ∈ (addEdge G e).edgeFinset ↔ e' ∈ G.edgeFinset ∨ e' = e := by
  induction e' using Sym2.ind with | _ u v =>
  simp only [mem_edgeFinset, mem_edgeSet, addEdge_adj]
  constructor
  · rintro (h | ⟨_, rfl⟩)
    · exact Or.inl h
    · exact Or.inr rfl
  · rintro (h | heq)
    · exact Or.inl h
    · right
      refine ⟨fun huv ↦ hnd ?_, heq⟩
      rw [← heq, Sym2.mk_isDiag_iff]
      exact huv

/-- Edge finset cardinality increases by `1` when adjoining a new non-diagonal edge. -/
theorem card_edgeFinset_addEdge_of_notMem {G : SimpleGraph V} {e : Sym2 V} [Fintype G.edgeSet]
    [Fintype (addEdge G e).edgeSet] (hnd : ¬e.IsDiag) (hnot : e ∉ G.edgeFinset) :
    (addEdge G e).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have heq : (addEdge G e).edgeFinset = insert e G.edgeFinset := by
    ext e'
    rw [Finset.mem_insert, mem_edgeFinset_addEdge_iff hnd, or_comm]
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- Reachability characterization in `addEdge G s(a, b)`. -/
theorem reachable_addEdge_mk_iff (G : SimpleGraph V) (a b u v : V) :
    (addEdge G s(a, b)).Reachable u v ↔
      G.Reachable u v ∨ (G.Reachable u a ∧ G.Reachable b v) ∨
        (G.Reachable u b ∧ G.Reachable a v) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl Reachable.rfl
    | @cons x y z hxy q ih =>
      rw [addEdge_adj] at hxy
      rcases hxy with hGxy | ⟨_, heq⟩
      · rcases ih with hGyz | ⟨hya, hbz⟩ | ⟨hyb, haz⟩
        · exact Or.inl (hGxy.reachable.trans hGyz)
        · exact Or.inr (Or.inl ⟨hGxy.reachable.trans hya, hbz⟩)
        · exact Or.inr (Or.inr ⟨hGxy.reachable.trans hyb, haz⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hGbz | ⟨hba, hbz'⟩ | ⟨hbb, haz⟩
          · exact Or.inr (Or.inl ⟨Reachable.rfl, hGbz⟩)
          · exact Or.inr (Or.inl ⟨Reachable.rfl, hbz'⟩)
          · exact Or.inl haz
        · rcases ih with hGaz | ⟨haa, hbz⟩ | ⟨hab, haz'⟩
          · exact Or.inr (Or.inr ⟨Reachable.rfl, hGaz⟩)
          · exact Or.inl hbz
          · exact Or.inr (Or.inr ⟨Reachable.rfl, haz'⟩)
  · intro h
    by_cases hab : a = b
    · subst hab
      have hsub : addEdge G s(a, a) ≤ G := by
        intro x y hxy
        rw [addEdge_adj] at hxy
        rcases hxy with hG | ⟨hne, heq⟩
        · exact hG
        · exfalso
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
      rcases h with hG | ⟨hua, hav⟩ | ⟨hua, hav⟩
      · exact hG.mono (le_addEdge G s(a, a))
      · exact (hua.trans hav).mono (le_addEdge G s(a, a))
      · exact (hua.trans hav).mono (le_addEdge G s(a, a))
    · have hadj : (addEdge G s(a, b)).Adj a b :=
        (addEdge_adj G s(a, b) a b).mpr (Or.inr ⟨hab, rfl⟩)
      rcases h with hG | ⟨hua, hbv⟩ | ⟨hub, hav⟩
      · exact hG.mono (le_addEdge G s(a, b))
      · exact (hua.mono (le_addEdge G s(a, b))).trans
          (hadj.reachable.trans (hbv.mono (le_addEdge G s(a, b))))
      · exact (hub.mono (le_addEdge G s(a, b))).trans
          (hadj.symm.reachable.trans (hav.mono (le_addEdge G s(a, b))))

/-- Reachability in `addEdge G s(a, b)` coincides with `G.Reachable` when `G.Reachable a b`. -/
theorem reachable_addEdge_mk_of_reachable {G : SimpleGraph V} {a b : V} (hab : G.Reachable a b)
    (u v : V) : (addEdge G s(a, b)).Reachable u v ↔ G.Reachable u v := by
  rw [reachable_addEdge_mk_iff]
  constructor
  · rintro (h | ⟨hua, hbv⟩ | ⟨hub, hav⟩)
    · exact h
    · exact hua.trans (hab.trans hbv)
    · exact hub.trans (hab.symm.trans hav)
  · exact Or.inl

/-- Components avoiding both `a` and `b` keep the same support under `addEdge G s(a, b)`. -/
theorem supp_addEdge_other {G : SimpleGraph V} {a b x : V}
    (hxa : ¬G.Reachable x a) (hxb : ¬G.Reachable x b) :
    ((addEdge G s(a, b)).connectedComponentMk x).supp = (G.connectedComponentMk x).supp := by
  ext y
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq, reachable_addEdge_mk_iff]
  constructor
  · rintro (h | ⟨_, hbx⟩ | ⟨_, hax⟩)
    · exact h
    · exact absurd hbx.symm hxb
    · exact absurd hax.symm hxa
  · exact Or.inl

/-- Adding an edge inside an existing connected component preserves all `componentVerts`. -/
theorem componentVerts_addEdge_of_reachable [Fintype V] {G : SimpleGraph V} {a b : V}
    (hab : G.Reachable a b) (x : V) :
    componentVerts (addEdge G s(a, b)) x = componentVerts G x := by
  ext y
  rw [mem_componentVerts_iff, mem_componentVerts_iff, reachable_addEdge_mk_of_reachable hab]

/-- Adding a bridging edge `s(a, b)` merges `componentVerts G a` and `componentVerts G b`. -/
theorem componentVerts_addEdge_of_not_reachable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (a b : V) :
    componentVerts (addEdge G s(a, b)) a = componentVerts G a ∪ componentVerts G b := by
  ext y
  rw [Finset.mem_union, mem_componentVerts_iff, mem_componentVerts_iff, mem_componentVerts_iff,
    reachable_addEdge_mk_iff]
  constructor
  · rintro (h | ⟨_, hby⟩ | ⟨_, hay⟩)
    · exact Or.inl h
    · exact Or.inr hby
    · exact Or.inl hay
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Reachable.rfl, h⟩)

/-- Components not containing `a` or `b` keep the same vertex set under `addEdge G s(a, b)`. -/
theorem componentVerts_addEdge_other [Fintype V] {G : SimpleGraph V} {a b x : V}
    (hxa : ¬G.Reachable x a) (hxb : ¬G.Reachable x b) :
    componentVerts (addEdge G s(a, b)) x = componentVerts G x := by
  ext y
  rw [mem_componentVerts_iff, mem_componentVerts_iff, reachable_addEdge_mk_iff]
  exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun h1 ↦ absurd h1.1 hxa) (fun h2 ↦ absurd h2.1 hxb),
    Or.inl⟩

/-- Edge-set update inside `componentEdges` when adding `s(a, b)` inside `a`'s component. -/
theorem componentEdges_addEdge_of_reachable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} [Fintype G.edgeSet] [Fintype (addEdge G s(a, b)).edgeSet] (hab_ne : a ≠ b)
    (hab : G.Reachable a b) :
    componentEdges (addEdge G s(a, b)) a = insert s(a, b) (componentEdges G a) := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  rw [Finset.mem_insert, mem_componentEdges_mk_iff, mem_componentEdges_mk_iff,
    mem_componentVerts_iff, mem_componentVerts_iff, reachable_addEdge_mk_of_reachable hab,
    addEdge_adj]
  constructor
  · rintro ⟨hxy | ⟨_, heq⟩, hax⟩
    · exact Or.inr ⟨hxy, hax⟩
    · exact Or.inl heq
  · rintro (heq | ⟨hxy, hax⟩)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr ⟨hab_ne, rfl⟩, Reachable.rfl⟩
      · exact ⟨Or.inr ⟨hab_ne.symm, Sym2.eq_swap⟩, hab⟩
    · exact ⟨Or.inl hxy, hax⟩

/-- Edge-set update when `s(a, b)` bridges two distinct components `a` and `b`. -/
theorem componentEdges_addEdge_of_not_reachable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} [Fintype G.edgeSet] [Fintype (addEdge G s(a, b)).edgeSet] (hab_ne : a ≠ b) :
    componentEdges (addEdge G s(a, b)) a =
      insert s(a, b) (componentEdges G a ∪ componentEdges G b) := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  rw [Finset.mem_insert, Finset.mem_union, mem_componentEdges_mk_iff, mem_componentEdges_mk_iff,
    mem_componentEdges_mk_iff, componentVerts_addEdge_of_not_reachable, Finset.mem_union,
    mem_componentVerts_iff, mem_componentVerts_iff, addEdge_adj]
  constructor
  · rintro ⟨hxy | ⟨_, heq⟩, hax | hbx⟩
    · exact Or.inr (Or.inl ⟨hxy, hax⟩)
    · exact Or.inr (Or.inr ⟨hxy, hbx⟩)
    · exact Or.inl heq
    · exact Or.inl heq
  · rintro (heq | ⟨hxy, hax⟩ | ⟨hxy, hbx⟩)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr ⟨hab_ne, rfl⟩, Or.inl Reachable.rfl⟩
      · exact ⟨Or.inr ⟨hab_ne.symm, Sym2.eq_swap⟩, Or.inr Reachable.rfl⟩
    · exact ⟨Or.inl hxy, Or.inl hax⟩
    · exact ⟨Or.inl hxy, Or.inr hbx⟩

/-- Components avoiding both `a` and `b` keep the exact same edges under `addEdge G s(a, b)`. -/
theorem componentEdges_addEdge_other [Fintype V] {G : SimpleGraph V} {a b x : V}
    [Fintype G.edgeSet] [Fintype (addEdge G s(a, b)).edgeSet]
    (hxa : ¬G.Reachable x a) (hxb : ¬G.Reachable x b) :
    componentEdges (addEdge G s(a, b)) x = componentEdges G x := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [mem_componentEdges_mk_iff, mem_componentEdges_mk_iff,
    componentVerts_addEdge_other hxa hxb, addEdge_adj]
  constructor
  · rintro ⟨huv | ⟨_, heq⟩, hxu⟩
    · exact ⟨huv, hxu⟩
    · exfalso
      rw [mem_componentVerts_iff] at hxu
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxa hxu
      · exact hxb hxu
  · rintro ⟨huv, hxu⟩
    exact ⟨Or.inl huv, hxu⟩

/-- Components avoiding both `a` and `b` preserve triangle-factor existence under
`addEdge G s(a, b)`. -/
theorem hasTriangleFactor_addEdge_other_iff {G : SimpleGraph V} {a b x : V}
    (hxa : ¬G.Reachable x a) (hxb : ¬G.Reachable x b) :
    ((addEdge G s(a, b)).connectedComponentMk x).toSimpleGraph.HasTriangleFactor ↔
      (G.connectedComponentMk x).toSimpleGraph.HasTriangleFactor := by
  refine Iso.hasTriangleFactor_iff ?_
  refine connectedComponentIsoOfEq (supp_addEdge_other hxa hxb) fun u hu v _ ↦ ?_
  rw [addEdge_adj]
  refine ⟨fun h ↦ h.elim id fun ⟨_, heq⟩ ↦ ?_, Or.inl⟩
  exfalso
  have hu' : u ∈ ((addEdge G s(a, b)).connectedComponentMk x).supp := hu
  rw [supp_addEdge_other hxa hxb, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hu'
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxa hu'.symm
  · exact hxb hu'.symm

/-- Components disjoint from a single endpoint `a` when `G.Reachable a b` also preserve
triangle-factor existence under `addEdge G s(a, b)`. -/
theorem hasTriangleFactor_addEdge_of_not_reachable_left {G : SimpleGraph V} {a b x : V}
    (hab : G.Reachable a b) (hxa : ¬G.Reachable x a) :
    ((addEdge G s(a, b)).connectedComponentMk x).toSimpleGraph.HasTriangleFactor ↔
      (G.connectedComponentMk x).toSimpleGraph.HasTriangleFactor :=
  hasTriangleFactor_addEdge_other_iff hxa fun hxb ↦ hxa (hxb.trans hab.symm)

/-- When `s(a, b)` bridges two distinct connected components `a` and `b` of `G`, if the merged
component of `addEdge G s(a, b)` has a triangle factor, then BOTH original components `a` and `b`
of `G` already had triangle factors (because `s(a, b)` belongs to no triangle). -/
theorem hasTriangleFactor_addEdge_bridge_components {G : SimpleGraph V} {a b : V}
    (hnot : ¬G.Reachable a b)
    (hFac : ((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph.HasTriangleFactor) :
    (G.connectedComponentMk a).toSimpleGraph.HasTriangleFactor ∧
      (G.connectedComponentMk b).toSimpleGraph.HasTriangleFactor := by
  classical
  have hab_ne : a ≠ b := fun h ↦ hnot (h ▸ Reachable.rfl)
  obtain ⟨T, hT⟩ := hFac
  have hno_bridge : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, s(x.1, y.1) ≠ s(a, b) := by
    intro t ht x hx y hy hxy
    have hcard : t.card = 3 := (hT.1 t ht).card_eq
    have hxy_ne : x ≠ y := by
      intro h
      subst h
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab_ne (h1.symm.trans h2)
      · exact hab_ne (h2.symm.trans h1)
    have hz_card : 0 < ((t.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩),
        Finset.card_erase_of_mem hx]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hz_card
    have hzx : z ≠ x := by
      intro h
      subst h
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 rfl
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzt : z ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hax : ((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph.Adj x z :=
      (hT.1 t ht).isClique hx hzt hzx.symm
    have hay : ((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph.Adj y z :=
      (hT.1 t ht).isClique hy hzt hzy.symm
    rw [((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph_adj x.2 z.2, addEdge_adj]
      at hax
    rw [((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph_adj y.2 z.2, addEdge_adj]
      at hay
    have hzx_val : z.1 ≠ x.1 := fun h ↦ hzx (Subtype.ext h)
    have hzy_val : z.1 ≠ y.1 := fun h ↦ hzy (Subtype.ext h)
    have hz_ne_xy : s(x.1, z.1) ≠ s(a, b) ∧ s(y.1, z.1) ≠ s(a, b) := by
      rw [Sym2.eq_iff] at hxy
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩ <;> rw [Sym2.eq_iff] at h1
      · rcases hxy with ⟨hx_a, hy_b⟩ | ⟨hx_b, hy_a⟩ <;>
          rcases h1 with ⟨_, hz_b⟩ | ⟨_, hz_a⟩
        · exact hzy_val (by simp_all)
        · exact hzx_val (by simp_all)
        · exact hzx_val (by simp_all)
        · exact hzy_val (by simp_all)
      · rcases hxy with ⟨hx_a, hy_b⟩ | ⟨hx_b, hy_a⟩ <;>
          rcases h1 with ⟨_, hz_b⟩ | ⟨_, hz_a⟩
        · exact hzy_val (by simp_all)
        · exact hzx_val (by simp_all)
        · exact hzx_val (by simp_all)
        · exact hzy_val (by simp_all)
    have hGxz : G.Adj x.1 z.1 := hax.elim id fun h ↦ absurd h.2 hz_ne_xy.1
    have hGyz : G.Adj y.1 z.1 := hay.elim id fun h ↦ absurd h.2 hz_ne_xy.2
    have hGxy : G.Reachable x.1 y.1 := hGxz.reachable.trans hGyz.symm.reachable
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨hx_a, hy_b⟩ | ⟨hx_b, hy_a⟩
    · exact hnot (by simpa [hx_a, hy_b] using hGxy)
    · exact hnot (by simpa [hx_b, hy_a] using hGxy.symm)
  have hAdjG : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x.1 y.1 := by
    intro t ht x hx y hy hxy
    have hadj := (hT.1 t ht).isClique hx hy hxy
    rw [((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph_adj x.2 y.2, addEdge_adj]
      at hadj
    exact hadj.elim id fun h ↦ absurd h.2 (hno_bridge t ht x hx y hy)
  have hpart : ∀ c : V, c = a ∨ c = b →
      (G.connectedComponentMk c).toSimpleGraph.HasTriangleFactor := by
    intro c hc_eq
    have hreach_ac : (addEdge G s(a, b)).Reachable a c := by
      rcases hc_eq with hca | hcb
      · rw [hca]
      · rw [hcb]
        exact ((addEdge_adj G s(a, b) a b).mpr (Or.inr ⟨hab_ne, rfl⟩)).reachable
    let toH : G.connectedComponentMk c ↪ (addEdge G s(a, b)).connectedComponentMk a :=
      ⟨fun u ↦ ⟨u.1, by
        have huc : G.Reachable c u.1 := ConnectedComponent.exact (Eq.symm u.2)
        exact ConnectedComponent.sound (hreach_ac.trans (huc.mono (le_addEdge G s(a, b)))).symm⟩,
        fun u v h ↦ Subtype.ext (congrArg
          (Subtype.val : (addEdge G s(a, b)).connectedComponentMk a → V) h)⟩
    let f : Finset (G.connectedComponentMk c) ↪
        Finset ((addEdge G s(a, b)).connectedComponentMk a) :=
      ⟨Finset.map toH, Finset.map_injective toH⟩
    let Tc : Finset (Finset (G.connectedComponentMk c)) := T.preimage f (f.injective.injOn)
    refine ⟨Tc, ?_, ?_, ?_⟩
    · intro tc htc
      have hmem : f tc ∈ T := Finset.mem_preimage.mp htc
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [(G.connectedComponentMk c).toSimpleGraph_adj x.2 y.2]
        exact hAdjG (f tc) hmem (toH x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
          (toH y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (fun h ↦ hxy (toH.injective h))
      · have hcard := (hT.1 (f tc) hmem).card_eq
        change (tc.map toH).card = 3 at hcard
        rwa [Finset.card_map] at hcard
    · intro t₁ ht₁ t₂ ht₂ hne
      rw [Finset.mem_coe] at ht₁ ht₂
      have hm₁ : f t₁ ∈ T := Finset.mem_preimage.mp ht₁
      have hm₂ : f t₂ ∈ T := Finset.mem_preimage.mp ht₂
      have hdisj := hT.2.1 hm₁ hm₂ (fun h ↦ hne (f.injective h))
      dsimp only [Function.onFun, id]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact Finset.disjoint_left.mp hdisj (Finset.mem_map.mpr ⟨u, hu₁, rfl⟩)
        (Finset.mem_map.mpr ⟨u, hu₂, rfl⟩)
    · intro u
      have huH : u.1 ∈ (addEdge G s(a, b)).connectedComponentMk a := by
        have huc : G.Reachable c u.1 := ConnectedComponent.exact (Eq.symm u.2)
        exact ConnectedComponent.sound (hreach_ac.trans (huc.mono (le_addEdge G s(a, b)))).symm
      obtain ⟨t, ht, hut⟩ := hT.2.2 ⟨u.1, huH⟩
      have hall_in : ∀ z ∈ t, z.1 ∈ G.connectedComponentMk c := by
        intro z hz
        by_cases hzu : z.1 = u.1
        · exact hzu ▸ u.2
        · have hadj : G.Adj u.1 z.1 :=
            hAdjG t ht ⟨u.1, huH⟩ hut z hz (fun h ↦ hzu (congrArg Subtype.val h).symm)
          exact (G.connectedComponentMk c).mem_supp_of_adj_mem_supp u.2 hadj
      let tc : Finset (G.connectedComponentMk c) := t.preimage toH (toH.injective.injOn)
      have hftc : f tc = t := by
        ext z
        simp only [f, tc, Function.Embedding.coeFn_mk, Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hw
        · intro hz
          let zc : G.connectedComponentMk c := ⟨z.1, hall_in z hz⟩
          have hzc : toH zc = z := Subtype.ext rfl
          exact ⟨zc, hzc.symm ▸ hz, hzc⟩
      refine ⟨tc, Finset.mem_preimage.mpr (hftc ▸ ht), ?_⟩
      exact (Finset.mem_preimage (f := toH)).mpr
        (by rwa [show toH u = ⟨u.1, huH⟩ from Subtype.ext rfl])
  exact ⟨hpart a (Or.inl rfl), hpart b (Or.inr rfl)⟩

end AddEdge


/-- Inserting edge `e` into `S` corresponds to `Papers.«arxiv-2103.00066».addEdge` on `clientGraph
  S`. -/
theorem clientGraph_insert_eq_addEdge {n : ℕ} (e : (completeGraph (Fin n)).edgeSet)
    (S : Finset (completeGraph (Fin n)).edgeSet) :
    clientGraph (insert e S) = addEdge (clientGraph S) e.1 :=
  clientGraph_insert e S

end Papers.arxiv_2103_00066

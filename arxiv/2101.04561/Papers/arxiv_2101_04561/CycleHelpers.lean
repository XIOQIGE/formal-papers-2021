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

public import Papers.arxiv_2101_04561.Defs
public import Papers.arxiv_2101_04561.IncidenceGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import Mathlib.Data.Set.Card

/-!
# Shared Incidence-Graph, Even-Deletion, and Bipartite-Cycle Helpers

This module collects paper-local reusable combinatorial lemmas on Euler incidence subgraphs of
`3`-uniform hypergraphs, edge deletion in even incidence subgraphs, and alternating cycles in
`H.leviGraph`, supporting `DiminishingCycles`, `OrderSevenSetup`, `SmallOrders`, and
`OrderSeven`.

## Main declarations

- `exists_third_mem_inc_of_ne`, `mem_inc_eq_of_three_mem`: `3`-uniform hyperedge vertex
  enumeration helpers.
- `IsEulerIncidenceSubgraph.exists_two_adj_inr`, `IsEulerIncidenceSubgraph.adj_inr_of_not_adj`,
  `IsEulerIncidenceSubgraph.adj_xor_adj_of_not_reachable`,
  `IsEulerIncidenceSubgraph.not_adj_third_of_adj_adj`: incidence-degree `2` forcing in
  `3`-uniform Euler incidence subgraphs.
- `IsEulerIncidenceSubgraph.reachable_deleteEdges_singleton`,
  `reachable_deleteEdges_singleton_of_isCycle`,
  `IsEulerIncidenceSubgraph.reachable_deleteEdges_pair_of_cycle`,
  `deleteEdges_le_graphSymmDiff`, `deleteEdges_le_graphSymmDiff_walkGraph`,
  `reachable_graphSymmDiff_of_reachable_deleteEdges`: connectivity preservation under single-edge
  and cycle-edge deletion in even subgraphs.
- `bipartiteCycle`, `bipartiteCycle_isCycle`, `mem_bipartiteCycle_support_inl_iff`,
  `mem_bipartiteCycle_support_inr_iff`, `mem_bipartiteCycle_edges_iff`,
  `isInterchangingCycle_bipartiteCycle_iff`: general `2k`-cycle constructor in `H.leviGraph`.
- `ncard_neighborSet_walkGraph_eq_two_of_mem`, `ncard_neighborSet_walkGraph_eq_zero_of_notMem`,
  `ncard_neighborSet_graphSymmDiff_eq_of_notMem`, `ncard_neighborSet_graphSymmDiff_lt_of_two_adj`,
  `ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt`, `exists_min_degree_minimumEulerFamily`:
  vertex-degree drop under symmetric difference and extremal minimum Euler family selection.

## Source correspondence

- `CoveringPaper.tex` (Sections 4.2–4.4, L176–488): shared
  incidence-graph, cycle-construction, and parity/deletion mechanics.
-/

public section

namespace Papers.arxiv_2101_04561

open SimpleGraph
open scoped Finset Sym2 symmDiff

section ThreeUniformIncidence

variable {V E : Type*}

/-- In a `3`-uniform hypergraph, any two distinct vertices in an edge `e` determine a unique
third vertex in `H.inc e`. -/
lemma exists_third_mem_inc_of_ne {H : MultiHypergraph V E} (hU : H.IsUniform 3)
    {e : E} (he : e ∈ H.edges) {u v : V} (hu : u ∈ H.inc e) (hv : v ∈ H.inc e) (huv : u ≠ v) :
    ∃ w ∈ H.inc e, w ≠ u ∧ w ≠ v ∧ ∀ x : V, x ∈ H.inc e ↔ x = u ∨ x = v ∨ x = w := by
  classical
  have hsub : ({u, v} : Finset V) ⊆ H.inc e := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · exact (Finset.mem_singleton.mp hx) ▸ hv
  have hcard_sdiff : #(H.inc e \ {u, v}) = 1 := by
    have hadd := Finset.card_sdiff_add_card_inter (H.inc e) ({u, v} : Finset V)
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_pair huv, hU e he] at hadd
    omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hw_mem : w ∈ H.inc e \ {u, v} := hw_eq ▸ Finset.mem_singleton_self w
  obtain ⟨hw, hw_not⟩ := Finset.mem_sdiff.mp hw_mem
  have hwu : w ≠ u := fun h ↦ hw_not (by simp [h])
  have hwv : w ≠ v := fun h ↦ hw_not (by simp [h])
  have hpair3 : ({u, v, w} : Finset V) ⊆ H.inc e := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact (Finset.mem_singleton.mp hx) ▸ hw
  have hcard3 : #({u, v, w} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hwv)]
    simp [huv, hwu.symm]
  have heq : H.inc e = {u, v, w} :=
    (Finset.eq_of_subset_of_card_le hpair3 (by rw [hU e he, hcard3])).symm
  exact ⟨w, hw, hwu, hwv, fun x ↦ by simp [heq]⟩

/-- Any vertex in a `3`-uniform hyperedge containing three pairwise distinct vertices `a, b, c`
must be one of `a, b, c`. -/
lemma mem_inc_eq_of_three_mem {H : MultiHypergraph V E} (hU : H.IsUniform 3)
    {e : E} (he : e ∈ H.edges) {a b c x : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ H.inc e) (hb : b ∈ H.inc e) (hc : c ∈ H.inc e) (hx : x ∈ H.inc e) :
    x = a ∨ x = b ∨ x = c := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ H.inc e := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ha
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hb
      · exact (Finset.mem_singleton.mp hy) ▸ hc
  have hcard3 : #({a, b, c} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have heq : H.inc e = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hU e he, hcard3])).symm
  rw [heq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx

/-- Every `e`-vertex in an Euler incidence subgraph `G'` has exactly two distinct `v`-neighbors
in `G'`, and any `v`-neighbor of `Sum.inr e` in `G'` is one of them. -/
lemma IsEulerIncidenceSubgraph.exists_two_adj_inr {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G') (e : H.edges) :
    ∃ u v : H.verts, u ≠ v ∧ G'.Adj (Sum.inl u) (Sum.inr e) ∧
      G'.Adj (Sum.inl v) (Sum.inr e) ∧
      ∀ w : H.verts, G'.Adj (Sum.inl w) (Sum.inr e) → w = u ∨ w = v := by
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp (hG''.2.1 e)
  have hx : G'.Adj (Sum.inr e) x := by
    rw [← SimpleGraph.mem_neighborSet, hset]; exact Set.mem_insert x {y}
  have hy : G'.Adj (Sum.inr e) y := by
    rw [← SimpleGraph.mem_neighborSet, hset]; exact Set.mem_insert_of_mem x rfl
  rcases x with u | f₁
  · rcases y with v | f₂
    · refine ⟨u, v, fun h ↦ hxy (congrArg Sum.inl h), hx.symm, hy.symm, fun w hw ↦ ?_⟩
      have hmem : (Sum.inl w : H.verts ⊕ H.edges) ∈ G'.neighborSet (Sum.inr e) := hw.symm
      rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact hmem.imp Sum.inl.inj Sum.inl.inj
    · exact False.elim ((H.not_leviGraph_adj_inr_inr e f₂) (hG''.1 hy))
  · exact False.elim ((H.not_leviGraph_adj_inr_inr e f₁) (hG''.1 hx))

/-- In a `3`-uniform Euler incidence subgraph `G'`, if `u ≠ v` both lie in `H.inc e` and `u` is
not adjacent to `e` in `G'`, then `v` must be adjacent to `e` in `G'`. -/
lemma IsEulerIncidenceSubgraph.adj_inr_of_not_adj {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hU : H.IsUniform 3) (e : H.edges) {u v : H.verts}
    (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1) (huv : u ≠ v)
    (hnot : ¬G'.Adj (Sum.inl u) (Sum.inr e)) : G'.Adj (Sum.inl v) (Sum.inr e) := by
  obtain ⟨w, hw, hwu, hwv, hinc⟩ :=
    exists_third_mem_inc_of_ne hU e.2 hu hv (fun h ↦ huv (Subtype.ext h))
  obtain ⟨x, y, hxy, hx, hy, _⟩ := hG'.exists_two_adj_inr e
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  have hx_mem : x.1 ∈ H.inc e.1 := (H.leviGraph_adj_inl_inr x e).mp (hG''.1 hx)
  have hy_mem : y.1 ∈ H.inc e.1 := (H.leviGraph_adj_inl_inr y e).mp (hG''.1 hy)
  have hxu : x ≠ u := fun h ↦ hnot (h ▸ hx)
  have hyu : y ≠ u := fun h ↦ hnot (h ▸ hy)
  have hx_eq : x.1 = v.1 ∨ x.1 = w := by
    rcases (hinc x.1).mp hx_mem with h | h | h
    · exact False.elim (hxu (Subtype.ext h))
    · exact Or.inl h
    · exact Or.inr h
  have hy_eq : y.1 = v.1 ∨ y.1 = w := by
    have hym := mem_inc_eq_of_three_mem hU e.2 (fun h ↦ huv (Subtype.ext h)) hwu.symm hwv.symm
      hu hv hw hy_mem
    rcases hym with h | h | h
    · exact False.elim (hyu (Subtype.ext h))
    · exact Or.inl h
    · exact Or.inr h
  rcases hx_eq with hx_v | hx_w <;> rcases hy_eq with hy_v | hy_w
  · exact False.elim (hxy (Subtype.ext (hx_v.trans hy_v.symm)))
  · exact (Subtype.ext hx_v) ▸ hx
  · exact (Subtype.ext hy_v) ▸ hy
  · exact False.elim (hxy (Subtype.ext (hx_w.trans hy_w.symm)))

/-- If `u` and `v` lie in `H.inc e` and are disconnected in `G'`, then `Xor` holds for their
adjacencies to `Sum.inr e` in `G'`. -/
lemma IsEulerIncidenceSubgraph.adj_xor_adj_of_not_reachable {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hU : H.IsUniform 3) (e : H.edges) {u v : H.verts}
    (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1)
    (hnot : ¬G'.Reachable (Sum.inl u) (Sum.inl v)) :
    Xor (G'.Adj (Sum.inl u) (Sum.inr e)) (G'.Adj (Sum.inl v) (Sum.inr e)) := by
  have huv : u ≠ v := fun h ↦ hnot (h ▸ SimpleGraph.Reachable.rfl)
  by_cases h1 : G'.Adj (Sum.inl u) (Sum.inr e)
  · refine Or.inl ⟨h1, fun h2 ↦ hnot (h1.reachable.trans h2.symm.reachable)⟩
  · exact Or.inr ⟨hG'.adj_inr_of_not_adj hU e hu hv huv h1, h1⟩

/-- If `a, b, c : H.verts` are pairwise distinct vertices of `H.inc e` and `G'` connects `a` and
`b` to `e`, then `c` is not adjacent to `e` in `G'`. -/
lemma IsEulerIncidenceSubgraph.not_adj_third_of_adj_adj {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (e : H.edges) {a b c : H.verts} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G'.Adj (Sum.inl a) (Sum.inr e)) (hb : G'.Adj (Sum.inl b) (Sum.inr e)) :
    ¬G'.Adj (Sum.inl c) (Sum.inr e) := by
  intro hc
  obtain ⟨u, v, _, _, _, huniv⟩ := hG'.exists_two_adj_inr e
  rcases huniv a ha with rfl | rfl <;> rcases huniv b hb with rfl | rfl <;>
    rcases huniv c hc with rfl | rfl <;> tauto

end ThreeUniformIncidence

section EvenGraphDeletion

variable {V E : Type*}

/-- Every vertex of an Euler incidence subgraph `G'` has even neighbor-set cardinality. -/
lemma IsEulerIncidenceSubgraph.even_ncard_neighborSet {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (x : H.verts ⊕ H.edges) : Even (G'.neighborSet x).ncard := by
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  rcases x with v | e
  · exact hG''.2.2 v
  · rw [hG''.2.1 e]; exact ⟨1, rfl⟩

/-- No edge of an Euler incidence subgraph `G'` is a bridge of `G'`. -/
lemma IsEulerIncidenceSubgraph.not_isBridge {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {e : Sym2 (H.verts ⊕ H.edges)} (he : e ∈ G'.edgeSet) : ¬G'.IsBridge e := by
  classical
  have : Fintype (H.verts ⊕ H.edges) := Fintype.ofFinite _
  have heven : ∀ x : H.verts ⊕ H.edges, Even (G'.degree x) := fun x ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact hG'.even_ncard_neighborSet x
  exact SimpleGraph.not_isBridge_of_forall_even_degree heven he

/-- Deleting any single edge from an Euler incidence subgraph `G'` preserves reachability. -/
theorem IsEulerIncidenceSubgraph.reachable_deleteEdges_singleton {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (e : Sym2 (H.verts ⊕ H.edges)) (x y : H.verts ⊕ H.edges) :
    (G'.deleteEdges {e}).Reachable x y ↔ G'.Reachable x y := by
  refine ⟨fun h ↦ h.mono (SimpleGraph.deleteEdges_le _), fun h ↦ ?_⟩
  by_cases he : e ∈ G'.edgeSet
  · exact h.reachable_deleteEdges_of_not_isBridge (hG'.not_isBridge he)
  · rw [SimpleGraph.deleteEdges_eq_self.mpr (Set.disjoint_singleton_right.mpr he)]
    exact h

/-- Deleting a single edge that belongs to a cycle of `G` preserves reachability in `G`. -/
theorem reachable_deleteEdges_singleton_of_isCycle {W : Type*} {G : SimpleGraph W}
    {u : W} {q : G.Walk u u} (hq : q.IsCycle) {e : Sym2 W} (he : e ∈ q.edges) (x y : W) :
    (G.deleteEdges {e}).Reachable x y ↔ G.Reachable x y := by
  refine ⟨fun h ↦ h.mono (SimpleGraph.deleteEdges_le _), fun h ↦ ?_⟩
  have hnb : ¬G.IsBridge e := by
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (q.edges_subset_edgeSet he)]
    push Not
    exact ⟨u, q, hq, he⟩
  exact h.reachable_deleteEdges_of_not_isBridge hnb

/-- Deleting two edges `{e₁, e₂}` from an Euler incidence subgraph `G'`, where `e₂` lies on a
cycle in `G'.deleteEdges {e₁}`, preserves reachability in `G'`. -/
theorem IsEulerIncidenceSubgraph.reachable_deleteEdges_pair_of_cycle {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (e₁ e₂ : Sym2 (H.verts ⊕ H.edges)) {u : H.verts ⊕ H.edges}
    {q : (G'.deleteEdges {e₁}).Walk u u} (hq : q.IsCycle) (hqe : e₂ ∈ q.edges)
    (x y : H.verts ⊕ H.edges) :
    (G'.deleteEdges ({e₁, e₂} : Set (Sym2 (H.verts ⊕ H.edges)))).Reachable x y ↔
      G'.Reachable x y := by
  rw [← Set.singleton_union, ← SimpleGraph.deleteEdges_deleteEdges,
    reachable_deleteEdges_singleton_of_isCycle hq hqe,
    hG'.reachable_deleteEdges_singleton e₁]

/-- Deleting the edge set of `G₂` from `G₁` yields a subgraph of `graphSymmDiff G₁ G₂`. -/
lemma deleteEdges_le_graphSymmDiff {W : Type*} (G₁ G₂ : SimpleGraph W) :
    G₁.deleteEdges G₂.edgeSet ≤ graphSymmDiff G₁ G₂ := by
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj] at hxy
  rw [graphSymmDiff_adj]
  exact Or.inl ⟨hxy.1, fun h2 ↦ hxy.2 (G₂.mem_edgeSet.mpr h2)⟩

/-- Any walk `c` on `G` has `(walkGraph c).edgeSet = c.edgeSet`. -/
lemma edgeSet_walkGraph {W : Type*} {G : SimpleGraph W} {u v : W} (c : G.Walk u v) :
    (walkGraph c).edgeSet = c.edgeSet := by
  rw [walkGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Sym2.mem_diagSet]
  exact ⟨And.left, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet he)⟩⟩

/-- Deleting a superset `s` of `c.edgeSet` (or `c.edgeSet ∩ G'.edgeSet`) from `G'` yields a
subgraph of `graphSymmDiff G' (walkGraph c)`. -/
lemma deleteEdges_le_graphSymmDiff_walkGraph {W : Type*} {G G' : SimpleGraph W}
    {u v : W} (c : G.Walk u v) {s : Set (Sym2 W)} (hs : c.edgeSet ∩ G'.edgeSet ⊆ s) :
    G'.deleteEdges s ≤ graphSymmDiff G' (walkGraph c) := by
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj] at hxy
  rw [graphSymmDiff_adj, walkGraph_adj]
  exact Or.inl ⟨hxy.1, fun hmem ↦ hxy.2 (hs ⟨hmem, G'.mem_edgeSet.mpr hxy.1⟩)⟩

/-- Reachability in `G'.deleteEdges s` transfers to `graphSymmDiff G' (walkGraph c)` whenever
`c.edgeSet ∩ G'.edgeSet ⊆ s`. -/
lemma reachable_graphSymmDiff_of_reachable_deleteEdges {W : Type*} {G G' : SimpleGraph W}
    {u v : W} (c : G.Walk u v) {s : Set (Sym2 W)} (hs : c.edgeSet ∩ G'.edgeSet ⊆ s)
    {x y : W} (hreach : (G'.deleteEdges s).Reachable x y) :
    (graphSymmDiff G' (walkGraph c)).Reachable x y :=
  hreach.mono (deleteEdges_le_graphSymmDiff_walkGraph c hs)

end EvenGraphDeletion

section CycleConstructors

variable {V E : Type*}

private def bipartiteStep {H : MultiHypergraph V E} {k : ℕ} (v : Fin k → H.verts)
    (e : Fin k → H.edges) (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩).1 ∈ H.inc (e i).1)
    (i : Fin k) :
    H.leviGraph.Walk (Sum.inl (v i))
      (Sum.inl (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩)) :=
  Walk.cons ((H.leviGraph_adj_inl_inr (v i) (e i)).mpr (hinc₁ i))
    (Walk.cons ((H.leviGraph_adj_inr_inl (e i) _).mpr (hinc₂ i)) .nil)

private def bipartiteChain {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1) :
    ∀ m : ℕ, m ≤ k →
      H.leviGraph.Walk (Sum.inl (v ⟨0, by omega⟩))
        (Sum.inl (v ⟨m % k, Nat.mod_lt _ (by omega)⟩))
  | 0, _ => .nil
  | m + 1, hm =>
    have hm' : m < k := Nat.lt_of_succ_le hm
    have hmod : m % k = m := Nat.mod_eq_of_lt hm'
    let w₀ := (bipartiteChain hk v e hinc₁ hinc₂ m hm'.le).copy rfl
      (congrArg (fun j ↦ Sum.inl (v j)) (Fin.ext hmod))
    w₀.append (bipartiteStep v e hinc₁ hinc₂ ⟨m, hm'⟩)

private lemma bipartiteChain_length {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (m : ℕ) (hm : m ≤ k) :
    (bipartiteChain hk v e hinc₁ hinc₂ m hm).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_le hm
    dsimp only [bipartiteChain]
    rw [Walk.length_append, Walk.length_copy, ih hm'.le]
    simp [bipartiteStep, Nat.mul_succ]

private lemma finRange_succ_eq_castSucc_append (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  by_cases h : i < m
  · simp [List.getElem_append_left, h]
  · have him : i = m := by simp only [List.length_finRange] at hi; omega
    subst him
    simp only [List.getElem_append_right, List.length_map, List.length_finRange, le_refl,
      tsub_self, List.getElem_singleton, List.getElem_finRange]
    exact Fin.ext rfl

private lemma bipartiteChain_support {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (m : ℕ) (hm : m ≤ k) :
    (bipartiteChain hk v e hinc₁ hinc₂ m hm).support.dropLast =
      (List.finRange m).flatMap fun j ↦
        [Sum.inl (v ⟨j.1, by omega⟩), Sum.inr (e ⟨j.1, by omega⟩)] := by
  induction m with
  | zero => simp [bipartiteChain]
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_le hm
    have hstep_drop : (bipartiteStep v e hinc₁ hinc₂ ⟨m, hm'⟩).support.dropLast =
        [Sum.inl (v ⟨m, hm'⟩), Sum.inr (e ⟨m, hm'⟩)] := by
      simp [bipartiteStep]
    have hstep_ne : (bipartiteStep v e hinc₁ hinc₂ ⟨m, hm'⟩).support ≠ [] :=
      Walk.support_ne_nil _
    dsimp only [bipartiteChain]
    rw [Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil hstep_ne,
      Walk.support_copy, ih hm'.le, hstep_drop, finRange_succ_eq_castSucc_append,
      List.flatMap_append, List.flatMap_map]
    simp

private lemma bipartiteChain_edges {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (m : ℕ) (hm : m ≤ k) :
    (bipartiteChain hk v e hinc₁ hinc₂ m hm).edges =
      (List.finRange m).flatMap fun j ↦
        [s(Sum.inl (v ⟨j.1, by omega⟩), Sum.inr (e ⟨j.1, by omega⟩)),
         s(Sum.inr (e ⟨j.1, by omega⟩),
           Sum.inl (v ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))] := by
  induction m with
  | zero => simp [bipartiteChain]
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_le hm
    dsimp only [bipartiteChain]
    rw [Walk.edges_append, Walk.edges_copy, ih hm'.le, finRange_succ_eq_castSucc_append,
      List.flatMap_append, List.flatMap_map]
    simp [bipartiteStep]

/-- Construct the closed alternating walk `v₀ e₀ v₁ e₁ ... v_{k-1} e_{k-1} v₀` of length `2 * k`
in `H.leviGraph` for `2 ≤ k`. -/
def bipartiteCycle {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1) :
    H.leviGraph.Walk (Sum.inl (v ⟨0, by omega⟩)) (Sum.inl (v ⟨0, by omega⟩)) :=
  (bipartiteChain hk v e hinc₁ hinc₂ k le_rfl).copy rfl (by simp)

lemma bipartiteCycle_length {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1) :
    (bipartiteCycle hk v e hinc₁ hinc₂).length = 2 * k := by
  unfold bipartiteCycle
  rw [Walk.length_copy, bipartiteChain_length]

lemma bipartiteCycle_support {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1) :
    (bipartiteCycle hk v e hinc₁ hinc₂).support =
      ((List.finRange k).flatMap fun j ↦ [Sum.inl (v j), Sum.inr (e j)]) ++
        [Sum.inl (v ⟨0, by omega⟩)] := by
  have hcopy : (bipartiteCycle hk v e hinc₁ hinc₂).support =
      (bipartiteChain hk v e hinc₁ hinc₂ k le_rfl).support := by
    unfold bipartiteCycle; exact Walk.support_copy _ rfl _
  rw [hcopy]
  have hdrop := bipartiteChain_support hk v e hinc₁ hinc₂ k le_rfl
  have hlast : (bipartiteChain hk v e hinc₁ hinc₂ k le_rfl).support =
      (bipartiteChain hk v e hinc₁ hinc₂ k le_rfl).support.dropLast ++
        [Sum.inl (v ⟨0, by omega⟩)] := by
    have hend : (bipartiteChain hk v e hinc₁ hinc₂ k le_rfl).support.getLast
        (Walk.support_ne_nil _) = Sum.inl (v ⟨0, by omega⟩) := by
      rw [Walk.getLast_support]; simp
    simpa [hend] using
      (List.dropLast_concat_getLast (Walk.support_ne_nil
        (bipartiteChain hk v e hinc₁ hinc₂ k le_rfl))).symm
  rw [hlast, hdrop]

lemma bipartiteCycle_edges {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1) :
    (bipartiteCycle hk v e hinc₁ hinc₂).edges =
      (List.finRange k).flatMap fun j ↦
        [s(Sum.inl (v j), Sum.inr (e j)),
         s(Sum.inr (e j), Sum.inl (v ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))] := by
  have hcopy : (bipartiteCycle hk v e hinc₁ hinc₂).edges =
      (bipartiteChain hk v e hinc₁ hinc₂ k le_rfl).edges := by
    unfold bipartiteCycle; exact Walk.edges_copy _ rfl _
  rw [hcopy, bipartiteChain_edges]

lemma mem_bipartiteCycle_support_inl_iff {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (x : H.verts) :
    Sum.inl x ∈ (bipartiteCycle hk v e hinc₁ hinc₂).support ↔ ∃ i : Fin k, v i = x := by
  rw [bipartiteCycle_support]
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_cons,
    List.not_mem_nil, or_false, true_and, Sum.inl.injEq, reduceCtorEq]
  constructor
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨i, hi.symm⟩
    · exact ⟨⟨0, by omega⟩, hi.symm⟩
  · rintro ⟨i, hi⟩
    exact Or.inl ⟨i, hi.symm⟩

lemma mem_bipartiteCycle_support_inr_iff {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (f : H.edges) :
    Sum.inr f ∈ (bipartiteCycle hk v e hinc₁ hinc₂).support ↔ ∃ i : Fin k, e i = f := by
  rw [bipartiteCycle_support]
  simp [eq_comm]

lemma mem_bipartiteCycle_edges_iff {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (p : Sym2 (H.verts ⊕ H.edges)) :
    p ∈ (bipartiteCycle hk v e hinc₁ hinc₂).edges ↔
      ∃ i : Fin k, p = s(Sum.inl (v i), Sum.inr (e i)) ∨
        p = s(Sum.inr (e i), Sum.inl (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) := by
  rw [bipartiteCycle_edges]
  simp

/-- When `v` and `e` are injective (`2 ≤ k`), `bipartiteCycle` is a simple-graph cycle in
`H.leviGraph`. -/
theorem bipartiteCycle_isCycle {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hv : Function.Injective v) (he : Function.Injective e)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1) :
    (bipartiteCycle hk v e hinc₁ hinc₂).IsCycle := by
  let c := bipartiteCycle hk v e hinc₁ hinc₂
  have hsupp_tail : c.support.tail.Nodup := by
    have hdrop : c.support.dropLast.Nodup := by
      have hc_eq : c.support.dropLast =
          (List.finRange k).flatMap fun j ↦ [Sum.inl (v j), Sum.inr (e j)] := by
        rw [bipartiteCycle_support, List.dropLast_concat]
      rw [hc_eq]
      refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
      · simp
      · exact (List.nodup_finRange k).imp fun {i j} hij ↦ by
          intro x hxi hxj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
          rcases hxi with rfl | rfl <;> rcases hxj with h | h
          · exact hij (hv (Sum.inl.inj h))
          · cases h
          · cases h
          · exact hij (he (Sum.inr.inj h))
    have hrot : List.Perm c.support.tail c.support.dropLast := by
      rw [bipartiteCycle_support, List.dropLast_concat]
      have hfr_ne : List.finRange k ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      obtain ⟨i₀, rest, hfr⟩ := List.exists_cons_of_ne_nil hfr_ne
      have hi₀ : i₀ = ⟨0, by omega⟩ := by
        have h0 : (List.finRange k)[0]'(by simp; omega) = i₀ := by simp [hfr]
        exact Fin.ext (by rw [← h0]; simp)
      rw [hfr, hi₀]
      simp only [List.flatMap_cons, List.cons_append, List.tail_cons, List.nil_append]
      rw [← List.cons_append]
      exact (List.perm_append_comm (l₁ := [Sum.inl (v ⟨0, by omega⟩)])).symm
    exact hrot.nodup_iff.mpr hdrop
  have hedges_nodup : c.edges.Nodup := by
    rw [bipartiteCycle_edges]
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · have hi_eq : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
          hv (Sum.inl.inj h1.symm)
        have hval := congrArg Fin.val hi_eq
        dsimp only at hval
        rcases Nat.lt_trichotomy (i.1 + 1) k with hlt | heq | hgt
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [heq, Nat.mod_self] at hval; omega
        · omega
    · exact (List.nodup_finRange k).imp fun {i j} hij ↦ by
        intro x hxi hxj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        rcases hxi with rfl | rfl <;> rcases hxj with h | h <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hij (he (Sum.inr.inj h2))
        · cases h1
        · cases h1
        · exact hij (he (Sum.inr.inj h2))
        · cases h1
        · exact hij (he (Sum.inr.inj h1))
        · exact hij (he (Sum.inr.inj h1))
        · cases h1
  have hne : c ≠ .nil := by
    intro h0
    have hlen := congrArg Walk.length h0
    rw [bipartiteCycle_length] at hlen
    simp at hlen
    omega
  exact ⟨⟨⟨hedges_nodup⟩, hne⟩, hsupp_tail⟩

/-- `bipartiteCycle` is `G'`-interchanging iff at every step `i`, `e i` is adjacent in `G'` to
exactly one of `v i` and `v (i + 1)`. -/
theorem isInterchangingCycle_bipartiteCycle_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hv : Function.Injective v) (he : Function.Injective e)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1) :
    IsInterchangingCycle H G' (bipartiteCycle hk v e hinc₁ hinc₂) ↔
      ∀ i : Fin k, Xor (G'.Adj (Sum.inl (v i)) (Sum.inr (e i)))
        (G'.Adj (Sum.inl (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) (Sum.inr (e i))) := by
  let c := bipartiteCycle hk v e hinc₁ hinc₂
  rw [isInterchangingCycle_iff]
  constructor
  · intro ⟨_, hint⟩ i
    have hi_supp : Sum.inr (e i) ∈ c.support :=
      (mem_bipartiteCycle_support_inr_iff hk v e hinc₁ hinc₂ (e i)).mpr ⟨i, rfl⟩
    have hcard := hint (e i) hi_supp
    let u₁ := v i
    let u₂ := v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hu12 : u₁ ≠ u₂ := by
      intro hEq
      have hidx := hv hEq
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      rcases Nat.lt_trichotomy (i.1 + 1) k with hlt | heq | hgt
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [heq, Nat.mod_self] at hval; omega
      · omega
    have hsub : (G' ⊓ walkGraph c).neighborSet (Sum.inr (e i)) ⊆
        ({Sum.inl u₁, Sum.inl u₂} : Set (H.verts ⊕ H.edges)) := by
      intro x hx
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj,
        SimpleGraph.Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hx
      obtain ⟨_, j, hj | hj⟩ := hx
      · rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        · have hij : j = i := he (Sum.inr.inj h1.symm)
          subst hij; rw [h2]; exact Set.mem_insert _ _
      · rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hij : j = i := he (Sum.inr.inj h1.symm)
          subst hij; rw [h2]; exact Set.mem_insert_of_mem _ rfl
        · cases h1
    by_cases h1 : G'.Adj (Sum.inl u₁) (Sum.inr (e i)) <;>
      by_cases h2 : G'.Adj (Sum.inl u₂) (Sum.inr (e i))
    · exfalso
      have heq : (G' ⊓ walkGraph c).neighborSet (Sum.inr (e i)) = {Sum.inl u₁, Sum.inl u₂} := by
        apply Set.Subset.antisymm hsub
        rintro x (rfl | rfl)
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj,
            SimpleGraph.Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
          exact ⟨h1.symm, i, Or.inl (Sym2.eq_swap)⟩
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj,
            SimpleGraph.Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
          exact ⟨h2.symm, i, Or.inr rfl⟩
      rw [heq, Set.ncard_pair (fun h ↦ hu12 (Sum.inl.inj h))] at hcard
      omega
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exfalso
      have hemp : (G' ⊓ walkGraph c).neighborSet (Sum.inr (e i)) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        rcases hsub hx with rfl | rfl
        · exact h1 hx.1.symm
        · exact h2 hx.1.symm
      rw [hemp, Set.ncard_empty] at hcard
      omega
  · intro hxor
    refine ⟨bipartiteCycle_isCycle hk v e hv he hinc₁ hinc₂, fun f hf ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (mem_bipartiteCycle_support_inr_iff hk v e hinc₁ hinc₂ f).mp hf
    have he₁ : s(Sum.inr (e i), Sum.inl (v i)) ∈ c.edges := by
      rw [mem_bipartiteCycle_edges_iff]; exact ⟨i, Or.inl Sym2.eq_swap⟩
    have he₂ : s(Sum.inr (e i),
        Sum.inl (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∈ c.edges := by
      rw [mem_bipartiteCycle_edges_iff]; exact ⟨i, Or.inr rfl⟩
    have hsub : (G' ⊓ walkGraph c).neighborSet (Sum.inr (e i)) ⊆
        ({Sum.inl (v i),
          Sum.inl (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)} : Set (H.verts ⊕ H.edges)) := by
      intro x hx
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj,
        SimpleGraph.Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hx
      obtain ⟨_, j, hj | hj⟩ := hx
      · rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        · have hij : j = i := he (Sum.inr.inj h1.symm)
          subst hij; rw [h2]; exact Set.mem_insert _ _
      · rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hij : j = i := he (Sum.inr.inj h1.symm)
          subst hij; rw [h2]; exact Set.mem_insert_of_mem _ rfl
        · cases h1
    rcases hxor i with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have heq : (G' ⊓ walkGraph c).neighborSet (Sum.inr (e i)) = {Sum.inl (v i)} := by
        apply Set.Subset.antisymm
        · intro x hx
          rcases hsub hx with rfl | rfl
          · rfl
          · exact False.elim (h2 hx.1.symm)
        · rintro x rfl
          rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj,
            SimpleGraph.Walk.mem_edgeSet]
          exact ⟨h1.symm, he₁⟩
      rw [heq, Set.ncard_singleton]
    · have heq : (G' ⊓ walkGraph c).neighborSet (Sum.inr (e i)) =
          {Sum.inl (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)} := by
        apply Set.Subset.antisymm
        · intro x hx
          rcases hsub hx with rfl | rfl
          · exact False.elim (h1 hx.1.symm)
          · rfl
        · rintro x rfl
          rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj,
            SimpleGraph.Walk.mem_edgeSet]
          exact ⟨h2.symm, he₂⟩
      rw [heq, Set.ncard_singleton]

end CycleConstructors

section DegreeDropAndExtremal

variable {V E : Type*}

private lemma mem_support_of_isPath_eq {W : Type*} {G : SimpleGraph W} {a x : W}
    {p : G.Walk a a} (hp : p.IsPath) (hx : x ∈ p.support) : x = a := by
  cases p with
  | nil => simpa using hx
  | @cons _ y _ hadj q =>
    exact False.elim (((Walk.cons_isPath_iff hadj q).mp hp).2 q.end_mem_support)

private lemma countP_edges_isPath {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {a b : W} (p : G.Walk a b) (hp : p.IsPath) (x : W) :
    p.edges.countP (fun e ↦ decide (x ∈ e)) =
      if x ∉ p.support then 0 else if a = b then 0 else if x = a ∨ x = b then 1 else 2 := by
  induction p with
  | nil => simp
  | @cons a' y' b' hadj q ih =>
    have ha_not : a' ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
    have hab : a' ≠ b' := fun hEq ↦ ha_not (hEq ▸ q.end_mem_support)
    have hcons : (Walk.cons hadj q).edges.countP (fun e ↦ decide (x ∈ e)) =
        (if x ∈ s(a', y') then 1 else 0) + q.edges.countP (fun e ↦ decide (x ∈ e)) := by
      rw [Walk.edges_cons, List.countP_cons]
      by_cases hx : x ∈ s(a', y') <;> simp [hx, Nat.add_comm]
    rw [hcons, ih hp.of_cons]
    simp only [Walk.support_cons, List.mem_cons, Sym2.mem_iff, hab, ite_false]
    by_cases hxa : x = a'
    · subst hxa; simp [ha_not]
    · by_cases hxy : x = y'
      · subst hxy
        by_cases hxb : x = b' <;> simp [hxa, hxb, q.start_mem_support]
      · by_cases hxq : x ∈ q.support
        · have hyb : y' ≠ b' := fun h ↦ by
            subst h; exact hxy (mem_support_of_isPath_eq hp.of_cons hxq)
          by_cases hxb : x = b'
          · subst hxb; simp [hxa, hxy, hyb, hxq]
          · simp [hxa, hxy, hyb, hxq, hxb]
        · simp [hxa, hxy, hxq]

private lemma ncard_neighborSet_walkGraph_aux {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {u : W} (c : G.Walk u u) (hc : c.IsCycle) (x : W) :
    ((walkGraph c).neighborSet x).ncard = if x ∈ c.support then 2 else 0 := by
  have hedge : (walkGraph c).edgeSet = c.edgeSet := edgeSet_walkGraph c
  have hinc : (walkGraph c).incidenceSet x =
      ((c.edges.filter (fun e ↦ decide (x ∈ e))).toFinset : Set (Sym2 W)) := by
    ext e
    change (e ∈ (walkGraph c).edgeSet ∧ x ∈ e) ↔ _
    rw [hedge]
    simp [Walk.mem_edgeSet, and_comm]
  have hnodup : (c.edges.filter (fun e ↦ decide (x ∈ e))).Nodup :=
    hc.isCircuit.isTrail.edges_nodup.filter _
  rw [Set.ncard_congr' ((walkGraph c).incidenceSetEquivNeighborSet x).symm, hinc,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, ← List.countP_eq_length_filter]
  cases c with
  | nil => exact False.elim (hc.not_nil Walk.nil_nil)
  | @cons _ v' _ hadj p =>
    obtain ⟨hp_path, _⟩ := (Walk.cons_isCycle_iff p hadj).mp hc
    have hvu : v' ≠ u := hadj.ne.symm
    rw [Walk.edges_cons, List.countP_cons, countP_edges_isPath p hp_path x]
    simp only [Sym2.mem_iff, hvu, ite_false]
    by_cases hxu : x = u
    · subst hxu
      simp [p.end_mem_support]
    · by_cases hxv : x = v'
      · subst hxv
        simp [hxu, p.start_mem_support]
      · by_cases hxp : x ∈ p.support
        · simp [hxu, hxv, hxp]
        · simp [hxu, hxv, hxp]

/-- Every vertex on a simple-graph cycle `c` has degree `2` in `walkGraph c`. -/
lemma ncard_neighborSet_walkGraph_eq_two_of_mem {W : Type*} {G : SimpleGraph W} {u : W}
    (c : G.Walk u u) (hc : c.IsCycle) {x : W} (hx : x ∈ c.support) :
    ((walkGraph c).neighborSet x).ncard = 2 := by
  classical
  simpa only [hx, ite_true] using ncard_neighborSet_walkGraph_aux c hc x

/-- Every vertex off a simple-graph cycle `c` has degree `0` in `walkGraph c`. -/
lemma ncard_neighborSet_walkGraph_eq_zero_of_notMem {W : Type*} {G : SimpleGraph W} {u : W}
    (c : G.Walk u u) (hc : c.IsCycle) {x : W} (hx : x ∉ c.support) :
    ((walkGraph c).neighborSet x).ncard = 0 := by
  classical
  simpa only [hx, ite_false] using ncard_neighborSet_walkGraph_aux c hc x

/-- Neighbor set of `graphSymmDiff G₁ G₂` is the symmetric difference of neighbor sets. -/
lemma neighborSet_graphSymmDiff {W : Type*} (G₁ G₂ : SimpleGraph W) (x : W) :
    (graphSymmDiff G₁ G₂).neighborSet x = G₁.neighborSet x ∆ G₂.neighborSet x := by
  ext y; simp only [SimpleGraph.mem_neighborSet, graphSymmDiff_adj, Set.mem_symmDiff]; rfl

private lemma ncard_symmDiff_add_two_mul_inter {α : Type*} {A B : Set α}
    (hA : A.Finite) (hB : B.Finite) :
    (A ∆ B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (s := A) (t := B)) hA
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (s := B) (t := A)) hB
  have hs1 : A \ (A ∩ B) = A \ B := by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hs2 : B \ (B ∩ A) = B \ A := by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [hs1] at h1
  rw [hs2, Set.inter_comm B A] at h2
  rw [Set.symmDiff_def, Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff]
  omega

/-- If `x` does not lie in the support of a cycle `c`, its neighbor count in
`graphSymmDiff G' (walkGraph c)` equals its neighbor count in `G'`. -/
lemma ncard_neighborSet_graphSymmDiff_eq_of_notMem {W : Type*} [Finite W]
    {G G' : SimpleGraph W} {u : W} (c : G.Walk u u) (hc : c.IsCycle) {x : W}
    (hx : x ∉ c.support) :
    ((graphSymmDiff G' (walkGraph c)).neighborSet x).ncard = (G'.neighborSet x).ncard := by
  have hB : ((walkGraph c).neighborSet x).ncard = 0 :=
    ncard_neighborSet_walkGraph_eq_zero_of_notMem c hc hx
  have hB_emp : (walkGraph c).neighborSet x = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp hB
  rw [neighborSet_graphSymmDiff, hB_emp, Set.symmDiff_def, Set.sdiff_empty, Set.empty_sdiff,
    Set.union_empty]

/-- If a vertex `x` has `2` distinct neighbors `y ≠ z` in `walkGraph c` and both are also
neighbors of `x` in `G'`, then `((graphSymmDiff G' (walkGraph c)).neighborSet x).ncard` is
strictly smaller than `(G'.neighborSet x).ncard`. -/
theorem ncard_neighborSet_graphSymmDiff_lt_of_two_adj {W : Type*} [Finite W]
    {G G' : SimpleGraph W} {u : W} (c : G.Walk u u) (hc : c.IsCycle) {x y z : W}
    (hyz : y ≠ z) (hyG' : G'.Adj x y) (hzG' : G'.Adj x z)
    (hyc : (walkGraph c).Adj x y) (hzc : (walkGraph c).Adj x z) :
    ((graphSymmDiff G' (walkGraph c)).neighborSet x).ncard < (G'.neighborSet x).ncard := by
  have hx_supp : x ∈ c.support :=
    Walk.fst_mem_support_of_mem_edges c ((walkGraph_adj c).mp hyc)
  have hB : ((walkGraph c).neighborSet x).ncard = 2 :=
    ncard_neighborSet_walkGraph_eq_two_of_mem c hc hx_supp
  have hsub : ({y, z} : Set W) ⊆ G'.neighborSet x ∩ (walkGraph c).neighborSet x := by
    rintro w (rfl | rfl)
    · exact ⟨hyG', hyc⟩
    · exact ⟨hzG', hzc⟩
  have hinter : 2 ≤ (G'.neighborSet x ∩ (walkGraph c).neighborSet x).ncard := by
    rw [← Set.ncard_pair hyz]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have heq := ncard_symmDiff_add_two_mul_inter (Set.toFinite (G'.neighborSet x))
    (Set.toFinite ((walkGraph c).neighborSet x))
  rw [neighborSet_graphSymmDiff]
  omega

/-- Specialization of `ncard_neighborSet_graphSymmDiff_lt_of_two_adj` to the starting vertex
`Sum.inl (v 0)` of a `bipartiteCycle`: if both incident cycle edges lie in `G'`, the neighbor
count of `Sum.inl (v 0)` strictly decreases in `graphSymmDiff G' (walkGraph c)`. -/
theorem ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hv : Function.Injective v) (he : Function.Injective e)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (h0 : G'.Adj (Sum.inl (v ⟨0, by omega⟩)) (Sum.inr (e ⟨0, by omega⟩)))
    (hlast : G'.Adj (Sum.inl (v ⟨0, by omega⟩)) (Sum.inr (e ⟨k - 1, by omega⟩))) :
    ((graphSymmDiff G' (walkGraph (bipartiteCycle hk v e hinc₁ hinc₂))).neighborSet
        (Sum.inl (v ⟨0, by omega⟩))).ncard <
      (G'.neighborSet (Sum.inl (v ⟨0, by omega⟩))).ncard := by
  let c := bipartiteCycle hk v e hinc₁ hinc₂
  have hc := bipartiteCycle_isCycle hk v e hv he hinc₁ hinc₂
  have hne_e : (Sum.inr (e ⟨0, by omega⟩) : H.verts ⊕ H.edges) ≠
      Sum.inr (e ⟨k - 1, by omega⟩) := by
    intro hEq
    have hidx := congrArg Fin.val (he (Sum.inr.inj hEq))
    dsimp only at hidx
    omega
  have hc0 : (walkGraph c).Adj (Sum.inl (v ⟨0, by omega⟩)) (Sum.inr (e ⟨0, by omega⟩)) := by
    rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
    exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
  have hclast : (walkGraph c).Adj (Sum.inl (v ⟨0, by omega⟩))
      (Sum.inr (e ⟨k - 1, by omega⟩)) := by
    rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
    refine ⟨⟨k - 1, by omega⟩, Or.inr ?_⟩
    have hmod : ((k - 1) + 1) % k = 0 := by
      have : (k - 1) + 1 = k := by omega
      rw [this, Nat.mod_self]
    have hfin : (⟨((k - 1) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
      Fin.ext hmod
    rw [hfin, Sym2.eq_swap]
  exact ncard_neighborSet_graphSymmDiff_lt_of_two_adj c hc hne_e h0 hlast hc0 hclast

/-- Whenever `H` is quasi-eulerian and nonempty-edged, and `v₀ ∈ H.verts`, there exists a minimum
Euler family `F` minimizing `((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard` among
all minimum Euler families of `H`. -/
theorem exists_min_degree_minimumEulerFamily {H : MultiHypergraph V E}
    (hq : IsQuasiEulerian H) (hne : H.edges.Nonempty) (v₀ : H.verts) :
    ∃ F : EulerFamily H, IsMinimumEulerFamily H F ∧
      ∀ F' : EulerFamily H, IsMinimumEulerFamily H F' →
        ((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard ≤
          ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard := by
  have hFne : Nonempty (EulerFamily H) := by
    rcases (isQuasiEulerian_iff.mp hq) with hemp | hnon
    · exact False.elim (hne.ne_empty hemp)
    · exact hnon
  obtain ⟨F₀⟩ := hFne
  let S : Set ℕ := {n : ℕ | ∃ F' : EulerFamily H, F'.size = n}
  have hS_ne : S.Nonempty := ⟨F₀.size, F₀, rfl⟩
  obtain ⟨F₁, hF₁⟩ := Nat.sInf_mem hS_ne
  have hF₁_min : IsMinimumEulerFamily H F₁ := by
    rw [isMinimumEulerFamily_iff]
    intro F'
    rw [hF₁]
    exact Nat.sInf_le ⟨F', rfl⟩
  let T : Set ℕ := {d : ℕ | ∃ F' : EulerFamily H, IsMinimumEulerFamily H F' ∧
    ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard = d}
  have hT_ne : T.Nonempty := ⟨_, F₁, hF₁_min, rfl⟩
  obtain ⟨F, hF_min, hF_deg⟩ := Nat.sInf_mem hT_ne
  refine ⟨F, hF_min, fun F' hF' ↦ ?_⟩
  rw [hF_deg]
  exact Nat.sInf_le ⟨F', hF', rfl⟩

end DegreeDropAndExtremal

end Papers.arxiv_2101_04561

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
public import Papers.arxiv_2101_04561.BlockCutLemmas
public import Papers.arxiv_2101_04561.CycleHelpers

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Diminishing Cycles and Component Bounds for Euler Families

This module formalizes Lemma `lem:dimcycle` and Corollaries `cor:simpledimcycle`, `cor:dimcycle`,
`cor:3comps`, and `lem:isolated` from Section 4.2 (``) of Mateja Šajna
and Andrew Wagner, "Covering hypergraphs are eulerian" (`arXiv:2101.04561v1`), using only standard
Lean axioms.

## Main declarations

- `nonTrivialCompCount_induce_graphSymmDiff_le_one`,
  `nonTrivialCompCount_graphSymmDiff_lt_of_deleteEdges`,
  `nonTrivialCompCount_graphSymmDiff_le_one_of_forall_nontrivial`: Lemma `lem:dimcycle`, showing
  that flipping an interchanging cycle merges all incident components whose edge deletions remain
  unfragmented.
- `isDiminishingCycle_of_distinct_components`: Corollary `cor:simpledimcycle`.
- `isDiminishingCycle_of_noncut_inl`, `isEulerian_of_noncut_inl_covers`: Corollary `cor:dimcycle`.
- `isEulerian_of_three_le_ncard_connectedComponent_subgraph`,
  `isEulerian_of_three_le_ncard_connectedComponent`: Corollary `cor:3comps`.
- `eulerFamily_size_eq_two`, `eulerFamily_ncard_connectedComponent_eq_two`,
  `eulerFamily_comp_nontrivial`, `eulerFamily_not_isolated`,
  `eulerFamily_two_le_ncard_neighborSet_inl`, `exists_minimumEulerFamily_graphSymmDiff`,
  `not_isDiminishingCycle_of_isMinimumEulerFamily`, `not_isInterchangingCycle_ncard_lt`:
  Corollary `lem:isolated`.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.2 (``, L197–268): `lem:dimcycle`, `cor:simpledimcycle`,
    `cor:dimcycle`, `cor:3comps`, `lem:isolated`.
-/

public section

namespace Papers.arxiv_2101_04561

open SimpleGraph
open scoped Finset Sym2 symmDiff

section DimCycleLemma

variable {V E : Type*}

private lemma exists_adj_of_reachable_ne {W : Type*} {G : SimpleGraph W} {a b : W}
    (hr : G.Reachable a b) (hab : a ≠ b) : ∃ z : W, G.Adj a z := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => exact False.elim (hab rfl)
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma nonTrivialCompCount_le_one_of_forall_adj_reachable {W : Type*} [Finite W]
    {G : SimpleGraph W}
    (hreach : ∀ x₁ y₁ x₂ y₂ : W, G.Adj x₁ y₁ → G.Adj x₂ y₂ → G.Reachable x₁ x₂) :
    nonTrivialCompCount G ≤ 1 := by
  rw [nonTrivialCompCount_def, Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨x₁, hx₁⟩ := hC₁.nonempty
  obtain ⟨y₁, hy₁, hxy₁⟩ := hC₁.exists_ne x₁
  obtain ⟨z₁, hz₁⟩ := exists_adj_of_reachable_ne (C₁.reachable_of_mem_supp hx₁ hy₁) hxy₁.symm
  obtain ⟨x₂, hx₂⟩ := hC₂.nonempty
  obtain ⟨y₂, hy₂, hxy₂⟩ := hC₂.exists_ne x₂
  obtain ⟨z₂, hz₂⟩ := exists_adj_of_reachable_ne (C₂.reachable_of_mem_supp hx₂ hy₂) hxy₂.symm
  have h12 : G.Reachable x₁ x₂ := hreach x₁ z₁ x₂ z₂ hz₁ hz₂
  rw [ConnectedComponent.mem_supp_iff] at hx₁ hx₂
  exact hx₁.symm.trans ((ConnectedComponent.eq.mpr h12).trans hx₂)

private lemma exists_inr_mem_support {H : MultiHypergraph V E}
    {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u) (hc : c.IsCycle) :
    ∃ e : H.edges, Sum.inr e ∈ c.support := by
  cases c with
  | nil => exact False.elim (hc.not_nil .nil)
  | @cons _ w _ hadj _ =>
    rcases u with v | e
    · rcases w with v' | e'
      · exact False.elim (H.not_leviGraph_adj_inl_inl v v' hadj)
      · exact ⟨e', List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩
    · exact ⟨e, Walk.start_mem_support _⟩

private lemma exists_two_walkGraph_adj_of_mem_support {W : Type*} {G : SimpleGraph W}
    {u : W} (c : G.Walk u u) (hc : c.IsCycle) {x : W} (hx : x ∈ c.support) :
    ∃ y z : W, y ≠ z ∧ y ∈ c.support ∧ z ∈ c.support ∧
      (walkGraph c).Adj x y ∧ (walkGraph c).Adj x z := by
  have h2 : ((walkGraph c).neighborSet x).ncard = 2 :=
    ncard_neighborSet_walkGraph_eq_two_of_mem c hc hx
  obtain ⟨y, z, hyz, hset⟩ := Set.ncard_eq_two.mp h2
  have hy : (walkGraph c).Adj x y := by
    rw [← SimpleGraph.mem_neighborSet, hset]; exact Set.mem_insert y {z}
  have hz : (walkGraph c).Adj x z := by
    rw [← SimpleGraph.mem_neighborSet, hset]; exact Set.mem_insert_of_mem y rfl
  exact ⟨y, z, hyz, Walk.snd_mem_support_of_mem_edges c ((walkGraph_adj c).mp hy),
    Walk.snd_mem_support_of_mem_edges c ((walkGraph_adj c).mp hz), hy, hz⟩

private lemma not_isolated_deleteEdges_of_inr_mem {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    {e : H.edges} (he : Sum.inr e ∈ c.support) :
    ∃ w : H.verts ⊕ H.edges, (G'.deleteEdges c.edgeSet).Adj (Sum.inr e) w := by
  classical
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  have hc' := isInterchangingCycle_iff.mp hc
  have h2 : (G'.neighborSet (Sum.inr e)).ncard = 2 := hG''.2.1 e
  have h1 : ((G' ⊓ walkGraph c).neighborSet (Sum.inr e)).ncard = 1 := hc'.2 e he
  have hne :
      (G'.neighborSet (Sum.inr e) \ (G' ⊓ walkGraph c).neighborSet (Sum.inr e)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : G'.neighborSet (Sum.inr e) ⊆ (G' ⊓ walkGraph c).neighborSet (Sum.inr e) :=
      fun w hw ↦ by_contra fun hn ↦ by
        have : w ∈ G'.neighborSet (Sum.inr e) \ (G' ⊓ walkGraph c).neighborSet (Sum.inr e) :=
          ⟨hw, hn⟩
        rw [hemp] at this; exact this
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨w, hw_in, hw_not⟩ := hne
  refine ⟨w, SimpleGraph.deleteEdges_adj.mpr ⟨hw_in, fun hmem ↦ hw_not ?_⟩⟩
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj, Walk.mem_edgeSet]
  exact ⟨hw_in, hmem⟩

private lemma two_le_ncard_neighborSet_of_adj {W : Type*} [Finite W] {G : SimpleGraph W}
    (heven : ∀ x : W, Even (G.neighborSet x).ncard) {x y : W} (hxy : G.Adj x y) :
    2 ≤ (G.neighborSet x).ncard := by
  have hpos : 0 < (G.neighborSet x).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy⟩
  obtain ⟨k, hk⟩ := heven x
  omega

private lemma inter_walkGraph_ncard_eq_one {W : Type*} [Finite W] {G : SimpleGraph W}
    {u : W} (c : G.Walk u u) (hc : c.IsCycle) (G' : SimpleGraph W) (x : W)
    {y : W} (hyG' : G'.Adj x y) (hyc : (walkGraph c).Adj x y)
    {z : W} (hzG' : ¬G'.Adj x z) (hzc : (walkGraph c).Adj x z) :
    ((G' ⊓ walkGraph c).neighborSet x).ncard = 1 := by
  have hx_supp : x ∈ c.support :=
    Walk.fst_mem_support_of_mem_edges c ((walkGraph_adj c).mp hyc)
  have h2 : ((walkGraph c).neighborSet x).ncard = 2 :=
    ncard_neighborSet_walkGraph_eq_two_of_mem c hc hx_supp
  have hyz : y ≠ z := fun h ↦ hzG' (h ▸ hyG')
  have hsub : (G' ⊓ walkGraph c).neighborSet x ⊆ {y} := by
    intro w hw
    have hw_c : w ∈ (walkGraph c).neighborSet x := hw.2
    have hpair : (walkGraph c).neighborSet x = {y, z} := by
      have hsub2 : ({y, z} : Set W) ⊆ (walkGraph c).neighborSet x := by
        rintro a (rfl | rfl) <;> assumption
      exact (Set.eq_of_subset_of_ncard_le hsub2 (by rw [h2, Set.ncard_pair hyz])
        (Set.toFinite _)).symm
    rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hw_c
    rcases hw_c with rfl | rfl
    · rfl
    · exact False.elim (hzG' hw.1)
  have heq : (G' ⊓ walkGraph c).neighborSet x = {y} :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨hyG', hyc⟩)
  rw [heq, Set.ncard_singleton]

private lemma reachable_induce_of_deleteEdges_comp {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u)
    (S : Set (H.verts ⊕ H.edges)) (hS_comp : ∀ C : G'.ConnectedComponent,
      (∃ y ∈ c.support, y ∈ C.supp) → C.supp ⊆ S)
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1)
    {C : G'.ConnectedComponent} (hC_meet : ∃ y ∈ c.support, y ∈ C.supp)
    {x₁ y₁ x₂ y₂ : H.verts ⊕ H.edges}
    (hx₁ : x₁ ∈ C.supp) (hx₂ : x₂ ∈ C.supp)
    (h₁ : (G'.deleteEdges c.edgeSet).Adj x₁ y₁)
    (h₂ : (G'.deleteEdges c.edgeSet).Adj x₂ y₂) :
    ((graphSymmDiff G' (walkGraph c)).induce S).Reachable
      ⟨x₁, hS_comp C hC_meet hx₁⟩ ⟨x₂, hS_comp C hC_meet hx₂⟩ := by
  have hy₁ : y₁ ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hx₁ ⊢
    exact (ConnectedComponent.eq.mpr (G'.deleteEdges_le _ h₁).reachable).symm.trans hx₁
  have hy₂ : y₂ ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hx₂ ⊢
    exact (ConnectedComponent.eq.mpr (G'.deleteEdges_le _ h₂).reachable).symm.trans hx₂
  have hne1 : x₁ ≠ y₁ := G'.ne_of_adj (G'.deleteEdges_le _ h₁)
  have hne2 : x₂ ≠ y₂ := G'.ne_of_adj (G'.deleteEdges_le _ h₂)
  let G_C := (G'.deleteEdges c.edgeSet).induce C.supp
  let D₁ := G_C.connectedComponentMk ⟨x₁, hx₁⟩
  let D₂ := G_C.connectedComponentMk ⟨x₂, hx₂⟩
  have h₁_ind : G_C.Adj ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ := h₁
  have h₂_ind : G_C.Adj ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩ := h₂
  have hD₁_nt : D₁.supp.Nontrivial := ⟨⟨x₁, hx₁⟩, rfl, ⟨y₁, hy₁⟩, by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr h₁_ind.reachable).symm,
    fun h ↦ hne1 (congrArg Subtype.val h)⟩
  have hD₂_nt : D₂.supp.Nontrivial := ⟨⟨x₂, hx₂⟩, rfl, ⟨y₂, hy₂⟩, by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr h₂_ind.reachable).symm,
    fun h ↦ hne2 (congrArg Subtype.val h)⟩
  have hsub : Subsingleton { D : G_C.ConnectedComponent // D.supp.Nontrivial } := by
    rw [← Finite.card_le_one_iff_subsingleton]
    have hd := hdel C hC_meet
    rw [nonTrivialCompCount_def] at hd
    exact hd
  have hDeq : D₁ = D₂ := congrArg Subtype.val (hsub.elim ⟨D₁, hD₁_nt⟩ ⟨D₂, hD₂_nt⟩)
  obtain ⟨w⟩ := ConnectedComponent.exact hDeq
  let f : G_C →g ((graphSymmDiff G' (walkGraph c)).induce S) :=
    { toFun := fun z ↦ ⟨z.1, hS_comp C hC_meet z.2⟩
      map_rel' := fun h ↦ deleteEdges_le_graphSymmDiff_walkGraph c Set.inter_subset_left h }
  exact ⟨w.map f⟩

private lemma reachable_two_step_inr_mixed {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (S : Set (H.verts ⊕ H.edges))
    (hS_sub : ∀ y ∈ c.support, y ∈ S)
    (hS_comp : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) → C.supp ⊆ S)
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1)
    {e₁ e₂ : H.edges} {v : H.verts}
    (he₁ : Sum.inr e₁ ∈ c.support) (hv : Sum.inl v ∈ c.support) (he₂ : Sum.inr e₂ ∈ c.support)
    (hadj₁ : (walkGraph c).Adj (Sum.inr e₁) (Sum.inl v))
    (hadj₂ : (walkGraph c).Adj (Sum.inl v) (Sum.inr e₂))
    (h1 : G'.Adj (Sum.inr e₁) (Sum.inl v)) (h2 : ¬G'.Adj (Sum.inl v) (Sum.inr e₂)) :
    ((graphSymmDiff G' (walkGraph c)).induce S).Reachable
      ⟨Sum.inr e₁, hS_sub _ he₁⟩ ⟨Sum.inr e₂, hS_sub _ he₂⟩ := by
  let Gstar := graphSymmDiff G' (walkGraph c)
  let C := G'.connectedComponentMk (Sum.inl v)
  have he₁C : Sum.inr e₁ ∈ C.supp := ConnectedComponent.eq.mpr h1.reachable
  have hC_meet : ∃ y ∈ c.support, y ∈ C.supp := ⟨Sum.inl v, hv, rfl⟩
  have hcard1 : ((G' ⊓ walkGraph c).neighborSet (Sum.inl v)).ncard = 1 :=
    inter_walkGraph_ncard_eq_one c (isInterchangingCycle_iff.mp hc).1 G' (Sum.inl v)
      h1.symm hadj₁.symm h2 hadj₂
  have h2le : 2 ≤ (G'.neighborSet (Sum.inl v)).ncard :=
    two_le_ncard_neighborSet_of_adj hG'.even_ncard_neighborSet h1.symm
  have hne_del :
      (G'.neighborSet (Sum.inl v) \ (G' ⊓ walkGraph c).neighborSet (Sum.inl v)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : G'.neighborSet (Sum.inl v) ⊆ (G' ⊓ walkGraph c).neighborSet (Sum.inl v) :=
      fun w hw ↦ by_contra fun hn ↦ by
        have : w ∈ G'.neighborSet (Sum.inl v) \ (G' ⊓ walkGraph c).neighborSet (Sum.inl v) :=
          ⟨hw, hn⟩
        rw [hemp] at this; exact this
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨w_v, hwv_in, hwv_not⟩ := hne_del
  have hwv_del : (G'.deleteEdges c.edgeSet).Adj (Sum.inl v) w_v := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hwv_in, fun hmem ↦ hwv_not ?_⟩
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, walkGraph_adj, Walk.mem_edgeSet]
    exact ⟨hwv_in, hmem⟩
  obtain ⟨w₁, hw₁⟩ := not_isolated_deleteEdges_of_inr_mem hG' hc he₁
  have hr1 := reachable_induce_of_deleteEdges_comp c S hS_comp hdel hC_meet he₁C rfl hw₁ hwv_del
  have hadj_star : (Gstar.induce S).Adj ⟨Sum.inl v, hS_sub _ hv⟩
      ⟨Sum.inr e₂, hS_sub _ he₂⟩ := by
    rw [SimpleGraph.induce_adj, graphSymmDiff_adj]
    exact Or.inr ⟨hadj₂, h2⟩
  exact hr1.trans hadj_star.reachable

private lemma reachable_two_step_inr {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (S : Set (H.verts ⊕ H.edges))
    (hS_sub : ∀ y ∈ c.support, y ∈ S)
    (hS_comp : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) → C.supp ⊆ S)
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1)
    {e₁ e₂ : H.edges} {v : H.verts}
    (he₁ : Sum.inr e₁ ∈ c.support) (hv : Sum.inl v ∈ c.support) (he₂ : Sum.inr e₂ ∈ c.support)
    (hadj₁ : (walkGraph c).Adj (Sum.inr e₁) (Sum.inl v))
    (hadj₂ : (walkGraph c).Adj (Sum.inl v) (Sum.inr e₂)) :
    ((graphSymmDiff G' (walkGraph c)).induce S).Reachable
      ⟨Sum.inr e₁, hS_sub _ he₁⟩ ⟨Sum.inr e₂, hS_sub _ he₂⟩ := by
  let Gstar := graphSymmDiff G' (walkGraph c)
  by_cases h1 : G'.Adj (Sum.inr e₁) (Sum.inl v) <;>
    by_cases h2 : G'.Adj (Sum.inl v) (Sum.inr e₂)
  · let C := G'.connectedComponentMk (Sum.inl v)
    have he₁C : Sum.inr e₁ ∈ C.supp := ConnectedComponent.eq.mpr h1.reachable
    have he₂C : Sum.inr e₂ ∈ C.supp := ConnectedComponent.eq.mpr h2.symm.reachable
    have hC_meet : ∃ y ∈ c.support, y ∈ C.supp := ⟨Sum.inl v, hv, rfl⟩
    obtain ⟨w₁, hw₁⟩ := not_isolated_deleteEdges_of_inr_mem hG' hc he₁
    obtain ⟨w₂, hw₂⟩ := not_isolated_deleteEdges_of_inr_mem hG' hc he₂
    exact reachable_induce_of_deleteEdges_comp c S hS_comp hdel hC_meet he₁C he₂C hw₁ hw₂
  · exact reachable_two_step_inr_mixed hG' hc S hS_sub hS_comp hdel he₁ hv he₂ hadj₁ hadj₂ h1 h2
  · exact (reachable_two_step_inr_mixed hG' hc S hS_sub hS_comp hdel he₂ hv he₁ hadj₂.symm
      hadj₁.symm h2.symm (fun k ↦ h1 k.symm)).symm
  · have hadj1_star : (Gstar.induce S).Adj ⟨Sum.inr e₁, hS_sub _ he₁⟩
        ⟨Sum.inl v, hS_sub _ hv⟩ := by
      rw [SimpleGraph.induce_adj, graphSymmDiff_adj]
      exact Or.inr ⟨hadj₁, h1⟩
    have hadj2_star : (Gstar.induce S).Adj ⟨Sum.inl v, hS_sub _ hv⟩
        ⟨Sum.inr e₂, hS_sub _ he₂⟩ := by
      rw [SimpleGraph.induce_adj, graphSymmDiff_adj]
      exact Or.inr ⟨hadj₂, h2⟩
    exact hadj1_star.reachable.trans hadj2_star.reachable

private lemma reachable_all_inr_support {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (S : Set (H.verts ⊕ H.edges))
    (hS_sub : ∀ y ∈ c.support, y ∈ S)
    (hS_comp : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) → C.supp ⊆ S)
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1)
    {e₀ : H.edges} (he₀ : Sum.inr e₀ ∈ c.support) :
    ∀ e : H.edges, (he : Sum.inr e ∈ c.support) →
      ((graphSymmDiff G' (walkGraph c)).induce S).Reachable
        ⟨Sum.inr e₀, hS_sub _ he₀⟩ ⟨Sum.inr e, hS_sub _ he⟩ := by
  classical
  let Gstar := graphSymmDiff G' (walkGraph c)
  have hwalk : ∀ (n : ℕ) {a b : H.verts ⊕ H.edges} (q : H.leviGraph.Walk a b),
      q.length = n → (∀ s ∈ q.edges, s ∈ c.edges) → (∀ z ∈ q.support, z ∈ c.support) →
      ∀ (e₁ e₂ : H.edges), a = Sum.inr e₁ → b = Sum.inr e₂ →
      ∀ (he₁ : Sum.inr e₁ ∈ c.support) (he₂ : Sum.inr e₂ ∈ c.support),
        (Gstar.induce S).Reachable ⟨Sum.inr e₁, hS_sub _ he₁⟩ ⟨Sum.inr e₂, hS_sub _ he₂⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b q hlen hq_e hq_s e₁ e₂ ha hb he₁ he₂
      cases q with
      | nil =>
        have hEq : e₁ = e₂ := Sum.inr.inj (ha.symm.trans hb)
        subst hEq; rfl
      | @cons _ x _ h1 q1 =>
        cases q1 with
        | nil =>
          subst ha hb
          exact False.elim (H.not_leviGraph_adj_inr_inr e₁ e₂ h1)
        | @cons _ y _ h2 q2 =>
          subst ha
          rcases x with vx | ex
          · rcases y with vy | ey
            · exact False.elim (H.not_leviGraph_adj_inl_inl vx vy h2)
            · have hvx : Sum.inl vx ∈ c.support :=
                hq_s _ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
              have hey : Sum.inr ey ∈ c.support :=
                hq_s _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (Walk.start_mem_support _)))
              have hc1 : (walkGraph c).Adj (Sum.inr e₁) (Sum.inl vx) := by
                rw [walkGraph_adj, Walk.mem_edgeSet]; exact hq_e _ List.mem_cons_self
              have hc2 : (walkGraph c).Adj (Sum.inl vx) (Sum.inr ey) := by
                rw [walkGraph_adj, Walk.mem_edgeSet]
                exact hq_e _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have hr1 := reachable_two_step_inr hG' hc S hS_sub hS_comp hdel
                he₁ hvx hey hc1 hc2
              have hlen2 : q2.length < n := by
                simp only [Walk.length_cons] at hlen; omega
              have hr2 := ih q2.length hlen2 q2 rfl
                (fun s hs ↦ hq_e s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
                (fun z hz ↦ hq_s z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
                ey e₂ rfl hb hey he₂
              exact hr1.trans hr2
          · exact False.elim (H.not_leviGraph_adj_inr_inr e₁ ex h1)
  intro e he
  let cr := c.rotate (Sum.inr e₀) he₀
  have he_cr : Sum.inr e ∈ cr.support := (c.mem_support_rotate_iff _ he₀).mpr he
  let p := cr.takeUntil (Sum.inr e) he_cr
  refine hwalk p.length p rfl ?_ ?_ e₀ e rfl rfl he₀ he
  · intro s hs
    exact (c.rotate_edges _ he₀).mem_iff.mp (cr.edges_takeUntil_subset_edges he_cr hs)
  · intro z hz
    exact (c.mem_support_rotate_iff _ he₀).mp (cr.support_takeUntil_subset_support he_cr hz)

/-- **Lemma `lem:dimcycle` (core induced bound).** Let `c` be a `G'`-interchanging cycle in
`H.leviGraph`, and let `S` be the union of all `G'`-connected components meeting `c.support`.
If `(G'.deleteEdges c.edgeSet).induce C.supp` has at most one nontrivial connected component for
every `G'`-component `C` meeting `c.support`, then `(graphSymmDiff G' (walkGraph c)).induce S` has
at most one nontrivial connected component. -/
theorem nonTrivialCompCount_induce_graphSymmDiff_le_one {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1) :
    nonTrivialCompCount ((graphSymmDiff G' (walkGraph c)).induce
      {x : H.verts ⊕ H.edges | ∃ y ∈ c.support, G'.Reachable x y}) ≤ 1 := by
  have hc_cyc : c.IsCycle := (isInterchangingCycle_iff.mp hc).1
  let S : Set (H.verts ⊕ H.edges) := {x | ∃ y ∈ c.support, G'.Reachable x y}
  let Gstar := graphSymmDiff G' (walkGraph c)
  have hS_sub : ∀ y ∈ c.support, y ∈ S := fun y hy ↦ ⟨y, hy, .rfl⟩
  have hS_comp : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) → C.supp ⊆ S := by
    intro C ⟨y, hy_c, hy_C⟩ x hx_C
    rw [ConnectedComponent.mem_supp_iff] at hy_C hx_C
    exact ⟨y, hy_c, ConnectedComponent.eq.mp (hx_C.trans hy_C.symm)⟩
  obtain ⟨e₀, he₀⟩ := exists_inr_mem_support c hc_cyc
  have hto_e₀ : ∀ x y : S, (Gstar.induce S).Adj x y →
      (Gstar.induce S).Reachable x ⟨Sum.inr e₀, hS_sub _ he₀⟩ := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hreach_inl : ∀ (v : H.verts) (hv : Sum.inl v ∈ c.support)
        (z : H.verts ⊕ H.edges) (hdel_v : (G'.deleteEdges c.edgeSet).Adj (Sum.inl v) z),
        (Gstar.induce S).Reachable ⟨Sum.inl v, hS_sub _ hv⟩ ⟨Sum.inr e₀, hS_sub _ he₀⟩ := by
      intro v hv z hdel_v
      obtain ⟨w₁, _, _, hw₁_s, _, hw₁_c, _⟩ :=
        exists_two_walkGraph_adj_of_mem_support c hc_cyc hv
      have hstep_w : ∀ {w : H.verts ⊕ H.edges} (hw_c : (walkGraph c).Adj (Sum.inl v) w),
          ∃ e₁ : H.edges, w = Sum.inr e₁ := by
        intro w hw_c
        rcases w with v' | e₁
        · exact False.elim (H.not_leviGraph_adj_inl_inl v v' (walkGraph_le c hw_c))
        · exact ⟨e₁, rfl⟩
      by_cases h1 : G'.Adj (Sum.inl v) w₁
      · obtain ⟨e₁, rfl⟩ := hstep_w hw₁_c
        let C := G'.connectedComponentMk (Sum.inl v)
        have hC_meet : ∃ y ∈ c.support, y ∈ C.supp := ⟨Sum.inl v, hv, rfl⟩
        have he₁C : Sum.inr e₁ ∈ C.supp := ConnectedComponent.eq.mpr h1.symm.reachable
        obtain ⟨w_e₁, hw_e₁⟩ := not_isolated_deleteEdges_of_inr_mem hG' hc hw₁_s
        have hr1 := reachable_induce_of_deleteEdges_comp c S hS_comp hdel hC_meet rfl he₁C
          hdel_v hw_e₁
        exact hr1.trans (reachable_all_inr_support hG' hc S hS_sub hS_comp hdel he₀ e₁ hw₁_s).symm
      · obtain ⟨e₁, rfl⟩ := hstep_w hw₁_c
        have hadj_star : (Gstar.induce S).Adj ⟨Sum.inl v, hS_sub _ hv⟩
            ⟨Sum.inr e₁, hS_sub _ hw₁_s⟩ := by
          rw [SimpleGraph.induce_adj, graphSymmDiff_adj]
          exact Or.inr ⟨hw₁_c, h1⟩
        exact hadj_star.reachable.trans
          (reachable_all_inr_support hG' hc S hS_sub hS_comp hdel he₀ e₁ hw₁_s).symm
    by_cases hdel_x : ∃ z : H.verts ⊕ H.edges, (G'.deleteEdges c.edgeSet).Adj x z
    · obtain ⟨z, hz⟩ := hdel_x
      let C := G'.connectedComponentMk x
      have hx_ex : ∃ w ∈ c.support, G'.Reachable x w := hx
      obtain ⟨w, hw_c, hw_reach⟩ := hx_ex
      have hw_C : w ∈ C.supp := (ConnectedComponent.eq.mpr hw_reach).symm
      have hC_meet : ∃ a ∈ c.support, a ∈ C.supp := ⟨w, hw_c, hw_C⟩
      rcases w with vw | ew
      · by_cases hdel_w : ∃ z' : H.verts ⊕ H.edges, (G'.deleteEdges c.edgeSet).Adj (Sum.inl vw) z'
        · obtain ⟨z', hz'⟩ := hdel_w
          have hr1 := reachable_induce_of_deleteEdges_comp c S hS_comp hdel hC_meet rfl hw_C hz hz'
          exact hr1.trans (hreach_inl vw hw_c z' hz')
        · obtain ⟨w₁, w₂, hw12, hw₁_s, hw₂_s, hw₁_c, hw₂_c⟩ :=
            exists_two_walkGraph_adj_of_mem_support c hc_cyc hw_c
          have hw_not_iso : ¬G'.IsIsolated (Sum.inl vw) := by
            intro hiso
            have hxz : G'.Adj x z := G'.deleteEdges_le _ hz
            obtain ⟨w_r⟩ := hw_reach.symm
            cases w_r with
            | nil => exact False.elim (hiso z hxz)
            | cons hadj_r _ => exact False.elim (hiso _ hadj_r)
          have hpair_adj : G'.Adj (Sum.inl vw) w₁ ∨ G'.Adj (Sum.inl vw) w₂ := by
            by_contra hneither
            push Not at hneither
            obtain ⟨a, ha_not⟩ := Classical.not_forall.mp hw_not_iso
            have ha : G'.Adj (Sum.inl vw) a := Classical.not_not.mp ha_not
            have ha_del : (G'.deleteEdges c.edgeSet).Adj (Sum.inl vw) a := by
              refine SimpleGraph.deleteEdges_adj.mpr ⟨ha, fun hmem ↦ ?_⟩
              have ha_c : (walkGraph c).Adj (Sum.inl vw) a := (walkGraph_adj c).mpr hmem
              have h2c : ((walkGraph c).neighborSet (Sum.inl vw)).ncard = 2 :=
                ncard_neighborSet_walkGraph_eq_two_of_mem c hc_cyc hw_c
              have hsub2 : ({w₁, w₂} : Set _) ⊆ (walkGraph c).neighborSet (Sum.inl vw) := by
                rintro b (rfl | rfl) <;> assumption
              have heq_nb := (Set.eq_of_subset_of_ncard_le hsub2
                (by rw [h2c, Set.ncard_pair hw12]) (Set.toFinite _)).symm
              have ha_mem : a ∈ ({w₁, w₂} : Set _) := by rw [← heq_nb]; exact ha_c
              rcases ha_mem with rfl | rfl
              · exact hneither.1 ha
              · exact hneither.2 ha
            exact hdel_w ⟨a, ha_del⟩
          have hstep_adj : ∀ {w_k : H.verts ⊕ H.edges}, w_k ∈ c.support →
              (walkGraph c).Adj (Sum.inl vw) w_k → G'.Adj (Sum.inl vw) w_k →
              (Gstar.induce S).Reachable ⟨x, hx⟩ ⟨Sum.inr e₀, hS_sub _ he₀⟩ := by
            intro w_k hw_k_s hw_k_c hwk_adj
            have hwk_C : w_k ∈ C.supp := by
              rw [ConnectedComponent.mem_supp_iff] at hw_C ⊢
              exact (ConnectedComponent.eq.mpr hwk_adj.reachable).symm.trans hw_C
            rcases w_k with vwk | ewk
            · exact False.elim (H.not_leviGraph_adj_inl_inl vw vwk (walkGraph_le c hw_k_c))
            · obtain ⟨wek, hwek⟩ := not_isolated_deleteEdges_of_inr_mem hG' hc hw_k_s
              have hr1 := reachable_induce_of_deleteEdges_comp c S hS_comp hdel hC_meet
                rfl hwk_C hz hwek
              exact hr1.trans
                (reachable_all_inr_support hG' hc S hS_sub hS_comp hdel he₀ ewk hw_k_s).symm
          rcases hpair_adj with h1 | h2
          · exact hstep_adj hw₁_s hw₁_c h1
          · exact hstep_adj hw₂_s hw₂_c h2
      · obtain ⟨we, hwe⟩ := not_isolated_deleteEdges_of_inr_mem hG' hc hw_c
        have hr1 := reachable_induce_of_deleteEdges_comp c S hS_comp hdel hC_meet rfl hw_C hz hwe
        exact hr1.trans
          (reachable_all_inr_support hG' hc S hS_sub hS_comp hdel he₀ ew hw_c).symm
    · have hc_xy : (walkGraph c).Adj x y := by
        rw [SimpleGraph.induce_adj, graphSymmDiff_adj] at hxy
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact False.elim (hdel_x ⟨y, SimpleGraph.deleteEdges_adj.mpr
            ⟨h1, fun hmem ↦ h2 ((walkGraph_adj c).mpr hmem)⟩⟩)
        · exact h1
      have hx_s : x ∈ c.support := Walk.fst_mem_support_of_mem_edges c ((walkGraph_adj c).mp hc_xy)
      have hy_s : y ∈ c.support := Walk.snd_mem_support_of_mem_edges c ((walkGraph_adj c).mp hc_xy)
      rcases x with vx | ex
      · rcases y with vy | ey
        · exact False.elim (H.not_leviGraph_adj_inl_inl vx vy (walkGraph_le c hc_xy))
        · exact hxy.reachable.trans
            (reachable_all_inr_support hG' hc S hS_sub hS_comp hdel he₀ ey hy_s).symm
      · exact (reachable_all_inr_support hG' hc S hS_sub hS_comp hdel he₀ ex hx_s).symm
  exact nonTrivialCompCount_le_one_of_forall_adj_reachable fun x₁ y₁ x₂ y₂ h₁ h₂ ↦
    (hto_e₀ x₁ y₁ h₁).trans (hto_e₀ x₂ y₂ h₂).symm

private lemma comp_graphSymmDiff_subset_of_inter_nonempty {W : Type*} {G' G0 : SimpleGraph W}
    {u : W} (c : G0.Walk u u)
    {S : Set W} (hS : S = {x : W | ∃ y ∈ c.support, G'.Reachable x y})
    {D : (graphSymmDiff G' (walkGraph c)).ConnectedComponent} (hD : (D.supp ∩ S).Nonempty) :
    D.supp ⊆ S := by
  intro x hx
  obtain ⟨a, ha_D, ha_S⟩ := hD
  have hadj : ∀ p q : W, p ∈ S → (graphSymmDiff G' (walkGraph c)).Adj p q → q ∈ S := by
    intro p q hp hpq
    rw [graphSymmDiff_adj] at hpq
    rw [hS] at hp ⊢
    rcases hpq with ⟨h1, _⟩ | ⟨h2, _⟩
    · obtain ⟨y, hy, hpy⟩ := hp
      exact ⟨y, hy, h1.symm.reachable.trans hpy⟩
    · exact ⟨q, Walk.snd_mem_support_of_mem_edges c ((walkGraph_adj c).mp h2), .rfl⟩
  have hreach_S : ∀ {p q : W}, p ∈ S →
      (graphSymmDiff G' (walkGraph c)).Reachable p q → q ∈ S := by
    intro p q hp hpq
    obtain ⟨w⟩ := hpq
    induction w with
    | nil => exact hp
    | cons h1 _ ih => exact ih (hadj _ _ hp h1)
  exact hreach_S ha_S (D.reachable_of_mem_supp ha_D hx)

private lemma nonTrivialCompCount_graphSymmDiff_bound {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1)
    (hG' : IsEulerIncidenceSubgraph H G') (hc : IsInterchangingCycle H G' c) :
    nonTrivialCompCount (graphSymmDiff G' (walkGraph c)) ≤
      1 + Nat.card { C : G'.ConnectedComponent //
        C.supp.Nontrivial ∧ Disjoint C.supp {x | x ∈ c.support} } := by
  classical
  let S : Set (H.verts ⊕ H.edges) := {x | ∃ y ∈ c.support, G'.Reachable x y}
  let Gstar := graphSymmDiff G' (walkGraph c)
  have hadj_eq : ∀ x y : H.verts ⊕ H.edges, x ∉ c.support → (Gstar.Adj x y ↔ G'.Adj x y) := by
    intro x y hx
    rw [graphSymmDiff_adj]
    have hnot_c : ¬(walkGraph c).Adj x y := fun h ↦
      hx (Walk.fst_mem_support_of_mem_edges c ((walkGraph_adj c).mp h))
    exact ⟨fun h ↦ h.elim And.left fun ⟨h2, _⟩ ↦ (hnot_c h2).elim,
      fun h ↦ Or.inl ⟨h, hnot_c⟩⟩
  let Nstar := { D : Gstar.ConnectedComponent // D.supp.Nontrivial }
  let Nin := { D : Nstar // (D.1.supp ∩ S).Nonempty }
  let Nout := { D : Nstar // Disjoint D.1.supp S }
  have hsum_le : Nat.card Nstar ≤ Nat.card Nin + Nat.card Nout := by
    have hbij : Nstar ≃ Nin ⊕ Nout :=
      { toFun := fun D ↦ if h : (D.1.supp ∩ S).Nonempty then Sum.inl ⟨D, h⟩ else
          Sum.inr ⟨D, Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun D ↦ by by_cases h : (D.1.supp ∩ S).Nonempty <;> simp [h]
        right_inv := fun x ↦ by
          rcases x with ⟨D, h⟩ | ⟨D, h⟩
          · simp [h]
          · have hnot : ¬(D.1.supp ∩ S).Nonempty := by
              rw [Set.not_nonempty_iff_eq_empty]
              exact Set.disjoint_iff_inter_eq_empty.mp h
            simp [hnot] }
    rw [Nat.card_congr hbij, Nat.card_sum]
  have hin_le : Nat.card Nin ≤ 1 := by
    have hinj : Function.Injective (fun D : Nin ↦
        let a := D.1.2.nonempty.some
        let ha_D : a ∈ D.1.1.supp := D.1.2.nonempty.some_mem
        let ha_S : a ∈ S := comp_graphSymmDiff_subset_of_inter_nonempty c rfl D.2 ha_D
        (⟨(Gstar.induce S).connectedComponentMk ⟨a, ha_S⟩, by
          obtain ⟨b, hb_D, hab⟩ := D.1.2.exists_ne a
          have hb_S : b ∈ S := comp_graphSymmDiff_subset_of_inter_nonempty c rfl D.2 hb_D
          have hsub : D.1.1.supp ⊆ S := comp_graphSymmDiff_subset_of_inter_nonempty c rfl D.2
          have hr_ind : (Gstar.induce S).Reachable ⟨a, ha_S⟩ ⟨b, hb_S⟩ := by
            obtain ⟨w⟩ := (D.1.1.maximal_connected_induce_supp.prop).preconnected
              ⟨a, ha_D⟩ ⟨b, hb_D⟩
            exact ⟨w.map ({ toFun := fun z ↦ ⟨z.1, hsub z.2⟩, map_rel' := fun h ↦ h } :
              (Gstar.induce D.1.1.supp) →g (Gstar.induce S))⟩
          refine ⟨⟨a, ha_S⟩, rfl, ⟨b, hb_S⟩, ?_, fun h ↦ hab (congrArg Subtype.val h).symm⟩
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr hr_ind).symm⟩ :
          { K : (Gstar.induce S).ConnectedComponent // K.supp.Nontrivial })) := by
      rintro ⟨⟨D₁, hD₁⟩, h₁⟩ ⟨⟨D₂, hD₂⟩, h₂⟩ hEq
      have hsub1 : D₁.supp ⊆ S := comp_graphSymmDiff_subset_of_inter_nonempty c rfl h₁
      have hsub2 : D₂.supp ⊆ S := comp_graphSymmDiff_subset_of_inter_nonempty c rfl h₂
      let a₁ := hD₁.nonempty.some
      let a₂ := hD₂.nonempty.some
      have hr : (Gstar.induce S).Reachable ⟨a₁, hsub1 hD₁.nonempty.some_mem⟩
          ⟨a₂, hsub2 hD₂.nonempty.some_mem⟩ :=
        ConnectedComponent.exact (congrArg Subtype.val hEq)
      have hrG : Gstar.Reachable a₁ a₂ :=
        hr.map { toFun := Subtype.val, map_rel' := fun h ↦ h }
      have ha₁ : Gstar.connectedComponentMk a₁ = D₁ :=
        (ConnectedComponent.mem_supp_iff D₁ a₁).mp hD₁.nonempty.some_mem
      have ha₂ : Gstar.connectedComponentMk a₂ = D₂ :=
        (ConnectedComponent.mem_supp_iff D₂ a₂).mp hD₂.nonempty.some_mem
      have hDeq : D₁ = D₂ := ha₁.symm.trans ((ConnectedComponent.eq.mpr hrG).trans ha₂)
      exact Subtype.ext (Subtype.ext hDeq)
    have hle_ind := Nat.card_le_card_of_injective _ hinj
    have hbound := nonTrivialCompCount_induce_graphSymmDiff_le_one hG' hc hdel
    rw [nonTrivialCompCount_def] at hbound
    exact hle_ind.trans hbound
  have hwalk_Gstar_to_G' : ∀ {x y : H.verts ⊕ H.edges}, x ∉ S →
      Gstar.Reachable x y → G'.Reachable x y := by
    intro x y hx hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => rfl
    | @cons a b d hab rest ih =>
      have ha_c : a ∉ c.support := fun h ↦ hx ⟨a, h, .rfl⟩
      have hab' : G'.Adj a b := (hadj_eq a b ha_c).mp hab
      have hb_S : b ∉ S := fun ⟨z, hz, hbz⟩ ↦ hx ⟨z, hz, hab'.reachable.trans hbz⟩
      exact hab'.reachable.trans (ih hb_S)
  have hwalk_G'_to_Gstar : ∀ {x y : H.verts ⊕ H.edges}, x ∉ S →
      G'.Reachable x y → Gstar.Reachable x y := by
    intro x y hx hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => rfl
    | @cons a b d hab rest ih =>
      have ha_c : a ∉ c.support := fun h ↦ hx ⟨a, h, .rfl⟩
      have hab' : Gstar.Adj a b := (hadj_eq a b ha_c).mpr hab
      have hb_S : b ∉ S := fun ⟨z, hz, hbz⟩ ↦ hx ⟨z, hz, hab.reachable.trans hbz⟩
      exact hab'.reachable.trans (ih hb_S)
  have hout_le : Nat.card Nout ≤
      Nat.card { C : G'.ConnectedComponent //
        C.supp.Nontrivial ∧ Disjoint C.supp {x | x ∈ c.support} } := by
    refine Nat.card_le_card_of_injective (fun D : Nout ↦
        let a := D.1.2.nonempty.some
        let ha_D : a ∈ D.1.1.supp := D.1.2.nonempty.some_mem
        let ha_nS : a ∉ S := Set.disjoint_left.mp D.2 ha_D
        ⟨G'.connectedComponentMk a, by
          obtain ⟨b, hb_D, hab⟩ := D.1.2.exists_ne a
          have hr' : G'.Reachable a b :=
            hwalk_Gstar_to_G' ha_nS (D.1.1.reachable_of_mem_supp ha_D hb_D)
          refine ⟨a, rfl, b, ?_, hab.symm⟩
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr hr').symm,
          Set.disjoint_left.mpr fun z hz_C hz_c ↦ by
            have hz_reach : G'.Reachable a z :=
              ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ z).mp hz_C).symm
            exact ha_nS ⟨z, hz_c, hz_reach⟩⟩) ?_
    rintro ⟨⟨D₁, hD₁⟩, h₁⟩ ⟨⟨D₂, hD₂⟩, h₂⟩ hEq
    let a₁ := hD₁.nonempty.some
    let a₂ := hD₂.nonempty.some
    have ha₁_nS : a₁ ∉ S := Set.disjoint_left.mp h₁ hD₁.nonempty.some_mem
    have hr' : G'.Reachable a₁ a₂ := ConnectedComponent.exact (congrArg Subtype.val hEq)
    have hr_star : Gstar.Reachable a₁ a₂ := hwalk_G'_to_Gstar ha₁_nS hr'
    have ha₁ : Gstar.connectedComponentMk a₁ = D₁ :=
      (ConnectedComponent.mem_supp_iff D₁ a₁).mp hD₁.nonempty.some_mem
    have ha₂ : Gstar.connectedComponentMk a₂ = D₂ :=
      (ConnectedComponent.mem_supp_iff D₂ a₂).mp hD₂.nonempty.some_mem
    exact Subtype.ext (Subtype.ext (ha₁.symm.trans ((ConnectedComponent.eq.mpr hr_star).trans ha₂)))
  rw [nonTrivialCompCount_def]
  exact hsum_le.trans (Nat.add_le_add hin_le hout_le)

/-- **Lemma `lem:dimcycle` (diminishing criterion).** If every `G'`-component meeting `c.support`
has at most one nontrivial connected component after deleting `c.edgeSet`, and `c.support` meets at
least two nontrivial `G'`-components, then `c` is `G'`-diminishing. -/
theorem nonTrivialCompCount_graphSymmDiff_lt_of_deleteEdges {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1)
    (h2 : 2 ≤ Nat.card { C : G'.ConnectedComponent //
      C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) }) :
    IsDiminishingCycle H G' c := by
  classical
  rw [isDiminishingCycle_iff]
  refine ⟨hc, ?_⟩
  have hbound := nonTrivialCompCount_graphSymmDiff_bound hdel hG' hc
  let N_all := { C : G'.ConnectedComponent // C.supp.Nontrivial }
  let N_disj := { C : G'.ConnectedComponent //
    C.supp.Nontrivial ∧ Disjoint C.supp {x | x ∈ c.support} }
  let N_meet := { C : G'.ConnectedComponent //
    C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) }
  have hbij : N_all ≃ N_disj ⊕ N_meet :=
    { toFun := fun C ↦ if h : ∃ y ∈ c.support, y ∈ C.1.supp then
        Sum.inr ⟨C.1, C.2, h⟩
      else
        Sum.inl ⟨C.1, C.2, Set.disjoint_left.mpr fun z hz hzc ↦ h ⟨z, hzc, hz⟩⟩
      invFun := Sum.elim (fun C ↦ ⟨C.1, C.2.1⟩) (fun C ↦ ⟨C.1, C.2.1⟩)
      left_inv := fun C ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
        · dsimp only
          split_ifs with h_if
          · exact False.elim (by
              obtain ⟨y, hyc, hyC⟩ := h_if
              exact Set.disjoint_left.mp h2 hyC hyc)
          · rfl
        · dsimp only
          split_ifs with h_if
          · rfl
          · exact False.elim (h_if h2) }
  have hcard : nonTrivialCompCount G' = Nat.card N_disj + Nat.card N_meet := by
    rw [nonTrivialCompCount_def, Nat.card_congr hbij, Nat.card_sum]
  dsimp only [N_disj, N_meet] at hcard
  omega

/-- **Lemma `lem:dimcycle` (single-component conclusion).** If in addition every nontrivial
connected component of `G'` meets `c.support`, then `graphSymmDiff G' (walkGraph c)` has at most
one nontrivial connected component. -/
theorem nonTrivialCompCount_graphSymmDiff_le_one_of_forall_nontrivial {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1)
    (hall : ∀ C : G'.ConnectedComponent, C.supp.Nontrivial →
      ∃ y ∈ c.support, y ∈ C.supp) :
    nonTrivialCompCount (graphSymmDiff G' (walkGraph c)) ≤ 1 := by
  have hbound := nonTrivialCompCount_graphSymmDiff_bound hdel hG' hc
  have hemp : IsEmpty { C : G'.ConnectedComponent //
      C.supp.Nontrivial ∧ Disjoint C.supp {x | x ∈ c.support} } := by
    refine ⟨fun ⟨C, hnt, hdisj⟩ ↦ ?_⟩
    obtain ⟨y, hyc, hyC⟩ := hall C hnt
    exact Set.disjoint_left.mp hdisj hyC hyc
  rw [Nat.card_of_isEmpty, add_zero] at hbound
  exact hbound

end DimCycleLemma

section SimpleDimCycleAndCorDimCycle

variable {V E : Type*}

/-- **Corollary `cor:simpledimcycle`.** Let `c` be a `G'`-interchanging cycle in `H.leviGraph`.
If all `G'`-edges of `c` lie in pairwise distinct connected components of `G'` (i.e., any two in
the same `G'`-component are equal), then `c` is `G'`-diminishing. -/
theorem isDiminishingCycle_of_distinct_components {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (hdist : ∀ e₁ e₂ : Sym2 (H.verts ⊕ H.edges), e₁ ∈ c.edgeSet → e₂ ∈ c.edgeSet →
      e₁ ∈ G'.edgeSet → e₂ ∈ G'.edgeSet →
      (∃ x ∈ e₁, ∃ y ∈ e₂, G'.Reachable x y) → e₁ = e₂) :
    IsDiminishingCycle H G' c := by
  classical
  have hc_cyc : c.IsCycle := (isInterchangingCycle_iff.mp hc).1
  have hdel : ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1 := by
    intro C _
    by_cases hC : ∃ e₀ : Sym2 (H.verts ⊕ H.edges),
        e₀ ∈ c.edgeSet ∧ e₀ ∈ G'.edgeSet ∧ ∀ x ∈ e₀, x ∈ C.supp
    · obtain ⟨e₀, he₀_c, he₀_G', he₀_C⟩ := hC
      have hind_eq : (G'.deleteEdges c.edgeSet).induce C.supp =
          (G'.deleteEdges {e₀}).induce C.supp := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hEq ↦ h2 (hEq ▸ he₀_c)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hc' ↦ ?_⟩⟩
        have heq := hdist s(a, b) e₀ hc' he₀_c (G'.mem_edgeSet.mpr h1) he₀_G'
          ⟨a, Sym2.mem_mk_left a b, by
            induction e₀ using Sym2.ind with | _ u₀ v₀ =>
              exact ⟨u₀, Sym2.mem_mk_left u₀ v₀,
                C.reachable_of_mem_supp ha (he₀_C u₀ (Sym2.mem_mk_left u₀ v₀))⟩⟩
        exact h2 heq
      rw [hind_eq]
      refine nonTrivialCompCount_le_one_of_forall_adj_reachable fun ⟨a, ha⟩ _ ⟨b, hb⟩ _ _ _ ↦ ?_
      have hr : (G'.deleteEdges {e₀}).Reachable a b :=
        (hG'.reachable_deleteEdges_singleton e₀ a b).mpr (C.reachable_of_mem_supp ha hb)
      obtain ⟨w⟩ := hr
      have hw_C : ∀ z ∈ w.support, z ∈ C.supp := fun z hz ↦
        mem_supp_of_walk_mem_support ha (w.mapLe (G'.deleteEdges_le _)) (by simpa using hz)
      exact ⟨w.induce C.supp hw_C⟩
    · have hind_eq : (G'.deleteEdges c.edgeSet).induce C.supp = G'.induce C.supp := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
        refine ⟨And.left, fun h1 ↦ ⟨h1, fun hc' ↦ hC ⟨s(a, b), hc', G'.mem_edgeSet.mpr h1, ?_⟩⟩⟩
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      rw [hind_eq]
      exact nonTrivialCompCount_le_one_of_forall_adj_reachable fun a _ b _ _ _ ↦
        (connected_induce_supp C).preconnected a b
  have hex_two_e : ∃ e₁ e₂ : H.edges, e₁ ≠ e₂ ∧ Sum.inr e₁ ∈ c.support ∧
      Sum.inr e₂ ∈ c.support := by
    obtain ⟨e₁, he₁⟩ := exists_inr_mem_support c hc_cyc
    obtain ⟨v₁, _, _, hv₁_s, _, hv₁_c, _⟩ :=
      exists_two_walkGraph_adj_of_mem_support c hc_cyc he₁
    rcases v₁ with u₁ | f₁
    · obtain ⟨w₁, w₂, hw12, hw₁_s, hw₂_s, hw₁_c, hw₂_c⟩ :=
        exists_two_walkGraph_adj_of_mem_support c hc_cyc hv₁_s
      have hne_or : w₁ ≠ Sum.inr e₁ ∨ w₂ ≠ Sum.inr e₁ := by
        by_contra h
        push Not at h
        exact hw12 (h.1.trans h.2.symm)
      rcases hne_or with hne1 | hne2
      · rcases w₁ with v' | e₂
        · exact False.elim (H.not_leviGraph_adj_inl_inl u₁ v' (walkGraph_le c hw₁_c))
        · exact ⟨e₁, e₂, fun h ↦ hne1 (congrArg Sum.inr h.symm), he₁, hw₁_s⟩
      · rcases w₂ with v' | e₂
        · exact False.elim (H.not_leviGraph_adj_inl_inl u₁ v' (walkGraph_le c hw₂_c))
        · exact ⟨e₁, e₂, fun h ↦ hne2 (congrArg Sum.inr h.symm), he₁, hw₂_s⟩
    · exact False.elim (H.not_leviGraph_adj_inr_inr e₁ f₁ (walkGraph_le c hv₁_c))
  obtain ⟨e₁, e₂, he12, he₁_s, he₂_s⟩ := hex_two_e
  have hex_edge : ∀ e : H.edges, Sum.inr e ∈ c.support →
      ∃ v : H.verts,
        s(Sum.inr e, Sum.inl v) ∈ c.edgeSet ∧ s(Sum.inr e, Sum.inl v) ∈ G'.edgeSet := by
    intro e he
    have hcard1 : ((G' ⊓ walkGraph c).neighborSet (Sum.inr e)).ncard = 1 :=
      (isInterchangingCycle_iff.mp hc).2 e he
    have hne : ((G' ⊓ walkGraph c).neighborSet (Sum.inr e)).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    obtain ⟨w, hw⟩ := hne
    rcases w with v | f
    · refine ⟨v, (walkGraph_adj c).mp hw.2, G'.mem_edgeSet.mpr hw.1⟩
    · exact False.elim (H.not_leviGraph_adj_inr_inr e f (walkGraph_le c hw.2))
  obtain ⟨v₁, hv₁_c, hv₁_G'⟩ := hex_edge e₁ he₁_s
  obtain ⟨v₂, hv₂_c, hv₂_G'⟩ := hex_edge e₂ he₂_s
  let C₁ := G'.connectedComponentMk (Sum.inr e₁)
  let C₂ := G'.connectedComponentMk (Sum.inr e₂)
  have hC12 : C₁ ≠ C₂ := by
    intro hEq
    have hreach : G'.Reachable (Sum.inr e₁) (Sum.inr e₂) := ConnectedComponent.exact hEq
    have heq_edge := hdist s(Sum.inr e₁, Sum.inl v₁) s(Sum.inr e₂, Sum.inl v₂)
      hv₁_c hv₂_c hv₁_G' hv₂_G' ⟨Sum.inr e₁, Sym2.mem_mk_left _ _,
        Sum.inr e₂, Sym2.mem_mk_left _ _, hreach⟩
    rcases Sym2.eq_iff.mp heq_edge with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact he12 (Sum.inr.inj h1)
    · cases h1
  have hC₁_nt : C₁.supp.Nontrivial := ⟨Sum.inr e₁, rfl, Sum.inl v₁, by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (G'.mem_edgeSet.mp hv₁_G').reachable).symm, by simp⟩
  have hC₂_nt : C₂.supp.Nontrivial := ⟨Sum.inr e₂, rfl, Sum.inl v₂, by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (G'.mem_edgeSet.mp hv₂_G').reachable).symm, by simp⟩
  have h2_card : 2 ≤ Nat.card { C : G'.ConnectedComponent //
      C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) } := by
    let p₁ : { C : G'.ConnectedComponent // C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) } :=
      ⟨C₁, hC₁_nt, Sum.inr e₁, he₁_s, rfl⟩
    let p₂ : { C : G'.ConnectedComponent // C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) } :=
      ⟨C₂, hC₂_nt, Sum.inr e₂, he₂_s, rfl⟩
    have hp12 : p₁ ≠ p₂ := fun h ↦ hC12 (congrArg Subtype.val h)
    have hinj_b : Function.Injective (fun b : Bool ↦ if b then p₁ else p₂) := by
      rintro (_ | _) (_ | _) h
      · rfl
      · exact False.elim (hp12 h.symm)
      · exact False.elim (hp12 h)
      · rfl
    have hcard := Nat.card_le_card_of_injective _ hinj_b
    rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hcard
    exact hcard
  exact nonTrivialCompCount_graphSymmDiff_lt_of_deleteEdges hG' hc hdel h2_card

private lemma hdel_of_noncut_inl {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u)
    (hdistinct : ∀ v₁ v₂ : H.verts, Sum.inl v₁ ∈ c.support → Sum.inl v₂ ∈ c.support →
      G'.Reachable (Sum.inl v₁) (Sum.inl v₂) → v₁ = v₂)
    (hnoncut : ∀ v : H.verts, Sum.inl v ∈ c.support → ¬G'.IsCutVertex (Sum.inl v)) :
    ∀ C : G'.ConnectedComponent, (∃ y ∈ c.support, y ∈ C.supp) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C.supp) ≤ 1 := by
  intro C _
  by_cases hC_v : ∃ v : H.verts, Sum.inl v ∈ c.support ∧ Sum.inl v ∈ C.supp
  · obtain ⟨v, hv_c, hv_C⟩ := hC_v
    by_cases hnt : C.supp.Nontrivial
    · have hconn_sdiff := connected_induce_sdiff_of_not_isCutVertex hnt (hnoncut v hv_c)
      have hind_eq : (G'.deleteEdges c.edgeSet).induce (C.supp \ {Sum.inl v}) =
          G'.induce (C.supp \ {Sum.inl v}) := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
        refine ⟨And.left, fun h1 ↦ ⟨h1, fun hc' ↦ ?_⟩⟩
        have hadj_c : (walkGraph c).Adj a b := (walkGraph_adj c).mpr hc'
        rcases a with va | ea <;> rcases b with vb | eb
        · exact H.not_leviGraph_adj_inl_inl va vb (walkGraph_le c hadj_c)
        · have hva_c : Sum.inl va ∈ c.support :=
            Walk.fst_mem_support_of_mem_edges c ((walkGraph_adj c).mp hadj_c)
          have hr : G'.Reachable (Sum.inl va) (Sum.inl v) :=
            C.reachable_of_mem_supp ha.1 hv_C
          exact ha.2 (congrArg Sum.inl (hdistinct va v hva_c hv_c hr))
        · have hvb_c : Sum.inl vb ∈ c.support :=
            Walk.snd_mem_support_of_mem_edges c ((walkGraph_adj c).mp hadj_c)
          have hr : G'.Reachable (Sum.inl vb) (Sum.inl v) :=
            C.reachable_of_mem_supp hb.1 hv_C
          exact hb.2 (congrArg Sum.inl (hdistinct vb v hvb_c hv_c hr))
        · exact H.not_leviGraph_adj_inr_inr ea eb (walkGraph_le c hadj_c)
      have hconn_del : ((G'.deleteEdges c.edgeSet).induce (C.supp \ {Sum.inl v})).Connected :=
        hind_eq ▸ hconn_sdiff
      rw [nonTrivialCompCount_def, Finite.card_le_one_iff_subsingleton]
      refine ⟨fun ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ ↦ Subtype.ext ?_⟩
      obtain ⟨a₁, ha₁_D, ha₁_ne⟩ := hD₁.exists_ne ⟨Sum.inl v, hv_C⟩
      obtain ⟨a₂, ha₂_D, ha₂_ne⟩ := hD₂.exists_ne ⟨Sum.inl v, hv_C⟩
      have ha₁_s : a₁.1 ∈ C.supp \ {Sum.inl v} :=
        ⟨a₁.2, fun h ↦ ha₁_ne (Subtype.ext h)⟩
      have ha₂_s : a₂.1 ∈ C.supp \ {Sum.inl v} :=
        ⟨a₂.2, fun h ↦ ha₂_ne (Subtype.ext h)⟩
      have hr : ((G'.deleteEdges c.edgeSet).induce C.supp).Reachable a₁ a₂ := by
        obtain ⟨w⟩ := hconn_del.preconnected ⟨a₁.1, ha₁_s⟩ ⟨a₂.1, ha₂_s⟩
        exact ⟨w.map ({ toFun := fun z ↦ ⟨z.1, z.2.1⟩, map_rel' := fun h ↦ h } :
          ((G'.deleteEdges c.edgeSet).induce (C.supp \ {Sum.inl v})) →g
            ((G'.deleteEdges c.edgeSet).induce C.supp))⟩
      rw [ConnectedComponent.mem_supp_iff] at ha₁_D ha₂_D
      exact ha₁_D.symm.trans ((ConnectedComponent.eq.mpr hr).trans ha₂_D)
    · rw [nonTrivialCompCount_def, Finite.card_le_one_iff_subsingleton]
      refine ⟨fun ⟨D₁, hD₁⟩ _ ↦ False.elim ?_⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hD₁
      exact hnt ⟨x.1, x.2, y.1, y.2, fun h ↦ hxy (Subtype.ext h)⟩
  · have hind_eq : (G'.deleteEdges c.edgeSet).induce C.supp = G'.induce C.supp := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
      refine ⟨And.left, fun h1 ↦ ⟨h1, fun hc' ↦ ?_⟩⟩
      have hadj_c : (walkGraph c).Adj a b := (walkGraph_adj c).mpr hc'
      rcases a with va | ea <;> rcases b with vb | eb
      · exact H.not_leviGraph_adj_inl_inl va vb (walkGraph_le c hadj_c)
      · exact hC_v ⟨va, Walk.fst_mem_support_of_mem_edges c ((walkGraph_adj c).mp hadj_c), ha⟩
      · exact hC_v ⟨vb, Walk.snd_mem_support_of_mem_edges c ((walkGraph_adj c).mp hadj_c), hb⟩
      · exact H.not_leviGraph_adj_inr_inr ea eb (walkGraph_le c hadj_c)
    rw [hind_eq]
    exact nonTrivialCompCount_le_one_of_forall_adj_reachable fun a _ b _ _ _ ↦
      (connected_induce_supp C).preconnected a b

/-- **Corollary `cor:dimcycle` (Part 1).** If all `v`-vertices on an interchanging cycle `c` lie
in pairwise distinct `G'`-components, at least two of which are nontrivial, and none of these
`v`-vertices are cut vertices of `G'`, then `c` is `G'`-diminishing. -/
theorem isDiminishingCycle_of_noncut_inl {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (hdistinct : ∀ v₁ v₂ : H.verts, Sum.inl v₁ ∈ c.support → Sum.inl v₂ ∈ c.support →
      G'.Reachable (Sum.inl v₁) (Sum.inl v₂) → v₁ = v₂)
    (hnoncut : ∀ v : H.verts, Sum.inl v ∈ c.support → ¬G'.IsCutVertex (Sum.inl v))
    (h2 : ∃ v₁ v₂ : H.verts, v₁ ≠ v₂ ∧ Sum.inl v₁ ∈ c.support ∧ Sum.inl v₂ ∈ c.support ∧
      (G'.connectedComponentMk (Sum.inl v₁)).supp.Nontrivial ∧
      (G'.connectedComponentMk (Sum.inl v₂)).supp.Nontrivial) :
    IsDiminishingCycle H G' c := by
  classical
  obtain ⟨v₁, v₂, hv12, hv₁_s, hv₂_s, hnt1, hnt2⟩ := h2
  have hC12 : G'.connectedComponentMk (Sum.inl v₁) ≠ G'.connectedComponentMk (Sum.inl v₂) :=
    fun hEq ↦ hv12 (hdistinct v₁ v₂ hv₁_s hv₂_s (ConnectedComponent.exact hEq))
  have h2_card : 2 ≤ Nat.card { C : G'.ConnectedComponent //
      C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) } := by
    let p₁ : { C : G'.ConnectedComponent // C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) } :=
      ⟨G'.connectedComponentMk (Sum.inl v₁), hnt1, Sum.inl v₁, hv₁_s, rfl⟩
    let p₂ : { C : G'.ConnectedComponent // C.supp.Nontrivial ∧ (∃ y ∈ c.support, y ∈ C.supp) } :=
      ⟨G'.connectedComponentMk (Sum.inl v₂), hnt2, Sum.inl v₂, hv₂_s, rfl⟩
    have hp12 : p₁ ≠ p₂ := fun h ↦ hC12 (congrArg Subtype.val h)
    have hinj_b : Function.Injective (fun b : Bool ↦ if b then p₁ else p₂) := by
      rintro (_ | _) (_ | _) h
      · rfl
      · exact False.elim (hp12 h.symm)
      · exact False.elim (hp12 h)
      · rfl
    have hcard := Nat.card_le_card_of_injective _ hinj_b
    rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hcard
    exact hcard
  exact nonTrivialCompCount_graphSymmDiff_lt_of_deleteEdges hG' hc
    (hdel_of_noncut_inl c hdistinct hnoncut) h2_card

/-- **Corollary `cor:dimcycle` (Part 2).** Under the hypotheses of Part 1, if in addition every
nontrivial `G'`-component contains a `v`-vertex of `c`, then `graphSymmDiff G' (walkGraph c)`
has at most one nontrivial connected component and `H` is eulerian. -/
theorem isEulerian_of_noncut_inl_covers {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} (hc : IsInterchangingCycle H G' c)
    (hdistinct : ∀ v₁ v₂ : H.verts, Sum.inl v₁ ∈ c.support → Sum.inl v₂ ∈ c.support →
      G'.Reachable (Sum.inl v₁) (Sum.inl v₂) → v₁ = v₂)
    (hnoncut : ∀ v : H.verts, Sum.inl v ∈ c.support → ¬G'.IsCutVertex (Sum.inl v))
    (hcovers : ∀ C : G'.ConnectedComponent, C.supp.Nontrivial →
      ∃ v : H.verts, Sum.inl v ∈ c.support ∧ Sum.inl v ∈ C.supp) :
    nonTrivialCompCount (graphSymmDiff G' (walkGraph c)) ≤ 1 ∧ IsEulerian H := by
  have hle1 : nonTrivialCompCount (graphSymmDiff G' (walkGraph c)) ≤ 1 :=
    nonTrivialCompCount_graphSymmDiff_le_one_of_forall_nontrivial hG' hc
      (hdel_of_noncut_inl c hdistinct hnoncut) fun C hnt ↦
        let ⟨v, hvc, hvC⟩ := hcovers C hnt
        ⟨Sum.inl v, hvc, hvC⟩
  exact ⟨hle1, (isEulerian_iff_exists_isEulerIncidenceSubgraph H).mpr
    ⟨graphSymmDiff G' (walkGraph c), hG'.graphSymmDiff_walkGraph hc, hle1⟩⟩

end SimpleDimCycleAndCorDimCycle

section ThreeCompsAndIsolated

variable {V E : Type*}

/-- **Corollary `cor:3comps` (Euler-incidence subgraph form).** Let `H` be a covering
`3`-hypergraph and `G'` an Euler-incidence subgraph of `H.leviGraph` having at least three
connected components. Then `H` is eulerian. -/
theorem isEulerian_of_three_le_ncard_connectedComponent_subgraph {H : MultiHypergraph V E}
    (hH : IsCovering H 3) {G' : SimpleGraph (H.verts ⊕ H.edges)}
    (hG' : IsEulerIncidenceSubgraph H G') (h3 : 3 ≤ Nat.card G'.ConnectedComponent) :
    IsEulerian H := by
  classical
  have hfin_comp : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  let k := Nat.card G'.ConnectedComponent
  have hk3 : 3 ≤ k := h3
  have hk2 : 2 ≤ k := by omega
  let eComp : G'.ConnectedComponent ≃ Fin k :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let C : Fin k → G'.ConnectedComponent := eComp.symm
  have hC_inj : Function.Injective C := eComp.symm.injective
  have hex_v : ∀ i : Fin k,
      ∃ v : H.verts, Sum.inl v ∈ (C i).supp ∧ ¬G'.IsCutVertex (Sum.inl v) := by
    intro i
    by_cases hnt : (C i).supp.Nontrivial
    · obtain ⟨v, _, _, hvC, _, hv_nc, _⟩ :=
        exists_two_noncut_inl_of_isEulerIncidenceSubgraph hG' hnt
      exact ⟨v, hvC, hv_nc⟩
    · obtain ⟨x, hxC⟩ := (C i).nonempty_supp
      rcases x with v | e
      · refine ⟨v, hxC, fun hcut ↦ ?_⟩
        rw [isCutVertex_iff_isCutVertex_induce_supp hxC] at hcut
        obtain ⟨a, b, hav, hbv, _, hforall⟩ :=
          (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support).mp hcut
        have hEq : a = b := by
          apply Subtype.ext
          by_contra hab
          exact hnt ⟨a.1, a.2, b.1, b.2, hab⟩
        subst hEq
        have ha_mem := hforall .nil
        simp only [Walk.support_nil, List.mem_singleton] at ha_mem
        exact hav ha_mem.symm
      · obtain ⟨u, _, _, hu, _, _⟩ := hG'.exists_two_adj_inr e
        have huC : Sum.inl u ∈ (C i).supp := by
          rw [ConnectedComponent.mem_supp_iff] at hxC ⊢
          exact (ConnectedComponent.eq.mpr hu.reachable).trans hxC
        exact False.elim (hnt ⟨Sum.inl u, huC, Sum.inr e, hxC, by simp⟩)
  choose v hv_supp hv_nc using hex_v
  have hv_inj : Function.Injective v := by
    intro i j hEq
    apply hC_inj
    rw [← (ConnectedComponent.mem_supp_iff (C i) (Sum.inl (v i))).mp (hv_supp i),
      ← (ConnectedComponent.mem_supp_iff (C j) (Sum.inl (v j))).mp (hv_supp j), hEq]
  have hreach_iff : ∀ i j : Fin k, G'.Reachable (Sum.inl (v i)) (Sum.inl (v j)) → i = j := by
    intro i j hr
    apply hC_inj
    rw [← (ConnectedComponent.mem_supp_iff (C i) (Sum.inl (v i))).mp (hv_supp i),
      ← (ConnectedComponent.mem_supp_iff (C j) (Sum.inl (v j))).mp (hv_supp j)]
    exact ConnectedComponent.eq.mpr hr
  have hex_edge : ∀ i : Fin k, ∃ e : H.edges, (v i).1 ∈ H.inc e.1 ∧
      (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc e.1 := by
    intro i
    let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only [j] at hval
      rcases Nat.lt_trichotomy (i.1 + 1) k with hlt | heq | hgt
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [heq, Nat.mod_self] at hval; omega
      · omega
    have hvne : (v i).1 ≠ (v j).1 := fun h ↦ hij (hv_inj (Subtype.ext h))
    obtain ⟨e, he, h1, h2⟩ := hH.exists_edge_pair (v i).2 (v j).2 hvne
    exact ⟨⟨e, he⟩, h1, h2⟩
  choose e he₁ he₂ using hex_edge
  have he_inj : Function.Injective e := by
    intro i₁ i₂ hEq
    by_contra hi12
    let j₁ : Fin k := ⟨(i₁.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    let j₂ : Fin k := ⟨(i₂.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hcard_pair : 3 ≤ ({i₁, j₁, i₂, j₂} : Finset (Fin k)).card := by
      have hi₁j₁ : i₁ ≠ j₁ := by
        intro h; have := congrArg Fin.val h; dsimp only [j₁] at this
        rcases Nat.lt_trichotomy (i₁.1 + 1) k with hlt | heq | hgt
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · rw [heq, Nat.mod_self] at this; omega
        · omega
      have hpair1 : ({i₁, j₁} : Finset (Fin k)).card = 2 := Finset.card_pair hi₁j₁
      by_cases hi2_mem : i₂ ∈ ({i₁, j₁} : Finset (Fin k)) <;>
        by_cases hj2_mem : j₂ ∈ ({i₁, j₁} : Finset (Fin k))
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi2_mem hj2_mem
        rcases hi2_mem with rfl | hi2_eq
        · exact hi12 rfl
        · have h1 : i₂.1 = (i₁.1 + 1) % k := congrArg Fin.val hi2_eq
          rcases hj2_mem with hj2_eq | hj2_eq
          · have h2 : (i₂.1 + 1) % k = i₁.1 := congrArg Fin.val hj2_eq
            have hadd : ((i₁.1 + 1) % k + 1) % k = i₁.1 := h1 ▸ h2
            rcases Nat.lt_trichotomy (i₁.1 + 1) k with hlt | heq | hgt
            · rw [Nat.mod_eq_of_lt hlt] at hadd
              have : i₁.1 + 1 + 1 < k ∨ i₁.1 + 1 + 1 = k := by omega
              rcases this with hlt2 | heq2
              · rw [Nat.mod_eq_of_lt hlt2] at hadd; omega
              · rw [heq2, Nat.mod_self] at hadd; omega
            · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hadd; omega
            · omega
          · have h2 : (i₂.1 + 1) % k = (i₁.1 + 1) % k := congrArg Fin.val hj2_eq
            have hmod := h1 ▸ h2
            rcases Nat.lt_trichotomy (i₁.1 + 1) k with hlt | heq | hgt
            · rw [Nat.mod_eq_of_lt hlt] at hmod
              have : i₁.1 + 1 + 1 < k ∨ i₁.1 + 1 + 1 = k := by omega
              rcases this with hlt2 | heq2
              · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
              · rw [heq2, Nat.mod_self] at hmod; omega
            · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · omega
      · calc 3 = #({i₁, j₁} : Finset (Fin k)) + 1 := by omega
          _ = #(insert j₂ {i₁, j₁}) := (Finset.card_insert_of_notMem hj2_mem).symm
          _ ≤ #({i₁, j₁, i₂, j₂} : Finset (Fin k)) := Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      · calc 3 = #({i₁, j₁} : Finset (Fin k)) + 1 := by omega
          _ = #(insert i₂ {i₁, j₁}) := (Finset.card_insert_of_notMem hi2_mem).symm
          _ ≤ #({i₁, j₁, i₂, j₂} : Finset (Fin k)) := Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      · calc 3 = #({i₁, j₁} : Finset (Fin k)) + 1 := by omega
          _ = #(insert i₂ {i₁, j₁}) := (Finset.card_insert_of_notMem hi2_mem).symm
          _ ≤ #({i₁, j₁, i₂, j₂} : Finset (Fin k)) := Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    have hsub_inc :
        ({i₁, j₁, i₂, j₂} : Finset (Fin k)).image (fun r ↦ (v r).1) ⊆ H.inc (e i₁).1 := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h | h
      · rw [h]; exact he₁ i₁
      · rw [h]; exact he₂ i₁
      · rw [h, hEq]; exact he₁ i₂
      · rw [h, hEq]; exact he₂ i₂
    have h3_img : 3 ≤ #(Finset.image (fun r ↦ (v r).1) {i₁, j₁, i₂, j₂}) := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hv_inj (Subtype.ext h))]
      exact hcard_pair
    have hinc_card : #(H.inc (e i₁).1) = 3 := hH.isUniform (e i₁).1 (e i₁).2
    have hsub_eq : Finset.image (fun r ↦ (v r).1) {i₁, j₁, i₂, j₂} = H.inc (e i₁).1 :=
      Finset.eq_of_subset_of_card_le hsub_inc (by omega)
    obtain ⟨w₁, w₂, hw12, hw₁_adj, hw₂_adj, _⟩ := hG'.exists_two_adj_inr (e i₁)
    have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
    have hw₁_mem : w₁.1 ∈ H.inc (e i₁).1 := (H.leviGraph_adj_inl_inr w₁ (e i₁)).mp (hG''.1 hw₁_adj)
    have hw₂_mem : w₂.1 ∈ H.inc (e i₁).1 := (H.leviGraph_adj_inl_inr w₂ (e i₁)).mp (hG''.1 hw₂_adj)
    rw [← hsub_eq, Finset.mem_image] at hw₁_mem hw₂_mem
    obtain ⟨r₁, _, hr₁⟩ := hw₁_mem
    obtain ⟨r₂, _, hr₂⟩ := hw₂_mem
    have hr12 : r₁ = r₂ := by
      apply hreach_iff r₁ r₂
      have hw1_eq : v r₁ = w₁ := Subtype.ext hr₁
      have hw2_eq : v r₂ = w₂ := Subtype.ext hr₂
      rw [hw1_eq, hw2_eq]
      exact hw₁_adj.reachable.trans hw₂_adj.symm.reachable
    exact hw12 (Subtype.ext (hr₁.symm.trans (hr12 ▸ hr₂)))
  let c := bipartiteCycle hk2 v e he₁ he₂
  have hc_int : IsInterchangingCycle H G' c := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk2 v e hv_inj he_inj he₁ he₂]
    intro i
    let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro hEq; have hval := congrArg Fin.val hEq; dsimp only [j] at hval
      rcases Nat.lt_trichotomy (i.1 + 1) k with hlt | heq | hgt
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [heq, Nat.mod_self] at hval; omega
      · omega
    have hnot : ¬G'.Reachable (Sum.inl (v i)) (Sum.inl (v j)) :=
      fun hr ↦ hij (hreach_iff i j hr)
    exact hG'.adj_xor_adj_of_not_reachable hH.isUniform (e i) (he₁ i) (he₂ i) hnot
  have hc_distinct : ∀ v₁ v₂ : H.verts, Sum.inl v₁ ∈ c.support → Sum.inl v₂ ∈ c.support →
      G'.Reachable (Sum.inl v₁) (Sum.inl v₂) → v₁ = v₂ := by
    intro u₁ u₂ hu₁ hu₂ hr
    obtain ⟨i₁, rfl⟩ := (mem_bipartiteCycle_support_inl_iff hk2 v e he₁ he₂ u₁).mp hu₁
    obtain ⟨i₂, rfl⟩ := (mem_bipartiteCycle_support_inl_iff hk2 v e he₁ he₂ u₂).mp hu₂
    exact congrArg v (hreach_iff i₁ i₂ hr)
  have hc_nc : ∀ w : H.verts, Sum.inl w ∈ c.support → ¬G'.IsCutVertex (Sum.inl w) := by
    intro w hw
    obtain ⟨i, rfl⟩ := (mem_bipartiteCycle_support_inl_iff hk2 v e he₁ he₂ w).mp hw
    exact hv_nc i
  have hc_cov : ∀ Comp : G'.ConnectedComponent, Comp.supp.Nontrivial →
      ∃ w : H.verts, Sum.inl w ∈ c.support ∧ Sum.inl w ∈ Comp.supp := by
    intro Comp _
    let i := eComp Comp
    refine ⟨v i, (mem_bipartiteCycle_support_inl_iff hk2 v e he₁ he₂ (v i)).mpr ⟨i, rfl⟩, ?_⟩
    simpa [C, i] using hv_supp i
  exact (isEulerian_of_noncut_inl_covers hG' hc_int hc_distinct hc_nc hc_cov).2

/-- **Corollary `cor:3comps`.** If `H` is a covering `3`-hypergraph and `F` is an Euler family
such that `correspondingGraph H F` has at least three connected components, then `H` is eulerian. -/
theorem isEulerian_of_three_le_ncard_connectedComponent {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (F : EulerFamily H)
    (h3 : 3 ≤ Nat.card (correspondingGraph H F).ConnectedComponent) : IsEulerian H :=
  isEulerian_of_three_le_ncard_connectedComponent_subgraph hH
    (isEulerIncidenceSubgraph_correspondingGraph F) h3

/-- **Corollary `lem:isolated` (Part 1a: size `= 2`).** If `H` is a non-eulerian covering
`3`-hypergraph and `F` is a minimum Euler family of `H`, then `F.size = 2`. -/
theorem eulerFamily_size_eq_two {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H) :
    F.size = 2 := by
  have h2_le_size : 2 ≤ F.size := by
    by_contra hlt
    have hle1 : F.size ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hne : H.edges = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨i, _⟩ := F.covers_edges e he
        have hi := i.isLt
        omega
      exact hnot ((isEulerian_iff).mpr (Or.inl hne))
    · exact hnot ((isEulerian_iff).mpr (Or.inr (F.exists_eulerTour_of_size_one h1)))
  have hcomp_le2 : Nat.card (correspondingGraph H F).ConnectedComponent ≤ 2 := by
    by_contra h3
    exact hnot (isEulerian_of_three_le_ncard_connectedComponent hH F (by omega))
  have hnt_le : nonTrivialCompCount (correspondingGraph H F) ≤
      Nat.card (correspondingGraph H F).ConnectedComponent := by
    rw [nonTrivialCompCount_def]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hnt_eq := nonTrivialCompCount_correspondingGraph F
  omega

/-- **Corollary `lem:isolated` (Part 1b: component count `= 2`).** Under the hypotheses of
`eulerFamily_size_eq_two`, `correspondingGraph H F` has exactly two connected components. -/
theorem eulerFamily_ncard_connectedComponent_eq_two {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H) :
    Nat.card (correspondingGraph H F).ConnectedComponent = 2 := by
  have hsz := eulerFamily_size_eq_two hH hnot F
  have hcomp_le2 : Nat.card (correspondingGraph H F).ConnectedComponent ≤ 2 := by
    by_contra h3
    exact hnot (isEulerian_of_three_le_ncard_connectedComponent hH F (by omega))
  have hnt_le : nonTrivialCompCount (correspondingGraph H F) ≤
      Nat.card (correspondingGraph H F).ConnectedComponent := by
    rw [nonTrivialCompCount_def]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [nonTrivialCompCount_correspondingGraph F, hsz] at hnt_le
  omega

/-- **Corollary `lem:isolated` (Part 1c: all components nontrivial).** Every connected component
of `correspondingGraph H F` for an Euler family `F` of a non-eulerian covering `3`-hypergraph is
nontrivial. -/
theorem eulerFamily_comp_nontrivial {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (C : (correspondingGraph H F).ConnectedComponent) :
    C.supp.Nontrivial := by
  classical
  have hfin : Fintype (correspondingGraph H F).ConnectedComponent := Fintype.ofFinite _
  have hcard_comp := eulerFamily_ncard_connectedComponent_eq_two hH hnot F
  have hsz := eulerFamily_size_eq_two hH hnot F
  have hnt_eq :
      Fintype.card { C : (correspondingGraph H F).ConnectedComponent // C.supp.Nontrivial } =
        Fintype.card (correspondingGraph H F).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← nonTrivialCompCount_def, nonTrivialCompCount_correspondingGraph F, hsz, hcard_comp]
  have hsub : (Finset.univ.filter fun K : (correspondingGraph H F).ConnectedComponent ↦
      K.supp.Nontrivial) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [Finset.card_univ, ← Fintype.card_subtype, hnt_eq]
  have hmem : C ∈ Finset.univ.filter fun K : (correspondingGraph H F).ConnectedComponent ↦
      K.supp.Nontrivial := by
    rw [hsub]; exact Finset.mem_univ C
  exact (Finset.mem_filter.mp hmem).2

/-- **Corollary `lem:isolated` (Part 1d: no isolated vertices).** Under the hypotheses of
`eulerFamily_size_eq_two`, `correspondingGraph H F` has no isolated vertices. -/
theorem eulerFamily_not_isolated {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (x : H.verts ⊕ H.edges) :
    ((correspondingGraph H F).neighborSet x).Nonempty := by
  let C := (correspondingGraph H F).connectedComponentMk x
  have hnt := eulerFamily_comp_nontrivial hH hnot F C
  obtain ⟨y, hyC, hxy⟩ := hnt.exists_ne x
  exact exists_adj_of_reachable_ne (C.reachable_of_mem_supp rfl hyC) hxy.symm

/-- **Corollary `lem:isolated` (Part 1e: every `v`-vertex has degree `≥ 2`).** Every `v`-vertex
has at least two neighbors in `correspondingGraph H F`. -/
theorem eulerFamily_two_le_ncard_neighborSet_inl {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H) (v : H.verts) :
    2 ≤ ((correspondingGraph H F).neighborSet (Sum.inl v)).ncard := by
  obtain ⟨y, hy⟩ := eulerFamily_not_isolated hH hnot F (Sum.inl v)
  have hG' := isEulerIncidenceSubgraph_correspondingGraph F
  exact two_le_ncard_neighborSet_of_adj hG'.even_ncard_neighborSet hy

/-- **Corollary `lem:isolated` (Part 2).** If `H` is a non-eulerian covering `3`-hypergraph,
`F` is a minimum Euler family of `H`, and `c` is an `F`-interchanging cycle of `H.leviGraph`, then
`graphSymmDiff (correspondingGraph H F) (walkGraph c)` corresponds to a minimum Euler family `F'`
of `H`. -/
theorem exists_minimumEulerFamily_graphSymmDiff {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F) {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}
    (hc : IsInterchangingCycle H (correspondingGraph H F) c) :
    ∃ F' : EulerFamily H,
      correspondingGraph H F' = graphSymmDiff (correspondingGraph H F) (walkGraph c) ∧
      IsMinimumEulerFamily H F' := by
  obtain ⟨F', hGF', _⟩ := exists_eulerFamily_graphSymmDiff F hc
  have hFsize := eulerFamily_size_eq_two hH hnot F
  have hcomp_le2 : Nat.card (correspondingGraph H F').ConnectedComponent ≤ 2 := by
    by_contra h3
    exact hnot (isEulerian_of_three_le_ncard_connectedComponent hH F' (by omega))
  have hnt_le : nonTrivialCompCount (correspondingGraph H F') ≤
      Nat.card (correspondingGraph H F').ConnectedComponent := by
    rw [nonTrivialCompCount_def]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [nonTrivialCompCount_correspondingGraph F'] at hnt_le
  have hle_F' : F.size ≤ F'.size := (isMinimumEulerFamily_iff.mp hF) F'
  have hF'_eq : F'.size = F.size := by omega
  refine ⟨F', hGF', isMinimumEulerFamily_iff.mpr fun F'' ↦
    hF'_eq ▸ (isMinimumEulerFamily_iff.mp hF) F''⟩

/-- **Corollary `lem:isolated` (Part 3).** For a minimum Euler family `F` of a non-eulerian
covering `3`-hypergraph `H`, there is no `F`-diminishing cycle in `H.leviGraph`. -/
theorem not_isDiminishingCycle_of_isMinimumEulerFamily {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F) {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u} :
    ¬IsDiminishingCycle H (correspondingGraph H F) c := by
  rw [isDiminishingCycle_iff]
  rintro ⟨hc, hlt⟩
  obtain ⟨F', hGF', _⟩ := exists_minimumEulerFamily_graphSymmDiff hH hnot F hF hc
  have h1 :
      F'.size = nonTrivialCompCount (graphSymmDiff (correspondingGraph H F) (walkGraph c)) := by
    rw [← hGF', nonTrivialCompCount_correspondingGraph F']
  have h2 : F.size = nonTrivialCompCount (correspondingGraph H F) :=
    (nonTrivialCompCount_correspondingGraph F).symm
  have hle : F.size ≤ F'.size := (isMinimumEulerFamily_iff.mp hF) F'
  omega

/-- **Corollary `lem:isolated` (extremal degree form).** If `F` minimizes
`((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard` among all minimum Euler families,
there is no `F`-interchanging cycle `c` strictly decreasing this degree. -/
theorem not_isInterchangingCycle_ncard_lt {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F) {v₀ : H.verts}
    (hmin : ∀ F' : EulerFamily H, IsMinimumEulerFamily H F' →
      ((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard)
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}
    (hc : IsInterchangingCycle H (correspondingGraph H F) c) :
    ¬((graphSymmDiff (correspondingGraph H F) (walkGraph c)).neighborSet (Sum.inl v₀)).ncard <
        ((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard := by
  intro hlt
  obtain ⟨F', hGF', hF'⟩ := exists_minimumEulerFamily_graphSymmDiff hH hnot F hF hc
  have hle := hmin F' hF'
  rw [hGF'] at hle
  omega

end ThreeCompsAndIsolated

end Papers.arxiv_2101_04561

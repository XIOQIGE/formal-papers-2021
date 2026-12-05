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

import PaperLib.Combinatorics.Graph.Eulerian
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Incidence-Graph Characterization of Euler Families and Interchanging Cycles

This module formalizes the incidence-graph characterization of quasi-eulerian and eulerian
hypergraphs and the interchanging-cycle invariance lemma from Mateja Šajna and Andrew Wagner,
"Covering hypergraphs are eulerian" (`arXiv:2101.04561v1`), proven completely under standard Lean
axioms via `PaperLib.Combinatorics.Graph.Eulerian`.

## Main declarations

- `isEulerIncidenceSubgraph_correspondingGraph`: the subgraph `G_F = correspondingGraph H F`
  associated with any Euler family `F` of `H` is an Euler incidence subgraph of `H.leviGraph`.
- `nonTrivialCompCount_correspondingGraph`: the number of nontrivial connected components of
  `correspondingGraph H F` equals `F.size`.
- `exists_eulerFamily_of_isEulerIncidenceSubgraph`: every `G'` satisfying
  `IsEulerIncidenceSubgraph H G'` arises as `correspondingGraph H F` for an Euler family `F` with
  `F.size = nonTrivialCompCount G'`.
- `isQuasiEulerian_iff_exists_isEulerIncidenceSubgraph`: characterization of quasi-eulerian
  hypergraphs via Euler incidence subgraphs.
- `isEulerian_iff_exists_isEulerIncidenceSubgraph`: characterization of eulerian hypergraphs via
  Euler incidence subgraphs having at most one nontrivial connected component.
- `isEulerIncidenceSubgraph_graphSymmDiff`, `exists_eulerFamily_graphSymmDiff`: if `c` is an
  `F`-interchanging cycle in `H.leviGraph`, then `graphSymmDiff (correspondingGraph H F)`
  `(walkGraph c)` is an Euler incidence subgraph and corresponds to a new Euler family `F'`.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.1 (``):
    - `` (L134–140):
      `isQuasiEulerian_iff_exists_isEulerIncidenceSubgraph`,
      `isEulerian_iff_exists_isEulerIncidenceSubgraph`,
      `isEulerIncidenceSubgraph_correspondingGraph`, `nonTrivialCompCount_correspondingGraph`,
      `exists_eulerFamily_of_isEulerIncidenceSubgraph`.
    - `` (L162–168): `isEulerIncidenceSubgraph_graphSymmDiff`,
      `exists_eulerFamily_graphSymmDiff`.
-/

public section

open Set
open scoped Finset Graph symmDiff Sym2

namespace Papers.arxiv_2101_04561

section IncidencePairLemmas

variable {V E : Type*} {H : MultiHypergraph V E}

private lemma setOf_walkIncidencePairs_eq_empty_of_notMem {u v : V} {W : HyperWalk H u v}
    {e : E} (he : e ∉ W.edges) : {z : V | (z, e) ∈ walkIncidencePairs W} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun hz ↦ he (mem_walkIncidencePairs_implies hz).1

private lemma exists_pair_setOf_walkIncidencePairs_of_mem {u v : V} {W : HyperWalk H u v}
    (hW : W.IsTrail) {e : E} (he : e ∈ W.edges) :
    ∃ x y : V, x ≠ y ∧ x ∈ H.inc e ∧ y ∈ H.inc e ∧
      {z : V | (z, e) ∈ walkIncidencePairs W} = {x, y} := by
  induction W with
  | nil _ => simp at he
  | @cons u' v' w' e' he' hu' hv' hne' rest ih =>
    simp only [HyperWalk.isTrail_iff, HyperWalk.edges_cons, List.nodup_cons,
      List.mem_cons] at hW he
    rcases he with heq | he
    · rw [heq]
      refine ⟨u', v', hne', hu', hv', ?_⟩
      have hemp := setOf_walkIncidencePairs_eq_empty_of_notMem (W := rest) hW.1
      ext z
      have hz_not : (z, e') ∉ walkIncidencePairs rest :=
        fun hz ↦ Set.eq_empty_iff_forall_notMem.mp hemp z hz
      simp only [Set.mem_ofPred_eq, walkIncidencePairs_cons, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      tauto
    · have hne_e : e ≠ e' := fun hEq ↦ hW.1 (hEq ▸ he)
      obtain ⟨x, y, hxy, hx, hy, hset⟩ := ih (HyperWalk.isTrail_iff.mpr hW.2) he
      refine ⟨x, y, hxy, hx, hy, ?_⟩
      rw [← hset]
      ext z
      simp only [Set.mem_ofPred_eq, walkIncidencePairs_cons, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      tauto

private lemma ncard_verts_walkIncidencePairs_eq_two {u v : V} {W : HyperWalk H u v}
    (hW : W.IsTrail) {e : H.edges} (he : e.1 ∈ W.edges) :
    {z : H.verts | (z.1, e.1) ∈ walkIncidencePairs W}.ncard = 2 := by
  obtain ⟨x, y, hxy, hx, hy, hset⟩ := exists_pair_setOf_walkIncidencePairs_of_mem hW he
  have hsub : {z : H.verts | (z.1, e.1) ∈ walkIncidencePairs W} =
      ({⟨x, H.inc_subset_verts e.2 hx⟩, ⟨y, H.inc_subset_verts e.2 hy⟩} : Set H.verts) := by
    ext z
    have hz : (z.1, e.1) ∈ walkIncidencePairs W ↔ z.1 ∈ ({x, y} : Set V) := by
      rw [← hset]; rfl
    simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff] using hz
  rw [hsub]
  exact Set.ncard_pair (fun hEq ↦ hxy (congrArg Subtype.val hEq))

private lemma even_ncard_edges_walkIncidencePairs_iff {u w : V} (W : HyperWalk H u w)
    (hW : W.IsTrail) (x : V) :
    Even {e : E | (x, e) ∈ walkIncidencePairs W}.ncard ↔ (u ≠ w → x ≠ u ∧ x ≠ w) := by
  classical
  induction W with
  | nil hu => simp [walkIncidencePairs_nil]
  | @cons u' v' w' e' he' hu' hv' hne' rest ih =>
    simp only [HyperWalk.isTrail_iff, HyperWalk.edges_cons, List.nodup_cons] at hW
    have h_ih := ih (HyperWalk.isTrail_iff.mpr hW.2)
    have he'_not : e' ∉ {e : E | (x, e) ∈ walkIncidencePairs rest} :=
      fun hmem ↦ hW.1 (mem_walkIncidencePairs_implies hmem).1
    have hfin : {e : E | (x, e) ∈ walkIncidencePairs rest}.Finite :=
      rest.edges.finite_toSet.subset fun _ he ↦ (mem_walkIncidencePairs_implies he).1
    by_cases hxuv : x = u' ∨ x = v'
    · have hset :
          {e : E | (x, e) ∈ walkIncidencePairs (HyperWalk.cons e' he' hu' hv' hne' rest)} =
            insert e' {e : E | (x, e) ∈ walkIncidencePairs rest} := by
        ext e
        simp only [Set.mem_ofPred_eq, walkIncidencePairs_cons, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.mk.injEq]
        tauto
      rw [hset, Set.ncard_insert_of_notMem he'_not hfin, Nat.even_add_one, h_ih]
      rcases hxuv with hxu | hxv
      · rw [hxu]
        by_cases huw : u' = w'
        · subst huw; simp [hne'.symm]
        · simp [hne', huw]
      · rw [hxv]
        by_cases hvw : v' = w'
        · subst hvw; simp [hne']
        · by_cases huw : u' = w' <;> simp [hvw, huw, hne'.symm]
    · have hset :
          {e : E | (x, e) ∈ walkIncidencePairs (HyperWalk.cons e' he' hu' hv' hne' rest)} =
            {e : E | (x, e) ∈ walkIncidencePairs rest} := by
        ext e
        simp only [Set.mem_ofPred_eq, walkIncidencePairs_cons, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.mk.injEq]
        tauto
      rw [hset, h_ih]
      have hxu : x ≠ u' := fun h ↦ hxuv (Or.inl h)
      have hxv : x ≠ v' := fun h ↦ hxuv (Or.inr h)
      by_cases hxw : x = w'
      · subst hxw; simp [hxu.symm, hxv.symm]
      · simp [hxu, hxv, hxw]

private lemma even_ncard_edges_walkIncidencePairs_self {u : V} (W : HyperWalk H u u)
    (hW : W.IsTrail) (x : V) : Even {e : E | (x, e) ∈ walkIncidencePairs W}.ncard :=
  (even_ncard_edges_walkIncidencePairs_iff W hW x).mpr (fun h ↦ False.elim (h rfl))

/-- For any Euler family `F` of `H`, its corresponding incidence subgraph `correspondingGraph H F`
is an Euler incidence subgraph of `H.leviGraph`. -/
theorem isEulerIncidenceSubgraph_correspondingGraph {H : MultiHypergraph V E}
    (F : EulerFamily H) : IsEulerIncidenceSubgraph H (correspondingGraph H F) := by
  classical
  rw [isEulerIncidenceSubgraph_iff]
  refine ⟨correspondingGraph_le_leviGraph H F, fun e ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := F.covers_edges e.1 e.2
    have hnb : (correspondingGraph H F).neighborSet (Sum.inr e) =
        Sum.inl '' {z : H.verts | (z.1, e.1) ∈ walkIncidencePairs (F.comp i₀).2} := by
      ext x
      rcases x with z | f
      · simp only [SimpleGraph.mem_neighborSet, correspondingGraph_adj_inr_inl, Set.mem_image,
          Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_right]
        refine ⟨?_, fun h ↦ ⟨i₀, h⟩⟩
        rintro ⟨j, hj⟩
        by_cases hji : j = i₀
        · exact hji ▸ hj
        · exact False.elim (Finset.disjoint_left.mp (F.pairwise_edgeDisjoint hji)
            (HyperWalk.mem_edgeFinset_iff.mpr (mem_walkIncidencePairs_implies hj).1)
            (HyperWalk.mem_edgeFinset_iff.mpr hi₀))
      · simp
    rw [hnb, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact ncard_verts_walkIncidencePairs_eq_two
      (HyperWalk.isClosedTrail_iff.mp (F.isClosedTrail i₀)).1 hi₀
  · let S : Fin F.size → Finset H.edges := fun i ↦
      Finset.univ.filter fun e : H.edges ↦ (v.1, e.1) ∈ walkIncidencePairs (F.comp i).2
    have hnb : (correspondingGraph H F).neighborSet (Sum.inl v) =
        Sum.inr '' ((Finset.univ.biUnion S : Finset H.edges) : Set H.edges) := by
      ext x
      rcases x with w | e <;> simp [S]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin F.size)) S := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hei hej
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hei hej
      exact Finset.disjoint_left.mp (F.pairwise_edgeDisjoint hij)
        (HyperWalk.mem_edgeFinset_iff.mpr (mem_walkIncidencePairs_implies hei).1)
        (HyperWalk.mem_edgeFinset_iff.mpr (mem_walkIncidencePairs_implies hej).1)
    rw [hnb, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
      Finset.card_biUnion hdisj]
    refine Finset.sum_induction _ (fun n ↦ Even n) (fun _ _ ha hb ↦ ha.add hb) Even.zero
      fun i _ ↦ ?_
    have heven := even_ncard_edges_walkIncidencePairs_self (F.comp i).2
      (HyperWalk.isClosedTrail_iff.mp (F.isClosedTrail i)).1 v.1
    have hsub : {e : E | (v.1, e) ∈ walkIncidencePairs (F.comp i).2} =
        Subtype.val '' ((S i : Finset H.edges) : Set H.edges) := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      exact ⟨fun he ↦ ⟨⟨e, HyperWalk.mem_hyperedges_of_mem_edges
          (mem_walkIncidencePairs_implies he).1⟩, he, rfl⟩,
        fun ⟨⟨_, _⟩, he', h⟩ ↦ h ▸ he'⟩
    rw [hsub, Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_coe_finset] at heven
    exact heven

end IncidencePairLemmas

section ComponentCorrespondence

variable {V E : Type*}

private def inFamilyComp {H : MultiHypergraph V E} (F : EulerFamily H) (i : Fin F.size) :
    H.verts ⊕ H.edges → Prop
  | Sum.inl v => v.1 ∈ (F.comp i).2.anchors
  | Sum.inr e => e.1 ∈ (F.comp i).2.edges

private lemma reachable_of_walkIncidencePairs_subset {H : MultiHypergraph V E}
    (F : EulerFamily H) (i : Fin F.size) {a b : V} (W : HyperWalk H a b)
    (hsub : walkIncidencePairs W ⊆ walkIncidencePairs (F.comp i).2) :
    (∀ x ∈ W.anchors, ∃ hx : x ∈ H.verts,
      (correspondingGraph H F).Reachable (Sum.inl ⟨a, W.start_mem⟩) (Sum.inl ⟨x, hx⟩)) ∧
    (∀ e ∈ W.edges, ∃ he : e ∈ H.edges,
      (correspondingGraph H F).Reachable (Sum.inl ⟨a, W.start_mem⟩) (Sum.inr ⟨e, he⟩)) := by
  induction W with
  | nil ha =>
    refine ⟨fun x hx ↦ ?_, fun e he ↦ by simp at he⟩
    simp only [HyperWalk.anchors_nil, List.mem_singleton] at hx
    subst hx; exact ⟨ha, SimpleGraph.Reachable.rfl⟩
  | @cons a' b' c' e' he' ha' hb' hne' rest ih =>
    have ha'V : a' ∈ H.verts := H.inc_subset_verts he' ha'
    have hb'V : b' ∈ H.verts := H.inc_subset_verts he' hb'
    have hadj₁ : (correspondingGraph H F).Adj (Sum.inl ⟨a', ha'V⟩) (Sum.inr ⟨e', he'⟩) :=
      (correspondingGraph_adj_inl_inr ..).mpr ⟨i, hsub (by simp [walkIncidencePairs_cons])⟩
    have hadj₂ : (correspondingGraph H F).Adj (Sum.inr ⟨e', he'⟩) (Sum.inl ⟨b', hb'V⟩) :=
      (correspondingGraph_adj_inr_inl ..).mpr ⟨i, hsub (by simp [walkIncidencePairs_cons])⟩
    have hreach_b := hadj₁.reachable.trans hadj₂.reachable
    obtain ⟨ihA, ihE⟩ := ih fun p hp ↦ hsub (by simp [walkIncidencePairs_cons, hp])
    refine ⟨fun x hx ↦ ?_, fun e he ↦ ?_⟩
    · simp only [HyperWalk.anchors_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨ha'V, SimpleGraph.Reachable.rfl⟩
      · exact ⟨(ihA x hx).1, hreach_b.trans (ihA x hx).2⟩
    · simp only [HyperWalk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨he', hadj₁.reachable⟩
      · exact ⟨(ihE e he).1, hreach_b.trans (ihE e he).2⟩

private lemma inFamilyComp_of_adj {H : MultiHypergraph V E} (F : EulerFamily H) (i : Fin F.size)
    {x y : H.verts ⊕ H.edges} (hx : inFamilyComp F i x)
    (hadj : (correspondingGraph H F).Adj x y) : inFamilyComp F i y := by
  rcases x with v | e <;> rcases y with w | f
  · exact False.elim ((not_correspondingGraph_adj_inl_inl H F v w) hadj)
  · obtain ⟨j, hj⟩ := (correspondingGraph_adj_inl_inr H F v f).mp hadj
    obtain ⟨hfj, hvj, _⟩ := mem_walkIncidencePairs_implies hj
    have hij : j = i := by_contra fun hne ↦ Finset.disjoint_left.mp
      (F.pairwise_anchorDisjoint hne) (HyperWalk.mem_anchorFinset_iff.mpr hvj)
      (HyperWalk.mem_anchorFinset_iff.mpr hx)
    exact hij ▸ hfj
  · obtain ⟨j, hj⟩ := (correspondingGraph_adj_inr_inl H F e w).mp hadj
    obtain ⟨hej, hwj, _⟩ := mem_walkIncidencePairs_implies hj
    have hij : j = i := by_contra fun hne ↦ Finset.disjoint_left.mp
      (F.pairwise_edgeDisjoint hne) (HyperWalk.mem_edgeFinset_iff.mpr hej)
      (HyperWalk.mem_edgeFinset_iff.mpr hx)
    exact hij ▸ hwj
  · exact False.elim ((not_correspondingGraph_adj_inr_inr H F e f) hadj)

private lemma inFamilyComp_of_reachable {H : MultiHypergraph V E} (F : EulerFamily H)
    (i : Fin F.size) {x y : H.verts ⊕ H.edges} (hx : inFamilyComp F i x)
    (hreach : (correspondingGraph H F).Reachable x y) : inFamilyComp F i y := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hx
  | @cons _ _ _ hadj _ ih => exact ih (inFamilyComp_of_adj F i hx hadj)

private lemma reachable_start_iff_inFamilyComp {H : MultiHypergraph V E} (F : EulerFamily H)
    (i : Fin F.size) (y : H.verts ⊕ H.edges) :
    (correspondingGraph H F).Reachable
        (Sum.inl ⟨(F.comp i).1, (F.comp i).2.start_mem⟩) y ↔ inFamilyComp F i y := by
  constructor
  · exact inFamilyComp_of_reachable F i (HyperWalk.start_mem_anchors (F.comp i).2)
  · intro hy
    obtain ⟨hA, hE⟩ := reachable_of_walkIncidencePairs_subset F i (F.comp i).2 Subset.rfl
    rcases y with v | e
    · exact (hA v.1 hy).2
    · exact (hE e.1 hy).2

private lemma comp_nontrivial {H : MultiHypergraph V E} (F : EulerFamily H) (i : Fin F.size) :
    ((correspondingGraph H F).connectedComponentMk
      (Sum.inl ⟨(F.comp i).1, (F.comp i).2.start_mem⟩)).supp.Nontrivial := by
  have hlen : 2 ≤ (F.comp i).2.length := (HyperWalk.isClosedTrail_iff.mp (F.isClosedTrail i)).2
  cases hW : (F.comp i).2 with
  | nil hu => rw [hW] at hlen; simp at hlen
  | cons e he hu hv hne rest =>
    have hreach : (correspondingGraph H F).Reachable
        (Sum.inl ⟨(F.comp i).1, (F.comp i).2.start_mem⟩) (Sum.inr ⟨e, he⟩) :=
      (reachable_start_iff_inFamilyComp F i (Sum.inr ⟨e, he⟩)).mpr
        (by change e ∈ (F.comp i).2.edges; rw [hW]; simp)
    exact ⟨Sum.inl ⟨(F.comp i).1, (F.comp i).2.start_mem⟩,
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem, Sum.inr ⟨e, he⟩,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.sound hreach.symm),
      Sum.inl_ne_inr⟩

/-- The number of nontrivial connected components of `correspondingGraph H F` equals `F.size`. -/
theorem nonTrivialCompCount_correspondingGraph {H : MultiHypergraph V E} (F : EulerFamily H) :
    nonTrivialCompCount (correspondingGraph H F) = F.size := by
  let G' := correspondingGraph H F
  let φ : Fin F.size → { C : G'.ConnectedComponent // C.supp.Nontrivial } := fun i ↦
    ⟨G'.connectedComponentMk (Sum.inl ⟨(F.comp i).1, (F.comp i).2.start_mem⟩),
      comp_nontrivial F i⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨C, hnt⟩ ↦ ?_⟩
    · have hmem : Sum.inl ⟨(F.comp i).1, (F.comp i).2.start_mem⟩ ∈ (φ j).1.supp :=
        hij ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hreach : G'.Reachable
          (Sum.inl ⟨(F.comp j).1, (F.comp j).2.start_mem⟩)
          (Sum.inl ⟨(F.comp i).1, (F.comp i).2.start_mem⟩) :=
        (SimpleGraph.ConnectedComponent.exact
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hmem)).symm
      have hanc : (F.comp i).1 ∈ (F.comp j).2.anchors :=
        (reachable_start_iff_inFamilyComp F j _).mp hreach
      exact by_contra fun hne ↦ Finset.disjoint_left.mp (F.pairwise_anchorDisjoint hne)
        (HyperWalk.mem_anchorFinset_iff.mpr (HyperWalk.start_mem_anchors (F.comp i).2))
        (HyperWalk.mem_anchorFinset_iff.mpr hanc)
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      obtain ⟨z, hadj⟩ := (C.reachable_of_mem_supp hx hy).nonempty_neighborSet_left hxy
      have hin : ∃ i : Fin F.size, inFamilyComp F i x := by
        rcases x with v | e <;> rcases z with w | f
        · exact False.elim ((not_correspondingGraph_adj_inl_inl H F v w) hadj)
        · obtain ⟨i, hi⟩ := (correspondingGraph_adj_inl_inr H F v f).mp hadj
          exact ⟨i, (mem_walkIncidencePairs_implies hi).2.1⟩
        · obtain ⟨i, hi⟩ := (correspondingGraph_adj_inr_inl H F e w).mp hadj
          exact ⟨i, (mem_walkIncidencePairs_implies hi).1⟩
        · exact False.elim ((not_correspondingGraph_adj_inr_inr H F e f) hadj)
      obtain ⟨i, hix⟩ := hin
      have hreach_i := (reachable_start_iff_inFamilyComp F i x).mpr hix
      exact ⟨i, Subtype.ext (C.eq_of_common_vertex hx
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (SimpleGraph.ConnectedComponent.sound hreach_i.symm))).symm⟩
  rw [nonTrivialCompCount_def, ← Nat.card_fin F.size]
  exact Nat.card_congr (Equiv.ofBijective φ hbij).symm

end ComponentCorrespondence

section Reconstruction

variable {V E : Type*}

private lemma neighborSet_inr_eq_pair {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {e : H.edges} {x y : H.verts} (hx : G'.Adj (Sum.inl x) (Sum.inr e))
    (hy : G'.Adj (Sum.inl y) (Sum.inr e)) (hxy : x ≠ y) :
    ({Sum.inl x, Sum.inl y} : Set (H.verts ⊕ H.edges)) = G'.neighborSet (Sum.inr e) := by
  have hsub : ({Sum.inl x, Sum.inl y} : Set (H.verts ⊕ H.edges)) ⊆
      G'.neighborSet (Sum.inr e) := by
    rintro z (rfl | rfl) <;> exact SimpleGraph.adj_symm _ (by assumption)
  exact Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_pair (fun h ↦ hxy (Sum.inl.inj h)),
      (isEulerIncidenceSubgraph_iff.mp hG').2.1])
    (Set.toFinite _)

private def eulerMultigraph (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) (hG' : IsEulerIncidenceSubgraph H G') :
    Graph H.verts H.edges where
  vertexSet := Set.univ
  IsLink e x y := G'.Adj (Sum.inl x) (Sum.inr e) ∧ G'.Adj (Sum.inl y) (Sum.inr e) ∧ x ≠ y
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ ⟨hx, hy, hne⟩ ↦ ⟨hy, hx, hne.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink {e x y v w} hxy hvw := by
    have heq := neighborSet_inr_eq_pair hG' hvw.1 hvw.2.1 hvw.2.2
    have hx_mem : (Sum.inl x : H.verts ⊕ H.edges) ∈ G'.neighborSet (Sum.inr e) := hxy.1.symm
    rw [← heq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem
    exact hx_mem.imp Sum.inl.inj Sum.inl.inj
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ e⟩
    have hG := isEulerIncidenceSubgraph_iff.mp hG'
    obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp (hG.2.1 e)
    have ha_adj : G'.Adj (Sum.inr e) a :=
      (hset ▸ Set.mem_insert a {b} : a ∈ G'.neighborSet (Sum.inr e))
    have hb_adj : G'.Adj (Sum.inr e) b :=
      (hset ▸ Set.mem_insert_of_mem a (Set.mem_singleton b) : b ∈ G'.neighborSet (Sum.inr e))
    rcases a with x | e₁
    · rcases b with y | e₂
      · exact ⟨x, y, ha_adj.symm, hb_adj.symm, fun hEq ↦ hab (congrArg Sum.inl hEq)⟩
      · exact False.elim ((H.not_leviGraph_adj_inr_inr e e₂) (hG.1 hb_adj))
    · exact False.elim ((H.not_leviGraph_adj_inr_inr e e₁) (hG.1 ha_adj))
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma eulerMultigraph_isLink_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {e : H.edges} {x y : H.verts} :
    (eulerMultigraph H G' hG').IsLink e x y ↔
      G'.Adj (Sum.inl x) (Sum.inr e) ∧ G'.Adj (Sum.inl y) (Sum.inr e) ∧ x ≠ y := Iff.rfl

private lemma eulerMultigraph_loopless (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) (hG' : IsEulerIncidenceSubgraph H G') :
    (eulerMultigraph H G' hG').Loopless :=
  ⟨fun _ _ h ↦ ((eulerMultigraph_isLink_iff hG').mp h).2.2 rfl⟩

private lemma eulerMultigraph_inc_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (e : H.edges) (v : H.verts) :
    (eulerMultigraph H G' hG').Inc e v ↔ G'.Adj (Sum.inl v) (Sum.inr e) := by
  refine ⟨fun ⟨_, hw⟩ ↦ ((eulerMultigraph_isLink_iff hG').mp hw).1, fun hv ↦ ?_⟩
  obtain ⟨x, y, hlink⟩ := (eulerMultigraph H G' hG').exists_isLink_of_mem_edgeSet
    (show e ∈ E(eulerMultigraph H G' hG') from Set.mem_univ e)
  obtain ⟨hx, hy, hxy⟩ := (eulerMultigraph_isLink_iff hG').mp hlink
  have hv_mem : (Sum.inl v : H.verts ⊕ H.edges) ∈ G'.neighborSet (Sum.inr e) := hv.symm
  rw [← neighborSet_inr_eq_pair hG' hx hy hxy, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hv_mem
  rcases hv_mem with hEq | hEq
  · exact ⟨y, (eulerMultigraph_isLink_iff hG').mpr ⟨Sum.inl.inj hEq ▸ hx, hy,
      Sum.inl.inj hEq ▸ hxy⟩⟩
  · exact ⟨x, (eulerMultigraph_isLink_iff hG').mpr ⟨Sum.inl.inj hEq ▸ hy, hx,
      Sum.inl.inj hEq ▸ hxy.symm⟩⟩

private lemma eulerMultigraph_isEven {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G') :
    (eulerMultigraph H G' hG').IsEven := by
  let M := eulerMultigraph H G' hG'
  have _ : M.Loopless := eulerMultigraph_loopless H G' hG'
  have _ : Finite E(M) := by change Finite (Set.univ : Set H.edges); infer_instance
  have hG := isEulerIncidenceSubgraph_iff.mp hG'
  rw [Graph.isEven_iff_forall_even_degree]
  intro v _
  rw [M.degree_eq_incidenceCount, Graph.incidenceCount_def]
  have himg : G'.neighborSet (Sum.inl v) = Sum.inr '' M.incidenceSet v := by
    ext x
    rcases x with w | e
    · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, reduceCtorEq, and_false,
        exists_false, iff_false]
      exact fun h ↦ (H.not_leviGraph_adj_inl_inl v w) (hG.1 h)
    · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Graph.mem_incidenceSet,
        Sum.inr.injEq, exists_eq_right]
      exact (eulerMultigraph_inc_iff hG' e v).symm
  rw [← Set.ncard_image_of_injective _ Sum.inr_injective, ← himg]
  exact hG.2.2 v

private lemma component_isEven {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (C : (eulerMultigraph H G' hG').ConnectedComponent) : C.1.IsEven := by
  let M := eulerMultigraph H G' hG'
  have _ : M.Loopless := eulerMultigraph_loopless H G' hG'
  have _ : C.1.Loopless := Graph.Loopless.anti C.property.le
  have _ : Finite E(C.1) := (Set.toFinite Set.univ).subset C.property.le.edgeSet_mono
  rw [Graph.isEven_iff_forall_even_degree]
  intro v hv
  have hinc : C.1.incidenceSet v = M.incidenceSet v := by
    ext e; simp only [Graph.mem_incidenceSet]; exact C.property.isClosedSubgraph.inc_congr hv
  rw [C.1.degree_eq_incidenceCount, Graph.incidenceCount_def, hinc, ← Graph.incidenceCount_def,
    ← M.degree_eq_incidenceCount]
  exact ((Graph.isEven_def M).mp (eulerMultigraph_isEven hG') v (Set.mem_univ v)).2

private def liftComponentWalk {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : (eulerMultigraph H G' hG').ConnectedComponent} :
    ∀ {x y : H.verts}, C.1.Walk x y → HyperWalk H x.1 y.1
  | x, _, .nil => HyperWalk.nil x.2
  | x, _, .cons e h rest =>
    have hG := (isEulerIncidenceSubgraph_iff.mp hG').1
    have hm := (eulerMultigraph_isLink_iff hG').mp (C.property.le.isLink_mono h)
    HyperWalk.cons e.1 e.2 ((H.leviGraph_adj_inl_inr x e).mp (hG hm.1))
      ((H.leviGraph_adj_inl_inr _ e).mp (hG hm.2.1)) (fun hEq ↦ hm.2.2 (Subtype.ext hEq))
      (liftComponentWalk hG' rest)

private lemma edges_liftComponentWalk {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : (eulerMultigraph H G' hG').ConnectedComponent} {x y : H.verts} (p : C.1.Walk x y) :
    (liftComponentWalk hG' p).edges = p.edges.map Subtype.val := by
  induction p with
  | nil => simp [liftComponentWalk]
  | cons _ _ _ ih => simp [liftComponentWalk, ih]

private lemma length_liftComponentWalk {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : (eulerMultigraph H G' hG').ConnectedComponent} {x y : H.verts} (p : C.1.Walk x y) :
    (liftComponentWalk hG' p).length = p.length := by
  induction p with
  | nil => simp [liftComponentWalk]
  | cons _ _ _ ih => simp [liftComponentWalk, ih]

private lemma mem_anchors_liftComponentWalk_implies {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : (eulerMultigraph H G' hG').ConnectedComponent} {x y : H.verts}
    (hx : x ∈ V(C.1)) (p : C.1.Walk x y) {z : V}
    (hz : z ∈ (liftComponentWalk hG' p).anchors) :
    ∃ hzV : z ∈ H.verts, (⟨z, hzV⟩ : H.verts) ∈ V(C.1) := by
  induction p with
  | @nil x' =>
    simp only [liftComponentWalk, HyperWalk.anchors_nil, List.mem_singleton] at hz
    have hzV : z ∈ H.verts := by rw [hz]; exact x'.2
    have hzx : (⟨z, hzV⟩ : H.verts) = x' := Subtype.ext hz
    refine ⟨hzV, ?_⟩; rwa [hzx]
  | @cons x' y' z' e h rest ih =>
    simp only [liftComponentWalk, HyperWalk.anchors_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨x'.2, hx⟩
    · exact ih h.right_mem hz

private lemma mem_walkIncidencePairs_liftComponentWalk_implies {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : (eulerMultigraph H G' hG').ConnectedComponent} {x y : H.verts}
    (p : C.1.Walk x y) {v : H.verts} {e : H.edges}
    (hv : (v.1, e.1) ∈ walkIncidencePairs (liftComponentWalk hG' p)) :
    G'.Adj (Sum.inl v) (Sum.inr e) ∧ e ∈ p.edges := by
  induction p with
  | nil => simp [liftComponentWalk] at hv
  | @cons x' y' z' e' h rest ih =>
    simp only [liftComponentWalk, walkIncidencePairs_cons, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at hv
    have hm := (eulerMultigraph_isLink_iff hG').mp (C.property.le.isLink_mono h)
    rcases hv with (⟨hvx, he⟩ | ⟨hvy, he⟩) | hrest
    · exact ⟨Subtype.ext hvx ▸ Subtype.ext he ▸ hm.1, by simp [Subtype.ext he]⟩
    · exact ⟨Subtype.ext hvy ▸ Subtype.ext he ▸ hm.2.1, by simp [Subtype.ext he]⟩
    · exact ⟨(ih hrest).1, by simp [(ih hrest).2]⟩

private lemma mem_walkIncidencePairs_liftComponentWalk_of_adj {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : (eulerMultigraph H G' hG').ConnectedComponent} {x y : H.verts}
    (p : C.1.Walk x y) {v : H.verts} {e : H.edges}
    (he : e ∈ p.edges) (hadj : G'.Adj (Sum.inl v) (Sum.inr e)) :
    (v.1, e.1) ∈ walkIncidencePairs (liftComponentWalk hG' p) := by
  induction p with
  | nil => simp at he
  | @cons x' y' z' e' h rest ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons] at he
    simp only [liftComponentWalk, walkIncidencePairs_cons, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    rcases he with rfl | he
    · have hm := (eulerMultigraph_isLink_iff hG').mp (C.property.le.isLink_mono h)
      have hv_mem : (Sum.inl v : H.verts ⊕ H.edges) ∈ G'.neighborSet (Sum.inr e) := hadj.symm
      rw [← neighborSet_inr_eq_pair hG' hm.1 hm.2.1 hm.2.2, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv_mem
      rcases hv_mem with hEq | hEq
      · exact Or.inl (Or.inl ⟨congrArg Subtype.val (Sum.inl.inj hEq), rfl⟩)
      · exact Or.inl (Or.inr ⟨congrArg Subtype.val (Sum.inl.inj hEq), rfl⟩)
    · exact Or.inr (ih he)

/-- Every Euler incidence subgraph `G'` of `H.leviGraph` is the corresponding graph
`correspondingGraph H F` of some Euler family `F` of `H`, with
`F.size = nonTrivialCompCount G'`. -/
theorem exists_eulerFamily_of_isEulerIncidenceSubgraph {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G') :
    ∃ F : EulerFamily H, correspondingGraph H F = G' ∧ F.size = nonTrivialCompCount G' := by
  classical
  let M := eulerMultigraph H G' hG'
  have _ : M.Loopless := eulerMultigraph_loopless H G' hG'
  have _ : Finite V(M) := by change Finite (Set.univ : Set H.verts); infer_instance
  let NontrivComp := { C : M.ConnectedComponent // E(C.1).Nonempty }
  cases nonempty_fintype NontrivComp
  let equivC : Fin (Fintype.card NontrivComp) ≃ NontrivComp :=
    (Fintype.equivFin NontrivComp).symm
  have htrail_exists : ∀ C : NontrivComp, ∃ (u : H.verts) (p : C.1.1.Walk u u),
      u ∈ V(C.1.1) ∧ p.IsEulerianTrail ∧ 2 ≤ p.length := by
    intro C
    obtain ⟨u, hu⟩ := C.1.property.nonempty
    have _ : Finite V(C.1.1) :=
      (Set.toFinite (Set.univ : Set H.verts)).subset C.1.property.le.vertexSet_mono
    have _ : Finite E(C.1.1) :=
      (Set.toFinite (Set.univ : Set H.edges)).subset C.1.property.le.edgeSet_mono
    obtain ⟨p, hp⟩ := (C.1.property.connected.exists_isEulerianTrail_self_iff hu).mpr
      (component_isEven hG' C.1)
    have hlen : 2 ≤ p.length := by
      obtain ⟨e, he⟩ := C.2
      have hep : e ∈ p.edges := ((Graph.Walk.isEulerianTrail_def p).mp hp).2 he
      have _ : C.1.1.Loopless := Graph.Loopless.anti C.1.property.le
      cases p with
      | nil => simp at hep
      | cons _ h₁ rest => cases rest with
        | nil => exact False.elim (h₁.ne rfl)
        | cons _ _ _ => simp [Graph.Walk.length_cons]
    exact ⟨u, p, hu, hp, hlen⟩
  let uOf := fun C ↦ (htrail_exists C).choose
  let pOf : ∀ C : NontrivComp, C.1.1.Walk (uOf C) (uOf C) :=
    fun C ↦ (htrail_exists C).choose_spec.choose
  have huOf : ∀ C, uOf C ∈ V(C.1.1) := fun C ↦ (htrail_exists C).choose_spec.choose_spec.1
  have hpOf : ∀ C, (pOf C).IsEulerianTrail :=
    fun C ↦ (htrail_exists C).choose_spec.choose_spec.2.1
  have hlenOf : ∀ C, 2 ≤ (pOf C).length :=
    fun C ↦ (htrail_exists C).choose_spec.choose_spec.2.2
  let WOf : ∀ C : NontrivComp, HyperWalk H (uOf C).1 (uOf C).1 :=
    fun C ↦ liftComponentWalk hG' (pOf C)
  let F : EulerFamily H := {
    size := Fintype.card NontrivComp
    comp := fun i ↦ ⟨(uOf (equivC i)).1, WOf (equivC i)⟩
    isClosedTrail := fun i ↦ by
      dsimp only [WOf]
      rw [HyperWalk.isClosedTrail_iff, HyperWalk.isTrail_iff, edges_liftComponentWalk,
        length_liftComponentWalk]
      have htrail := ((Graph.Walk.isEulerianTrail_def (pOf (equivC i))).mp (hpOf (equivC i))).1
      exact ⟨((Graph.Walk.isTrail_def _).mp htrail).map Subtype.val_injective,
        hlenOf (equivC i)⟩
    pairwise_anchorDisjoint := fun i j hij ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro z hzi hzj
      rw [HyperWalk.mem_anchorFinset_iff] at hzi hzj
      obtain ⟨_, hC₁⟩ :=
        mem_anchors_liftComponentWalk_implies hG' (huOf (equivC i)) (pOf (equivC i)) hzi
      obtain ⟨_, hC₂⟩ :=
        mem_anchors_liftComponentWalk_implies hG' (huOf (equivC j)) (pOf (equivC j)) hzj
      exact hij (equivC.injective (Subtype.ext
        (Graph.ConnectedComponent.eq_of_mem_of_mem hC₁ hC₂)))
    pairwise_edgeDisjoint := fun i j hij ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro e hei hej
      rw [HyperWalk.mem_edgeFinset_iff] at hei hej
      simp only [WOf, edges_liftComponentWalk, List.mem_map] at hei hej
      obtain ⟨e₁, he₁, rfl⟩ := hei
      obtain ⟨e₂, he₂, heq⟩ := hej
      have he₂_eq : e₂ = e₁ := Subtype.ext heq
      subst he₂_eq
      obtain ⟨_, _, hx₁⟩ :=
        (equivC i).1.1.exists_isLink_of_mem_edgeSet ((pOf (equivC i)).edges_subset_edgeSet he₁)
      obtain ⟨_, _, hx₂⟩ :=
        (equivC j).1.1.exists_isLink_of_mem_edgeSet ((pOf (equivC j)).edges_subset_edgeSet he₂)
      rcases ((equivC i).1.property.le.isLink_mono hx₁).left_eq_or_eq
          ((equivC j).1.property.le.isLink_mono hx₂) with rfl | rfl
      · exact hij (equivC.injective (Subtype.ext
          (Graph.ConnectedComponent.eq_of_mem_of_mem hx₁.left_mem hx₂.left_mem)))
      · exact hij (equivC.injective (Subtype.ext
          (Graph.ConnectedComponent.eq_of_mem_of_mem hx₁.left_mem hx₂.right_mem)))
    covers_edges := fun e he ↦ by
      let e' : H.edges := ⟨e, he⟩
      obtain ⟨x, _, hxy⟩ := M.exists_isLink_of_mem_edgeSet (Set.mem_univ e')
      let C₀ : M.ConnectedComponent := M.connectedComponentOf x (Set.mem_univ x)
      have heC₀ : e' ∈ E(C₀.1) := C₀.property.isClosedSubgraph.closed hxy.inc_left
        (M.mem_vertexSet_connectedComponentOf_self (Set.mem_univ x))
      let C : NontrivComp := ⟨C₀, ⟨e', heC₀⟩⟩
      refine ⟨equivC.symm C, ?_⟩
      dsimp only [WOf]
      rw [Equiv.apply_symm_apply, edges_liftComponentWalk, List.mem_map]
      exact ⟨e', ((Graph.Walk.isEulerianTrail_def (pOf C)).mp (hpOf C)).2 heC₀, rfl⟩
  }
  have hdir : ∀ (v : H.verts) (f : H.edges),
      (correspondingGraph H F).Adj (Sum.inl v) (Sum.inr f) ↔ G'.Adj (Sum.inl v) (Sum.inr f) := by
    intro v f
    rw [correspondingGraph_adj_inl_inr]
    refine ⟨fun ⟨i, hi⟩ ↦
      (mem_walkIncidencePairs_liftComponentWalk_implies hG' (pOf (equivC i)) hi).1, fun hadj ↦ ?_⟩
    let C₀ : M.ConnectedComponent := M.connectedComponentOf v (Set.mem_univ v)
    have hfC₀ : f ∈ E(C₀.1) := C₀.property.isClosedSubgraph.closed
      ((eulerMultigraph_inc_iff hG' f v).mpr hadj)
      (M.mem_vertexSet_connectedComponentOf_self (Set.mem_univ v))
    let C : NontrivComp := ⟨C₀, ⟨f, hfC₀⟩⟩
    refine ⟨equivC.symm C, ?_⟩
    dsimp only [F, WOf]
    rw [Equiv.apply_symm_apply]
    exact mem_walkIncidencePairs_liftComponentWalk_of_adj hG' (pOf C)
      (((Graph.Walk.isEulerianTrail_def (pOf C)).mp (hpOf C)).2 hfC₀) hadj
  have hGeq : correspondingGraph H F = G' := by
    have hG_le := (isEulerIncidenceSubgraph_iff.mp hG').1
    ext a b
    rcases a with v | e <;> rcases b with w | f
    · exact ⟨fun h ↦ False.elim ((not_correspondingGraph_adj_inl_inl H F v w) h),
        fun h ↦ False.elim ((H.not_leviGraph_adj_inl_inl v w) (hG_le h))⟩
    · exact hdir v f
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm G']; exact hdir w e
    · exact ⟨fun h ↦ False.elim ((not_correspondingGraph_adj_inr_inr H F e f) h),
        fun h ↦ False.elim ((H.not_leviGraph_adj_inr_inr e f) (hG_le h))⟩
  refine ⟨F, hGeq, ?_⟩
  rw [← hGeq, nonTrivialCompCount_correspondingGraph F]

end Reconstruction

section IncidenceGraphTheorem

variable {V E : Type*}

private lemma isEulerIncidenceSubgraph_bot_of_edges_eq_empty {H : MultiHypergraph V E}
    (hemp : H.edges = ∅) :
    IsEulerIncidenceSubgraph H (⊥ : SimpleGraph (H.verts ⊕ H.edges)) := by
  rw [isEulerIncidenceSubgraph_iff]
  refine ⟨bot_le, fun e ↦ ?_, fun v ↦ ?_⟩
  · exfalso; have hmem := e.2; simp [hemp] at hmem
  · have hnb : (⊥ : SimpleGraph (H.verts ⊕ H.edges)).neighborSet (Sum.inl v) = ∅ := by
      ext x; simp
    rw [hnb, Set.ncard_empty]; exact Even.zero

private lemma nonTrivialCompCount_bot {W : Type*} :
    nonTrivialCompCount (⊥ : SimpleGraph W) = 0 := by
  rw [nonTrivialCompCount_def]
  have hemp : IsEmpty { C : (⊥ : SimpleGraph W).ConnectedComponent // C.supp.Nontrivial } := by
    refine ⟨fun ⟨C, x, hx, y, hy, hxy⟩ ↦ hxy ?_⟩
    exact SimpleGraph.reachable_bot.mp (C.reachable_of_mem_supp hx hy)
  exact Nat.card_of_isEmpty

/-- **Incidence-Graph Characterization (Quasi-Eulerian)**: a multi-hypergraph `H` is
quasi-eulerian if and only if `H.leviGraph` admits an Euler incidence subgraph. -/
theorem isQuasiEulerian_iff_exists_isEulerIncidenceSubgraph (H : MultiHypergraph V E) :
    IsQuasiEulerian H ↔
      ∃ G' : SimpleGraph (H.verts ⊕ H.edges), IsEulerIncidenceSubgraph H G' := by
  rw [isQuasiEulerian_iff]
  constructor
  · rintro (hemp | hF)
    · exact ⟨⊥, isEulerIncidenceSubgraph_bot_of_edges_eq_empty hemp⟩
    · obtain ⟨F⟩ := hF
      exact ⟨correspondingGraph H F, isEulerIncidenceSubgraph_correspondingGraph F⟩
  · rintro ⟨G', hG'⟩
    obtain ⟨F, _, _⟩ := exists_eulerFamily_of_isEulerIncidenceSubgraph hG'
    exact Or.inr ⟨F⟩

/-- **Incidence-Graph Characterization (Eulerian)**: a multi-hypergraph `H` is eulerian if and
only if `H.leviGraph` admits an Euler incidence subgraph with at most one nontrivial connected
component. -/
theorem isEulerian_iff_exists_isEulerIncidenceSubgraph (H : MultiHypergraph V E) :
    IsEulerian H ↔
      ∃ G' : SimpleGraph (H.verts ⊕ H.edges),
        IsEulerIncidenceSubgraph H G' ∧ nonTrivialCompCount G' ≤ 1 := by
  rw [isEulerian_iff]
  constructor
  · rintro (hemp | ⟨u, W, hW⟩)
    · refine ⟨⊥, isEulerIncidenceSubgraph_bot_of_edges_eq_empty hemp, ?_⟩
      rw [nonTrivialCompCount_bot]; exact Nat.zero_le 1
    · rw [isEulerTour_iff] at hW
      let F : EulerFamily H := {
        size := 1
        comp := fun _ ↦ ⟨u, W⟩
        isClosedTrail := fun _ ↦ hW.1
        pairwise_anchorDisjoint := fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))
        pairwise_edgeDisjoint := fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))
        covers_edges := fun e he ↦ ⟨0, hW.2 e he⟩
      }
      refine ⟨correspondingGraph H F, isEulerIncidenceSubgraph_correspondingGraph F, ?_⟩
      rw [nonTrivialCompCount_correspondingGraph F]
  · rintro ⟨G', hG', hle⟩
    rcases H.edges.eq_empty_or_nonempty with hemp | hne
    · exact Or.inl hemp
    · obtain ⟨F, _, hFsize⟩ := exists_eulerFamily_of_isEulerIncidenceSubgraph hG'
      have hpos : 0 < F.size := F.pos_size_of_edges_nonempty hne
      exact Or.inr (F.exists_eulerTour_of_size_one (by omega))

end IncidenceGraphTheorem

section InterchangingCycles

variable {V E : Type*}

private lemma mem_support_of_isPath_eq {W : Type*} {G : SimpleGraph W} {a x : W}
    {p : G.Walk a a} (hp : p.IsPath) (hx : x ∈ p.support) : x = a := by
  cases p with
  | nil => simpa using hx
  | @cons _ y _ hadj q =>
    have ha_not : a ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2
    exact False.elim (ha_not q.end_mem_support)

private lemma countP_edges_isPath {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {a b : W} (p : G.Walk a b) (hp : p.IsPath) (x : W) :
    p.edges.countP (fun e ↦ decide (x ∈ e)) =
      if x ∉ p.support then 0 else if a = b then 0 else if x = a ∨ x = b then 1 else 2 := by
  induction p with
  | nil => simp
  | @cons a' y' b' hadj q ih =>
    have ha_not : a' ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2
    have hab : a' ≠ b' := fun hEq ↦ ha_not (hEq ▸ q.end_mem_support)
    have hcons : (SimpleGraph.Walk.cons hadj q).edges.countP (fun e ↦ decide (x ∈ e)) =
        (if x ∈ s(a', y') then 1 else 0) + q.edges.countP (fun e ↦ decide (x ∈ e)) := by
      rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
      by_cases hx : x ∈ s(a', y') <;> simp [hx, Nat.add_comm]
    rw [hcons, ih hp.of_cons]
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Sym2.mem_iff, hab, ite_false]
    by_cases hxa : x = a'
    · subst hxa
      simp [ha_not]
    · by_cases hxy : x = y'
      · subst hxy
        by_cases hxb : x = b' <;> simp [hxa, hxb, q.start_mem_support]
      · by_cases hxq : x ∈ q.support
        · have hyb : y' ≠ b' := by
            intro h; subst h; exact hxy (mem_support_of_isPath_eq hp.of_cons hxq)
          by_cases hxb : x = b'
          · subst hxb; simp [hxa, hxy, hyb, hxq]
          · simp [hxa, hxy, hyb, hxq, hxb]
        · simp [hxa, hxy, hxq]

private lemma countP_edges_isCycle {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u : W} (c : G.Walk u u) (hc : c.IsCycle) (x : W) :
    c.edges.countP (fun e ↦ decide (x ∈ e)) = if x ∈ c.support then 2 else 0 := by
  cases c with
  | nil => exact False.elim (hc.not_nil SimpleGraph.Walk.nil_nil)
  | @cons _ v' _ hadj p =>
    obtain ⟨hp_path, _⟩ := (SimpleGraph.Walk.cons_isCycle_iff p hadj).mp hc
    have hvu : v' ≠ u := hadj.ne.symm
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons, countP_edges_isPath p hp_path x]
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Sym2.mem_iff, hvu, ite_false]
    by_cases hxu : x = u
    · subst hxu; simp [p.end_mem_support]
    · by_cases hxv : x = v'
      · subst hxv; simp [p.start_mem_support]
      · by_cases hxp : x ∈ p.support <;> simp [hxu, hxv, hxp]

private lemma ncard_neighborSet_walkGraph_of_isCycle {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {u : W} (c : G.Walk u u) (hc : c.IsCycle) (x : W) :
    ((walkGraph c).neighborSet x).ncard = if x ∈ c.support then 2 else 0 := by
  have hedge : (walkGraph c).edgeSet = c.edgeSet := by
    rw [walkGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Sym2.mem_diagSet]
    exact ⟨And.left, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet he)⟩⟩
  have hinc : (walkGraph c).incidenceSet x =
      ((c.edges.filter (fun e ↦ decide (x ∈ e))).toFinset : Set (Sym2 W)) := by
    ext e
    change (e ∈ (walkGraph c).edgeSet ∧ x ∈ e) ↔ _
    rw [hedge]
    simp [SimpleGraph.Walk.mem_edgeSet, and_comm]
  have hnodup : (c.edges.filter (fun e ↦ decide (x ∈ e))).Nodup :=
    hc.isCircuit.isTrail.edges_nodup.filter _
  rw [Set.ncard_congr' ((walkGraph c).incidenceSetEquivNeighborSet x).symm, hinc,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, ← List.countP_eq_length_filter]
  exact countP_edges_isCycle c hc x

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

private lemma neighborSet_graphSymmDiff {W : Type*} (G₁ G₂ : SimpleGraph W) (x : W) :
    (graphSymmDiff G₁ G₂).neighborSet x = G₁.neighborSet x ∆ G₂.neighborSet x := by
  ext y; simp only [SimpleGraph.mem_neighborSet, graphSymmDiff_adj, Set.mem_symmDiff]; rfl

/-- General form of the interchanging-cycle invariance lemma: for any Euler incidence subgraph
`G'` and any `G'`-interchanging cycle `c` of `H.leviGraph`, the symmetric difference
`graphSymmDiff G' (walkGraph c)` is an Euler incidence subgraph of `H.leviGraph`. -/
theorem IsEulerIncidenceSubgraph.graphSymmDiff_walkGraph {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}
    (hc : IsInterchangingCycle H G' c) :
    IsEulerIncidenceSubgraph H (graphSymmDiff G' (walkGraph c)) := by
  classical
  rw [isEulerIncidenceSubgraph_iff] at hG' ⊢
  rw [isInterchangingCycle_iff] at hc
  refine ⟨fun x y hxy ↦ ?_, fun e ↦ ?_, fun v ↦ ?_⟩
  · rw [graphSymmDiff_adj] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hG'.1 h1
    · exact walkGraph_le c h2
  · let A := G'.neighborSet (Sum.inr e)
    let B := (walkGraph c).neighborSet (Sum.inr e)
    have hinter : (G' ⊓ walkGraph c).neighborSet (Sum.inr e) = A ∩ B := by
      ext y; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.inf_adj, Set.mem_inter_iff, A, B]
    have heq := ncard_symmDiff_add_two_mul_inter (Set.toFinite A) (Set.toFinite B)
    have hA : A.ncard = 2 := hG'.2.1 e
    have hB : B.ncard = _ := ncard_neighborSet_walkGraph_of_isCycle c hc.1 (Sum.inr e)
    rw [neighborSet_graphSymmDiff]
    change (A ∆ B).ncard = 2
    by_cases he_supp : Sum.inr e ∈ c.support
    · simp only [he_supp, ite_true] at hB
      have hAB : (A ∩ B).ncard = 1 := by rw [← hinter]; exact hc.2 e he_supp
      omega
    · simp only [he_supp, ite_false] at hB
      have hB_emp : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hB
      have hAB : (A ∩ B).ncard = 0 := by simp [hB_emp]
      omega
  · let A := G'.neighborSet (Sum.inl v)
    let B := (walkGraph c).neighborSet (Sum.inl v)
    have heq := ncard_symmDiff_add_two_mul_inter (Set.toFinite A) (Set.toFinite B)
    obtain ⟨kA, hkA⟩ := hG'.2.2 v
    have hA : A.ncard = kA + kA := hkA
    have hB : B.ncard = _ := ncard_neighborSet_walkGraph_of_isCycle c hc.1 (Sum.inl v)
    have hEvenB : Even B.ncard := by
      by_cases hv_supp : Sum.inl v ∈ c.support
      · simp only [hv_supp, ite_true] at hB; exact ⟨1, hB⟩
      · simp only [hv_supp, ite_false] at hB; exact ⟨0, hB⟩
    obtain ⟨kB, hkB⟩ := hEvenB
    have hleA : (A ∩ B).ncard ≤ A.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite A)
    have hleB : (A ∩ B).ncard ≤ B.ncard :=
      Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite B)
    rw [neighborSet_graphSymmDiff]
    change Even (A ∆ B).ncard
    exact ⟨kA + kB - (A ∩ B).ncard, by omega⟩

/-- If `c` is an `F`-interchanging cycle of `H.leviGraph` with respect to
`correspondingGraph H F`, then `graphSymmDiff (correspondingGraph H F) (walkGraph c)` is an
Euler incidence subgraph of `H.leviGraph`. -/
theorem isEulerIncidenceSubgraph_graphSymmDiff {H : MultiHypergraph V E} (F : EulerFamily H)
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}
    (hc : IsInterchangingCycle H (correspondingGraph H F) c) :
    IsEulerIncidenceSubgraph H (graphSymmDiff (correspondingGraph H F) (walkGraph c)) :=
  (isEulerIncidenceSubgraph_correspondingGraph F).graphSymmDiff_walkGraph hc

/-- If `c` is an `F`-interchanging cycle of `H.leviGraph` with respect to
`correspondingGraph H F`, then `graphSymmDiff (correspondingGraph H F) (walkGraph c)`
corresponds to a new Euler family `F'` of `H` whose size equals the number of nontrivial connected
components of the symmetric difference. -/
theorem exists_eulerFamily_graphSymmDiff {H : MultiHypergraph V E} (F : EulerFamily H)
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}
    (hc : IsInterchangingCycle H (correspondingGraph H F) c) :
    ∃ F' : EulerFamily H,
      correspondingGraph H F' = graphSymmDiff (correspondingGraph H F) (walkGraph c) ∧
        F'.size = nonTrivialCompCount (graphSymmDiff (correspondingGraph H F) (walkGraph c)) :=
  exists_eulerFamily_of_isEulerIncidenceSubgraph (isEulerIncidenceSubgraph_graphSymmDiff F hc)

end InterchangingCycles

end Papers.arxiv_2101_04561

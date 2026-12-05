module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Parity-Deleting Forests and Eulerian Circuit Extraction

This module proves under standard Lean axioms the graph-theoretic core needed for multicolor trail
and circuit Ramsey bounds: every finite simple graph `H` admits an acyclic subgraph (forest) `F ≤ H`
on at most `|V| - 1` edges whose deletion leaves every vertex of `H \ F` with even degree, and every
component of an even-degree graph yields a closed trail (and, when nonempty, a circuit) covering all
of its edges.

## Main declarations

* `exists_forest_oddDegree_eq_of_isAcyclic_ncard`,
  `exists_forest_oddDegree_eq_of_isAcyclic`: given an acyclic finite graph `T` and a
  target subset `S` having evenly many vertices in each connected component of `T`, there exists a
  subforest `F ≤ T` whose odd-degree vertices are precisely `S`.
* `ncard_edgeSet_deleteEdges_add_ncard_edgeSet`,
  `ncard_edgeSet_le_ncard_deleteEdges_add`: edge-count identities and bounds for
  `H.deleteEdges`.
* `exists_forest_parity_deleteEdges`: every finite graph `H` has an acyclic subgraph
  `F ≤ H` with `F.edgeSet.ncard ≤ Fintype.card V - 1` such that `H.deleteEdges F.edgeSet` has
  even degree at every vertex.
* `exists_edgeLabeling_deleteEdges_forest`,
  `sum_ncard_edgeSet_labelGraph`,
  `choose_sub_mul_le_sum_ncard_deleteEdges_labelGraph`: simultaneously deletes a
  parity-fixing forest of at most `|V| - 1` edges from each color class of `C : TopEdgeLabeling V K`
  and bounds the total remaining edges below by `choose |V| 2 - |K| * (|V| - 1)`.
* `exists_closed_isTrail_of_forall_even_degree`,
  `exists_closed_isTrail_ncard_of_forall_even_degree`,
  `exists_walk_isCircuit_of_forall_even_degree`,
  `exists_walk_isCircuit_ncard_of_forall_even_degree`,
  `isTrail_length_le_card_connectedComponent_edgeFinset`,
  `isTrail_length_le_ncard_connectedComponent_edgeSet`: extraction of closed trails
  and circuits spanning a connected component of an even-degree finite graph, and trail-length
  upper bounds by component size.
* `forest_eulerian_nonvacuous_witness`: explicit non-vacuity check on
  `(⊤ : SimpleGraph (Fin 4))` witnessing a parity-deleting forest and a circuit of length `≥ 3`.

## Source correspondence

Corresponds to the parity-deleting forest and Eulerian-circuit reduction step in
`main.tex` (`arXiv:2111.13342`, ``,
``, lines 359–379 and 440):

* Forest parity lemma (`exists_forest_oddDegree_eq_of_isAcyclic`,
  `exists_forest_parity_deleteEdges`).
* Per-color forest deletion in `TopEdgeLabeling` (`exists_edgeLabeling_deleteEdges_forest`,
  `choose_sub_mul_le_sum_ncard_deleteEdges_labelGraph`).
* Eulerian circuit extraction on even-degree components
  (`exists_walk_isCircuit_of_forall_even_degree`,
  `isTrail_length_le_card_connectedComponent_edgeFinset`,
  `exists_closed_isTrail_of_forall_even_degree`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13342

open Finset SimpleGraph

section ForestParity

private lemma degree_connectedComponent_toSimpleGraph {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (c : H.ConnectedComponent) (w : c)
    [Fintype (c.toSimpleGraph.neighborSet w)] :
    c.toSimpleGraph.degree w = H.degree w.1 := by
  classical
  have hsub : H.neighborSet w.1 ⊆ c.supp := fun y hy ↦ c.mem_supp_of_adj_mem_supp w.2 hy
  rw [← c.toSimpleGraph.ncard_neighborSet, ← H.ncard_neighborSet]
  have himg : Subtype.val '' c.toSimpleGraph.neighborSet w = H.neighborSet w.1 := by
    ext y
    simp only [Set.mem_image, mem_neighborSet, Subtype.exists]
    exact ⟨fun ⟨z, _, hwz, hzw⟩ ↦ hzw ▸ hwz, fun hy ↦ ⟨y, hsub hy, hy, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma notMem_support_of_isPath_of_unique_adj {V : Type*} {T : SimpleGraph V}
    {u w x y : V} (huw : ∀ z, T.Adj u z → z = w) {p : T.Walk x y} (hp : p.IsPath)
    (hx : x ≠ u) (hy : y ≠ u) : u ∉ p.support := by
  induction p with
  | nil => simp [hx.symm]
  | @cons a b c hab q ih =>
    rw [Walk.cons_isPath_iff] at hp
    simp only [Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem)
    · exact hx rfl
    · by_cases hbu : b = u
      · subst hbu
        cases q with
        | nil => exact hy rfl
        | @cons _ d _ hbd q' =>
          have hda : d = a := (huw d hbd).trans (huw a hab.symm).symm
          exact hp.2 (List.mem_cons_of_mem _ (hda ▸ q'.start_mem_support))
      · exact ih hp.1 hbu hy hmem

private lemma reachable_deleteEdges_singleton_iff {V : Type*} {T : SimpleGraph V}
    {u w x y : V} (huw : ∀ z, T.Adj u z → z = w) (hx : x ≠ u) (hy : y ≠ u) :
    (T.deleteEdges {s(u, w)}).Reachable x y ↔ T.Reachable x y := by
  refine ⟨Reachable.mono (T.deleteEdges_le _), fun hr ↦ ?_⟩
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hu : u ∉ p.support := notMem_support_of_isPath_of_unique_adj huw hp hx hy
  have he : s(u, w) ∉ p.edges := fun hmem ↦
    hu (p.mem_support_of_mem_edges hmem (Sym2.mem_mk_left u w))
  exact ⟨p.toDeleteEdge s(u, w) he⟩

private lemma reachable_deleteEdges_singleton_left {V : Type*} {T : SimpleGraph V}
    {u w : V} (huw : ∀ z, T.Adj u z → z = w) {v : V} :
    (T.deleteEdges {s(u, w)}).Reachable u v ↔ u = v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ Reachable.rfl⟩
  cases p with
  | nil => rfl
  | @cons _ z _ hadj _ =>
    rw [deleteEdges_adj] at hadj
    exact (hadj.2 (by simp [huw z hadj.1])).elim

private lemma ncard_neighborSet_sup_edge {V : Type*} [Finite V] [DecidableEq V]
    {F : SimpleGraph V} {u w : V} (hF : ¬ F.Adj u w) (hne : u ≠ w) (v : V) :
    ((F ⊔ edge u w).neighborSet v).ncard =
      (F.neighborSet v).ncard + if v = u ∨ v = w then 1 else 0 := by
  have hdisj_g : Disjoint F (edge u w) := (F.disjoint_edge).mpr hF
  have hdisj_s : Disjoint (F.neighborSet v) ((edge u w).neighborSet v) :=
    (disjoint_neighborSet.mpr hdisj_g) v
  rw [neighborSet_sup, Set.ncard_union_eq hdisj_s (Set.toFinite _) (Set.toFinite _)]
  congr 1
  by_cases hvu : v = u
  · subst hvu
    have hset : (edge v w).neighborSet v = {w} := by
      ext z
      simp only [mem_neighborSet, edge_adj, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, _⟩ ↦ h.elim (fun ⟨_, hzw⟩ ↦ hzw) (fun ⟨hvw, _⟩ ↦ (hne hvw).elim),
        fun hz ↦ by simp [hz, hne]⟩
    simp [hset]
  · by_cases hvw : v = w
    · subst hvw
      have hset : (edge u v).neighborSet v = {u} := by
        ext z
        simp only [mem_neighborSet, edge_adj, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h.elim (fun ⟨hvu', _⟩ ↦ (hvu hvu').elim) (fun ⟨_, hzu⟩ ↦ hzu),
          fun hz ↦ by simp [hz, hne.symm]⟩
      simp [hset, hvu]
    · have hset : (edge u w).neighborSet v = ∅ := by
        ext z; simp [mem_neighborSet, edge_adj, hvu, hvw]
      simp [hset, hvu, hvw]

private lemma even_ncard_inter_toggle {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {S : Finset V} {u w : V} (hadj : T.Adj u w)
    (huw : ∀ z, T.Adj u z → z = w) (huS : u ∈ S)
    (hT_even : ∀ c : T.ConnectedComponent, Even ((S : Set V) ∩ c.supp).ncard)
    (c₁ : (T.deleteEdges {s(u, w)}).ConnectedComponent) :
    let S₁ : Finset V := if w ∈ S then (S.erase u).erase w else insert w (S.erase u)
    Even ((S₁ : Set V) ∩ c₁.supp).ncard := by
  classical
  intro S₁
  let T₁ := T.deleteEdges {s(u, w)}
  change T₁.ConnectedComponent at c₁
  have hne : u ≠ w := hadj.ne
  have hmem_T₁u : ∀ v : V, v ∈ (T₁.connectedComponentMk u).supp ↔ v = u := fun v ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm,
      reachable_deleteEdges_singleton_left huw, eq_comm]
  by_cases hc₁ : c₁ = T₁.connectedComponentMk u
  · rw [hc₁]
    have hempty : (S₁ : Set V) ∩ (T₁.connectedComponentMk u).supp = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, Finset.mem_coe, hmem_T₁u, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro hv rfl
      dsimp only [S₁] at hv
      split_ifs at hv <;> simp [hne] at hv
    simp [hempty]
  · obtain ⟨x, hx⟩ := c₁.nonempty_supp
    have hxc₁ : c₁ = T₁.connectedComponentMk x :=
      ((ConnectedComponent.mem_supp_iff c₁ x).mp hx).symm
    rw [hxc₁]
    have hxu : x ≠ u := fun h ↦ hc₁ (hxc₁.trans (congrArg T₁.connectedComponentMk h))
    have huc₁ : u ∉ (T₁.connectedComponentMk x).supp := fun hu_mem ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
        reachable_deleteEdges_singleton_left huw] at hu_mem
      exact hxu hu_mem.symm
    let c := T.connectedComponentMk x
    have hA_even : Even ((S : Set V) ∩ c.supp).ncard := hT_even c
    let A : Finset V := S.filter (· ∈ c.supp)
    let B : Finset V := S₁.filter (· ∈ (T₁.connectedComponentMk x).supp)
    have hA_card : #A = ((S : Set V) ∩ c.supp).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A]
    have hB_card : #B = ((S₁ : Set V) ∩ (T₁.connectedComponentMk x).supp).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [B]
    rw [← hA_card] at hA_even
    rw [← hB_card]
    have hsub_supp : ∀ v : V, v ≠ u →
        (v ∈ (T₁.connectedComponentMk x).supp ↔ v ∈ c.supp) := fun v hv ↦ by
      simp only [c, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      rw [reachable_comm, reachable_comm (u := v) (v := x)]
      exact reachable_deleteEdges_singleton_iff huw hxu hv
    by_cases hw_mem : w ∈ (T₁.connectedComponentMk x).supp
    · have hwu : w ∈ c.supp := (hsub_supp w hne.symm).mp hw_mem
      have hu_c : u ∈ c.supp := (c.mem_supp_congr_adj hadj).mpr hwu
      have huA : u ∈ A := Finset.mem_filter.mpr ⟨huS, hu_c⟩
      by_cases hwS : w ∈ S
      · have hwA : w ∈ A := Finset.mem_filter.mpr ⟨hwS, hwu⟩
        have hB_eq : B = (A.erase u).erase w := by
          ext v
          simp only [B, A, S₁, hwS, ↓reduceIte, Finset.mem_filter, Finset.mem_erase, ne_eq]
          by_cases hvu : v = u
          · subst hvu; simp [huc₁]
          · simp only [hvu, not_false_eq_true, true_and, hsub_supp v hvu]
            tauto
        rw [hB_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hwA⟩),
          Finset.card_erase_of_mem huA]
        obtain ⟨k, hk⟩ := hA_even
        have h2 : 2 ≤ #A := by
          have hsub : {u, w} ⊆ A := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact huA
            · rw [Finset.mem_singleton.mp hz]; exact hwA
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        exact ⟨k - 1, by omega⟩
      · have hB_eq : B = insert w (A.erase u) := by
          ext v
          simp only [B, A, S₁, hwS, ↓reduceIte, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hvu : v = u
          · subst hvu; simp [huc₁, hne]
          · by_cases hvw : v = w
            · subst hvw; simp [hw_mem, hne.symm]
            · simp [hvu, hvw, hsub_supp v hvu]
        have hw_not_erase : w ∉ A.erase u := fun hmem ↦
          hwS (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).1
        rw [hB_eq, Finset.card_insert_of_notMem hw_not_erase, Finset.card_erase_of_mem huA]
        obtain ⟨k, hk⟩ := hA_even
        have h1 : 1 ≤ #A := Finset.card_pos.mpr ⟨u, huA⟩
        exact ⟨k, by omega⟩
    · have hw_not_c : w ∉ c.supp := fun hwc ↦ hw_mem ((hsub_supp w hne.symm).mpr hwc)
      have hu_not_c : u ∉ c.supp := fun huc ↦ hw_not_c ((c.mem_supp_congr_adj hadj).mp huc)
      have hB_eq : B = A := by
        ext v
        simp only [B, A, Finset.mem_filter]
        by_cases hvu : v = u
        · subst hvu; simp [huc₁, hu_not_c]
        · by_cases hvw : v = w
          · subst hvw; simp [hw_mem, hw_not_c]
          · have hvS₁ : v ∈ S₁ ↔ v ∈ S := by
              dsimp only [S₁]
              split_ifs <;> simp [hvu, hvw]
            rw [hvS₁, hsub_supp v hvu]
      rw [hB_eq]
      exact hA_even

private lemma even_ncard_inter_keep {V : Type*}
    {T : SimpleGraph V} {S : Finset V} {u w : V} (huw : ∀ z, T.Adj u z → z = w)
    (huS : u ∉ S)
    (hT_even : ∀ c : T.ConnectedComponent, Even ((S : Set V) ∩ c.supp).ncard)
    (c₁ : (T.deleteEdges {s(u, w)}).ConnectedComponent) :
    Even ((S : Set V) ∩ c₁.supp).ncard := by
  classical
  let T₁ := T.deleteEdges {s(u, w)}
  change T₁.ConnectedComponent at c₁
  have hmem_T₁u : ∀ v : V, v ∈ (T₁.connectedComponentMk u).supp ↔ v = u := fun v ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm,
      reachable_deleteEdges_singleton_left huw, eq_comm]
  by_cases hc₁ : c₁ = T₁.connectedComponentMk u
  · rw [hc₁]
    have hempty : (S : Set V) ∩ (T₁.connectedComponentMk u).supp = ∅ := by
      ext v; simp only [Set.mem_inter_iff, Finset.mem_coe, hmem_T₁u, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro hv rfl; exact huS hv
    simp [hempty]
  · obtain ⟨x, hx⟩ := c₁.nonempty_supp
    have hxc₁ : c₁ = T₁.connectedComponentMk x :=
      ((ConnectedComponent.mem_supp_iff c₁ x).mp hx).symm
    rw [hxc₁]
    have hxu : x ≠ u := fun h ↦ hc₁ (hxc₁.trans (congrArg T₁.connectedComponentMk h))
    have hset : (S : Set V) ∩ (T₁.connectedComponentMk x).supp =
        (S : Set V) ∩ (T.connectedComponentMk x).supp := by
      ext v
      simp only [Set.mem_inter_iff, Finset.mem_coe]
      by_cases hvu : v = u
      · subst hvu; simp [huS]
      · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        rw [reachable_comm, reachable_comm (u := v) (v := x),
          reachable_deleteEdges_singleton_iff huw hxu hvu]
    rw [hset]
    exact hT_even (T.connectedComponentMk x)

/-- **Forest parity realizability** (`ncard` form): given an acyclic finite graph `T` and a
vertex finset `S` whose intersection with every connected component of `T` has even cardinality,
there exists a subforest `F ≤ T` whose odd-degree vertices are precisely the elements of `S`. -/
theorem exists_forest_oddDegree_eq_of_isAcyclic_ncard
    {V : Type*} [Fintype V] (T : SimpleGraph V) (S : Finset V) (hT : T.IsAcyclic)
    (hS : ∀ c : T.ConnectedComponent, Even ((S : Set V) ∩ c.supp).ncard) :
    ∃ F ≤ T, ∀ [DecidableRel F.Adj] (v : V), Odd (F.degree v) ↔ v ∈ S := by
  classical
  have hmain : ∀ (n : ℕ) (T : SimpleGraph V) (S : Finset V),
      T.edgeSet.ncard = n → T.IsAcyclic →
      (∀ c : T.ConnectedComponent, Even ((S : Set V) ∩ c.supp).ncard) →
      ∃ F ≤ T, ∀ [DecidableRel F.Adj] (v : V), Odd (F.degree v) ↔ v ∈ S := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T S hn hT hS
      by_cases hn0 : n = 0
      · have hempty : T.edgeSet = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite T.edgeSet)).mp (hn.trans hn0)
        have hbot : T = ⊥ := edgeSet_eq_empty.mp hempty
        subst hbot
        have hS_empty : ∀ v : V, v ∉ S := fun v hvS ↦ by
          have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
            ext w; simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, eq_comm]
          have h1 : ((S : Set V) ∩ ((⊥ : SimpleGraph V).connectedComponentMk v).supp).ncard =
              1 := by
            have hinter : (S : Set V) ∩ {v} = {v} := Set.inter_eq_right.mpr
              (Set.singleton_subset_iff.mpr hvS)
            rw [hsupp, hinter, Set.ncard_singleton]
          have hev := hS ((⊥ : SimpleGraph V).connectedComponentMk v)
          rw [h1] at hev
          exact Nat.not_even_one hev
        refine ⟨⊥, le_rfl, fun {inst} v ↦ ?_⟩
        rw [← (⊥ : SimpleGraph V).ncard_neighborSet, neighborSet_bot, Set.ncard_empty]
        simp [hS_empty v]
      · have hne : T.edgeSet.Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hempty
          simp [hempty] at hn
          omega
        obtain ⟨e, he⟩ := hne
        induction e using Sym2.ind with | _ x y =>
          have hadj_xy : T.Adj x y := T.mem_edgeSet.mp he
          have hne_supp : Nonempty T.support := ⟨⟨x, y, hadj_xy⟩⟩
          obtain ⟨⟨u, hu_supp⟩, hdeg_le⟩ := (hT.induce T.support).exists_degree_le_one
          have hdeg_le_T : T.degree u ≤ 1 := by
            have hsub_deg : (T.induce T.support).degree ⟨u, hu_supp⟩ = T.degree u := by
              rw [← (T.induce T.support).ncard_neighborSet, ← T.ncard_neighborSet]
              have himg : Subtype.val '' (T.induce T.support).neighborSet ⟨u, hu_supp⟩ =
                  T.neighborSet u := by
                ext z
                simp only [Set.mem_image, mem_neighborSet, Subtype.exists, induce_adj]
                exact ⟨fun ⟨a, _, hua, haz⟩ ↦ haz ▸ hua,
                  fun huz ↦ ⟨z, ⟨u, huz.symm⟩, huz, rfl⟩⟩
              rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
            omega
          have hdeg_pos : 0 < T.degree u := (T.degree_pos_iff_mem_support u).mpr hu_supp
          have hdeg_one : T.degree u = 1 := by omega
          obtain ⟨w, hadj_uw, huw⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hdeg_one
          let T₁ := T.deleteEdges {s(u, w)}
          have hT₁_card : T₁.edgeSet.ncard + 1 = n := by
            rw [← hn, edgeSet_deleteEdges, ← Set.ncard_singleton s(u, w)]
            exact Set.ncard_sdiff_add_ncard_of_subset
              (Set.singleton_subset_iff.mpr (T.mem_edgeSet.mpr hadj_uw)) (Set.toFinite T.edgeSet)
          have hT₁_lt : T₁.edgeSet.ncard < n := by omega
          have hT₁_acyc : T₁.IsAcyclic := hT.anti (T.deleteEdges_le _)
          by_cases huS : u ∈ S
          · let S₁ : Finset V := if w ∈ S then (S.erase u).erase w else insert w (S.erase u)
            have hS₁ : ∀ c₁ : T₁.ConnectedComponent, Even ((S₁ : Set V) ∩ c₁.supp).ncard :=
              even_ncard_inter_toggle hadj_uw huw huS hS
            obtain ⟨F₁, hF₁T₁, hF₁⟩ := ih T₁.edgeSet.ncard hT₁_lt T₁ S₁ rfl hT₁_acyc hS₁
            let F := F₁ ⊔ edge u w
            have hFT : F ≤ T :=
              sup_le (hF₁T₁.trans (T.deleteEdges_le _)) ((T.edge_le_iff).mpr (.inr hadj_uw))
            have hnot_adj : ¬ F₁.Adj u w := fun hadjF ↦
              ((deleteEdges_adj.mp (hF₁T₁ hadjF)).2 (Set.mem_singleton _))
            refine ⟨F, hFT, fun {inst} v ↦ ?_⟩
            rw [← F.ncard_neighborSet, ncard_neighborSet_sup_edge hnot_adj hadj_uw.ne v,
              F₁.ncard_neighborSet (v := v)]
            by_cases hvu : v = u
            · subst hvu
              have hu_not_S₁ : v ∉ S₁ := by
                dsimp only [S₁]; split_ifs <;> simp [hadj_uw.ne]
              have hF₁u_even : ¬ Odd (F₁.degree v) := mt (hF₁ v).mp hu_not_S₁
              have hif : (if v = v ∨ v = w then 1 else 0) = 1 := by simp
              rw [hif, Nat.odd_add]
              simp [huS, hF₁u_even]
            · by_cases hvw : v = w
              · subst hvw
                have hiff_S₁ : v ∉ S₁ ↔ v ∈ S := by
                  dsimp only [S₁]; split_ifs with hw <;> simp [hadj_uw.ne.symm, hw]
                have hF₁w : Odd (F₁.degree v) ↔ v ∈ S₁ := hF₁ v
                have hif : (if v = u ∨ v = v then 1 else 0) = 1 := by simp
                rw [hif, Nat.odd_add]
                simp [hF₁w, hiff_S₁]
              · have hiff_S₁ : v ∈ S₁ ↔ v ∈ S := by
                  dsimp only [S₁]; split_ifs <;> simp [hvu, hvw]
                have hif : (if v = u ∨ v = w then 1 else 0) = 0 := by simp [hvu, hvw]
                rw [hif, add_zero, hF₁ v, hiff_S₁]
          · have hS₁ : ∀ c₁ : T₁.ConnectedComponent, Even ((S : Set V) ∩ c₁.supp).ncard :=
              even_ncard_inter_keep huw huS hS
            obtain ⟨F, hFT₁, hF⟩ := ih T₁.edgeSet.ncard hT₁_lt T₁ S rfl hT₁_acyc hS₁
            exact ⟨F, hFT₁.trans (T.deleteEdges_le _), hF⟩
  exact hmain T.edgeSet.ncard T S rfl hT hS

/-- **Forest parity realizability** (`Finset.filter` form): given an acyclic finite graph `T` and
a vertex finset `S` whose intersection with every connected component `c` of `T` has even
cardinality, there exists a subforest `F ≤ T` whose odd-degree vertices are precisely `S`. -/
theorem exists_forest_oddDegree_eq_of_isAcyclic
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (hT : T.IsAcyclic)
    (hS : ∀ c : T.ConnectedComponent, Even #{v ∈ S | v ∈ c.supp}) :
    ∃ F ≤ T, ∀ [DecidableRel F.Adj] (v : V), Odd (F.degree v) ↔ v ∈ S := by
  refine exists_forest_oddDegree_eq_of_isAcyclic_ncard T S hT fun c ↦ ?_
  have hcard : ((S : Set V) ∩ c.supp).ncard = #{v ∈ S | v ∈ c.supp} := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext v; simp
  rw [hcard]
  exact hS c

/-- When `F ≤ H`, the number of remaining edges in `H.deleteEdges F.edgeSet` plus `F.edgeSet.ncard`
equals `H.edgeSet.ncard`. -/
theorem ncard_edgeSet_deleteEdges_add_ncard_edgeSet
    {V : Type*} [Finite V] {H F : SimpleGraph V} (hFH : F ≤ H) :
    (H.deleteEdges F.edgeSet).edgeSet.ncard + F.edgeSet.ncard = H.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hFH) (Set.toFinite H.edgeSet)

/-- Deleting any edge set `s` from a finite graph `H` removes at most `s.ncard` edges. -/
theorem ncard_edgeSet_le_ncard_deleteEdges_add
    {V : Type*} [Finite V] (H : SimpleGraph V) (s : Set (Sym2 V)) :
    H.edgeSet.ncard ≤ (H.deleteEdges s).edgeSet.ncard + s.ncard := by
  rw [edgeSet_deleteEdges]
  have hsub : H.edgeSet ⊆ (H.edgeSet \ s) ∪ s := fun e he ↦ by
    by_cases hes : e ∈ s
    exacts [.inr hes, .inl ⟨he, hes⟩]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- **Parity-deleting forest theorem**: every finite simple graph `H` admits an acyclic subgraph
`F ≤ H` on at most `Fintype.card V - 1` edges whose deletion leaves every vertex of
`H.deleteEdges F.edgeSet` with even degree. -/
theorem exists_forest_parity_deleteEdges
    {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ F ≤ H, F.IsAcyclic ∧ F.edgeSet.ncard ≤ Fintype.card V - 1 ∧
      ∀ [DecidableRel (H.deleteEdges F.edgeSet).Adj] (v : V),
        Even ((H.deleteEdges F.edgeSet).degree v) := by
  classical
  obtain ⟨T, hTH, hT_acyc, hT_reach⟩ := H.exists_isAcyclic_reachable_eq_le
  let S : Finset V := Finset.univ.filter fun v : V ↦ Odd (H.degree v)
  have hS_even : ∀ c : T.ConnectedComponent, Even ((S : Set V) ∩ c.supp).ncard := fun c ↦ by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxc : c = T.connectedComponentMk x :=
      ((ConnectedComponent.mem_supp_iff c x).mp hx).symm
    let cH := H.connectedComponentMk x
    have hsupp_eq : c.supp = cH.supp := by
      ext v
      simp only [hxc, cH, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hT_reach]
    have hcomp_even : Even #{y : cH | Odd (cH.toSimpleGraph.degree y)} :=
      cH.toSimpleGraph.even_card_odd_degree_vertices
    have hdeg_cH : ∀ (v : V) (hv : v ∈ cH.supp),
        cH.toSimpleGraph.degree ⟨v, hv⟩ = H.degree v := fun v hv ↦
      degree_connectedComponent_toSimpleGraph cH ⟨v, hv⟩
    have hcard_eq : #{y : cH | Odd (cH.toSimpleGraph.degree y)} =
        ((S : Set V) ∩ c.supp).ncard := by
      rw [hsupp_eq, ← Set.ncard_coe_finset]
      symm
      refine Set.ncard_congr
        (fun v hv ↦ ⟨v, ((Set.mem_inter_iff v S cH.supp).mp hv).2⟩)
        (fun v hv ↦ ?_) (fun _ _ _ _ hab ↦ congrArg Subtype.val hab) ?_
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hvS := ((Set.mem_inter_iff v S cH.supp).mp hv).1
        have hv_odd : Odd (H.degree v) := (Finset.mem_filter.mp hvS).2
        rwa [hdeg_cH v ((Set.mem_inter_iff v S cH.supp).mp hv).2]
      · rintro ⟨v, hv_supp⟩ hv
        rw [Finset.mem_coe, Finset.mem_filter] at hv
        exact ⟨v, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdeg_cH v hv_supp) ▸ hv.2⟩,
          hv_supp⟩, rfl⟩
    rw [← hcard_eq]
    exact hcomp_even
  obtain ⟨F, hFT, hF_odd⟩ := exists_forest_oddDegree_eq_of_isAcyclic_ncard T S hT_acyc hS_even
  have hFH : F ≤ H := hFT.trans hTH
  have hF_acyc : F.IsAcyclic := hT_acyc.anti hFT
  have hF_card : F.edgeSet.ncard ≤ Fintype.card V - 1 := by
    by_cases hV : Nonempty V
    · have hle := hF_acyc.ncard_edgeSet_add_one_le_card
      rw [Nat.card_eq_fintype_card] at hle
      omega
    · have hE : IsEmpty V := not_nonempty_iff.mp hV
      have hbot : F.edgeSet = ∅ := by
        ext e; simp only [Set.mem_empty_iff_false, iff_false]
        exact Sym2.ind (fun x _ ↦ hE.elim x) e
      simp [hbot]
  refine ⟨F, hFH, hF_acyc, hF_card, fun {inst} v ↦ ?_⟩
  rw [← (H.deleteEdges F.edgeSet).ncard_neighborSet]
  have hdiff : (H.deleteEdges F.edgeSet).neighborSet v = H.neighborSet v \ F.neighborSet v := by
    ext w
    simp
  have hsub : F.neighborSet v ⊆ H.neighborSet v := fun w hw ↦ hFH hw
  have hsum : ((H.deleteEdges F.edgeSet).neighborSet v).ncard + F.degree v = H.degree v := by
    rw [hdiff, ← F.ncard_neighborSet, ← H.ncard_neighborSet]
    exact Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  have hiff : Odd (F.degree v) ↔ Odd (H.degree v) := by
    rw [hF_odd v]; simp [S]
  rw [Nat.even_iff]
  have hmod : F.degree v % 2 = H.degree v % 2 := by
    by_cases hodd : Odd (H.degree v)
    · have h1 := Nat.odd_iff.mp hodd
      have h2 := Nat.odd_iff.mp (hiff.mpr hodd)
      omega
    · have h1 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
      have h2 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt hiff.mp hodd))
      omega
  omega

end ForestParity

section EdgeLabelingForest

/-- **Per-color parity-deleting forests**: in any `K`-edge-labeling `C` of the complete graph on
`V`, every color class `C.labelGraph k` admits an acyclic subgraph `F k ≤ C.labelGraph k` with at
most `Fintype.card V - 1` edges whose deletion leaves every vertex of
`(C.labelGraph k).deleteEdges (F k).edgeSet` with even degree. -/
theorem exists_edgeLabeling_deleteEdges_forest
    {V K : Type*} [Fintype V] (C : TopEdgeLabeling V K) :
    ∃ F : K → SimpleGraph V,
      (∀ k, F k ≤ C.labelGraph k ∧ (F k).IsAcyclic ∧
        (F k).edgeSet.ncard ≤ Fintype.card V - 1) ∧
      (∀ k [DecidableRel ((C.labelGraph k).deleteEdges (F k).edgeSet).Adj] (v : V),
        Even (((C.labelGraph k).deleteEdges (F k).edgeSet).degree v)) := by
  choose F hFH hF_acyc hF_card hF_even using fun k : K ↦
    exists_forest_parity_deleteEdges (C.labelGraph k)
  exact ⟨F, fun k ↦ ⟨hFH k, hF_acyc k, hF_card k⟩, fun k _ v ↦ hF_even k v⟩

/-- The edge counts of the color classes in any `C : TopEdgeLabeling V K` sum to
`Nat.choose (Fintype.card V) 2`. -/
theorem sum_ncard_edgeSet_labelGraph
    {V K : Type*} [Fintype V] [Fintype K] (C : TopEdgeLabeling V K) :
    ∑ k : K, (C.labelGraph k).edgeSet.ncard = Nat.choose (Fintype.card V) 2 := by
  classical
  have hbi : (Finset.univ.biUnion fun k : K ↦ (C.labelGraph k).edgeFinset) =
      (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinset]
    have hsup : (⊤ : SimpleGraph V).edgeSet = (⨆ k : K, C.labelGraph k).edgeSet :=
      congrArg SimpleGraph.edgeSet C.iSup_labelGraph.symm
    rw [hsup, edgeSet_iSup, Set.mem_iUnion]
  have hpair : Set.PairwiseDisjoint (Finset.univ : Finset K)
      (fun k ↦ (C.labelGraph k).edgeFinset) := fun k _ l _ hkl ↦
    disjoint_edgeFinset.mpr (C.pairwise_disjoint_labelGraph hkl)
  have h1 : ∀ k : K, (C.labelGraph k).edgeSet.ncard = #(C.labelGraph k).edgeFinset := fun k ↦ by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  simp_rw [h1]
  rw [← Finset.card_biUnion hpair, hbi, card_edgeFinset_top_eq_card_choose_two]

/-- **Remaining-edge lower bound**: deleting subgraphs `F k ≤ C.labelGraph k` of at most
`Fintype.card V - 1` edges each from the color classes of `C : TopEdgeLabeling V K` leaves at
least `Nat.choose (Fintype.card V) 2 - Fintype.card K * (Fintype.card V - 1)` colored edges. -/
theorem choose_sub_mul_le_sum_ncard_deleteEdges_labelGraph
    {V K : Type*} [Fintype V] [Fintype K] (C : TopEdgeLabeling V K) {F : K → SimpleGraph V}
    (hF : ∀ k, F k ≤ C.labelGraph k ∧ (F k).edgeSet.ncard ≤ Fintype.card V - 1) :
    Nat.choose (Fintype.card V) 2 - Fintype.card K * (Fintype.card V - 1) ≤
      ∑ k : K, ((C.labelGraph k).deleteEdges (F k).edgeSet).edgeSet.ncard := by
  have hsum_top := sum_ncard_edgeSet_labelGraph C
  have hsum_split : ∑ k : K, ((C.labelGraph k).deleteEdges (F k).edgeSet).edgeSet.ncard +
      ∑ k : K, (F k).edgeSet.ncard = Nat.choose (Fintype.card V) 2 := by
    rw [← Finset.sum_add_distrib, ← hsum_top]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact ncard_edgeSet_deleteEdges_add_ncard_edgeSet (hF k).1
  have hsum_F : ∑ k : K, (F k).edgeSet.ncard ≤ Fintype.card K * (Fintype.card V - 1) := by
    calc
      ∑ k : K, (F k).edgeSet.ncard ≤ (Finset.univ : Finset K).card • (Fintype.card V - 1) :=
        Finset.sum_le_card_nsmul Finset.univ (fun k ↦ (F k).edgeSet.ncard) (Fintype.card V - 1)
          fun k _ ↦ (hF k).2
      _ = Fintype.card K * (Fintype.card V - 1) := by simp
  omega

end EdgeLabelingForest

section EvenDegreeCircuits

/-- Every connected component `c` of an even-degree finite simple graph `H` admits a closed trail
in `H` whose length equals `c.toSimpleGraph.edgeSet.ncard`. -/
theorem exists_closed_isTrail_ncard_of_forall_even_degree
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v)) (c : H.ConnectedComponent) :
    ∃ u : V, ∃ p : H.Walk u u, p.IsTrail ∧ p.length = c.toSimpleGraph.edgeSet.ncard := by
  classical
  have hact : c.toSimpleGraph.IsActiveConnected := c.connected_toSimpleGraph.isActiveConnected
  have hne : Nonempty c := c.connected_toSimpleGraph.nonempty
  have hdeg : ∀ w : c, Even (c.toSimpleGraph.degree w) := fun w ↦ by
    rw [degree_connectedComponent_toSimpleGraph c w]
    exact heven w.1
  obtain ⟨u₀, q, hq⟩ := exists_vertex_closed_isEulerian_iff.mpr ⟨hne, hact, hdeg⟩
  have hinj : Function.Injective c.toSimpleGraph_hom := fun a b hab ↦ Subtype.ext hab
  let p : H.Walk u₀.1 u₀.1 :=
    (q.map c.toSimpleGraph_hom).copy (c.toSimpleGraph_hom_apply u₀) (c.toSimpleGraph_hom_apply u₀)
  have hp_trail : p.IsTrail :=
    (Walk.isTrail_copy _ _ _).mpr (hq.isTrail.map hinj)
  have hp_len : p.length = c.toSimpleGraph.edgeSet.ncard := by
    rw [Walk.length_copy, Walk.length_map, ← coe_edgeFinset, Set.ncard_coe_finset,
      ← hq.edgesFinset_eq, ← q.length_edges]
    change q.edges.length = Multiset.card (Multiset.ofList q.edges)
    simp
  exact ⟨u₀.1, p, hp_trail, hp_len⟩

/-- Every connected component `c` of an even-degree finite simple graph `H` admits a closed trail
in `H` whose length equals `#c.toSimpleGraph.edgeFinset`. -/
theorem exists_closed_isTrail_of_forall_even_degree
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v)) (c : H.ConnectedComponent)
    [Fintype c.toSimpleGraph.edgeSet] :
    ∃ u : V, ∃ p : H.Walk u u, p.IsTrail ∧ p.length = #c.toSimpleGraph.edgeFinset := by
  obtain ⟨u, p, hp, hlen⟩ := exists_closed_isTrail_ncard_of_forall_even_degree heven c
  exact ⟨u, p, hp, by rwa [← Set.ncard_coe_finset, coe_edgeFinset]⟩

/-- Every connected component `c` with at least one edge in an even-degree finite simple graph `H`
admits a circuit in `H` whose length equals `#c.toSimpleGraph.edgeFinset`. -/
theorem exists_walk_isCircuit_of_forall_even_degree
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v)) (c : H.ConnectedComponent)
    [Fintype c.toSimpleGraph.edgeSet] (hpos : 0 < #c.toSimpleGraph.edgeFinset) :
    ∃ u : V, ∃ p : H.Walk u u, p.IsCircuit ∧ p.length = #c.toSimpleGraph.edgeFinset := by
  obtain ⟨u, p, hp, hlen⟩ := exists_closed_isTrail_of_forall_even_degree heven c
  have hne : p ≠ Walk.nil := fun h ↦ by simp [h] at hlen; omega
  exact ⟨u, p, ⟨hp, hne⟩, hlen⟩

/-- Every connected component `c` with at least one edge in an even-degree finite simple graph `H`
admits a circuit in `H` whose length equals `c.toSimpleGraph.edgeSet.ncard`. -/
theorem exists_walk_isCircuit_ncard_of_forall_even_degree
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v)) (c : H.ConnectedComponent)
    (hpos : 0 < c.toSimpleGraph.edgeSet.ncard) :
    ∃ u : V, ∃ p : H.Walk u u, p.IsCircuit ∧ p.length = c.toSimpleGraph.edgeSet.ncard := by
  obtain ⟨u, p, hp, hlen⟩ := exists_closed_isTrail_ncard_of_forall_even_degree heven c
  have hne : p ≠ Walk.nil := fun h ↦ by simp [h] at hlen; omega
  exact ⟨u, p, ⟨hp, hne⟩, hlen⟩

/-- Any closed trail `p : H.Walk u u` lies inside the connected component of `u`, so its length is
at most `#(H.connectedComponentMk u).toSimpleGraph.edgeFinset`. -/
theorem isTrail_length_le_card_connectedComponent_edgeFinset
    {V : Type*} {H : SimpleGraph V} {u : V} {p : H.Walk u u} (hp : p.IsTrail)
    [Fintype (H.connectedComponentMk u).toSimpleGraph.edgeSet] :
    p.length ≤ #(H.connectedComponentMk u).toSimpleGraph.edgeFinset := by
  let c := H.connectedComponentMk u
  have hsupp : ∀ x ∈ p.support, x ∈ c.supp := fun x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
    exact Walk.reachable_of_mem_support p.start_mem_support hx
  let q : c.toSimpleGraph.Walk ⟨u, hsupp u p.start_mem_support⟩
      ⟨u, hsupp u p.end_mem_support⟩ := p.induce c.supp hsupp
  have hmap : q.map (Embedding.induce c.supp).toHom = p := Walk.map_induce p hsupp
  have hq_trail : q.IsTrail :=
    (Walk.isTrail_map_iff_of_injective Subtype.val_injective).mp (hmap ▸ hp)
  have hlen : q.length = p.length :=
    calc
      q.length = (q.map (Embedding.induce c.supp).toHom).length := (Walk.length_map _ q).symm
      _ = p.length := congrArg Walk.length hmap
  exact hlen ▸ hq_trail.length_le_card_edgeFinset

/-- Any closed trail `p : H.Walk u u` in a finite graph `H` has length at most
`(H.connectedComponentMk u).toSimpleGraph.edgeSet.ncard`. -/
theorem isTrail_length_le_ncard_connectedComponent_edgeSet
    {V : Type*} [Finite V] {H : SimpleGraph V} {u : V} {p : H.Walk u u} (hp : p.IsTrail) :
    p.length ≤ (H.connectedComponentMk u).toSimpleGraph.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hle := isTrail_length_le_card_connectedComponent_edgeFinset hp
  rwa [← Set.ncard_coe_finset, coe_edgeFinset] at hle

end EvenDegreeCircuits

section Witness

/-- Concrete non-vacuity witness on `K_4 = (⊤ : SimpleGraph (Fin 4))`: deleting a parity-fixing
forest `F ≤ ⊤` leaves an even-degree graph `⊤ \ F` with at least `3` edges and a genuine
`Walk.IsCircuit` of length `≥ 3`. -/
theorem forest_eulerian_nonvacuous_witness :
    ∃ F ≤ (⊤ : SimpleGraph (Fin 4)), F.IsAcyclic ∧
      3 ≤ ((⊤ : SimpleGraph (Fin 4)) \ F).edgeSet.ncard ∧
      (∀ [DecidableRel ((⊤ : SimpleGraph (Fin 4)) \ F).Adj] (v : Fin 4),
        Even (((⊤ : SimpleGraph (Fin 4)) \ F).degree v)) ∧
      ∃ (u : Fin 4) (p : ((⊤ : SimpleGraph (Fin 4)) \ F).Walk u u),
        p.IsCircuit ∧ 3 ≤ p.length := by
  classical
  let K4 : SimpleGraph (Fin 4) := ⊤
  obtain ⟨F, hFK, hF_acyc, hF_card, hF_even⟩ := exists_forest_parity_deleteEdges K4
  have hdel : K4.deleteEdges F.edgeSet = K4 \ F := K4.deleteEdges_edgeSet F
  rw [hdel] at hF_even
  have hK4_card : K4.edgeSet.ncard = 6 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    decide
  have hH_card : 3 ≤ (K4 \ F).edgeSet.ncard := by
    have hsplit := ncard_edgeSet_deleteEdges_add_ncard_edgeSet hFK
    rw [hdel, hK4_card] at hsplit
    have hF3 : F.edgeSet.ncard ≤ 3 := by simpa using hF_card
    omega
  have hsum : ∑ c : (K4 \ F).ConnectedComponent, c.toSimpleGraph.edgeSet.ncard =
      (K4 \ F).edgeSet.ncard := (K4 \ F).sum_connectedComponent_ncard_edgeSet
  have hcomp_pos : ∃ c : (K4 \ F).ConnectedComponent, 0 < c.toSimpleGraph.edgeSet.ncard := by
    by_contra! h0
    have hz : ∑ c : (K4 \ F).ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = 0 :=
      Finset.sum_eq_zero fun c _ ↦ Nat.le_zero.mp (h0 c)
    omega
  obtain ⟨c, hc_pos⟩ := hcomp_pos
  obtain ⟨u, p, hp, _⟩ :=
    exists_walk_isCircuit_ncard_of_forall_even_degree (fun v ↦ hF_even v) c hc_pos
  exact ⟨F, hFK, hF_acyc, hH_card, hF_even, u, p, hp, hp.three_le_length⟩

end Witness

end Papers.arxiv_2111_13342

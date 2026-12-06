module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.EdgeTreewidthNP
public import Papers.arxiv_2112_07524.MinBisection

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Section 6: NP-Completeness of `EdgeTreewidth` (Claims 5–6 and Theorem 8)

This module completes Section 6 of `arXiv:2112.07524`:

1. `etwReductionGraph G`: given an `n`-vertex graph `G`, constructs `H` by adding an independent
   set `Q` of `n²` vertices universal to `V(G)`.
2. **Claim 5** (`claim5_minBisection_to_etw`): for every even-vertex graph `G`, if `(G, k)` is a
   YES-instance of `MinBisection`, then `(etwReductionGraph G, (n/2) * n² + k)` is a YES-instance
   of `EdgeTreewidth`.
3. **Claim 6** (`claim6_etw_to_minBisection`): for every even-vertex graph `G`, if
   `(etwReductionGraph G, (n/2) * n² + k)` is a YES-instance of `EdgeTreewidth`, then `(G, k)` is
   a YES-instance of `MinBisection`.
4. `padEvenGraph G`: pads an odd-vertex graph with one isolated vertex to obtain an even-vertex
   graph preserving `MinBisection`, yielding `polyTimeReducible_MinBisection_EdgeTreewidth`,
   `EdgeTreewidth_npHard`, and **Theorem 8** (`theorem8_EdgeTreewidth_npComplete`).
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] encMinBisection_graph_polyTime encMinBisection_bound_polyTime
  encMinBisection_mk_polyTime encEdgeTreewidth_graph_polyTime encEdgeTreewidth_bound_polyTime
  encEdgeTreewidth_mk_polyTime

/-! ### 1. The reduction graph `H` (`arXiv:2112.07524`, Section 6, Figure 9) -/

/-- Given `G` on `n = G.distinctVertices.length` vertices, constructs the `(n + n²)`-vertex graph
`H` obtained from `G` (relabeled to `0, …, n - 1`) by adding an independent set `Q = {n, …,
n + n² - 1}` of size `n²` whose vertices are universal to `V(G)`. -/
@[expose] def etwReductionGraph (G : Graph) : Graph :=
  let V := G.distinctVertices
  let n := V.length
  let edges := (List.range n).flatMap fun a ↦
    (((List.range n).filter fun b ↦
      decide (a < b) && G.adjBool (V.getD a 0) (V.getD b 0)).map fun b ↦ (a, b)) ++
    ((List.range (n * n)).map fun q ↦ (a, n + q))
  ⟨List.range (n + n * n), edges⟩

private theorem etwReductionGraph_adj_iff (G : Graph) {u v : ℕ}
    (hu : u < G.distinctVertices.length + G.distinctVertices.length * G.distinctVertices.length)
    (hv : v < G.distinctVertices.length + G.distinctVertices.length * G.distinctVertices.length) :
    (etwReductionGraph G).toSimpleGraph.Adj u v ↔
      (u < G.distinctVertices.length ∧ v < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)) ∨
      (u < G.distinctVertices.length ∧ G.distinctVertices.length ≤ v) ∨
      (G.distinctVertices.length ≤ u ∧ v < G.distinctVertices.length) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [etwReductionGraph, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, hmem | hmem⟩
    · rcases hmem with ⟨a, ha, ⟨b, ⟨hb, _, hadj⟩, rfl, rfl⟩ | ⟨q, _, rfl, rfl⟩⟩
      · exact Or.inl ⟨ha, hb, hadj⟩
      · exact Or.inr (Or.inl ⟨ha, by omega⟩)
    · rcases hmem with ⟨a, ha, ⟨b, ⟨hb, _, hadj⟩, rfl, rfl⟩ | ⟨q, _, rfl, rfl⟩⟩
      · exact Or.inl ⟨hb, ha, hadj.symm⟩
      · exact Or.inr (Or.inr ⟨by omega, ha⟩)
  · rintro (⟨hu', hv', hadj⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩)
    · have hne : u ≠ v := fun h ↦ hadj.ne (by rw [h])
      refine ⟨hne, ?_⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨u, hu', Or.inl ⟨v, ⟨hv', hlt, hadj⟩, rfl, rfl⟩⟩
      · right; exact ⟨v, hv', Or.inl ⟨u, ⟨hu', hgt, hadj.symm⟩, rfl, rfl⟩⟩
    · refine ⟨by omega,
        Or.inl ⟨u, hu', Or.inr ⟨v - G.distinctVertices.length, by omega, rfl, by omega⟩⟩⟩
    · refine ⟨by omega,
        Or.inr ⟨v, hv', Or.inr ⟨u - G.distinctVertices.length, by omega, rfl, by omega⟩⟩⟩

private theorem etwReductionGraph_interedges_card (G : Graph)
    (A : Finset {v // v ∈ (etwReductionGraph G).vertices}) :
    let n := G.distinctVertices.length
    let AG : Finset {v // v ∈ G.vertices} :=
      Finset.univ.filter fun w ↦
        (⟨(G.vertexEquiv.symm w).1,
          List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩ :
          {v // v ∈ (etwReductionGraph G).vertices}) ∈ A
    ((etwReductionGraph G).induced.interedges A Aᶜ).card =
      (G.induced.interedges AG AGᶜ).card +
      (A.filter fun u ↦ u.1 < n).card * (Aᶜ.filter fun u ↦ n ≤ u.1).card +
      (A.filter fun u ↦ n ≤ u.1).card * (Aᶜ.filter fun u ↦ u.1 < n).card := by
  classical
  intro n AG
  let H := etwReductionGraph G
  let E := H.induced.interedges A Aᶜ
  let E1 := E.filter fun p ↦ p.1.1 < n ∧ p.2.1 < n
  let E2 := E.filter fun p ↦ p.1.1 < n ∧ n ≤ p.2.1
  let E3 := E.filter fun p ↦ n ≤ p.1.1 ∧ p.2.1 < n
  have hdisj12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj123 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p h12 h3
    have h3' := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hunion : E = (E1 ∪ E2) ∪ E3 := by
    ext p
    simp only [Finset.mem_union, E1, E2, E3, Finset.mem_filter]
    constructor
    · intro hp
      have hadj : H.induced.Adj p.1 p.2 :=
        ((SimpleGraph.mem_interedges_iff (G := H.induced)).mp hp).2.2
      rw [Graph.induced_adj, etwReductionGraph_adj_iff G
        (List.mem_range.mp p.1.2) (List.mem_range.mp p.2.2)] at hadj
      rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
      · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
      · exact Or.inr ⟨hp, h1, h2⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hE1 : E1.card = (G.induced.interedges AG AGᶜ).card := by
    refine Finset.card_bij
      (fun p hp ↦
        have hlt := (Finset.mem_filter.mp hp).2
        (G.vertexEquiv ⟨p.1.1, hlt.1⟩, G.vertexEquiv ⟨p.2.1, hlt.2⟩))
      ?_ ?_ ?_
    · intro p hp
      have hpE := (Finset.mem_filter.mp hp).1
      have hlt := (Finset.mem_filter.mp hp).2
      rw [SimpleGraph.mem_interedges_iff] at hpE ⊢
      have hadj := hpE.2.2
      rw [Graph.induced_adj, etwReductionGraph_adj_iff G
        (List.mem_range.mp p.1.2) (List.mem_range.mp p.2.2)] at hadj
      have hadjG : G.toSimpleGraph.Adj (G.distinctVertices.getD p.1.1 0)
          (G.distinctVertices.getD p.2.1 0) := by
        rcases hadj with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · omega
        · omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [AG, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hpE.1
      · simp only [Finset.mem_compl, AG, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]
        exact Finset.mem_compl.mp hpE.2.1
      · rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
        exact hadjG
    · intro p1 hp1 p2 hp2 heq
      have h1 := congrArg (fun q ↦ (G.vertexEquiv.symm q.1).1) heq
      have h2 := congrArg (fun q ↦ (G.vertexEquiv.symm q.2).1) heq
      simp only [Equiv.symm_apply_apply] at h1 h2
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro q hq
      rw [SimpleGraph.mem_interedges_iff] at hq
      obtain ⟨hq1, hq2, hadj⟩ := hq
      let i1 := G.vertexEquiv.symm q.1
      let i2 := G.vertexEquiv.symm q.2
      let v1 : {v // v ∈ H.vertices} :=
        ⟨i1.1, List.mem_range.mpr (by have := i1.isLt; omega)⟩
      let v2 : {v // v ∈ H.vertices} :=
        ⟨i2.1, List.mem_range.mpr (by have := i2.isLt; omega)⟩
      have hv1A : v1 ∈ A := (Finset.mem_filter.mp hq1).2
      have hv2Ac : v2 ∈ Aᶜ := by
        rw [Finset.mem_compl] at hq2 ⊢
        intro hmem; exact hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      have hadjH : H.induced.Adj v1 v2 := by
        rw [Graph.induced_adj, etwReductionGraph_adj_iff G
          (List.mem_range.mp v1.2) (List.mem_range.mp v2.2)]
        left
        refine ⟨i1.isLt, i2.isLt, ?_⟩
        rw [← Graph.vertexEquiv_apply G i1, ← Graph.vertexEquiv_apply G i2]
        simp only [i1, i2, Equiv.apply_symm_apply]
        exact hadj
      refine ⟨(v1, v2), Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_interedges_iff (G := H.induced)).mpr ⟨hv1A, hv2Ac, hadjH⟩,
          i1.isLt, i2.isLt⟩, ?_⟩
      exact Prod.ext (G.vertexEquiv.apply_symm_apply q.1) (G.vertexEquiv.apply_symm_apply q.2)
  have hE2 : E2 = (A.filter fun u ↦ u.1 < n) ×ˢ (Aᶜ.filter fun u ↦ n ≤ u.1) := by
    ext ⟨u, v⟩
    simp only [E2, E, Finset.mem_filter, SimpleGraph.mem_interedges_iff, Finset.mem_product]
    constructor
    · rintro ⟨⟨hu, hv, _⟩, h1, h2⟩; exact ⟨⟨hu, h1⟩, ⟨hv, h2⟩⟩
    · rintro ⟨⟨hu, h1⟩, ⟨hv, h2⟩⟩
      refine ⟨⟨hu, hv, ?_⟩, h1, h2⟩
      rw [Graph.induced_adj, etwReductionGraph_adj_iff G
        (List.mem_range.mp u.2) (List.mem_range.mp v.2)]
      exact Or.inr (Or.inl ⟨h1, h2⟩)
  have hE3 : E3 = (A.filter fun u ↦ n ≤ u.1) ×ˢ (Aᶜ.filter fun u ↦ u.1 < n) := by
    ext ⟨u, v⟩
    simp only [E3, E, Finset.mem_filter, SimpleGraph.mem_interedges_iff, Finset.mem_product]
    constructor
    · rintro ⟨⟨hu, hv, _⟩, h1, h2⟩; exact ⟨⟨hu, h1⟩, ⟨hv, h2⟩⟩
    · rintro ⟨⟨hu, h1⟩, ⟨hv, h2⟩⟩
      refine ⟨⟨hu, hv, ?_⟩, h1, h2⟩
      rw [Graph.induced_adj, etwReductionGraph_adj_iff G
        (List.mem_range.mp u.2) (List.mem_range.mp v.2)]
      exact Or.inr (Or.inr ⟨h1, h2⟩)
  calc E.card = ((E1 ∪ E2) ∪ E3).card := congrArg Finset.card hunion
    _ = E1.card + E2.card + E3.card := by
        rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
    _ = (G.induced.interedges AG AGᶜ).card +
        (A.filter fun u ↦ u.1 < n).card * (Aᶜ.filter fun u ↦ n ≤ u.1).card +
        (A.filter fun u ↦ n ≤ u.1).card * (Aᶜ.filter fun u ↦ u.1 < n).card := by
        rw [hE1, hE2, hE3, Finset.card_product, Finset.card_product]

/-- In `etwReductionGraph G`, any suffix `S_i` meeting both `V(G)` and `Q` induces a connected
subgraph, so `layoutComp = layoutSuffix`. -/
private theorem etwReductionGraph_layoutComp_eq_suffix (G : Graph) {N : ℕ}
    (L : Fin N ≃ {v // v ∈ (etwReductionGraph G).vertices}) (i : Fin N)
    (hv0 : ∃ v0 ∈ layoutSuffix L i, v0.1 < G.distinctVertices.length)
    (hq0 : ∃ q0 ∈ layoutSuffix L i, G.distinctVertices.length ≤ q0.1) :
    layoutComp (graphMultigraph (etwReductionGraph G)) L i = layoutSuffix L i := by
  let n := G.distinctVertices.length
  let H := etwReductionGraph G
  rcases hv0 with ⟨v0, hv0_mem, hv0_lt⟩
  rcases hq0 with ⟨q0, hq0_mem, hq0_ge⟩
  have hreach_q0 : ∀ u : {v // v ∈ H.vertices}, (hu : u ∈ layoutSuffix L i) →
      ((graphMultigraph H).toSimpleGraph.induce (layoutSuffix L i)).Reachable
        ⟨u, hu⟩ ⟨q0, hq0_mem⟩ := by
    intro u hu
    rw [graphMultigraph_toSimpleGraph]
    by_cases hult : u.1 < n
    · have hadj : (H.induced.induce (layoutSuffix L i)).Adj ⟨u, hu⟩ ⟨q0, hq0_mem⟩ := by
        change H.toSimpleGraph.Adj u.1 q0.1
        rw [etwReductionGraph_adj_iff G (List.mem_range.mp u.2) (List.mem_range.mp q0.2)]
        exact Or.inr (Or.inl ⟨hult, hq0_ge⟩)
      exact hadj.reachable
    · have h1 : (H.induced.induce (layoutSuffix L i)).Adj ⟨u, hu⟩ ⟨v0, hv0_mem⟩ := by
        change H.toSimpleGraph.Adj u.1 v0.1
        rw [etwReductionGraph_adj_iff G (List.mem_range.mp u.2) (List.mem_range.mp v0.2)]
        exact Or.inr (Or.inr ⟨by omega, hv0_lt⟩)
      have h2 : (H.induced.induce (layoutSuffix L i)).Adj ⟨v0, hv0_mem⟩ ⟨q0, hq0_mem⟩ := by
        change H.toSimpleGraph.Adj v0.1 q0.1
        rw [etwReductionGraph_adj_iff G (List.mem_range.mp v0.2) (List.mem_range.mp q0.2)]
        exact Or.inr (Or.inl ⟨hv0_lt, hq0_ge⟩)
      exact h1.reachable.trans h2.reachable
  ext u
  rw [mem_layoutComp_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hu
    have hLi : L i ∈ layoutSuffix L i :=
      mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply])
    refine ⟨hu, (hreach_q0 (L i) hLi).trans (hreach_q0 u hu).symm⟩

private theorem interedges_swap_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.interedges Sᶜ S).card = (G.interedges S Sᶜ).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_interedges_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    rw [SimpleGraph.mem_interedges_iff] at hq
    exact ⟨(q.2, q.1),
      (SimpleGraph.mem_interedges_iff (G := G)).mpr ⟨hq.2.1, hq.1, hq.2.2.symm⟩, rfl⟩

private theorem card_V_and_Q (G : Graph) :
    let n := G.distinctVertices.length
    (Finset.univ.filter fun u : {v // v ∈ (etwReductionGraph G).vertices} ↦ u.1 < n).card = n ∧
    (Finset.univ.filter fun u : {v // v ∈ (etwReductionGraph G).vertices} ↦ n ≤ u.1).card =
      n * n := by
  intro n
  let H := etwReductionGraph G
  constructor
  · refine (Finset.card_bij (fun (i : Fin n) _ ↦
        (⟨i.1, List.mem_range.mpr (by have := i.isLt; change i.1 < n + n * n; omega)⟩ :
          {v // v ∈ H.vertices}))
      ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro i1 _ i2 _ h; exact Fin.ext (congrArg Subtype.val h)
    · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
  · refine (Finset.card_bij (fun (q : Fin (n * n)) _ ↦
        (⟨n + q.1, List.mem_range.mpr (by have := q.isLt; change n + q.1 < n + n * n; omega)⟩ :
          {v // v ∈ H.vertices}))
      ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right n q.1⟩
    · intro q1 _ q2 _ h
      exact Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega)
    · intro u hu
      have hge := (Finset.mem_filter.mp hu).2
      have hlt : u.1 < n + n * n := List.mem_range.mp u.2
      exact ⟨⟨u.1 - n, by omega⟩, Finset.mem_univ _, Subtype.ext (by dsimp only; omega)⟩

private theorem card_filter_add_compl {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (P : α → Prop) [DecidablePred P] :
    (A.filter P).card + (Aᶜ.filter P).card = (Finset.univ.filter P).card := by
  have hdisj : Disjoint (A.filter P) (Aᶜ.filter P) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
  tauto

private theorem card_AG_eq_card_filter_V (G : Graph)
    (A : Finset {v // v ∈ (etwReductionGraph G).vertices}) :
    let n := G.distinctVertices.length
    (Finset.univ.filter fun w : {v // v ∈ G.vertices} ↦
      (⟨(G.vertexEquiv.symm w).1,
        List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩ :
        {v // v ∈ (etwReductionGraph G).vertices}) ∈ A).card =
      (A.filter fun u ↦ u.1 < n).card := by
  intro n
  refine Finset.card_bij
    (fun w _ ↦ (⟨(G.vertexEquiv.symm w).1,
      List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩ :
      {v // v ∈ (etwReductionGraph G).vertices}))
    ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, (G.vertexEquiv.symm w).isLt⟩
  · intro w1 _ w2 _ h
    exact G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val h))
  · intro u hu
    have ⟨huA, hult⟩ := Finset.mem_filter.mp hu
    refine ⟨G.vertexEquiv ⟨u.1, hult⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [Equiv.symm_apply_apply]; exact huA
    · simp only [Equiv.symm_apply_apply]

/-! ### 2. Claim 5: `MinBisection` YES-instance implies `EdgeTreewidth` YES-instance -/

/-- **Claim 5** (`arXiv:2112.07524`, Section 6): for every graph `G` with an even number `n` of
distinct vertices, if `(G, k)` is a YES-instance of `MinBisection`, then
`(etwReductionGraph G, (n / 2) * n² + k)` is a YES-instance of `EdgeTreewidth`. -/
theorem claim5_minBisection_to_etw {G : Graph} {k : ℕ}
    (heven : Even G.distinctVertices.length)
    (hmb : (⟨G, k⟩ : MinBisectionInstance) ∈ MinBisection) :
    let n := G.distinctVertices.length
    (⟨etwReductionGraph G, (n / 2) * (n * n) + k⟩ : EdgeTreewidthInstance) ∈ EdgeTreewidth := by
  classical
  intro n
  let H := etwReductionGraph G
  change etw (graphMultigraph H) ≤ (n / 2) * (n * n) + k
  rw [etw_le_iff, hasEtwLe_iff]
  by_cases hn0 : n = 0
  · have hHcard : Fintype.card {v // v ∈ H.vertices} = 0 := by
      rw [Graph.card_vertexSubtype]
      change (List.range (n + n * n)).toFinset.card = 0
      rw [hn0]; simp
    let L : Fin 0 ≃ {v // v ∈ H.vertices} := (Fintype.equivFinOfCardEq hHcard).symm
    refine ⟨0, L, layoutCost_le_iff.mpr fun i ↦ Fin.elim0 i⟩
  · rcases heven with ⟨m, hm⟩
    have hn_eq : n = 2 * m := by omega
    have hm_pos : 1 ≤ m := by omega
    have hdiv : n / 2 = m := by omega
    rcases hmb with ⟨V1, h1, h2, hcut⟩
    dsimp only at hcut
    have hGcard : Fintype.card {v // v ∈ G.vertices} = n := by
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    have hsum_V : V1.card + V1ᶜ.card = n := by rw [Finset.card_add_card_compl, hGcard]
    have hV1_card : V1.card = m := by omega
    have hV2_card : V1ᶜ.card = m := by omega
    let eV1 : Fin m ≃ {w // w ∈ V1} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hV1_card])).symm
    let eV2 : Fin m ≃ {w // w ∈ V1ᶜ} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hV2_card])).symm
    let toVH (w : {v // v ∈ G.vertices}) : {v // v ∈ H.vertices} :=
      ⟨(G.vertexEquiv.symm w).1,
        List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; change _ < n + n * n; omega)⟩
    let toQH (q : Fin (n * n)) : {v // v ∈ H.vertices} :=
      ⟨n + q.1, List.mem_range.mpr (by have := q.isLt; change n + q.1 < n + n * n; omega)⟩
    -- Build layout `L = V₁ · Q · V₂` on `N = n + n * n = m + n * n + m`.
    let Lfun : Fin (n + n * n) → {v // v ∈ H.vertices} := fun idx ↦
      if h1 : idx.1 < m then toVH (eV1 ⟨idx.1, h1⟩).1
      else if h2 : idx.1 < m + n * n then toQH ⟨idx.1 - m, by omega⟩
      else toVH (eV2 ⟨idx.1 - (m + n * n), by omega⟩).1
    have hLfun_inj : Function.Injective Lfun := by
      intro i j hij
      dsimp only [Lfun] at hij
      split_ifs at hij with h1i h1j h2j h2i h1j' h2j' h1j'' h2j''
      · have hw : (eV1 ⟨i.1, h1i⟩).1 = (eV1 ⟨j.1, h1j⟩).1 :=
          G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val hij))
        have hfeq := congrArg Fin.val (eV1.injective (Subtype.ext hw))
        exact Fin.ext hfeq
      · have hval := congrArg Subtype.val hij; dsimp only [toVH, toQH] at hval
        have := (G.vertexEquiv.symm (eV1 ⟨i.1, h1i⟩).1).isLt; omega
      · have hw : (eV1 ⟨i.1, h1i⟩).1 = (eV2 ⟨j.1 - (m + n * n), by omega⟩).1 :=
          G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val hij))
        exact ((Finset.mem_compl.mp (eV2 _).2) (hw ▸ (eV1 _).2)).elim
      · have hval := congrArg Subtype.val hij; dsimp only [toVH, toQH] at hval
        have := (G.vertexEquiv.symm (eV1 ⟨j.1, h1j'⟩).1).isLt; omega
      · have hval := congrArg Subtype.val hij; dsimp only [toQH] at hval
        exact Fin.ext (by omega)
      · have hval := congrArg Subtype.val hij; dsimp only [toVH, toQH] at hval
        have := (G.vertexEquiv.symm (eV2 ⟨j.1 - (m + n * n), by omega⟩).1).isLt; omega
      · have hw : (eV2 ⟨i.1 - (m + n * n), by omega⟩).1 = (eV1 ⟨j.1, h1j''⟩).1 :=
          G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val hij))
        exact ((Finset.mem_compl.mp (eV2 _).2) (hw.symm ▸ (eV1 _).2)).elim
      · have hval := congrArg Subtype.val hij; dsimp only [toVH, toQH] at hval
        have := (G.vertexEquiv.symm (eV2 ⟨i.1 - (m + n * n), by omega⟩).1).isLt; omega
      · have hw : (eV2 ⟨i.1 - (m + n * n), by omega⟩).1 =
            (eV2 ⟨j.1 - (m + n * n), by omega⟩).1 :=
          G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val hij))
        have hfeq := congrArg Fin.val (eV2.injective (Subtype.ext hw))
        dsimp only at hfeq; exact Fin.ext (by omega)
    have hHcard : Fintype.card {v // v ∈ H.vertices} = n + n * n := by
      rw [Graph.card_vertexSubtype]
      change (List.range (n + n * n)).toFinset.card = n + n * n
      rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    let L : Fin (n + n * n) ≃ {v // v ∈ H.vertices} :=
      Equiv.ofBijective Lfun ((Fintype.bijective_iff_injective_and_card Lfun).mpr
        ⟨hLfun_inj, by rw [Fintype.card_fin, hHcard]⟩)
    refine ⟨n + n * n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    -- Helper: `cut_G ≤ n * n` for any subset `S` of `G`.
    have hcutG_le_nn : ∀ S : Finset {v // v ∈ G.vertices},
        (G.induced.interedges S Sᶜ).card ≤ n * n := fun S ↦ by
      have hsub : G.induced.interedges S Sᶜ ⊆ S ×ˢ Sᶜ := fun p hp ↦ by
        rw [SimpleGraph.mem_interedges_iff] at hp
        exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
      calc (G.induced.interedges S Sᶜ).card
          ≤ (S ×ˢ Sᶜ).card := Finset.card_le_card hsub
        _ = S.card * Sᶜ.card := Finset.card_product S Sᶜ
        _ ≤ n * n := Nat.mul_le_mul (by rw [← hGcard]; exact Finset.card_le_univ S)
            (by rw [← hGcard]; exact Finset.card_le_univ Sᶜ)
    -- Helper: `L j` membership characterization by range.
    have hL_lt_n_iff : ∀ j : Fin (n + n * n), (L j).1 < n ↔ j.1 < m ∨ m + n * n ≤ j.1 := by
      intro j
      change (Lfun j).1 < n ↔ _
      dsimp only [Lfun]
      split_ifs with h1 h2
      · simp only [toVH, h1, true_or, iff_true]; exact (G.vertexEquiv.symm _).isLt
      · simp only [toQH]; omega
      · simp only [toVH]
        have := (G.vertexEquiv.symm (eV2 ⟨j.1 - (m + n * n), by omega⟩).1).isLt; omega
    have hVQ : (Finset.univ.filter fun u : {v // v ∈ H.vertices} ↦ u.1 < n).card = n ∧
        (Finset.univ.filter fun u : {v // v ∈ H.vertices} ↦ n ≤ u.1).card = n * n :=
      card_V_and_Q G
    let C : Finset {v // v ∈ H.vertices} :=
      Finset.univ.filter fun u ↦ u ∈ layoutComp (graphMultigraph H) L i
    have hC_coe : (C : Set {v // v ∈ H.vertices}) = layoutComp (graphMultigraph H) L i := by
      ext u; simp [C]
    rw [deltaEC_eq, ← hC_coe, edgeCut_graphMultigraph_ncard, etwReductionGraph_interedges_card]
    let CG : Finset {v // v ∈ G.vertices} :=
      Finset.univ.filter fun w ↦ toVH w ∈ C
    change (G.induced.interedges CG CGᶜ).card +
        (C.filter fun u ↦ u.1 < n).card * (Cᶜ.filter fun u ↦ n ≤ u.1).card +
        (C.filter fun u ↦ n ≤ u.1).card * (Cᶜ.filter fun u ↦ u.1 < n).card ≤
      (n / 2) * (n * n) + k
    -- Split into the 3 index regimes of Claim 5!
    by_cases hi1 : i.1 < m
    · -- Case 1: `i < m` (`L i ∈ V₁`). `S_i` meets both `V(G)` and `Q`, so `C = S_i`.
      have hcomp_eq : layoutComp (graphMultigraph H) L i = layoutSuffix L i :=
        etwReductionGraph_layoutComp_eq_suffix G L i
          ⟨L i, mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply]),
            (hL_lt_n_iff i).mpr (Or.inl hi1)⟩
          ⟨L ⟨m, by omega⟩, mem_layoutSuffix_iff.mpr (by
            rw [Equiv.symm_apply_apply]; change i.1 ≤ m; omega), by
            have hnot := (hL_lt_n_iff ⟨m, by omega⟩).not.mpr (by
              have hnn : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
              dsimp only; omega)
            change ¬ (L ⟨m, by omega⟩).1 < n at hnot; omega⟩
      have hC_iff : ∀ u, u ∈ C ↔ i ≤ L.symm u := fun u ↦ by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hcomp_eq, mem_layoutSuffix_iff]
      have hCQ_compl : (Cᶜ.filter fun u ↦ n ≤ u.1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hge
        have hnot := (hC_iff u).not.mp (Finset.mem_compl.mp hu)
        have hjlt : (L.symm u).1 < i.1 := by change ¬ i.1 ≤ (L.symm u).1 at hnot; omega
        have hlt := (hL_lt_n_iff (L.symm u)).mpr (Or.inl (by omega))
        rw [Equiv.apply_symm_apply] at hlt; omega
      have hCV_compl : (Cᶜ.filter fun u ↦ u.1 < n).card ≤ m - 1 := by
        have hsub : (Cᶜ.filter fun u ↦ u.1 < n) ⊆
            (Finset.univ : Finset (Fin i.1)).map ⟨fun j ↦ L ⟨j.1, by omega⟩,
              fun j1 j2 h ↦ Fin.ext (by have := congrArg Fin.val (L.injective h); exact this)⟩ := by
          intro u hu
          have hnot := (hC_iff u).not.mp (Finset.mem_compl.mp (Finset.mem_filter.mp hu).1)
          have hjlt : (L.symm u).1 < i.1 := by change ¬ i.1 ≤ (L.symm u).1 at hnot; omega
          exact Finset.mem_map.mpr ⟨⟨(L.symm u).1, hjlt⟩, Finset.mem_univ _, L.apply_symm_apply u⟩
        calc (Cᶜ.filter fun u ↦ u.1 < n).card
            ≤ _ := Finset.card_le_card hsub
          _ = i.1 := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
          _ ≤ m - 1 := by omega
      have hCQ_le : (C.filter fun u ↦ n ≤ u.1).card ≤ n * n := by
        have := card_filter_add_compl C (fun u ↦ n ≤ u.1)
        rw [hVQ.2] at this; omega
      have h1 := hcutG_le_nn CG
      rw [hCQ_compl, Nat.mul_zero, Nat.add_zero, hdiv]
      calc (G.induced.interedges CG CGᶜ).card +
            (C.filter fun u ↦ n ≤ u.1).card * (Cᶜ.filter fun u ↦ u.1 < n).card
          ≤ n * n + (n * n) * (m - 1) :=
            Nat.add_le_add h1 (Nat.mul_le_mul hCQ_le hCV_compl)
        _ = m * (n * n) := by
            rw [Nat.mul_comm (n * n) (m - 1)]
            calc n * n + (m - 1) * (n * n) = (1 + (m - 1)) * (n * n) := by
                  rw [Nat.add_mul, Nat.one_mul]
              _ = m * (n * n) := by congr 1; omega
        _ ≤ m * (n * n) + k := Nat.le_add_right _ _
    · by_cases hi2 : i.1 < m + n * n
      · -- Case 2: `m ≤ i < m + n²` (`L i ∈ Q`). `C = S_i`, `CG = V₁ᶜ`.
        have hcomp_eq : layoutComp (graphMultigraph H) L i = layoutSuffix L i :=
          etwReductionGraph_layoutComp_eq_suffix G L i
            ⟨L ⟨m + n * n, by omega⟩, mem_layoutSuffix_iff.mpr (by
              rw [Equiv.symm_apply_apply]; change i.1 ≤ m + n * n; omega),
              (hL_lt_n_iff ⟨m + n * n, by omega⟩).mpr (Or.inr le_rfl)⟩
            ⟨L i, mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply]), by
              have := (hL_lt_n_iff i).not.mpr (by omega); omega⟩
        have hC_iff : ∀ u, u ∈ C ↔ i ≤ L.symm u := fun u ↦ by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hcomp_eq,
            mem_layoutSuffix_iff]
        have hCG_eq : CG = V1ᶜ := by
          ext w
          simp only [CG, Finset.mem_filter, Finset.mem_univ, true_and, hC_iff]
          constructor
          · intro hge
            by_contra hwV1
            have hwV1' : w ∈ V1 := by simpa using hwV1
            let j : Fin (n + n * n) := ⟨(eV1.symm ⟨w, hwV1'⟩).1, by
              have := (eV1.symm ⟨w, hwV1'⟩).isLt; omega⟩
            have hLj : L j = toVH w := by
              change Lfun j = toVH w
              have hjlt : j.1 < m := (eV1.symm ⟨w, hwV1'⟩).isLt
              dsimp only [Lfun]; simp only [hjlt, ↓reduceDIte]
              have : eV1 ⟨j.1, hjlt⟩ = ⟨w, hwV1'⟩ := eV1.apply_symm_apply ⟨w, hwV1'⟩
              rw [this]
            have hsym : L.symm (toVH w) = j := by rw [← hLj, Equiv.symm_apply_apply]
            rw [hsym] at hge
            have hjlt : j.1 < m := (eV1.symm ⟨w, hwV1'⟩).isLt
            change i.1 ≤ j.1 at hge; omega
          · intro hwV2
            let j : Fin (n + n * n) := ⟨m + n * n + (eV2.symm ⟨w, hwV2⟩).1, by
              have := (eV2.symm ⟨w, hwV2⟩).isLt; omega⟩
            have hLj : L j = toVH w := by
              change Lfun j = toVH w
              have hnot1 : ¬ j.1 < m := by dsimp only [j]; omega
              have hnot2 : ¬ j.1 < m + n * n := by dsimp only [j]; omega
              dsimp only [Lfun]; simp only [hnot1, hnot2, ↓reduceDIte]
              have hfin : (⟨j.1 - (m + n * n), by omega⟩ : Fin m) = eV2.symm ⟨w, hwV2⟩ :=
                Fin.ext (by dsimp only [j]; omega)
              rw [hfin, eV2.apply_symm_apply]
            have hsym : L.symm (toVH w) = j := by rw [← hLj, Equiv.symm_apply_apply]
            rw [hsym]; change i.1 ≤ j.1; dsimp only [j]; omega
        have hCV_card : (C.filter fun u ↦ u.1 < n).card = m := by
          rw [← card_AG_eq_card_filter_V G C]; change CG.card = m; rw [hCG_eq, hV2_card]
        have hCVc_card : (Cᶜ.filter fun u ↦ u.1 < n).card = m := by
          have := card_filter_add_compl C (fun u ↦ u.1 < n)
          rw [hVQ.1, hCV_card] at this; omega
        have hQ_sum : (C.filter fun u ↦ n ≤ u.1).card + (Cᶜ.filter fun u ↦ n ≤ u.1).card =
            n * n := by
          rw [card_filter_add_compl, hVQ.2]
        rw [hCV_card, hCVc_card, hCG_eq, compl_compl, interedges_swap_card, hdiv]
        have hQmul : m * (Cᶜ.filter fun u ↦ n ≤ u.1).card +
            (C.filter fun u ↦ n ≤ u.1).card * m = m * (n * n) := by
          rw [Nat.mul_comm _ m, ← Nat.mul_add, Nat.add_comm, hQ_sum]
        omega
      · -- Case 3: `m + n² ≤ i` (`L i ∈ V₂`). `C ⊆ S_i ⊆ V₂`, so `C ∩ Q = ∅` and `CG ⊆ V₁ᶜ`.
        have hCG_sub : CG ⊆ V1ᶜ := by
          intro w hw
          have hwC : toVH w ∈ C := (Finset.mem_filter.mp hw).2
          have hwS : toVH w ∈ layoutSuffix L i :=
            (mem_layoutComp_iff.mp (Finset.mem_filter.mp hwC).2).1
          rw [mem_layoutSuffix_iff] at hwS
          by_contra hwV1
          have hwV1' : w ∈ V1 := by simpa using hwV1
          let j : Fin (n + n * n) := ⟨(eV1.symm ⟨w, hwV1'⟩).1, by
            have := (eV1.symm ⟨w, hwV1'⟩).isLt; omega⟩
          have hLj : L j = toVH w := by
            change Lfun j = toVH w
            have hjlt : j.1 < m := (eV1.symm ⟨w, hwV1'⟩).isLt
            dsimp only [Lfun]; simp only [hjlt, ↓reduceDIte]
            have : eV1 ⟨j.1, hjlt⟩ = ⟨w, hwV1'⟩ := eV1.apply_symm_apply ⟨w, hwV1'⟩
            rw [this]
          have hsym : L.symm (toVH w) = j := by rw [← hLj, Equiv.symm_apply_apply]
          rw [hsym] at hwS
          have hjlt : j.1 < m := (eV1.symm ⟨w, hwV1'⟩).isLt
          change i.1 ≤ j.1 at hwS; omega
        have hCQ_zero : (C.filter fun u ↦ n ≤ u.1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hge
          have huS := (mem_layoutComp_iff.mp (Finset.mem_filter.mp hu).2).1
          rw [mem_layoutSuffix_iff] at huS
          change i.1 ≤ (L.symm u).1 at huS
          have hlt := (hL_lt_n_iff (L.symm u)).mpr (Or.inr (by omega))
          rw [Equiv.apply_symm_apply] at hlt; omega
        have hCQc : (Cᶜ.filter fun u ↦ n ≤ u.1).card = n * n := by
          have := card_filter_add_compl C (fun u ↦ n ≤ u.1)
          rw [hCQ_zero, hVQ.2] at this; omega
        have hCV_eq : (C.filter fun u ↦ u.1 < n).card = CG.card :=
          (card_AG_eq_card_filter_V G C).symm
        have hCG_le_m : CG.card ≤ m := (Finset.card_le_card hCG_sub).trans hV2_card.le
        rw [hCQ_zero, Nat.zero_mul, Nat.add_zero, hCQc, hCV_eq, hdiv]
        by_cases hCG_eq_m : CG.card = m
        · have hCG_eq : CG = V1ᶜ := Finset.eq_of_subset_of_card_le hCG_sub (by omega)
          rw [hCG_eq_m, hCG_eq, compl_compl, interedges_swap_card]
          omega
        · have h1 := hcutG_le_nn CG
          have hCG_lt : CG.card ≤ m - 1 := by omega
          calc (G.induced.interedges CG CGᶜ).card + CG.card * (n * n)
              ≤ n * n + (m - 1) * (n * n) :=
                Nat.add_le_add h1 (Nat.mul_le_mul_right _ hCG_lt)
            _ = (1 + (m - 1)) * (n * n) := by rw [Nat.add_mul, Nat.one_mul]
            _ = m * (n * n) := by congr 1; omega
            _ ≤ m * (n * n) + k := Nat.le_add_right _ _

/-! ### 3. Claim 6: `EdgeTreewidth` YES-instance implies `MinBisection` YES-instance -/

/-- **Claim 6** (`arXiv:2112.07524`, Section 6): for every graph `G` with an even number `n` of
distinct vertices and any `k : ℕ`, if `(etwReductionGraph G, (n / 2) * n² + k)` is a YES-instance
of `EdgeTreewidth`, then `(G, k)` is a YES-instance of `MinBisection`. -/
theorem claim6_etw_to_minBisection {G : Graph} {k : ℕ}
    (heven : Even G.distinctVertices.length)
    (hetw : let n := G.distinctVertices.length
      (⟨etwReductionGraph G, (n / 2) * (n * n) + k⟩ : EdgeTreewidthInstance) ∈ EdgeTreewidth) :
    (⟨G, k⟩ : MinBisectionInstance) ∈ MinBisection := by
  classical
  let n := G.distinctVertices.length
  let H := etwReductionGraph G
  have hGcard : Fintype.card {v // v ∈ G.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  by_cases hn0 : n = 0
  · refine ⟨∅, ?_, ?_, ?_⟩
    · simp
    · have hc : (∅ : Finset {v // v ∈ G.vertices})ᶜ.card = 0 := by
        have := Finset.card_add_card_compl (∅ : Finset {v // v ∈ G.vertices})
        rw [hGcard, hn0, Finset.card_empty] at this; omega
      omega
    · simp
  · rcases heven with ⟨m, hm⟩
    have hn_eq : n = 2 * m := by omega
    have hm_pos : 1 ≤ m := by omega
    have hdiv : n / 2 = m := by omega
    -- If `m * m ≤ k`, ANY balanced subset of size `m` trivially has cut ≤ `m * m ≤ k`!
    by_cases hk_big : m * m ≤ k
    · let embM : Fin m ↪ {v // v ∈ G.vertices} :=
        ⟨fun j ↦ G.vertexEquiv ⟨j.1, by omega⟩,
          fun j1 j2 h ↦ Fin.ext (congrArg (Fin.val (n := G.distinctVertices.length))
            (G.vertexEquiv.injective h))⟩
      let S : Finset {v // v ∈ G.vertices} := (Finset.univ : Finset (Fin m)).map embM
      have hScard : S.card = m := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hSccard : Sᶜ.card = m := by
        have := Finset.card_add_card_compl S; rw [hGcard, hScard] at this; omega
      have hsub : G.induced.interedges S Sᶜ ⊆ S ×ˢ Sᶜ := fun p hp ↦ by
        rw [SimpleGraph.mem_interedges_iff] at hp
        exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
      refine ⟨S, by omega, by omega, ?_⟩
      calc (G.induced.interedges S Sᶜ).card
          ≤ (S ×ˢ Sᶜ).card := Finset.card_le_card hsub
        _ = m * m := by rw [Finset.card_product, hScard, hSccard]
        _ ≤ k := hk_big
    · -- Main case: `k < m * m`, following the proof of Claim 6 in `arXiv:2112.07524`.
      have hk_lt : k < m * m := by omega
      change etw (graphMultigraph H) ≤ (n / 2) * (n * n) + k at hetw
      rw [etw_le_iff, hasEtwLe_iff] at hetw
      rcases hetw with ⟨N, L, hL⟩
      have hHcard : Fintype.card {v // v ∈ H.vertices} = n + n * n := by
        rw [Graph.card_vertexSubtype]
        change (List.range (n + n * n)).toFinset.card = n + n * n
        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hN : N = n + n * n := by
        have := Fintype.card_congr L
        rw [Fintype.card_fin, hHcard] at this; exact this
      have hVQ : (Finset.univ.filter fun u : {v // v ∈ H.vertices} ↦ u.1 < n).card = n ∧
          (Finset.univ.filter fun u : {v // v ∈ H.vertices} ↦ n ≤ u.1).card = n * n :=
        card_V_and_Q G
      -- Prefix count `f t = |{r < t | (L r).1 < n}|` grows by 0 or 1 at each step.
      let f (t : ℕ) : ℕ :=
        ((Finset.univ : Finset (Fin N)).filter fun r ↦ r.1 < t ∧ (L r).1 < n).card
      have hf0 : f 0 = 0 := by simp [f]
      have hfN : f N = n := by
        have h1 : (Finset.univ.filter fun r : Fin N ↦ r.1 < N ∧ (L r).1 < n).card =
            (Finset.univ.filter fun u : {v // v ∈ H.vertices} ↦ u.1 < n).card := by
          refine Finset.card_bij (fun r _ ↦ L r) ?_ ?_ ?_
          · intro r hr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩
          · intro r1 _ r2 _ h; exact L.injective h
          · intro u hu
            exact ⟨L.symm u, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (L.symm u).isLt,
               by rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hu).2⟩,
              L.apply_symm_apply u⟩
        exact h1.trans hVQ.1
      have hf_step : ∀ t (ht : t < N),
          f (t + 1) = f t + if (L ⟨t, ht⟩).1 < n then 1 else 0 := by
        intro t ht
        have hsplit : (Finset.univ.filter fun r : Fin N ↦ r.1 < t + 1 ∧ (L r).1 < n) =
            (Finset.univ.filter fun r : Fin N ↦ r.1 < t ∧ (L r).1 < n) ∪
            (Finset.univ.filter fun r : Fin N ↦ r.1 = t ∧ (L r).1 < n) := by
          ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hdisj : Disjoint
            (Finset.univ.filter fun r : Fin N ↦ r.1 < t ∧ (L r).1 < n)
            (Finset.univ.filter fun r : Fin N ↦ r.1 = t ∧ (L r).1 < n) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
        dsimp only [f]
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
        congr 1
        split_ifs with hlt
        · have heq : (Finset.univ.filter fun r : Fin N ↦ r.1 = t ∧ (L r).1 < n) = {⟨t, ht⟩} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, _⟩ ↦ Fin.ext h1, fun h ↦ by subst h; exact ⟨rfl, hlt⟩⟩
          rw [heq, Finset.card_singleton]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _ ⟨h1, h2⟩
          have hr : r = ⟨t, ht⟩ := Fin.ext h1
          exact hlt (hr ▸ h2)
      -- Pick the smallest `i₀ ≤ N` with `f i₀ = m` (`0 < i₀ < N` and `(L (i₀ - 1)).1 < n`).
      have hex_m : ∃ t ≤ N, f t = m := by
        suffices h : ∀ a ≤ N, ∀ target ≤ f a, ∃ t ≤ a, f t = target from
          h N le_rfl m (by omega)
        intro a
        induction a with
        | zero => intro _ target ht; refine ⟨0, le_rfl, by omega⟩
        | succ a ih =>
          intro ha target ht
          have hstep := hf_step a (by omega)
          by_cases hle : target ≤ f a
          · obtain ⟨t, hta, hft⟩ := ih (by omega) target hle
            exact ⟨t, by omega, hft⟩
          · refine ⟨a + 1, le_rfl, ?_⟩
            split_ifs at hstep <;> omega
      let i0 := Nat.find hex_m
      have hi0_spec : i0 ≤ N ∧ f i0 = m := Nat.find_spec hex_m
      have hi0_min : ∀ t < i0, ¬ (t ≤ N ∧ f t = m) := fun t ht ↦ Nat.find_min hex_m ht
      have hi0_pos : 0 < i0 := by
        by_contra h0
        have hi0z : i0 = 0 := by omega
        have hfm := hi0_spec.2
        rw [hi0z, hf0] at hfm; omega
      have hi0_lt_N : i0 < N := by
        by_contra hge
        have : i0 = N := by omega
        rw [this] at hi0_spec; omega
      have hi0_prev_lt : (L ⟨i0 - 1, by omega⟩).1 < n := by
        have hstep := hf_step (i0 - 1) (by omega)
        have hsub : i0 - 1 + 1 = i0 := by omega
        rw [hsub] at hstep
        by_contra hge
        simp only [hge, ↓reduceIte, Nat.add_zero] at hstep
        exact hi0_min (i0 - 1) (by omega) ⟨by omega, hstep.symm.trans hi0_spec.2⟩
      let i : Fin N := ⟨i0, hi0_lt_N⟩
      -- Helper: for any `idx : Fin N`, `|(layoutSuffix L idx) ∩ V(G)| = n - f idx.1`.
      have hV_suff_card : ∀ idx : Fin N,
          let S_idx : Finset {v // v ∈ H.vertices} :=
            Finset.univ.filter fun u ↦ u ∈ layoutSuffix L idx
          (S_idxᶜ.filter fun u ↦ u.1 < n).card = f idx.1 ∧
          (S_idx.filter fun u ↦ u.1 < n).card = n - f idx.1 := by
        intro idx S_idx
        have h1 : (S_idxᶜ.filter fun u ↦ u.1 < n).card = f idx.1 := by
          refine (Finset.card_bij (fun r _ ↦ L r) ?_ ?_ ?_).symm
          · intro r hr
            have ⟨hr1, hr2⟩ := (Finset.mem_filter.mp hr).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ?_, hr2⟩
            simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_layoutSuffix_iff, Equiv.symm_apply_apply]
            change ¬ idx.1 ≤ r.1; omega
          · intro r1 _ r2 _ h; exact L.injective h
          · intro u hu
            have ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
            have hnot : ¬ idx ≤ L.symm u := by
              simpa [S_idx, mem_layoutSuffix_iff] using Finset.mem_compl.mp hu1
            refine ⟨L.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by change ¬ idx.1 ≤ (L.symm u).1 at hnot; omega,
              by rw [Equiv.apply_symm_apply]; exact hu2⟩, L.apply_symm_apply u⟩
        have h2 := card_filter_add_compl S_idx (fun u ↦ u.1 < n)
        rw [hVQ.1, h1] at h2
        exact ⟨h1, by omega⟩
      -- Step 1: Prove `S_i ∩ Q ≠ ∅`!
      have hSi_Q : ∃ q0 ∈ layoutSuffix L i, n ≤ q0.1 := by
        by_contra hnoQ
        push Not at hnoQ
        -- All `n² ≥ 4` vertices of `Q` lie before `i`; pick the largest index `j` with `L j ∈ Q`.
        let Qidx : Finset (Fin N) := Finset.univ.filter fun r ↦ n ≤ (L r).1
        have hQidx_ne : Qidx.Nonempty := by
          let q : {v // v ∈ H.vertices} := ⟨n, List.mem_range.mpr (by
            change n < n + n * n
            have : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega); omega)⟩
          exact ⟨L.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply]⟩⟩
        obtain ⟨j, hj_mem, hj_max⟩ := Qidx.exists_max_image Fin.val hQidx_ne
        have hjQ : n ≤ (L j).1 := (Finset.mem_filter.mp hj_mem).2
        have hj_lt_i : j.1 < i0 := by
          by_contra hge
          have hmemS : L j ∈ layoutSuffix L i :=
            mem_layoutSuffix_iff.mpr (by
              rw [Equiv.symm_apply_apply]; change i0 ≤ j.1; omega)
          exact (not_le.mpr (hnoQ (L j) hmemS)) hjQ
        have hj_ne_prev : j.1 ≠ i0 - 1 := fun h ↦ by
          have : j = ⟨i0 - 1, by omega⟩ := Fin.ext h
          rw [this] at hjQ; omega
        have hj_lt_prev : j.1 < i0 - 1 := by omega
        -- At index `j`: `S_j` contains `L j ∈ Q` AND `L (i0 - 1) ∈ V(G)`, so `C_j = S_j`.
        have hprev_in_Sj : L ⟨i0 - 1, by omega⟩ ∈ layoutSuffix L j :=
          mem_layoutSuffix_iff.mpr (by
            rw [Equiv.symm_apply_apply]; change j.1 ≤ i0 - 1; omega)
        have hcomp_j : layoutComp (graphMultigraph H) L j = layoutSuffix L j :=
          etwReductionGraph_layoutComp_eq_suffix G L j
            ⟨L ⟨i0 - 1, by omega⟩, hprev_in_Sj, hi0_prev_lt⟩
            ⟨L j, mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply]), hjQ⟩
        let Sj : Finset {v // v ∈ H.vertices} :=
          Finset.univ.filter fun u ↦ u ∈ layoutSuffix L j
        have hSj_coe : (Sj : Set {v // v ∈ H.vertices}) = layoutComp (graphMultigraph H) L j := by
          ext u; simp [Sj, hcomp_j]
        have hdelta_j : deltaEC (graphMultigraph H) L j ≤ m * (n * n) + k := by
          have := (le_layoutCost (deltaEC (graphMultigraph H) L) j).trans hL
          rwa [hdiv] at this
        rw [deltaEC_eq, ← hSj_coe, edgeCut_graphMultigraph_ncard,
          etwReductionGraph_interedges_card] at hdelta_j
        change _ + (Sj.filter fun u ↦ u.1 < n).card * (Sjᶜ.filter fun u ↦ n ≤ u.1).card + _ ≤
          m * (n * n) + k at hdelta_j
        -- Bound `|(Sj ∩ V(G))| ≥ m + 1` and `|(Sjᶜ ∩ Q)| = n² - 1`!
        have hfj_lt : f j.1 ≤ m - 1 := by
          have hsub : (Finset.univ.filter fun r : Fin N ↦ r.1 < j.1 ∧ (L r).1 < n) ⊆
              (Finset.univ.filter fun r : Fin N ↦ r.1 < i0 - 1 ∧ (L r).1 < n) := by
            intro r hr
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩
          have hstep := hf_step (i0 - 1) (by omega)
          have hsub1 : i0 - 1 + 1 = i0 := by omega
          rw [hsub1, hi0_spec.2] at hstep
          simp only [hi0_prev_lt, ↓reduceIte] at hstep
          have hle := Finset.card_le_card hsub
          change f j.1 ≤ f (i0 - 1) at hle
          omega
        have hSj_V : m + 1 ≤ (Sj.filter fun u ↦ u.1 < n).card := by
          have := (hV_suff_card j).2; change (Sj.filter fun u ↦ u.1 < n).card = n - f j.1 at this
          omega
        have hSj_Q : (Sj.filter fun u ↦ n ≤ u.1).card = 1 := by
          have hEq : (Sj.filter fun u ↦ n ≤ u.1) = {L j} := by
            ext u
            simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and, mem_layoutSuffix_iff,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hge, huQ⟩
              have hle := hj_max (L.symm u) (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact huQ⟩)
              have heq_idx : L.symm u = j := Fin.ext (by change j.1 ≤ (L.symm u).1 at hge; omega)
              exact (L.apply_symm_apply u).symm.trans (congrArg L heq_idx)
            · rintro rfl
              exact ⟨by rw [Equiv.symm_apply_apply], hjQ⟩
          rw [hEq, Finset.card_singleton]
        have hSjc_Q : (Sjᶜ.filter fun u ↦ n ≤ u.1).card = n * n - 1 := by
          have := card_filter_add_compl Sj (fun u ↦ n ≤ u.1)
          rw [hVQ.2, hSj_Q] at this; omega
        have hprod_le : (m + 1) * (n * n - 1) ≤ m * (n * n) + k := by
          have hmul : (m + 1) * (n * n - 1) ≤
              (Sj.filter fun u ↦ u.1 < n).card * (Sjᶜ.filter fun u ↦ n ≤ u.1).card := by
            rw [hSjc_Q]; exact Nat.mul_le_mul_right _ hSj_V
          omega
        -- Arithmetic contradiction: `(m + 1)(4m² - 1) = 4m³ + 4m² - m - 1 > 4m³ + m² > 4m³ + k`!
        have hnn : n * n = 4 * (m * m) := by
          rw [hn_eq]
          calc 2 * m * (2 * m) = 2 * 2 * (m * m) := by
                rw [Nat.mul_assoc 2 m (2 * m), ← Nat.mul_assoc m 2 m, Nat.mul_comm m 2,
                  Nat.mul_assoc 2 m m, ← Nat.mul_assoc 2 2 (m * m)]
            _ = 4 * (m * m) := rfl
        have hmm : 1 ≤ m * m := Nat.mul_pos hm_pos hm_pos
        have h4mm : 4 * (m * m) ≥ 4 := by omega
        have hLHS : (m + 1) * (n * n - 1) + (m + 1) = (m + 1) * (n * n) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        have hRHS : (m + 1) * (n * n) = m * (n * n) + n * n := by
          rw [Nat.add_mul, Nat.one_mul]
        have hcontra : m * (n * n) + k + (m + 1) < m * (n * n) + n * n := by
          have h3 : m + 1 ≤ 3 * (m * m) := by
            have hle : m ≤ m * m := Nat.le_mul_of_pos_right m hm_pos
            omega
          rw [hnn]; omega
        omega
      -- Step 2: Since `S_i ∩ Q ≠ ∅` and `|S_i ∩ V(G)| = m ≥ 1`, `C_i = S_i`, giving the bisection!
      let Si : Finset {v // v ∈ H.vertices} :=
        Finset.univ.filter fun u ↦ u ∈ layoutSuffix L i
      have hSi_V : (Si.filter fun u ↦ u.1 < n).card = m := by
        have := (hV_suff_card i).2
        change (Si.filter fun u ↦ u.1 < n).card = n - f i0 at this
        rw [hi0_spec.2] at this; omega
      have hSic_V : (Siᶜ.filter fun u ↦ u.1 < n).card = m := by
        have := (hV_suff_card i).1
        change (Siᶜ.filter fun u ↦ u.1 < n).card = f i0 at this
        rw [hi0_spec.2] at this; exact this
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < (Si.filter fun u ↦ u.1 < n).card)
      have hcomp_i : layoutComp (graphMultigraph H) L i = layoutSuffix L i :=
        etwReductionGraph_layoutComp_eq_suffix G L i
          ⟨v0, (Finset.mem_filter.mp (Finset.mem_filter.mp hv0).1).2, (Finset.mem_filter.mp hv0).2⟩
          hSi_Q
      have hSi_coe : (Si : Set {v // v ∈ H.vertices}) = layoutComp (graphMultigraph H) L i := by
        ext u; simp [Si, hcomp_i]
      have hdelta_i : deltaEC (graphMultigraph H) L i ≤ m * (n * n) + k := by
        have := (le_layoutCost (deltaEC (graphMultigraph H) L) i).trans hL
        rwa [hdiv] at this
      rw [deltaEC_eq, ← hSi_coe, edgeCut_graphMultigraph_ncard,
        etwReductionGraph_interedges_card] at hdelta_i
      let SG : Finset {v // v ∈ G.vertices} :=
        Finset.univ.filter fun w ↦
          (⟨(G.vertexEquiv.symm w).1,
            List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩ :
            {v // v ∈ H.vertices}) ∈ Si
      have hSG_card : SG.card = m := by
        rw [card_AG_eq_card_filter_V G Si]; exact hSi_V
      have hSGc_card : SGᶜ.card = m := by
        have := Finset.card_add_card_compl SG; rw [hGcard, hSG_card] at this; omega
      have hQ_sum : (Si.filter fun u ↦ n ≤ u.1).card + (Siᶜ.filter fun u ↦ n ≤ u.1).card =
          n * n := by
        rw [card_filter_add_compl, hVQ.2]
      have hQmul : m * (Siᶜ.filter fun u ↦ n ≤ u.1).card +
          (Si.filter fun u ↦ n ≤ u.1).card * m = m * (n * n) := by
        rw [Nat.mul_comm _ m, ← Nat.mul_add, Nat.add_comm, hQ_sum]
      change (G.induced.interedges SG SGᶜ).card +
          (Si.filter fun u ↦ u.1 < n).card * (Siᶜ.filter fun u ↦ n ≤ u.1).card +
          (Si.filter fun u ↦ n ≤ u.1).card * (Siᶜ.filter fun u ↦ u.1 < n).card ≤
        m * (n * n) + k at hdelta_i
      rw [hSi_V, hSic_V] at hdelta_i
      refine ⟨SG, by omega, by omega, ?_⟩
      change (G.induced.interedges SG SGᶜ).card ≤ k
      omega

/-! ### 4. Padding odd-vertex graphs and Theorem 8 (`NP`-completeness of `EdgeTreewidth`) -/

/-- Relabels `G` to `0, …, n - 1` and adds one isolated vertex `n` when `n` is odd, producing an
even-vertex graph preserving `MinBisection`. -/
@[expose] def padEvenGraph (G : Graph) : Graph :=
  let V := G.distinctVertices
  let n := V.length
  let edges := (List.range n).flatMap fun a ↦
    ((List.range n).filter fun b ↦
      decide (a < b) && G.adjBool (V.getD a 0) (V.getD b 0)).map fun b ↦ (a, b)
  ⟨List.range (n + n % 2), edges⟩

private theorem padEvenGraph_distinctVertices_length (G : Graph) :
    (padEvenGraph G).distinctVertices.length =
      G.distinctVertices.length + G.distinctVertices.length % 2 := by
  rw [Graph.length_distinctVertices]
  change (List.range _).toFinset.card = _
  rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]

private theorem padEvenGraph_even (G : Graph) : Even (padEvenGraph G).distinctVertices.length := by
  rw [padEvenGraph_distinctVertices_length]
  exact ⟨(G.distinctVertices.length + 1) / 2, by omega⟩

private theorem padEvenGraph_adj_iff (G : Graph) {u v : ℕ} :
    (padEvenGraph G).toSimpleGraph.Adj u v ↔
      u < G.distinctVertices.length ∧ v < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [padEvenGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨a, ha, b, ⟨hb, _, hadj⟩, rfl, rfl⟩ | ⟨a, ha, b, ⟨hb, _, hadj⟩, rfl, rfl⟩⟩
    · exact ⟨ha, hb, hadj⟩
    · exact ⟨hb, ha, hadj.symm⟩
  · rintro ⟨hu, hv, hadj⟩
    have hne : u ≠ v := fun h ↦ hadj.ne (by rw [h])
    refine ⟨hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; exact ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl, rfl⟩
    · right; exact ⟨v, hv, u, ⟨hu, hgt, hadj.symm⟩, rfl, rfl⟩

private theorem padEvenGraph_cut_eq (G : Graph)
    (T : Finset {v // v ∈ (padEvenGraph G).vertices}) :
    let S : Finset {v // v ∈ G.vertices} :=
      Finset.univ.filter fun w ↦
        (⟨(G.vertexEquiv.symm w).1,
          List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩ :
          {v // v ∈ (padEvenGraph G).vertices}) ∈ T
    ((padEvenGraph G).induced.interedges T Tᶜ).card = (G.induced.interedges S Sᶜ).card := by
  intro S
  let G' := padEvenGraph G
  refine Finset.card_bij
    (fun p hp ↦
      have hadj : G'.induced.Adj p.1 p.2 :=
        ((SimpleGraph.mem_interedges_iff (G := G'.induced)).mp hp).2.2
      have hlt := (padEvenGraph_adj_iff G).mp hadj
      (G.vertexEquiv ⟨p.1.1, hlt.1⟩, G.vertexEquiv ⟨p.2.1, hlt.2.1⟩))
    ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_interedges_iff] at hp ⊢
    have hlt := (padEvenGraph_adj_iff G).mp hp.2.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact hp.1
    · simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply]
      exact Finset.mem_compl.mp hp.2.1
    · rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]; exact hlt.2.2
  · intro p1 _ p2 _ heq
    have h1 := congrArg (fun q ↦ (G.vertexEquiv.symm q.1).1) heq
    have h2 := congrArg (fun q ↦ (G.vertexEquiv.symm q.2).1) heq
    simp only [Equiv.symm_apply_apply] at h1 h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · intro q hq
    rw [SimpleGraph.mem_interedges_iff] at hq
    obtain ⟨hq1, hq2, hadj⟩ := hq
    let i1 := G.vertexEquiv.symm q.1
    let i2 := G.vertexEquiv.symm q.2
    let v1 : {v // v ∈ G'.vertices} := ⟨i1.1, List.mem_range.mpr (by have := i1.isLt; omega)⟩
    let v2 : {v // v ∈ G'.vertices} := ⟨i2.1, List.mem_range.mpr (by have := i2.isLt; omega)⟩
    have hv1 : v1 ∈ T := (Finset.mem_filter.mp hq1).2
    have hv2 : v2 ∈ Tᶜ := by
      rw [Finset.mem_compl] at hq2 ⊢
      intro hmem; exact hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hadj' : G'.induced.Adj v1 v2 := by
      rw [Graph.induced_adj, padEvenGraph_adj_iff]
      refine ⟨i1.isLt, i2.isLt, ?_⟩
      rw [← Graph.vertexEquiv_apply G i1, ← Graph.vertexEquiv_apply G i2]
      simp only [i1, i2, Equiv.apply_symm_apply]; exact hadj
    refine ⟨(v1, v2), (SimpleGraph.mem_interedges_iff (G := G'.induced)).mpr ⟨hv1, hv2, hadj'⟩, ?_⟩
    exact Prod.ext (G.vertexEquiv.apply_symm_apply q.1) (G.vertexEquiv.apply_symm_apply q.2)

private theorem padEvenGraph_minBisection_iff (G : Graph) (k : ℕ) :
    (⟨padEvenGraph G, k⟩ : MinBisectionInstance) ∈ MinBisection ↔
      (⟨G, k⟩ : MinBisectionInstance) ∈ MinBisection := by
  let n := G.distinctVertices.length
  let G' := padEvenGraph G
  have hGcard : Fintype.card {v // v ∈ G.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  have hG'card : Fintype.card {v // v ∈ G'.vertices} = n + n % 2 := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    exact padEvenGraph_distinctVertices_length G
  let emb : {v // v ∈ G.vertices} ↪ {v // v ∈ G'.vertices} :=
    ⟨fun w ↦ ⟨(G.vertexEquiv.symm w).1,
        List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩,
      fun w1 w2 h ↦ G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val h))⟩
  constructor
  · rintro ⟨T, h1, h2, hcut⟩
    dsimp only at hcut
    let S : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun w ↦ emb w ∈ T
    have hcutS : (G.induced.interedges S Sᶜ).card ≤ k := by
      have hEq : (G'.induced.interedges T Tᶜ).card = (G.induced.interedges S Sᶜ).card :=
        padEvenGraph_cut_eq G T
      rw [← hEq]; exact hcut
    have hS_le_T : S.card ≤ T.card := by
      have hsub : S.map emb ⊆ T := by
        intro u hu; rcases Finset.mem_map.mp hu with ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.mp hw).2
      exact (Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub)
    have hSc_le_Tc : Sᶜ.card ≤ Tᶜ.card := by
      have hsub : Sᶜ.map emb ⊆ Tᶜ := by
        intro u hu; rcases Finset.mem_map.mp hu with ⟨w, hw, rfl⟩
        rw [Finset.mem_compl] at hw ⊢
        intro hmem; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      exact (Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub)
    have hsumS : S.card + Sᶜ.card = n := by rw [Finset.card_add_card_compl, hGcard]
    have hsumT : T.card + Tᶜ.card = n + n % 2 := by rw [Finset.card_add_card_compl, hG'card]
    exact ⟨S, by omega, by omega, hcutS⟩
  · rintro ⟨S, h1, h2, hcut⟩
    dsimp only at hcut
    have hsumS : S.card + Sᶜ.card = n := by rw [Finset.card_add_card_compl, hGcard]
    let T0 : Finset {v // v ∈ G'.vertices} := S.map emb
    have hT0_card : T0.card = S.card := Finset.card_map emb
    by_cases hodd : n % 2 = 1
    · let pad : {v // v ∈ G'.vertices} := ⟨n, List.mem_range.mpr (by omega)⟩
      have hpad_not : pad ∉ T0 := by
        intro h; rcases Finset.mem_map.mp h with ⟨w, _, hw⟩
        have hval : (G.vertexEquiv.symm w).1 = n := congrArg Subtype.val hw
        have := (G.vertexEquiv.symm w).isLt; omega
      by_cases hS_small : S.card ≤ Sᶜ.card
      · let T := insert pad T0
        have hTcard : T.card = S.card + 1 := by
          rw [Finset.card_insert_of_notMem hpad_not, hT0_card]
        have hTccard : Tᶜ.card = Sᶜ.card := by
          have := Finset.card_add_card_compl T; rw [hG'card, hTcard] at this; omega
        have hSeq : (Finset.univ.filter fun w ↦ emb w ∈ T) = S := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert,
            T0, Finset.mem_map]
          constructor
          · rintro (hpad | ⟨w', hw', hww'⟩)
            · have hval : (G.vertexEquiv.symm w).1 = n := congrArg Subtype.val hpad
              have := (G.vertexEquiv.symm w).isLt; omega
            · exact (emb.injective hww') ▸ hw'
          · intro hw; right; exact ⟨w, hw, rfl⟩
        have hcutT : (G'.induced.interedges T Tᶜ).card =
            (G.induced.interedges (Finset.univ.filter fun w ↦ emb w ∈ T)
              (Finset.univ.filter fun w ↦ emb w ∈ T)ᶜ).card :=
          padEvenGraph_cut_eq G T
        rw [hSeq] at hcutT
        refine ⟨T, by omega, by omega, ?_⟩
        change (G'.induced.interedges T Tᶜ).card ≤ k; omega
      · have hT0c : T0ᶜ.card = Sᶜ.card + 1 := by
          have := Finset.card_add_card_compl T0; rw [hG'card, hT0_card] at this; omega
        have hSeq : (Finset.univ.filter fun w ↦ emb w ∈ T0) = S := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T0, Finset.mem_map]
          exact ⟨fun ⟨w', hw', hww'⟩ ↦ (emb.injective hww') ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩
        have hcutT : (G'.induced.interedges T0 T0ᶜ).card =
            (G.induced.interedges (Finset.univ.filter fun w ↦ emb w ∈ T0)
              (Finset.univ.filter fun w ↦ emb w ∈ T0)ᶜ).card :=
          padEvenGraph_cut_eq G T0
        rw [hSeq] at hcutT
        refine ⟨T0, by omega, by omega, ?_⟩
        change (G'.induced.interedges T0 T0ᶜ).card ≤ k; omega
    · have hT0c : T0ᶜ.card = Sᶜ.card := by
        have := Finset.card_add_card_compl T0; rw [hG'card, hT0_card] at this; omega
      have hSeq : (Finset.univ.filter fun w ↦ emb w ∈ T0) = S := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T0, Finset.mem_map]
        exact ⟨fun ⟨w', hw', hww'⟩ ↦ (emb.injective hww') ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩
      have hcutT : (G'.induced.interedges T0 T0ᶜ).card =
          (G.induced.interedges (Finset.univ.filter fun w ↦ emb w ∈ T0)
            (Finset.univ.filter fun w ↦ emb w ∈ T0)ᶜ).card :=
        padEvenGraph_cut_eq G T0
      rw [hSeq] at hcutT
      refine ⟨T0, by omega, by omega, ?_⟩
      change (G'.induced.interedges T0 T0ᶜ).card ≤ k; omega

/-- Polynomial-time reduction from `MinBisection` to `EdgeTreewidth` (`arXiv:2112.07524`,
Section 6): pads odd-vertex graphs by one isolated vertex, then applies `etwReductionGraph` with
threshold `(n' / 2) * n'² + k`. -/
@[expose] def minBisectionToEdgeTreewidth (x : MinBisectionInstance) : EdgeTreewidthInstance :=
  let G' := padEvenGraph x.graph
  let n' := G'.distinctVertices.length
  ⟨etwReductionGraph G', (n' / 2) * (n' * n') + x.bound⟩

private theorem range_binary_polyTime' {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (f x)) enc (encList encNat) := by
  have h : ComputableInPolyTime (fun x ↦ (List.range (f x)).map (fun k : ℕ ↦ k))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  simpa using h

private theorem computableInPolyTime_relabeledEdges :
    ComputableInPolyTime (fun G : Graph ↦
      (List.range G.distinctVertices.length).flatMap fun a ↦
        ((List.range G.distinctVertices.length).filter fun b ↦
          decide (a < b) &&
            G.adjBool (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)).map
          fun b ↦ (a, b))
      encGraph (encList (encPair encNat encNat)) := by
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hn)
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
  · apply ComputableInPolyTime.filterWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst _ _)))
    have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
    have ha : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hb : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hV : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
        (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp hG
    have hva := ComputableInPolyTime.listGetDWithInput hV ha 0
    have hvb := ComputableInPolyTime.listGetDWithInput hV hb 0
    have hadj := Graph.computableInPolyTime_adjBool_comp hG hva hvb
    fun_prop
  · exact (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_padEvenGraph :
    ComputableInPolyTime padEvenGraph encGraph encGraph := by
  unfold padEvenGraph
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hmod : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length % 2)
      encGraph encUnary :=
    ComputableInPolyTime.unary_mod' hn (ComputableInPolyTime.const 2)
  have hnp : ComputableInPolyTime
      (fun G : Graph ↦ G.distinctVertices.length + G.distinctVertices.length % 2)
      encGraph encUnary :=
    ComputableInPolyTime.unary_add' hn hmod
  exact encGraph_mk_polyTime (range_binary_polyTime' hnp) computableInPolyTime_relabeledEdges

private theorem computableInPolyTime_etwReductionGraph :
    ComputableInPolyTime etwReductionGraph encGraph encGraph := by
  unfold etwReductionGraph
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hnn : ComputableInPolyTime
      (fun G : Graph ↦ G.distinctVertices.length * G.distinctVertices.length)
      encGraph encUnary :=
    ComputableInPolyTime.unary_mul' hn hn
  have hN : ComputableInPolyTime
      (fun G : Graph ↦ G.distinctVertices.length +
        G.distinctVertices.length * G.distinctVertices.length)
      encGraph encUnary :=
    ComputableInPolyTime.unary_add' hn hnn
  have hverts := range_binary_polyTime' hN
  have hedges : ComputableInPolyTime (fun G : Graph ↦
      (List.range G.distinctVertices.length).flatMap fun a ↦
        (((List.range G.distinctVertices.length).filter fun b ↦
          decide (a < b) &&
            G.adjBool (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)).map
          fun b ↦ (a, b)) ++
        ((List.range (G.distinctVertices.length * G.distinctVertices.length)).map
          fun q ↦ (a, G.distinctVertices.length + q)))
      encGraph (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hn)
    have hpart1 : ComputableInPolyTime (fun p : Graph × ℕ ↦
        ((List.range p.1.distinctVertices.length).filter fun b ↦
          decide (p.2 < b) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD b 0)).map
          fun b ↦ (p.2, b))
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
      apply ComputableInPolyTime.mapWithInput (encA := encUnary)
      · apply ComputableInPolyTime.filterWithInput (encA := encUnary)
          (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst _ _)))
        have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
            (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
        have ha : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
            (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
        have hb : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
            (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
        have hV := Graph.computableInPolyTime_distinctVertices.comp hG
        have hva := ComputableInPolyTime.listGetDWithInput hV ha 0
        have hvb := ComputableInPolyTime.listGetDWithInput hV hb 0
        have hadj := Graph.computableInPolyTime_adjBool_comp hG hva hvb
        fun_prop
      · exact (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    have hpart2 : ComputableInPolyTime (fun p : Graph × ℕ ↦
        (List.range (p.1.distinctVertices.length * p.1.distinctVertices.length)).map
          fun q ↦ (p.2, p.1.distinctVertices.length + q))
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
      apply ComputableInPolyTime.mapWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp (hnn.comp (ComputableInPolyTime.fst _ _)))
      have ha : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ r.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst _ _))
      have hnq : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦
          r.1.1.distinctVertices.length + r.2)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
            (ComputableInPolyTime.snd _ _))
      exact ha.prod hnq
    exact (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hpart1.prod hpart2)
  exact encGraph_mk_polyTime hverts hedges

private theorem computableInPolyTime_minBisectionToEdgeTreewidth :
    ComputableInPolyTime minBisectionToEdgeTreewidth encMinBisection encEdgeTreewidth := by
  unfold minBisectionToEdgeTreewidth
  have hG' : ComputableInPolyTime (fun x : MinBisectionInstance ↦ padEvenGraph x.graph)
      encMinBisection encGraph :=
    computableInPolyTime_padEvenGraph.comp (by fun_prop)
  have hH : ComputableInPolyTime
      (fun x : MinBisectionInstance ↦ etwReductionGraph (padEvenGraph x.graph))
      encMinBisection encGraph :=
    computableInPolyTime_etwReductionGraph.comp hG'
  have hn' : ComputableInPolyTime
      (fun x : MinBisectionInstance ↦ (padEvenGraph x.graph).distinctVertices.length)
      encMinBisection encUnary := by
    have hV' := Graph.computableInPolyTime_distinctVertices.comp hG'
    fun_prop
  have hdiv : ComputableInPolyTime
      (fun x : MinBisectionInstance ↦ (padEvenGraph x.graph).distinctVertices.length / 2)
      encMinBisection encUnary :=
    ComputableInPolyTime.unary_div' hn' (ComputableInPolyTime.const 2)
  have hnn : ComputableInPolyTime
      (fun x : MinBisectionInstance ↦
        (padEvenGraph x.graph).distinctVertices.length *
          (padEvenGraph x.graph).distinctVertices.length)
      encMinBisection encUnary :=
    ComputableInPolyTime.unary_mul' hn' hn'
  have hcube : ComputableInPolyTime
      (fun x : MinBisectionInstance ↦
        ((padEvenGraph x.graph).distinctVertices.length / 2) *
          ((padEvenGraph x.graph).distinctVertices.length *
            (padEvenGraph x.graph).distinctVertices.length))
      encMinBisection encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mul' hdiv hnn)
  have hbd : ComputableInPolyTime
      (fun x : MinBisectionInstance ↦
        ((padEvenGraph x.graph).distinctVertices.length / 2) *
          ((padEvenGraph x.graph).distinctVertices.length *
            (padEvenGraph x.graph).distinctVertices.length) + x.bound)
      encMinBisection encNat := by fun_prop
  exact encEdgeTreewidth_mk_polyTime hH hbd

/-- `MinBisection` reduces in polynomial time to `EdgeTreewidth` (`arXiv:2112.07524`,
Section 6). -/
theorem polyTimeReducible_MinBisection_EdgeTreewidth :
    PolyTimeReducible encMinBisection encEdgeTreewidth MinBisection EdgeTreewidth := by
  refine ⟨minBisectionToEdgeTreewidth, computableInPolyTime_minBisectionToEdgeTreewidth, ?_⟩
  rintro ⟨G, k⟩
  dsimp only [minBisectionToEdgeTreewidth]
  rw [← padEvenGraph_minBisection_iff G k]
  exact ⟨claim5_minBisection_to_etw (padEvenGraph_even G),
    claim6_etw_to_minBisection (padEvenGraph_even G)⟩

/-- `EdgeTreewidth` is `NP`-hard (`arXiv:2112.07524`, Section 6). -/
theorem EdgeTreewidth_npHard : NPHard encEdgeTreewidth EdgeTreewidth :=
  MinBisection_npHard.trans polyTimeReducible_MinBisection_EdgeTreewidth

/-- **Theorem 8** (`arXiv:2112.07524`, Section 6): the **Edge-Treewidth** decision problem is
`NP`-complete. -/
theorem theorem8_EdgeTreewidth_npComplete : NPComplete encEdgeTreewidth EdgeTreewidth :=
  ⟨EdgeTreewidth_mem_NP, EdgeTreewidth_npHard⟩

end Papers.arxiv_2112_07524

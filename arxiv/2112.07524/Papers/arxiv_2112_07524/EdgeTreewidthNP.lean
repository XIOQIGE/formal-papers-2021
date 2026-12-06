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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2112_07524.Defs
public import Papers.arxiv_2112_07524.UniversalObstructionsFamilies

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Papers.arxiv_2112_07524.WeakTopMinor

/-!
# Section 6 (Part 1): The `EdgeTreewidth` Decision Problem and Membership in `NP`

This module defines the `EdgeTreewidth` decision problem (`arXiv:2112.07524`, Section 6) on
`Cslib.Complexity.Graph` instances and proves `EdgeTreewidth ∈ NP encEdgeTreewidth`:

1. `graphMultigraph G`: the canonical simple multigraph on `{v // v ∈ G.vertices}` with edge set
   `G.induced.edgeSet`, together with `edgeCut_graphMultigraph_ncard` and
   `etw_graphMultigraph_eq_simpleGraphToFinMultigraph`.
2. `EdgeTreewidthInstance`, `encEdgeTreewidth`, `EdgeTreewidth`: deciding whether
   `etw (graphMultigraph x.graph) ≤ x.bound`.
3. `EdgeTreewidth_mem_NP`: polynomial-time verification of a linear vertex layout via
   `Cslib.Complexity.Graph.verifyOrdering` and
   `Cslib.Complexity.Graph.RotationCertificate.componentVertices`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Canonical multigraph representation of `Cslib.Complexity.Graph` -/

/-- The simple multigraph associated with a `Cslib.Complexity.Graph`: vertices are declared
vertices `{v // v ∈ G.vertices}` and edges are unordered pairs in `G.induced.edgeSet`. -/
@[expose] def graphMultigraph (G : Graph) :
    Multigraph {v // v ∈ G.vertices} G.induced.edgeSet where
  ends e := e.1

/-- `graphMultigraph G` is loopless. -/
theorem graphMultigraph_loopless (G : Graph) : (graphMultigraph G).IsLoopless := by
  rw [Multigraph.isLoopless_iff]
  intro e hdiag
  exact G.induced.not_isDiag_of_mem_edgeSet e.2 hdiag

/-- The underlying simple graph of `graphMultigraph G` is `G.induced`. -/
theorem graphMultigraph_toSimpleGraph (G : Graph) :
    (graphMultigraph G).toSimpleGraph = G.induced := by
  ext u v
  rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
  constructor
  · rintro ⟨_, e, he⟩
    have hmem : s(u, v) ∈ G.induced.edgeSet := he ▸ e.2
    exact G.induced.mem_edgeSet.mp hmem
  · intro hadj
    exact ⟨hadj.ne, ⟨s(u, v), G.induced.mem_edgeSet.mpr hadj⟩, rfl⟩

/-- The edge-cut cardinality of a vertex subset `S` in `graphMultigraph G` equals the number of
crossing ordered pairs `G.induced.interedges S Sᶜ`. -/
theorem edgeCut_graphMultigraph_ncard (G : Graph) (S : Finset {v // v ∈ G.vertices}) :
    (edgeCut (graphMultigraph G) (S : Set {v // v ∈ G.vertices})).ncard =
      (G.induced.interedges S Sᶜ).card := by
  classical
  have hfin : (edgeCut (graphMultigraph G) (S : Set {v // v ∈ G.vertices})).ncard =
      (Finset.univ.filter fun e : G.induced.edgeSet ↦
        e ∈ edgeCut (graphMultigraph G) (S : Set {v // v ∈ G.vertices})).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext e; simp
  rw [hfin]
  refine (Finset.card_bij
    (fun p hp ↦
      (⟨s(p.1, p.2), G.induced.mem_edgeSet.mpr (by
        rw [SimpleGraph.mem_interedges_iff] at hp; exact hp.2.2)⟩ : G.induced.edgeSet))
    ?_ ?_ ?_).symm
  · intro p hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mem_edgeCut_iff]
    exact ⟨p.1, Finset.mem_coe.mpr hp.1, p.2,
      fun h ↦ (Finset.mem_compl.mp hp.2.1) (Finset.mem_coe.mp h),
      ((graphMultigraph G).isLink_iff ..).mpr rfl⟩
  · intro p1 hp1 p2 hp2 heq
    rw [SimpleGraph.mem_interedges_iff] at hp1 hp2
    have hs : s(p1.1, p1.2) = s(p2.1, p2.2) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact ((Finset.mem_compl.mp hp2.2.1) (h1 ▸ hp1.1)).elim
  · intro e he
    have hcut := (Finset.mem_filter.mp he).2
    rw [mem_edgeCut_iff] at hcut
    rcases hcut with ⟨u, hu, v, hv, hlink⟩
    have hends : e.1 = s(u, v) := hlink.ends_eq
    have hadj : G.induced.Adj u v := G.induced.mem_edgeSet.mp (hends ▸ e.2)
    refine ⟨(u, v), ?_, Subtype.ext hends.symm⟩
    rw [SimpleGraph.mem_interedges_iff]
    exact ⟨Finset.mem_coe.mp hu, Finset.mem_compl.mpr fun h ↦ hv (Finset.mem_coe.mpr h), hadj⟩

/-- `etw (graphMultigraph G)` coincides with `etw (simpleGraphToFinMultigraph G.induced).graph`. -/
theorem etw_graphMultigraph_eq_simpleGraphToFinMultigraph (G : Graph) :
    etw (graphMultigraph G) = etw (simpleGraphToFinMultigraph G.induced).graph := by
  let eV : {v // v ∈ G.vertices} ≃ Fin (simpleGraphToFinMultigraph G.induced).n :=
    Fintype.equivFin _
  let eE0 : G.induced.edgeSet ≃ G.induced.edgeFinset :=
    { toFun := fun e ↦ ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eE1 : G.induced.edgeFinset ≃ Fin (simpleGraphToFinMultigraph G.induced).m :=
    Fintype.equivFinOfCardEq (Fintype.card_coe G.induced.edgeFinset)
  let iso : Multigraph.Iso (graphMultigraph G) (simpleGraphToFinMultigraph G.induced).graph :=
    { vertexEquiv := eV
      edgeEquiv := eE0.trans eE1
      map_ends := fun e ↦ by
        change ((eE1.symm (eE1 (eE0 e))).1).map eV = e.1.map eV
        rw [Equiv.symm_apply_apply]; rfl }
  exact (iso_etw_eq iso).symm

/-! ### The `EdgeTreewidth` decision problem -/

/-- An instance of the **Edge-Treewidth** decision problem (`arXiv:2112.07524`, Section 6):
a graph `G` and an integer bound `k`. -/
structure EdgeTreewidthInstance where
  /-- The graph, read as the simple graph `graph.induced` on its declared vertices. -/
  graph : Graph
  /-- Upper bound on the edge-treewidth `etw(G)`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `EdgeTreewidthInstance`: the graph followed by the bound in binary. -/
enc_structure encEdgeTreewidth : EdgeTreewidthInstance where
  graph : encGraph, bound : encNat

attribute [local fun_prop] encEdgeTreewidth_graph_polyTime encEdgeTreewidth_bound_polyTime
  encEdgeTreewidth_mk_polyTime

/-- The **Edge-Treewidth** decision problem (`arXiv:2112.07524`, Section 6): decide whether
`etw(G) ≤ k`. -/
@[expose] def EdgeTreewidth : Set EdgeTreewidthInstance :=
  {x | etw (graphMultigraph x.graph) ≤ x.bound}

/-- Characterization of `EdgeTreewidth` via `simpleGraphToFinMultigraph`. -/
theorem mem_EdgeTreewidth_iff_finMultigraph {x : EdgeTreewidthInstance} :
    x ∈ EdgeTreewidth ↔ etw (simpleGraphToFinMultigraph x.graph.induced).graph ≤ x.bound := by
  change etw (graphMultigraph x.graph) ≤ x.bound ↔ _
  rw [etw_graphMultigraph_eq_simpleGraphToFinMultigraph]

/-! ### Membership of `EdgeTreewidth` in `NP` -/

section EdgeTreewidthNP

/-- Cut count `δ^{ec}(G, p, i)` computed from a vertex ordering `p` at position `i` using
breadth-first reachability `RotationCertificate.componentVertices` in `G[p.drop i]`. -/
private def stepCutCount (G : Graph) (p : List ℕ) (i : ℕ) : ℕ :=
  let pref := p.take i
  let suff := p.drop i
  let comp := Graph.RotationCertificate.componentVertices ⟨suff, G.edges⟩ (p.getD i 0)
  let compDistinct := suff.filter fun u ↦ comp.any fun w ↦ decide (w = u)
  ((compDistinct.flatMap fun u ↦ pref.map fun v ↦ (u, v)).filter
    fun e ↦ G.adjBool e.1 e.2).length

/-- Ordering checker for `EdgeTreewidth`: verifies `stepCutCount x.graph p i ≤ x.bound` for all
positions `i < p.length`. -/
private def checkEtwOrdering (x : EdgeTreewidthInstance) (p : List ℕ) : Bool :=
  (List.range p.length).all fun i ↦ decide (stepCutCount x.graph p i ≤ x.bound)

private theorem computableInPolyTime_stepCutCount :
    ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ stepCutCount r.1.1.graph r.1.2 r.2)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) encUnary := by
  unfold stepCutCount
  have hG : ComputableInPolyTime (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.1.1.graph)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) encGraph := by fun_prop
  have hp : ComputableInPolyTime (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.1.2)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) (encList encNat) := by
    fun_prop
  have hi : ComputableInPolyTime (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.2)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) encUnary := by fun_prop
  have hpref : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.1.2.take r.2)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hp hi
  have hsuff : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.1.2.drop r.2)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) (encList encNat) :=
    ComputableInPolyTime.listDropWithInput hp hi
  have hroot : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.1.2.getD r.2 0)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hp hi 0
  have hedges : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.1.1.graph.edges)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary)
      (encList (encPair encNat encNat)) := by fun_prop
  have hGsuff : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦
        ({ vertices := r.1.2.drop r.2, edges := r.1.1.graph.edges } : Graph))
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) encGraph :=
    encGraph_mk_polyTime hsuff hedges
  have hcomp : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦
        Graph.RotationCertificate.componentVertices ⟨r.1.2.drop r.2, r.1.1.graph.edges⟩
          (r.1.2.getD r.2 0))
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) (encList encNat) :=
    Graph.RotationCertificate.computableInPolyTime_componentVertices.comp (hGsuff.prod hroot)
  have hcompD : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦
        (r.1.2.drop r.2).filter fun u ↦
          (Graph.RotationCertificate.componentVertices ⟨r.1.2.drop r.2, r.1.1.graph.edges⟩
            (r.1.2.getD r.2 0)).any fun w ↦ decide (w = u))
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) (encList encNat) := by
    apply ComputableInPolyTime.filterWithInput hsuff
    apply ComputableInPolyTime.anyWithInput (hcomp.comp (ComputableInPolyTime.fst _ _))
    fun_prop
  have hpairs : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦
        ((r.1.2.drop r.2).filter fun u ↦
          (Graph.RotationCertificate.componentVertices ⟨r.1.2.drop r.2, r.1.1.graph.edges⟩
            (r.1.2.getD r.2 0)).any fun w ↦ decide (w = u)).flatMap fun u ↦
          (r.1.2.take r.2).map fun v ↦ (u, v))
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary)
      (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.flatMapWithInput hcompD
    apply ComputableInPolyTime.mapWithInput (hpref.comp (ComputableInPolyTime.fst _ _))
    fun_prop
  have hfilt : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦
        (((r.1.2.drop r.2).filter fun u ↦
          (Graph.RotationCertificate.componentVertices ⟨r.1.2.drop r.2, r.1.1.graph.edges⟩
            (r.1.2.getD r.2 0)).any fun w ↦ decide (w = u)).flatMap fun u ↦
          (r.1.2.take r.2).map fun v ↦ (u, v)).filter fun e ↦ r.1.1.graph.adjBool e.1 e.2)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary)
      (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.filterWithInput hpairs
    have hG' : ComputableInPolyTime
        (fun s : ((EdgeTreewidthInstance × List ℕ) × ℕ) × (ℕ × ℕ) ↦ s.1.1.1.graph)
        (encPair (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary)
          (encPair encNat encNat)) encGraph := by fun_prop
    exact Graph.computableInPolyTime_adjBool_comp hG' (by fun_prop) (by fun_prop)
  exact (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hfilt

private theorem computableInPolyTime_checkEtwOrdering :
    ComputableInPolyTime (fun q : EdgeTreewidthInstance × List ℕ ↦ checkEtwOrdering q.1 q.2)
      (encPair encEdgeTreewidth (encList encNat)) encBool := by
  unfold checkEtwOrdering
  apply ComputableInPolyTime.allWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (by fun_prop))
  have hcnt : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ stepCutCount r.1.1.graph r.1.2 r.2)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_stepCutCount
  have hbd : ComputableInPolyTime
      (fun r : (EdgeTreewidthInstance × List ℕ) × ℕ ↦ r.1.1.bound)
      (encPair (encPair encEdgeTreewidth (encList encNat)) encUnary) encNat := by fun_prop
  fun_prop

/-- Given a duplicate-free enumeration `p` of `G.vertices`, constructs the corresponding linear
layout `Fin p.length ≃ {v // v ∈ G.vertices}`. -/
private noncomputable def layoutOfList {G : Graph} {p : List ℕ}
    (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ G.vertices) :
    Fin p.length ≃ {v // v ∈ G.vertices} :=
  Equiv.ofBijective (fun i ↦ ⟨p[i.1], (hmem _).mp (List.getElem_mem i.isLt)⟩)
    ⟨fun i j h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Subtype.val h)),
     fun v ↦ by
       obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hmem v.1).mpr v.2)
       exact ⟨⟨idx, hidx⟩, Subtype.ext hget⟩⟩

private theorem stepCutCount_eq_deltaEC {G : Graph} {p : List ℕ}
    (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ G.vertices) (i : Fin p.length) :
    stepCutCount G p i.1 = deltaEC (graphMultigraph G) (layoutOfList hnd hmem) i := by
  classical
  let L := layoutOfList hnd hmem
  have hL_val : ∀ j : Fin p.length, (L j).1 = p[j.1] := fun _ ↦ rfl
  have hroot_eq : p.getD i.1 0 = p[i.1] := List.getD_eq_getElem p 0 i.isLt
  have hroot_mem : p.getD i.1 0 ∈ p.drop i.1 := by
    rw [hroot_eq]
    have : p[i.1] = (p.drop i.1)[0]'(by simp [i.isLt]) := by simp
    rw [this]; exact List.getElem_mem _
  -- Exact characterization of `layoutSuffix L i` as `p.drop i.1`.
  have hsuff_iff : ∀ v : {v // v ∈ G.vertices},
      v ∈ layoutSuffix L i ↔ v.1 ∈ p.drop i.1 := by
    intro v
    rw [mem_layoutSuffix_iff]
    constructor
    · intro hij
      let j := L.symm v
      have hv_eq : v.1 = p[j.1] := by
        have := congrArg Subtype.val (L.apply_symm_apply v)
        rw [hL_val] at this; exact this.symm
      rw [hv_eq]
      have hlt : j.1 - i.1 < (p.drop i.1).length := by rw [List.length_drop]; omega
      have hget : (p.drop i.1)[j.1 - i.1]'hlt = p[j.1] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hlt
    · intro hv
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
      rw [List.length_drop] at hk
      rw [List.getElem_drop] at hget
      let j : Fin p.length := ⟨i.1 + k, by omega⟩
      have hLj : L j = v := Subtype.ext (by rw [hL_val]; exact hget)
      have hsymm : L.symm v = j := by rw [← hLj, Equiv.symm_apply_apply]
      rw [hsymm]; change i.1 ≤ i.1 + k; omega
  -- Exact characterization of `layoutComp (graphMultigraph G) L i` via `SameComponent`.
  let Gsuff : Graph := ⟨p.drop i.1, G.edges⟩
  have hcomp_iff : ∀ v : {v // v ∈ G.vertices},
      v ∈ layoutComp (graphMultigraph G) L i ↔
        Graph.RotationCertificate.SameComponent Gsuff (p.getD i.1 0) v.1 := by
    intro v
    rw [mem_layoutComp_iff]
    constructor
    · rintro ⟨hv_suff, hreach⟩
      have hv_drop : v.1 ∈ p.drop i.1 := (hsuff_iff v).mp hv_suff
      refine ⟨hroot_mem, hv_drop, ?_⟩
      rw [graphMultigraph_toSimpleGraph] at hreach
      obtain ⟨w⟩ := hreach
      let emb : (G.induced.induce (layoutSuffix L i)) →g Gsuff.induced :=
        { toFun := fun z ↦ ⟨z.1.1, (hsuff_iff z.1).mp z.2⟩
          map_rel' := fun h ↦ h }
      have hLi_mem : L i ∈ layoutSuffix L i :=
        mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply])
      have hstart : emb ⟨L i, hLi_mem⟩ = ⟨p.getD i.1 0, hroot_mem⟩ :=
        Subtype.ext hroot_eq.symm
      exact ⟨(w.map emb).copy hstart rfl⟩
    · rintro ⟨_, hv_drop, hreach⟩
      have hv_suff : v ∈ layoutSuffix L i := (hsuff_iff v).mpr hv_drop
      refine ⟨hv_suff, ?_⟩
      rw [graphMultigraph_toSimpleGraph]
      obtain ⟨w⟩ := hreach
      let emb : Gsuff.induced →g G.induced.induce (layoutSuffix L i) :=
        { toFun := fun z ↦
            ⟨⟨z.1, (hmem z.1).mp (List.mem_of_mem_drop z.2)⟩, (hsuff_iff _).mpr z.2⟩
          map_rel' := fun h ↦ h }
      have hLi_mem : L i ∈ layoutSuffix L i :=
        mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply])
      have hstart : emb ⟨p.getD i.1 0, hroot_mem⟩ = ⟨L i, hLi_mem⟩ :=
        Subtype.ext (Subtype.ext hroot_eq)
      exact ⟨(w.map emb).copy hstart rfl⟩
  -- Compare `stepCutCount` with `(G.induced.interedges C Cᶜ).card`.
  let C : Finset {v // v ∈ G.vertices} :=
    Finset.univ.filter fun v ↦ v ∈ layoutComp (graphMultigraph G) L i
  have hC_coe : (C : Set {v // v ∈ G.vertices}) = layoutComp (graphMultigraph G) L i := by
    ext v; simp [C]
  rw [deltaEC_eq, ← hC_coe, edgeCut_graphMultigraph_ncard]
  -- Now prove `stepCutCount G p i.1 = (G.induced.interedges C Cᶜ).card`.
  let pref := p.take i.1
  let suff := p.drop i.1
  let comp := Graph.RotationCertificate.componentVertices Gsuff (p.getD i.1 0)
  let compD := suff.filter fun u ↦ comp.any fun w ↦ decide (w = u)
  let cross := (compD.flatMap fun u ↦ pref.map fun v ↦ (u, v)).filter fun e ↦ G.adjBool e.1 e.2
  change cross.length = (G.induced.interedges C Cᶜ).card
  have hcompD_mem : ∀ u : ℕ, u ∈ compD ↔
      ∃ hu : u ∈ G.vertices, (⟨u, hu⟩ : {v // v ∈ G.vertices}) ∈ C := by
    intro u
    simp only [compD, suff, List.mem_filter]
    have hcb : (comp.any fun w ↦ decide (w = u)) = true ↔
        Graph.RotationCertificate.SameComponent Gsuff (p.getD i.1 0) u :=
      Graph.RotationCertificate.componentBool_eq_true_iff hroot_mem
    rw [hcb]
    constructor
    · rintro ⟨hu_drop, hsc⟩
      have hu : u ∈ G.vertices := (hmem u).mp (List.mem_of_mem_drop hu_drop)
      exact ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_iff ⟨u, hu⟩).mpr hsc⟩⟩
    · rintro ⟨hu, huC⟩
      have hsc := (hcomp_iff ⟨u, hu⟩).mp (Finset.mem_filter.mp huC).2
      exact ⟨hsc.2.1, hsc⟩
  have hpref_nd : pref.Nodup := hnd.sublist (List.take_sublist i.1 p)
  have hsuff_nd : suff.Nodup := hnd.sublist (List.drop_sublist i.1 p)
  have hcompD_nd : compD.Nodup := hsuff_nd.filter _
  have hcross_nd : cross.Nodup := (hcompD_nd.product hpref_nd).filter _
  have hdisj_ps : ∀ u ∈ pref, u ∉ suff := by
    intro u hu hs
    have hnd_app : (pref ++ suff).Nodup := by rwa [List.take_append_drop]
    exact (List.nodup_append.mp hnd_app).2.2 u hu u hs rfl
  have hmem_split : ∀ v ∈ G.vertices, v ∈ pref ∨ v ∈ suff := by
    intro v hv
    have hv' : v ∈ pref ++ suff := by rw [List.take_append_drop]; exact (hmem v).mpr hv
    exact List.mem_append.mp hv'
  rw [← List.toFinset_card_of_nodup hcross_nd]
  refine Finset.card_bij
    (fun e he ↦
      have huV : e.1 ∈ G.vertices := by
        have hfilt := List.mem_filter.mp (List.mem_toFinset.mp he)
        rcases List.mem_flatMap.mp hfilt.1 with ⟨u, hu, hm⟩
        rcases List.mem_map.mp hm with ⟨v, _, heuv⟩
        have h1 : u = e.1 := congrArg Prod.fst heuv
        exact h1 ▸ ((hcompD_mem u).mp hu).1
      have hvV : e.2 ∈ G.vertices := by
        have hfilt := List.mem_filter.mp (List.mem_toFinset.mp he)
        rcases List.mem_flatMap.mp hfilt.1 with ⟨u, _, hm⟩
        rcases List.mem_map.mp hm with ⟨v, hv, heuv⟩
        have h2 : v = e.2 := congrArg Prod.snd heuv
        exact h2 ▸ (hmem v).mp (List.mem_of_mem_take hv)
      (⟨e.1, huV⟩, ⟨e.2, hvV⟩))
    ?_ ?_ ?_
  · intro e he
    have hfilt := List.mem_filter.mp (List.mem_toFinset.mp he)
    rcases List.mem_flatMap.mp hfilt.1 with ⟨u, hu, hm⟩
    rcases List.mem_map.mp hm with ⟨v, hv, heuv⟩
    have h1 : u = e.1 := congrArg Prod.fst heuv
    have h2 : v = e.2 := congrArg Prod.snd heuv
    rw [SimpleGraph.mem_interedges_iff]
    refine ⟨?_, Finset.mem_compl.mpr fun hvC ↦ ?_,
      (Graph.adjBool_eq_true_iff G e.1 e.2).mp hfilt.2⟩
    · have huC := ((hcompD_mem u).mp hu).2
      convert huC using 1; exact Subtype.ext h1.symm
    · have hv_drop := ((hcomp_iff ⟨e.2, _⟩).mp (Finset.mem_filter.mp hvC).2).2.1
      exact hdisj_ps e.2 (h2 ▸ hv) hv_drop
  · intro e1 _ e2 _ heq
    exact Prod.ext (congrArg (fun q ↦ q.1.1) heq) (congrArg (fun q ↦ q.2.1) heq)
  · intro q hq
    rw [SimpleGraph.mem_interedges_iff] at hq
    obtain ⟨hq1, hq2, hadj⟩ := hq
    have hu_compD : q.1.1 ∈ compD := (hcompD_mem q.1.1).mpr ⟨q.1.2, hq1⟩
    have hv_pref : q.2.1 ∈ pref := by
      rcases hmem_split q.2.1 q.2.2 with h1 | h2
      · exact h1
      · exfalso
        apply Finset.mem_compl.mp hq2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_iff q.2).mpr ?_⟩
        have hsc1 := (hcomp_iff q.1).mp (Finset.mem_filter.mp hq1).2
        exact hsc1.trans ⟨hsc1.2.1, h2, SimpleGraph.Adj.reachable hadj⟩
    refine ⟨(q.1.1, q.2.1), List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨q.1.1, hu_compD, List.mem_map.mpr ⟨q.2.1, hv_pref, rfl⟩⟩,
       (Graph.adjBool_eq_true_iff G q.1.1 q.2.1).mpr hadj⟩), rfl⟩

/-- `EdgeTreewidth` belongs to `NP` (`arXiv:2112.07524`, Section 6). -/
theorem EdgeTreewidth_mem_NP : EdgeTreewidth ∈ NP encEdgeTreewidth := by
  have hV_len : ∀ a : EdgeTreewidthInstance,
      a.graph.vertices.length ≤ (encEdgeTreewidth a).length := fun a ↦
    a.graph.length_vertices_le_encGraph.trans (by enc_len [encEdgeTreewidth_apply])
  have hset : {a : EdgeTreewidthInstance |
      ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ a.graph.vertices) ∧
        checkEtwOrdering a p = true} = EdgeTreewidth := by
    ext x
    simp only [Set.mem_ofPred_eq, EdgeTreewidth, etw_le_iff, hasEtwLe_iff]
    constructor
    · rintro ⟨p, hnd, hmem, hchk⟩
      refine ⟨p.length, layoutOfList hnd hmem, layoutCost_le_iff.mpr fun i ↦ ?_⟩
      rw [← stepCutCount_eq_deltaEC hnd hmem i]
      simp only [checkEtwOrdering, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
      exact hchk i.1 i.isLt
    · rintro ⟨n, L, hL⟩
      let p : List ℕ := (List.finRange n).map fun i ↦ (L i).1
      have hnd : p.Nodup :=
        (List.nodup_finRange n).map fun i j h ↦ L.injective (Subtype.ext h)
      have hmem : ∀ v, v ∈ p ↔ v ∈ x.graph.vertices := by
        intro v
        simp only [p, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (L i).2, fun hv ↦ ⟨L.symm ⟨v, hv⟩, by simp⟩⟩
      refine ⟨p, hnd, hmem, ?_⟩
      simp only [checkEtwOrdering, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro idx hidx
      rw [stepCutCount_eq_deltaEC hnd hmem ⟨idx, hidx⟩]
      have hlen : p.length = n := by simp [p]
      have hEq : layoutOfList hnd hmem = (finCongr hlen).trans L := by
        ext j
        change p[j.1] = (L ⟨j.1, hlen ▸ j.isLt⟩).1
        simp [p]
      have hcost : deltaEC (graphMultigraph x.graph) (layoutOfList hnd hmem) ⟨idx, hidx⟩ =
          deltaEC (graphMultigraph x.graph) L ⟨idx, hlen ▸ hidx⟩ := by
        have hcomp_eq : layoutComp (graphMultigraph x.graph) (layoutOfList hnd hmem) ⟨idx, hidx⟩ =
            layoutComp (graphMultigraph x.graph) L ⟨idx, hlen ▸ hidx⟩ := by
          ext v
          rw [mem_layoutComp_iff, mem_layoutComp_iff]
          have hsuf : layoutSuffix (layoutOfList hnd hmem) ⟨idx, hidx⟩ =
              layoutSuffix L ⟨idx, hlen ▸ hidx⟩ := by
            ext w; rw [mem_layoutSuffix_iff, mem_layoutSuffix_iff]
            have hsym : ((layoutOfList hnd hmem).symm w).1 = (L.symm w).1 := by
              rw [hEq]; rfl
            change idx ≤ ((layoutOfList hnd hmem).symm w).1 ↔ idx ≤ (L.symm w).1
            rw [hsym]
          have hLi : layoutOfList hnd hmem ⟨idx, hidx⟩ = L ⟨idx, hlen ▸ hidx⟩ := by
            rw [hEq]; rfl
          constructor
          · rintro ⟨hv, hreach⟩
            refine ⟨hsuf ▸ hv, ?_⟩
            obtain ⟨w⟩ := hreach
            let emb : (graphMultigraph x.graph).toSimpleGraph.induce
                (layoutSuffix (layoutOfList hnd hmem) ⟨idx, hidx⟩) →g
                (graphMultigraph x.graph).toSimpleGraph.induce
                (layoutSuffix L ⟨idx, hlen ▸ hidx⟩) :=
              { toFun := fun z ↦ ⟨z.1, hsuf ▸ z.2⟩, map_rel' := fun h ↦ h }
            exact ⟨(w.map emb).copy (Subtype.ext hLi) rfl⟩
          · rintro ⟨hv, hreach⟩
            refine ⟨hsuf.symm ▸ hv, ?_⟩
            obtain ⟨w⟩ := hreach
            let emb : (graphMultigraph x.graph).toSimpleGraph.induce
                (layoutSuffix L ⟨idx, hlen ▸ hidx⟩) →g
                (graphMultigraph x.graph).toSimpleGraph.induce
                (layoutSuffix (layoutOfList hnd hmem) ⟨idx, hidx⟩) :=
              { toFun := fun z ↦ ⟨z.1, hsuf.symm ▸ z.2⟩, map_rel' := fun h ↦ h }
            exact ⟨(w.map emb).copy (Subtype.ext hLi.symm) rfl⟩
        rw [deltaEC_eq, deltaEC_eq, hcomp_eq]
      rw [hcost]
      exact (le_layoutCost _ _).trans hL
  refine ⟨Polynomial.X ^ 2,
    Graph.verifyOrdering (fun x : EdgeTreewidthInstance ↦ x.graph.vertices) checkEtwOrdering,
    Graph.computableInPolyTime_verifyOrdering (by fun_prop) computableInPolyTime_checkEtwOrdering,
    hset ▸ Graph.isVerifier_verifyOrdering hV_len fun _ _ ↦ Iff.rfl⟩

end EdgeTreewidthNP

end Papers.arxiv_2112_07524

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.PolyTimePBSTSekanina

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-Time Subtree Helpers for the $k = 3$ Tree Partitioner (Theorem 8)

This module provides the shared polynomial-time (`ComputableInPolyTime`) primitives and tree-gluing
specifications used across all branches of the $k = 3$ balanced tree partitioner
(`PolyTimePBSTThreeSplit`):

* `isTree_induced_of_subtree_parent_closed`: any parent-closed subset `U ⊆ bfsSubtree tbl V rootU`
  containing `rootU` induces a tree under `inducedEdges U E`.
* `glueSubtreeList`: glues a list of child subtrees `(bfsSubtree tbl V c, inducedEdges ...)` onto a
  base tree via bridge edges `(anchor, c)`.
* `prefixSplitIdx`: locates the first index `j` in a child list whose cumulative subtree size
  reaches a unary target `target`.
* `pbstThreeSplitChild`: invokes `pbstTwoSplit` on `(v :: bfsSubtree tbl V c)` to split one child
  subtree plus its parent `v` into two `2 * W`-bottleneck trees containing `v` and `c`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Parent-closed induced subtrees -/

/-- Any parent-closed subset `U ⊆ bfsSubtree tbl V rootU` containing `rootU` forms a tree under
`inducedEdges U E`, provided `(S, E)` is a tree with BFS table `tbl = bfsTable S E r`. -/
theorem isTree_induced_of_subtree_parent_closed {D : List (List ℕ)} {S U : List ℕ}
    {E : List (ℕ × ℕ)} {r rootU : ℕ}
    (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length) (hT : (edgeListGraph D S E).IsTree)
    (hrS : r ∈ S)
    (hU_sub : ∀ u ∈ U, u ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) rootU)
    (hroot : rootU ∈ U)
    (hclosed : ∀ u ∈ U, u ≠ rootU → bfsParent (bfsTable S E r) u ∈ U) :
    (edgeListGraph D U (inducedEdges U E)).IsTree ∧
    (∀ e ∈ inducedEdges U E, e.1 ∈ U ∧ e.2 ∈ U ∧ e ∈ E) := by
  classical
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  obtain ⟨htbl, hViff, _, hVedge⟩ := isValidBfsTable_of_isTree hSnd hSb hT hrS
  change IsValidBfsTable V r tbl at htbl
  change ∀ v, v ∈ V ↔ v ∈ S at hViff
  change ∀ v ∈ V, v ≠ r → (v, bfsParent tbl v) ∈ E ∨ (bfsParent tbl v, v) ∈ E at hVedge
  have hUV : ∀ u ∈ U, u ∈ V := fun u hu =>
    ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hU_sub u hu)).1
  have hUb : ∀ u ∈ U, u < D.length := fun u hu => hSb u ((hViff u).mp (hUV u hu))
  have hrootV : rootU ∈ V := hUV rootU hroot
  have hne_r : ∀ u ∈ U, u ≠ rootU → u ≠ r := by
    intro u hu hne hur
    have hle := bfsSubtree_depth_le htbl (fun _ h => h) (hU_sub u hu)
    rw [hur, htbl.depth_root] at hle
    have hroot_r : rootU = r := (bfsDepth_eq_zero_iff htbl hrootV).mp (by omega)
    exact hne (hur.trans hroot_r.symm)
  let r0 : selectedVerts D U := ⟨⟨rootU, hUb rootU hroot⟩, mem_selectedVerts.mpr hroot⟩
  let parU : selectedVerts D U → selectedVerts D U := fun x =>
    if hx : x.1.1 = rootU then r0
    else
      have hpU : bfsParent tbl x.1.1 ∈ U := hclosed x.1.1 (mem_selectedVerts.mp x.2) hx
      ⟨⟨bfsParent tbl x.1.1, hUb _ hpU⟩, mem_selectedVerts.mpr hpU⟩
  have hT_parU : (SimpleGraph.parentGraph parU).IsTree :=
    isTree_parentGraph_of_rank_lt r0 parU (fun x => bfsDepth tbl x.1.1) (by simp [parU, r0])
      (fun x hx => by
        have hne : x.1.1 ≠ rootU := fun h => hx (Subtype.ext (Fin.ext h))
        have hnr : x.1.1 ≠ r := hne_r x.1.1 (mem_selectedVerts.mp x.2) hne
        have hst := htbl.step x.1.1 (hUV _ (mem_selectedVerts.mp x.2)) hnr
        simp only [parU, hne, ↓reduceDIte]; omega)
  -- Compare with `edgeListGraph D S E` via BFS spanning tree on `S`.
  have hE_par : ∀ x y : selectedVerts D U, (edgeListGraph D U (inducedEdges U E)).Adj x y →
      (x.1.1 ≠ r ∧ bfsParent tbl x.1.1 = y.1.1) ∨ (y.1.1 ≠ r ∧ bfsParent tbl y.1.1 = x.1.1) := by
    let parS : selectedVerts D S → selectedVerts D S := fun z =>
      if hz : z.1.1 = r then ⟨⟨r, hSb r hrS⟩, mem_selectedVerts.mpr hrS⟩
      else
        have hpS : bfsParent tbl z.1.1 ∈ S :=
          (hViff _).mp (htbl.step z.1.1 ((hViff _).mpr (mem_selectedVerts.mp z.2)) hz).1
        ⟨⟨bfsParent tbl z.1.1, hSb _ hpS⟩, mem_selectedVerts.mpr hpS⟩
    have hT_parS : (SimpleGraph.parentGraph parS).IsTree :=
      isTree_parentGraph_of_rank_lt ⟨⟨r, hSb r hrS⟩, mem_selectedVerts.mpr hrS⟩ parS
        (fun z => bfsDepth tbl z.1.1) (by simp [parS]) (fun z hz => by
          have hnr : z.1.1 ≠ r := fun h => hz (Subtype.ext (Fin.ext h))
          have hst := htbl.step z.1.1 ((hViff _).mpr (mem_selectedVerts.mp z.2)) hnr
          simp only [parS, hnr, ↓reduceDIte]; omega)
    have hle : SimpleGraph.parentGraph parS ≤ edgeListGraph D S E := by
      intro a b hab
      rw [SimpleGraph.parentGraph_adj] at hab
      rw [edgeListGraph_adj]
      refine ⟨hab.1, ?_⟩
      rcases hab.2 with h1 | h2
      · have har : a.1.1 ≠ r := fun h => hab.1 (Subtype.ext (Fin.ext (by
          have hv := congrArg (fun z : selectedVerts D S => z.1.1) h1
          simp only [parS, h, ↓reduceDIte] at hv; exact h.trans hv)))
        have hb_eq : b.1.1 = bfsParent tbl a.1.1 := by
          have hv := congrArg (fun z : selectedVerts D S => z.1.1) h1.symm
          simpa only [parS, har, ↓reduceDIte] using hv
        rw [hb_eq]; exact hVedge a.1.1 ((hViff _).mpr (mem_selectedVerts.mp a.2)) har
      · have hbr : b.1.1 ≠ r := fun h => hab.1 (Subtype.ext (Fin.ext (by
          have hv := congrArg (fun z : selectedVerts D S => z.1.1) h2
          simp only [parS, h, ↓reduceDIte] at hv; exact hv.symm.trans h.symm)))
        have ha_eq : a.1.1 = bfsParent tbl b.1.1 := by
          have hv := congrArg (fun z : selectedVerts D S => z.1.1) h2.symm
          simpa only [parS, hbr, ↓reduceDIte] using hv
        rw [ha_eq]; exact (hVedge b.1.1 ((hViff _).mpr (mem_selectedVerts.mp b.2)) hbr).symm
    have heqS : SimpleGraph.parentGraph parS = edgeListGraph D S E := by
      ext a b
      refine ⟨fun h => hle h, fun hab => ?_⟩
      by_contra hnot
      obtain ⟨w⟩ := hT_parS.1 a b
      let p := w.toPath
      let pG : (edgeListGraph D S E).Walk a b := p.1.map (SimpleGraph.Hom.ofLE hle)
      have hpG_path : pG.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact p.2.support_nodup.map (fun _ _ h => h)
      have hnot_mem : s(b, a) ∉ pG.edges := by
        intro hm
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hm
        obtain ⟨e, he, heq⟩ := hm
        have heH : e ∈ (SimpleGraph.parentGraph parS).edgeSet := p.1.edges_subset_edgeSet he
        have heq' : e = s(b, a) := by simpa using heq
        rw [heq', SimpleGraph.mem_edgeSet] at heH
        exact hnot heH.symm
      have hcyc : (SimpleGraph.Walk.cons hab.symm pG).IsCycle :=
        ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_mem, hpG_path.isTrail.edges_nodup⟩⟩, by simp⟩, by
          simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using hpG_path.support_nodup⟩
      exact hT.2 _ hcyc
    intro x y hxy
    have hxS : x.1.1 ∈ S := (hViff _).mp (hUV _ (mem_selectedVerts.mp x.2))
    have hyS : y.1.1 ∈ S := (hViff _).mp (hUV _ (mem_selectedVerts.mp y.2))
    have hxyS : (edgeListGraph D S E).Adj ⟨x.1, mem_selectedVerts.mpr hxS⟩
        ⟨y.1, mem_selectedVerts.mpr hyS⟩ := by
      rw [edgeListGraph_adj] at hxy ⊢
      refine ⟨fun h => hxy.1 (Subtype.ext (congrArg (fun z : selectedVerts D S => z.1) h)), ?_⟩
      rcases hxy.2 with h1 | h2
      · exact Or.inl (List.mem_filter.mp h1).1
      · exact Or.inr (List.mem_filter.mp h2).1
    rw [← heqS, SimpleGraph.parentGraph_adj] at hxyS
    rcases hxyS.2 with h1 | h2
    · have hxr : x.1.1 ≠ r := fun h => hxyS.1 (Subtype.ext (Fin.ext (by
        have hv := congrArg (fun z : selectedVerts D S => z.1.1) h1
        simp only [parS, h, ↓reduceDIte] at hv; exact h.trans hv)))
      have hy_eq : bfsParent tbl x.1.1 = y.1.1 := by
        have hv := congrArg (fun z : selectedVerts D S => z.1.1) h1
        simpa only [parS, hxr, ↓reduceDIte] using hv
      exact Or.inl ⟨hxr, hy_eq⟩
    · have hyr : y.1.1 ≠ r := fun h => hxyS.1 (Subtype.ext (Fin.ext (by
        have hv := congrArg (fun z : selectedVerts D S => z.1.1) h2
        simp only [parS, h, ↓reduceDIte] at hv; exact hv.symm.trans h.symm)))
      have hx_eq : bfsParent tbl y.1.1 = x.1.1 := by
        have hv := congrArg (fun z : selectedVerts D S => z.1.1) h2
        simpa only [parS, hyr, ↓reduceDIte] using hv
      exact Or.inr ⟨hyr, hx_eq⟩
  have hG_eq : edgeListGraph D U (inducedEdges U E) = SimpleGraph.parentGraph parU := by
    ext x y
    constructor
    · intro hxy
      rw [SimpleGraph.parentGraph_adj]
      refine ⟨hxy.ne, ?_⟩
      rcases hE_par x y hxy with ⟨hxr, hpx⟩ | ⟨hyr, hpy⟩
      · have hx_ne_root : x.1.1 ≠ rootU := by
          intro hEq
          have hst := htbl.step x.1.1 (hUV _ (mem_selectedVerts.mp x.2)) hxr
          have hle := bfsSubtree_depth_le htbl (fun _ h => h) (hU_sub _ (mem_selectedVerts.mp y.2))
          rw [hpx, hEq] at hst; omega
        left; apply Subtype.ext; apply Fin.ext
        simp only [parU, hx_ne_root, ↓reduceDIte]; exact hpx
      · have hy_ne_root : y.1.1 ≠ rootU := by
          intro hEq
          have hst := htbl.step y.1.1 (hUV _ (mem_selectedVerts.mp y.2)) hyr
          have hle := bfsSubtree_depth_le htbl (fun _ h => h) (hU_sub _ (mem_selectedVerts.mp x.2))
          rw [hpy, hEq] at hst; omega
        right; apply Subtype.ext; apply Fin.ext
        simp only [parU, hy_ne_root, ↓reduceDIte]; exact hpy
    · intro hxy
      rw [SimpleGraph.parentGraph_adj] at hxy
      rw [edgeListGraph_adj]
      refine ⟨hxy.1, ?_⟩
      have hdir : ∀ u w : selectedVerts D U, u ≠ w → parU u = w →
          (u.1.1, w.1.1) ∈ inducedEdges U E ∨ (w.1.1, u.1.1) ∈ inducedEdges U E := by
        intro u w huw hp
        have hu_ne : u.1.1 ≠ rootU := fun h => huw (by
          have hpa : parU u = r0 := by simp only [parU, h, ↓reduceDIte]
          rw [← hp, hpa]; exact Subtype.ext (Fin.ext h))
        have hw_eq : w.1.1 = bfsParent tbl u.1.1 := by
          have hv := congrArg (fun z : selectedVerts D U => z.1.1) hp.symm
          simpa only [parU, hu_ne, ↓reduceDIte] using hv
        have huU := mem_selectedVerts.mp u.2
        have hwU := mem_selectedVerts.mp w.2
        rcases hVedge u.1.1 (hUV _ huU) (hne_r u.1.1 huU hu_ne) with h | h
        · left; rw [hw_eq]
          exact List.mem_filter.mpr ⟨h, by simp [huU, hw_eq ▸ hwU]⟩
        · right; rw [hw_eq]
          exact List.mem_filter.mpr ⟨h, by simp [huU, hw_eq ▸ hwU]⟩
      rcases hxy.2 with h1 | h2
      · exact hdir x y hxy.1 h1
      · exact (hdir y x hxy.1.symm h2).symm
  refine ⟨hG_eq ▸ hT_parU, fun e he => ?_⟩
  obtain ⟨heE, he1, he2⟩ := mem_inducedEdges.mp he
  exact ⟨he1, he2, heE⟩

/-! ### Gluing a list of child subtrees onto a base tree (`glueSubtreeList`) -/

/-- Glue the induced subtrees of all vertices `c ∈ cs` onto `base = (A, EA)` via bridge edges
`(anchor, c)`. -/
@[expose] def glueSubtreeList (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (E : List (ℕ × ℕ))
    (anchor : ℕ) (base : List ℕ × List (ℕ × ℕ)) (cs : List ℕ) : List ℕ × List (ℕ × ℕ) :=
  (base.1 ++ cs.flatMap (bfsSubtree tbl V),
   base.2 ++ (cs.map fun c => (anchor, c)) ++
     cs.flatMap fun c => inducedEdges (bfsSubtree tbl V c) E)

private abbrev encThreeTL : (List ((ℕ × ℕ) × ℕ) × List ℕ) ↪ List Bool :=
  encPair (encList encBfsEntry) (encList encNat)

private abbrev encThreeTLE :
    ((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ↪ List Bool :=
  encPair encThreeTL (encList (encPair encNat encNat))

/-- Encoding for `glueSubtreeList` input `(((tbl, V), E), ((anchor, base), cs))`. -/
abbrev encGlueIn :
    (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
      ((ℕ × (List ℕ × List (ℕ × ℕ))) × List ℕ)) ↪ List Bool :=
  encPair
    (encPair (encPair (encList encBfsEntry) (encList encNat)) (encList (encPair encNat encNat)))
    (encPair (encPair encNat encVertsEdges) (encList encNat))

private theorem computableInPolyTime_bfsSubtreeInducedEdges :
    ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) × ℕ =>
        inducedEdges (bfsSubtree q.1.1.1 q.1.1.2 q.2) q.1.2)
      (encPair encThreeTLE encNat)
      (encList (encPair encNat encNat)) := by
  let encE := encList (encPair encNat encNat)
  let encQ := encPair encThreeTLE encNat
  have qTL : ComputableInPolyTime (fun q : _ × ℕ => q.1.1) encQ encThreeTL :=
    (fst encThreeTL encE).comp (fst encThreeTLE encNat)
  have qE : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encQ encE :=
    (snd encThreeTL encE).comp (fst encThreeTLE encNat)
  have qSub : ComputableInPolyTime (fun q : _ × ℕ => bfsSubtree q.1.1.1 q.1.1.2 q.2)
      encQ (encList encNat) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsSubtree.comp (qTL.prod (snd encThreeTLE encNat))
  simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (qSub.prod qE)

/-- `glueSubtreeList` is computable in polynomial time. -/
theorem computableInPolyTime_glueSubtreeList :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
          ((ℕ × (List ℕ × List (ℕ × ℕ))) × List ℕ)) =>
        glueSubtreeList p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      encGlueIn encVertsEdges := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encAB := encPair encNat encVertsEdges
  let encR := encPair encAB encL
  have hTLE : ComputableInPolyTime (fun p : _ × _ => p.1) encGlueIn encThreeTLE :=
    fst encThreeTLE encR
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1.1) encGlueIn encThreeTL :=
    (fst encThreeTL encE).comp hTLE
  have hR : ComputableInPolyTime (fun p : _ × _ => p.2) encGlueIn encR := snd encThreeTLE encR
  have hAB : ComputableInPolyTime (fun p : _ × _ => p.2.1) encGlueIn encAB :=
    (fst encAB encL).comp hR
  have hA : ComputableInPolyTime (fun p : _ × _ => p.2.1.1) encGlueIn encNat :=
    (fst encNat encVertsEdges).comp hAB
  have hB : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encGlueIn encVertsEdges :=
    (snd encNat encVertsEdges).comp hAB
  have hB1 : ComputableInPolyTime (fun p : _ × _ => p.2.1.2.1) encGlueIn encL :=
    (fst encL encE).comp hB
  have hB2 : ComputableInPolyTime (fun p : _ × _ => p.2.1.2.2) encGlueIn encE :=
    (snd encL encE).comp hB
  have hcs : ComputableInPolyTime (fun p : _ × _ => p.2.2) encGlueIn encL :=
    (snd encAB encL).comp hR
  have hVs : ComputableInPolyTime
      (fun p : _ × _ => p.2.2.flatMap (bfsSubtree p.1.1.1 p.1.1.2)) encGlueIn encL :=
    flatMapWith computableInPolyTime_bfsSubtree hTL hcs
  have hBr : ComputableInPolyTime
      (fun p : _ × _ => p.2.2.map fun c => (p.2.1.1, c)) encGlueIn encE :=
    mapWithInput (f := fun p c => (p.2.1.1, c)) hcs
      ((hA.comp (fst encGlueIn encNat)).prod (snd encGlueIn encNat))
  have hEs : ComputableInPolyTime
      (fun p : _ × _ => p.2.2.flatMap fun c => inducedEdges (bfsSubtree p.1.1.1 p.1.1.2 c) p.1.2)
      encGlueIn encE :=
    flatMapWith computableInPolyTime_bfsSubtreeInducedEdges hTLE hcs
  have hOutV : ComputableInPolyTime
      (fun p : _ × _ => p.2.1.2.1 ++ p.2.2.flatMap (bfsSubtree p.1.1.1 p.1.1.2))
      encGlueIn encL := by
    simpa only [Function.comp_def] using (listAppend encNat).comp (hB1.prod hVs)
  have hOutE1 : ComputableInPolyTime
      (fun p : _ × _ => p.2.1.2.2 ++ p.2.2.map fun c => (p.2.1.1, c))
      encGlueIn encE := by
    simpa only [Function.comp_def] using (listAppend encEdge).comp (hB2.prod hBr)
  have hOutE : ComputableInPolyTime
      (fun p : _ × _ => (p.2.1.2.2 ++ p.2.2.map fun c => (p.2.1.1, c)) ++
        p.2.2.flatMap fun c => inducedEdges (bfsSubtree p.1.1.1 p.1.1.2 c) p.1.2)
      encGlueIn encE := by
    simpa only [Function.comp_def] using (listAppend encEdge).comp (hOutE1.prod hEs)
  simpa only [glueSubtreeList, Function.comp_def] using hOutV.prod hOutE

/-- Specification of `glueSubtreeList`: gluing pairwise-disjoint child subtrees (disjoint from
`base.1`) onto a tree `base` via `≤ 2 * W` bridge edges yields a tree with exact vertex set,
length, and `≤ 2 * W` edge weight bound. -/
theorem glueSubtreeList_spec {D : List (List ℕ)} {S : List ℕ} {E : List (ℕ × ℕ)} {r anchor W : ℕ}
    {base : List ℕ × List (ℕ × ℕ)} {cs : List ℕ}
    (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hT : (edgeListGraph D S E).IsTree) (hrS : r ∈ S)
    (hW : ∀ e ∈ E, matGet D e.1 e.2 ≤ W)
    (hBnd : base.1.Nodup) (hBb : ∀ x ∈ base.1, x < D.length)
    (hB_in : ∀ e ∈ base.2, e.1 ∈ base.1 ∧ e.2 ∈ base.1 ∧ matGet D e.1 e.2 ≤ 2 * W)
    (hTB : (edgeListGraph D base.1 base.2).IsTree) (hanc : anchor ∈ base.1)
    (hcs_nd : cs.Nodup)
    (hcs_V : ∀ c ∈ cs, c ∈ bfsVerts (bfsTable S E r))
    (hcs_disj_base : ∀ c ∈ cs, ∀ x ∈ base.1,
      x ∉ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) c)
    (hcs_disj_pair : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ →
      ∀ x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) c₁,
        x ∉ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) c₂)
    (hcs_bridge : ∀ c ∈ cs, matGet D anchor c ≤ 2 * W) :
    let tbl := bfsTable S E r
    let V := bfsVerts tbl
    let res := glueSubtreeList tbl V E anchor base cs
    res.1.Nodup ∧
    (∀ x, x ∈ res.1 ↔ x ∈ base.1 ∨ ∃ c ∈ cs, x ∈ bfsSubtree tbl V c) ∧
    res.1.length = base.1.length + (cs.map fun c => (bfsSubtree tbl V c).length).sum ∧
    (edgeListGraph D res.1 res.2).IsTree ∧
    (∀ e ∈ res.2, e.1 ∈ res.1 ∧ e.2 ∈ res.1 ∧ matGet D e.1 e.2 ≤ 2 * W) := by
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  obtain ⟨htbl, hViff, _, _⟩ := isValidBfsTable_of_isTree hSnd hSb hT hrS
  change IsValidBfsTable V r tbl at htbl
  change ∀ v, v ∈ V ↔ v ∈ S at hViff
  have hVb : ∀ v ∈ V, v < D.length := fun v hv => hSb v ((hViff v).mp hv)
  have hsub_tree : ∀ c ∈ V, (edgeListGraph D (bfsSubtree tbl V c)
      (inducedEdges (bfsSubtree tbl V c) E)).IsTree ∧
      ∀ e ∈ inducedEdges (bfsSubtree tbl V c) E,
        e.1 ∈ bfsSubtree tbl V c ∧ e.2 ∈ bfsSubtree tbl V c ∧ matGet D e.1 e.2 ≤ W := by
    intro c hc
    have hself : c ∈ bfsSubtree tbl V c :=
      (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hc, 0, rfl⟩
    have hcl : ∀ u ∈ bfsSubtree tbl V c, u ≠ c → bfsParent tbl u ∈ bfsSubtree tbl V c := by
      intro u hu hne
      obtain ⟨huV, m, hm⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hu
      have hm_pos : 0 < m := by
        cases m with
        | zero => exact absurd hm hne
        | succ _ => omega
      have hur : u ≠ r := fun h => by
        have hle := bfsSubtree_depth_le htbl (fun _ h => h) hu
        rw [h, htbl.depth_root] at hle
        exact hne (h.trans ((bfsDepth_eq_zero_iff htbl hc).mp (by omega)).symm)
      refine (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨(htbl.step u huV hur).1, m - 1, ?_⟩
      have h1 : (bfsParent tbl)^[m - 1] (bfsParent tbl u) = (bfsParent tbl)^[m] u := by
        rw [← Function.iterate_succ_apply (bfsParent tbl) (m - 1) u, Nat.succ_eq_add_one]
        congr 1; omega
      exact h1.trans hm
    obtain ⟨hTc, hEc⟩ := isTree_induced_of_subtree_parent_closed hSnd hSb hT hrS
      (fun _ h => h) hself hcl
    exact ⟨hTc, fun e he => ⟨(hEc e he).1, (hEc e he).2.1, hW e (hEc e he).2.2⟩⟩
  -- Prove by induction on `cs` (generalizing `base`).
  suffices hgen : ∀ (L : List ℕ) (B : List ℕ × List (ℕ × ℕ)),
      B.1.Nodup → (∀ x ∈ B.1, x < D.length) →
      (∀ e ∈ B.2, e.1 ∈ B.1 ∧ e.2 ∈ B.1 ∧ matGet D e.1 e.2 ≤ 2 * W) →
      (edgeListGraph D B.1 B.2).IsTree → anchor ∈ B.1 →
      L.Nodup → (∀ c ∈ L, c ∈ V) →
      (∀ c ∈ L, ∀ x ∈ B.1, x ∉ bfsSubtree tbl V c) →
      (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁ ≠ c₂ →
        ∀ x ∈ bfsSubtree tbl V c₁, x ∉ bfsSubtree tbl V c₂) →
      (∀ c ∈ L, matGet D anchor c ≤ 2 * W) →
      let res := glueSubtreeList tbl V E anchor B L
      res.1.Nodup ∧
      (∀ x, x ∈ res.1 ↔ x ∈ B.1 ∨ ∃ c ∈ L, x ∈ bfsSubtree tbl V c) ∧
      res.1.length = B.1.length + (L.map fun c => (bfsSubtree tbl V c).length).sum ∧
      (edgeListGraph D res.1 res.2).IsTree ∧
      (∀ e ∈ res.2, e.1 ∈ res.1 ∧ e.2 ∈ res.1 ∧ matGet D e.1 e.2 ≤ 2 * W) by
    exact hgen cs base hBnd hBb hB_in hTB hanc hcs_nd hcs_V hcs_disj_base hcs_disj_pair hcs_bridge
  intro L
  induction L with
  | nil =>
    intro B hnd hbb hbin htb hancB _ _ _ _ _
    have hVnil : (glueSubtreeList tbl V E anchor B []).1 = B.1 := by
      simp [glueSubtreeList]
    have hEnil : (glueSubtreeList tbl V E anchor B []).2 = B.2 := by
      simp [glueSubtreeList]
    dsimp only
    rw [hVnil, hEnil]
    exact ⟨hnd, fun x => by simp, by simp, htb, hbin⟩
  | cons c0 tl ih =>
    intro B hnd hbb hbin htb hancB hLnd hLV hLdisjB hLdisjP hLbr
    rw [List.nodup_cons] at hLnd
    have hc0V : c0 ∈ V := hLV c0 List.mem_cons_self
    set S0 := bfsSubtree tbl V c0
    set E0 := inducedEdges S0 E
    have hS0_nd : S0.Nodup := htbl.nodup.filter _
    have hS0_b : ∀ x ∈ S0, x < D.length := fun x hx =>
      hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hx).1
    obtain ⟨hTS0, hES0⟩ := hsub_tree c0 hc0V
    have hc0_S0 : c0 ∈ S0 := (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hc0V, 0, rfl⟩
    let B' : List ℕ × List (ℕ × ℕ) := (B.1 ++ S0, (anchor, c0) :: (B.2 ++ E0))
    have hB'_nd : B'.1.Nodup :=
      List.nodup_append.mpr ⟨hnd, hS0_nd, fun x hx y hy hxy =>
        hLdisjB c0 List.mem_cons_self x hx (hxy ▸ hy)⟩
    have hB'_b : ∀ x ∈ B'.1, x < D.length := fun x hx =>
      (List.mem_append.mp hx).elim (hbb x) (hS0_b x)
    have hB'_in : ∀ e ∈ B'.2, e.1 ∈ B'.1 ∧ e.2 ∈ B'.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
      intro e he
      simp only [B', List.mem_cons, List.mem_append] at he
      rcases he with rfl | h1 | h2
      · exact ⟨List.mem_append_left _ hancB, List.mem_append_right _ hc0_S0,
          hLbr c0 List.mem_cons_self⟩
      · exact ⟨List.mem_append_left _ (hbin e h1).1, List.mem_append_left _ (hbin e h1).2.1,
          (hbin e h1).2.2⟩
      · exact ⟨List.mem_append_right _ (hES0 e h2).1, List.mem_append_right _ (hES0 e h2).2.1,
          by have := (hES0 e h2).2.2; omega⟩
    have hTB' : (edgeListGraph D B'.1 B'.2).IsTree :=
      (isTree_glue_two hK hnd hS0_nd hbb hS0_b (hLdisjB c0 List.mem_cons_self)
        (fun e he => ⟨(hbin e he).1, (hbin e he).2.1⟩)
        (fun e he => ⟨(hES0 e he).1, (hES0 e he).2.1⟩) htb hTS0 hancB hc0_S0).1
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih B' hB'_nd hB'_b hB'_in hTB'
      (List.mem_append_left _ hancB) hLnd.2
      (fun c hc => hLV c (List.mem_cons_of_mem c0 hc))
      (fun c hc x hx => by
        rcases List.mem_append.mp hx with hxB | hxS0
        · exact hLdisjB c (List.mem_cons_of_mem c0 hc) x hxB
        · exact hLdisjP c0 List.mem_cons_self c (List.mem_cons_of_mem c0 hc)
            (fun h => hLnd.1 (h ▸ hc)) x hxS0)
      (fun c₁ h₁ c₂ h₂ => hLdisjP c₁ (List.mem_cons_of_mem c0 h₁) c₂ (List.mem_cons_of_mem c0 h₂))
      (fun c hc => hLbr c (List.mem_cons_of_mem c0 hc))
    -- Relate `glueSubtreeList tbl V E anchor B (c0 :: tl)` to `glueSubtreeList ... B' tl`.
    have hV_eq : (glueSubtreeList tbl V E anchor B (c0 :: tl)).1 =
        (glueSubtreeList tbl V E anchor B' tl).1 := by
      simp only [glueSubtreeList, B', S0, List.flatMap_cons, List.append_assoc]
    have hE_iff : ∀ e, e ∈ (glueSubtreeList tbl V E anchor B (c0 :: tl)).2 ↔
        e ∈ (glueSubtreeList tbl V E anchor B' tl).2 := by
      intro e
      simp only [glueSubtreeList, B', S0, E0, List.map_cons, List.flatMap_cons, List.mem_append,
        List.mem_cons]
      tauto
    have hT_res : (edgeListGraph D (glueSubtreeList tbl V E anchor B (c0 :: tl)).1
        (glueSubtreeList tbl V E anchor B (c0 :: tl)).2).IsTree := by
      rw [hV_eq]
      have hG_eq : edgeListGraph D (glueSubtreeList tbl V E anchor B' tl).1
          (glueSubtreeList tbl V E anchor B (c0 :: tl)).2 =
          edgeListGraph D (glueSubtreeList tbl V E anchor B' tl).1
            (glueSubtreeList tbl V E anchor B' tl).2 := by
        ext x y; simp only [edgeListGraph_adj, hE_iff]
      exact hG_eq ▸ h4
    dsimp only
    refine ⟨hV_eq ▸ h1, fun x => ?_, ?_, hT_res, fun e he => ?_⟩
    · rw [hV_eq, h2]
      simp only [B', S0, List.mem_append, List.mem_cons, exists_eq_or_imp]
      tauto
    · rw [hV_eq, h3]
      simp only [B', S0, List.length_append, List.map_cons, List.sum_cons]
      omega
    · rw [hV_eq]; exact h5 e ((hE_iff e).mp he)

/-! ### Prefix-sum split index (`prefixSplitIdx`) -/

/-- First index `j < cs.length` where `((cs.take (j + 1)).flatMap (bfsSubtree tbl V)).length ≥ t`.
Returns `0` if none exists. -/
@[expose] def prefixSplitIdx (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (cs : List ℕ)
    (target : ℕ) : ℕ :=
  ((List.range cs.length).filter fun j =>
    decide (target ≤ ((cs.take (j + 1)).flatMap (bfsSubtree tbl V)).length)).headD 0

/-- Encoding for `prefixSplitIdx` input `(((tbl, V), cs), target)` (`target` in unary). -/
abbrev encPrefIn : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair (encPair (encList encBfsEntry) (encList encNat)) (encList encNat)) encUnary

/-- `prefixSplitIdx` is computable in polynomial time (with `target` and result in unary). -/
theorem computableInPolyTime_prefixSplitIdx :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ) =>
        prefixSplitIdx p.1.1.1 p.1.1.2 p.1.2 p.2)
      encPrefIn encUnary := by
  let encL := encList encNat
  let encTL := encPair (encList encBfsEntry) encL
  let encTLC := encPair encTL encL
  let encQ := encPair encPrefIn encUnary
  have hcs : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encPrefIn encL :=
    (snd encTL encL).comp (fst encTLC encUnary)
  have hRng : ComputableInPolyTime (fun p : _ × ℕ => List.range p.1.2.length)
      encPrefIn (encList encUnary) := range.comp ((length encNat).comp hcs)
  have qTL : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1) encQ encTL :=
    (fst encTL encL).comp ((fst encTLC encUnary).comp (fst encPrefIn encUnary))
  have qcs : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2) encQ encL :=
    hcs.comp (fst encPrefIn encUnary)
  have qj1 : ComputableInPolyTime (fun q : _ × ℕ => q.2 + 1) encQ encUnary := by
    simpa only [Function.comp_def] using unary_add.comp ((snd encPrefIn encUnary).prod (const 1))
  have qTake := listTakeWithInput qcs qj1
  have qFlat : ComputableInPolyTime
      (fun q : _ × ℕ => (q.1.1.2.take (q.2 + 1)).flatMap (bfsSubtree q.1.1.1.1 q.1.1.1.2))
      encQ encL :=
    flatMapWith computableInPolyTime_bfsSubtree qTL qTake
  have qTarg : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encQ encUnary :=
    (snd encTLC encUnary).comp (fst encPrefIn encUnary)
  have hfilt : ComputableInPolyTime
      (fun p : _ × ℕ => (List.range p.1.2.length).filter fun j =>
        decide (p.2 ≤ ((p.1.2.take (j + 1)).flatMap (bfsSubtree p.1.1.1 p.1.1.2)).length))
      encPrefIn (encList encUnary) :=
    filterWithInput (encA := encUnary)
      (test := fun p j =>
        decide (p.2 ≤ ((p.1.2.take (j + 1)).flatMap (bfsSubtree p.1.1.1 p.1.1.2)).length))
      hRng (unary_le' qTarg ((length encNat).comp qFlat))
  simpa only [prefixSplitIdx, Function.comp_def] using (headD (encA := encUnary) 0).comp hfilt

/-- Specification of `prefixSplitIdx`: when `1 ≤ target` and the total subtree size of `cs` is at
least `target`, returns `j < cs.length` with `pre = cs.take j`, `u = cs.getD j 0`,
`suf = cs.drop (j + 1)` such that `cs = pre ++ u :: suf`, `|sub(pre)| < target`, and
`target ≤ |sub(pre)| + |sub(u)|`. -/
theorem prefixSplitIdx_spec (tbl : List ((ℕ × ℕ) × ℕ)) (V cs : List ℕ) {target : ℕ}
    (htarg : 1 ≤ target) (htot : target ≤ (cs.flatMap (bfsSubtree tbl V)).length) :
    let j := prefixSplitIdx tbl V cs target
    j < cs.length ∧
    cs = cs.take j ++ cs.getD j 0 :: cs.drop (j + 1) ∧
    ((cs.take j).flatMap (bfsSubtree tbl V)).length < target ∧
    target ≤ ((cs.take j).flatMap (bfsSubtree tbl V)).length +
      (bfsSubtree tbl V (cs.getD j 0)).length := by
  intro j
  have hcs_pos : 0 < cs.length := by
    cases cs with
    | nil => simp at htot; omega
    | cons _ _ => simp
  set good := (List.range cs.length).filter fun i =>
    decide (target ≤ ((cs.take (i + 1)).flatMap (bfsSubtree tbl V)).length)
  have hlast_good : cs.length - 1 ∈ good := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩
    have : cs.take (cs.length - 1 + 1) = cs := List.take_of_length_le (by omega)
    rw [this]; exact htot
  obtain ⟨hd, tl, hgood_eq⟩ := List.exists_cons_of_ne_nil (l := good)
    (by intro h; rw [h] at hlast_good; simp at hlast_good)
  have hj_eq : j = hd := by change good.headD 0 = hd; rw [hgood_eq]; rfl
  have hj_mem : j ∈ good := by rw [hj_eq, hgood_eq]; exact List.mem_cons_self
  have hj_lt : j < cs.length := List.mem_range.mp (List.mem_filter.mp hj_mem).1
  have hj_ge : target ≤ ((cs.take (j + 1)).flatMap (bfsSubtree tbl V)).length :=
    of_decide_eq_true (List.mem_filter.mp hj_mem).2
  have hgetD : cs.getD j 0 = cs[j]'hj_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; rfl
  have hsplit : cs = cs.take j ++ cs[j]'hj_lt :: cs.drop (j + 1) := by
    have h1 := (List.take_append_drop j cs).symm
    have h2 : cs.drop j = cs[j]'hj_lt :: cs.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
    rw [h2] at h1; exact h1
  have htake1 : cs.take (j + 1) = cs.take j ++ [cs[j]'hj_lt] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      by_cases hij : i < j
      · simp
      · have hij' : i = j := by simp at hi1; omega
        subst hij'; simp
  have hpre_lt : ((cs.take j).flatMap (bfsSubtree tbl V)).length < target := by
    cases hj0 : j with
    | zero => simp; omega
    | succ j' =>
      by_contra hge
      have hj'_good : j' ∈ good :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩
      have hpw : good.Pairwise (· < ·) := List.pairwise_lt_range.filter _
      rw [hgood_eq, List.pairwise_cons] at hpw
      rw [hgood_eq, List.mem_cons] at hj'_good
      rcases hj'_good with hEq | htl
      · omega
      · have := hpw.1 j' htl; omega
  refine ⟨hj_lt, hgetD.symm ▸ hsplit, hpre_lt, ?_⟩
  rw [hgetD]
  rw [htake1, List.flatMap_append, List.flatMap_singleton, List.length_append] at hj_ge
  exact hj_ge

/-! ### Child-plus-parent `pbstTwoSplit` wrapper (`pbstThreeSplitChild`) -/

/-- Split `(parent :: bfsSubtree tbl V child)` with leaf root `parent` into two `2 * W`-bottleneck
trees `((T_par ∋ parent, E_par), (T_ch ∋ child, E_ch))` of sizes `(a, |sub(child)| + 1 - a)`. -/
@[expose] def pbstThreeSplitChild (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (E : List (ℕ × ℕ))
    (parent child a : ℕ) :
    (List ℕ × List (ℕ × ℕ)) × (List ℕ × List (ℕ × ℕ)) :=
  let sub := parent :: bfsSubtree tbl V child
  pbstTwoSplit sub (inducedEdges sub E) parent a

/-- `pbstThreeSplitChild` is computable in polynomial time (with `a` in unary). -/
theorem computableInPolyTime_pbstThreeSplitChild :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) =>
        pbstThreeSplitChild p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair (encList encBfsEntry) (encList encNat))
        (encList (encPair encNat encNat))) (encPair (encPair encNat encNat) encUnary))
      (encPair encVertsEdges encVertsEdges) := by
  let encL := encList encNat
  let encE := encList (encPair encNat encNat)
  let encNN := encPair encNat encNat
  let encR := encPair encNN encUnary
  let encP := encPair encThreeTLE encR
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1.1) encP encThreeTL :=
    (fst encThreeTL encE).comp (fst encThreeTLE encR)
  have hE : ComputableInPolyTime (fun p : _ × _ => p.1.2) encP encE :=
    (snd encThreeTL encE).comp (fst encThreeTLE encR)
  have hPar : ComputableInPolyTime (fun p : _ × _ => p.2.1.1) encP encNat :=
    (fst encNat encNat).comp ((fst encNN encUnary).comp (snd encThreeTLE encR))
  have hCh : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encP encNat :=
    (snd encNat encNat).comp ((fst encNN encUnary).comp (snd encThreeTLE encR))
  have ha : ComputableInPolyTime (fun p : _ × _ => p.2.2) encP encUnary :=
    (snd encNN encUnary).comp (snd encThreeTLE encR)
  have hSubCh : ComputableInPolyTime
      (fun p : _ × _ => bfsSubtree p.1.1.1 p.1.1.2 p.2.1.2) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsSubtree.comp (hTL.prod hCh)
  have hSub := cons' hPar hSubCh
  have hInd : ComputableInPolyTime
      (fun p : _ × _ => inducedEdges (p.2.1.1 :: bfsSubtree p.1.1.1 p.1.1.2 p.2.1.2) p.1.2)
      encP encE := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (hSub.prod hE)
  simpa only [Function.comp_def, pbstThreeSplitChild] using
    computableInPolyTime_pbstTwoSplit.comp ((hSub.prod hInd).prod (hPar.prod ha))

/-- Specification of `pbstThreeSplitChild`: when `child ∈ bfsChildren tbl V r parent` and
`1 ≤ a < |sub(child)| + 1`, returns two vertex-disjoint spanning trees
`((T_par, E_par), (T_ch, E_ch))` partitioning `parent :: sub(child)` with `parent ∈ T_par`
(size `a`), `child ∈ T_ch` (size `|sub(child)| + 1 - a`), and all edges of weight `≤ 2 * W`. -/
theorem pbstThreeSplitChild_spec {D : List (List ℕ)} {S : List ℕ} {E : List (ℕ × ℕ)}
    {r parent child a W : ℕ}
    (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hT : (edgeListGraph D S E).IsTree) (hrS : r ∈ S)
    (hW : ∀ e ∈ E, matGet D e.1 e.2 ≤ W)
    (hparV : parent ∈ bfsVerts (bfsTable S E r))
    (hch : child ∈ bfsChildren (bfsTable S E r) (bfsVerts (bfsTable S E r)) r parent)
    (ha1 : 1 ≤ a)
    (ha2 : a < (bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) child).length + 1) :
    let tbl := bfsTable S E r
    let V := bfsVerts tbl
    let sub := parent :: bfsSubtree tbl V child
    let res := pbstThreeSplitChild tbl V E parent child a
    res.1.1.Nodup ∧ res.2.1.Nodup ∧
    res.1.1.length = a ∧ res.2.1.length = (bfsSubtree tbl V child).length + 1 - a ∧
    (∀ v, v ∈ res.1.1 → v ∈ sub) ∧ (∀ v, v ∈ res.2.1 → v ∈ bfsSubtree tbl V child) ∧
    (∀ v ∈ sub, v ∈ res.1.1 ∨ v ∈ res.2.1) ∧ (∀ v, ¬(v ∈ res.1.1 ∧ v ∈ res.2.1)) ∧
    parent ∈ res.1.1 ∧ child ∈ res.2.1 ∧
    (edgeListGraph D res.1.1 res.1.2).IsTree ∧
    (edgeListGraph D res.2.1 res.2.2).IsTree ∧
    (∀ e ∈ res.1.2, e.1 ∈ res.1.1 ∧ e.2 ∈ res.1.1 ∧ matGet D e.1 e.2 ≤ 2 * W) ∧
    (∀ e ∈ res.2.2, e.1 ∈ res.2.1 ∧ e.2 ∈ res.2.1 ∧ matGet D e.1 e.2 ≤ 2 * W) := by
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  obtain ⟨htbl, hViff, _, hVedge⟩ := isValidBfsTable_of_isTree hSnd hSb hT hrS
  change IsValidBfsTable V r tbl at htbl
  change ∀ v, v ∈ V ↔ v ∈ S at hViff
  change ∀ v ∈ V, v ≠ r → (v, bfsParent tbl v) ∈ E ∨ (bfsParent tbl v, v) ∈ E at hVedge
  obtain ⟨_, hch_ok, hmem_par, _, hpar_not, _⟩ := bfsSubtree_children_decomp htbl hparV
  obtain ⟨hchV, hchr, hchp, hchd⟩ := hch_ok child hch
  set sub := parent :: bfsSubtree tbl V child
  have hsub_nd : sub.Nodup := List.nodup_cons.mpr ⟨hpar_not child hch, htbl.nodup.filter _⟩
  have hsub_in_par : ∀ u ∈ sub, u ∈ bfsSubtree tbl V parent := by
    intro u hu
    rcases List.mem_cons.mp hu with hEq | huc
    · rw [hEq]; exact (hmem_par parent).mpr (Or.inl rfl)
    · exact (hmem_par u).mpr (Or.inr ⟨child, hch, huc⟩)
  have hsub_b : ∀ u ∈ sub, u < D.length := fun u hu =>
    hSb u ((hViff u).mp ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hsub_in_par u hu)).1)
  have hsub_cl : ∀ u ∈ sub, u ≠ parent → bfsParent tbl u ∈ sub := by
    intro u hu hne
    have huc : u ∈ bfsSubtree tbl V child := (List.mem_cons.mp hu).resolve_left hne
    by_cases huch : u = child
    · rw [huch, hchp]; exact List.mem_cons_self
    · obtain ⟨huV, m, hm⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp huc
      have hm_pos : 0 < m := by
        cases m with
        | zero => exact absurd hm huch
        | succ _ => omega
      have hur : u ≠ r := fun h => by
        have hle := bfsSubtree_depth_le htbl (fun _ h => h) huc
        rw [h, htbl.depth_root] at hle; omega
      refine List.mem_cons_of_mem _ ((mem_bfsSubtree_iff htbl (fun _ h => h)).mpr
        ⟨(htbl.step u huV hur).1, m - 1, ?_⟩)
      have h1 : (bfsParent tbl)^[m - 1] (bfsParent tbl u) = (bfsParent tbl)^[m] u := by
        rw [← Function.iterate_succ_apply (bfsParent tbl) (m - 1) u, Nat.succ_eq_add_one]
        congr 1; omega
      exact h1.trans hm
  obtain ⟨hTsub, hEsub⟩ := isTree_induced_of_subtree_parent_closed hSnd hSb hT hrS
    hsub_in_par List.mem_cons_self hsub_cl
  have hch_sub : child ∈ sub :=
    List.mem_cons_of_mem _ ((mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hchV, 0, rfl⟩)
  have hch_ne_par : child ≠ parent := fun h => hpar_not child hch
    (h ▸ (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hchV, 0, rfl⟩)
  -- `parent` is a leaf of `(sub, inducedEdges sub E)` with unique neighbor `child`.
  have hleaf : ∀ u ∈ sub,
      (u ≠ parent ∧ ((u, parent) ∈ inducedEdges sub E ∨ (parent, u) ∈ inducedEdges sub E)) ↔
        u = child := by
    intro u hu
    constructor
    · rintro ⟨hne, h12⟩
      have huc : u ∈ bfsSubtree tbl V child := (List.mem_cons.mp hu).resolve_left hne
      have hadj : (edgeListGraph D sub (inducedEdges sub E)).Adj
          ⟨⟨u, hsub_b u hu⟩, mem_selectedVerts.mpr hu⟩
          ⟨⟨parent, hsub_b parent List.mem_cons_self⟩,
            mem_selectedVerts.mpr List.mem_cons_self⟩ :=
        edgeListGraph_adj.mpr
          ⟨fun h => hne (congrArg (fun z : selectedVerts D sub => z.1.1) h), h12⟩
      have hT_sub_par : ∀ x y : selectedVerts D sub,
          (edgeListGraph D sub (inducedEdges sub E)).Adj x y →
          (x.1.1 ≠ parent ∧ bfsParent tbl x.1.1 = y.1.1) ∨
          (y.1.1 ≠ parent ∧ bfsParent tbl y.1.1 = x.1.1) := by
        let parSub : selectedVerts D sub → selectedVerts D sub := fun z =>
          if hz : z.1.1 = parent then
            ⟨⟨parent, hsub_b parent List.mem_cons_self⟩,
              mem_selectedVerts.mpr List.mem_cons_self⟩
          else
            have hp := hsub_cl z.1.1 (mem_selectedVerts.mp z.2) hz
            ⟨⟨bfsParent tbl z.1.1, hsub_b _ hp⟩, mem_selectedVerts.mpr hp⟩
        have hle_sub :
            SimpleGraph.parentGraph parSub ≤ edgeListGraph D sub (inducedEdges sub E) := by
          intro a b hab
          rw [SimpleGraph.parentGraph_adj] at hab
          rw [edgeListGraph_adj]
          refine ⟨hab.1, ?_⟩
          have hdir : ∀ x y : selectedVerts D sub, x ≠ y → parSub x = y →
              (x.1.1, y.1.1) ∈ inducedEdges sub E ∨ (y.1.1, x.1.1) ∈ inducedEdges sub E := by
            intro x y hxy hp
            have hxne : x.1.1 ≠ parent := fun h => hxy (by
              have : parSub x = ⟨⟨parent, hsub_b parent List.mem_cons_self⟩,
                mem_selectedVerts.mpr List.mem_cons_self⟩ := by simp only [parSub, h, ↓reduceDIte]
              rw [← hp, this]; exact Subtype.ext (Fin.ext h))
            have hxr : x.1.1 ≠ r := fun h => by
              have huc' : x.1.1 ∈ bfsSubtree tbl V child :=
                (List.mem_cons.mp (mem_selectedVerts.mp x.2)).resolve_left hxne
              have hle := bfsSubtree_depth_le htbl (fun _ h => h) huc'
              rw [h, htbl.depth_root] at hle; omega
            have hy_eq : y.1.1 = bfsParent tbl x.1.1 := by
              have hv := congrArg (fun z : selectedVerts D sub => z.1.1) hp.symm
              simpa only [parSub, hxne, ↓reduceDIte] using hv
            have hxV := ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp
              (hsub_in_par x.1.1 (mem_selectedVerts.mp x.2))).1
            rcases hVedge x.1.1 hxV hxr with h | h
            · left; rw [hy_eq]
              exact List.mem_filter.mpr
                ⟨h, by simp [mem_selectedVerts.mp x.2, hy_eq ▸ mem_selectedVerts.mp y.2]⟩
            · right; rw [hy_eq]
              exact List.mem_filter.mpr
                ⟨h, by simp [mem_selectedVerts.mp x.2, hy_eq ▸ mem_selectedVerts.mp y.2]⟩
          rcases hab.2 with h1 | h2
          · exact hdir a b hab.1 h1
          · exact (hdir b a hab.1.symm h2).symm
        have hT_ps : (SimpleGraph.parentGraph parSub).IsTree :=
          isTree_parentGraph_of_rank_lt ⟨⟨parent, hsub_b parent List.mem_cons_self⟩,
            mem_selectedVerts.mpr List.mem_cons_self⟩ parSub (fun z => bfsDepth tbl z.1.1)
            (by simp [parSub]) (fun z hz => by
              have hzne : z.1.1 ≠ parent := fun h => hz (Subtype.ext (Fin.ext h))
              have hzr : z.1.1 ≠ r := fun h => by
                have huc' : z.1.1 ∈ bfsSubtree tbl V child :=
                  (List.mem_cons.mp (mem_selectedVerts.mp z.2)).resolve_left hzne
                have hle := bfsSubtree_depth_le htbl (fun _ h => h) huc'
                rw [h, htbl.depth_root] at hle; omega
              have hzV := ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp
                (hsub_in_par z.1.1 (mem_selectedVerts.mp z.2))).1
              have hst := htbl.step z.1.1 hzV hzr
              simp only [parSub, hzne, ↓reduceDIte]; omega)
        have heq_sub :
            SimpleGraph.parentGraph parSub = edgeListGraph D sub (inducedEdges sub E) := by
          classical
          ext a b; refine ⟨fun h => hle_sub h, fun hab => ?_⟩
          by_contra hnot
          obtain ⟨w⟩ := hT_ps.1 a b
          let p := w.toPath
          let pG : (edgeListGraph D sub (inducedEdges sub E)).Walk a b :=
            p.1.map (SimpleGraph.Hom.ofLE hle_sub)
          have hpG_path : pG.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
            exact p.2.support_nodup.map (fun _ _ h => h)
          have hnot_mem : s(b, a) ∉ pG.edges := by
            intro hm; rw [SimpleGraph.Walk.edges_map, List.mem_map] at hm
            obtain ⟨e, he, heq⟩ := hm
            have heH := p.1.edges_subset_edgeSet he
            have heq' : e = s(b, a) := by simpa using heq
            rw [heq', SimpleGraph.mem_edgeSet] at heH; exact hnot heH.symm
          have hcyc : (SimpleGraph.Walk.cons hab.symm pG).IsCycle :=
            ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_mem, hpG_path.isTrail.edges_nodup⟩⟩, by simp⟩, by
              simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using
                hpG_path.support_nodup⟩
          exact hTsub.2 _ hcyc
        intro x y hxy
        rw [← heq_sub, SimpleGraph.parentGraph_adj] at hxy
        rcases hxy.2 with h1 | h2
        · have hxne : x.1.1 ≠ parent := fun h => hxy.1 (Subtype.ext (Fin.ext (by
            have hv := congrArg (fun z : selectedVerts D sub => z.1.1) h1
            simp only [parSub, h, ↓reduceDIte] at hv; exact h.trans hv)))
          have hy_eq := congrArg (fun z : selectedVerts D sub => z.1.1) h1
          simp only [parSub, hxne, ↓reduceDIte] at hy_eq
          exact Or.inl ⟨hxne, hy_eq⟩
        · have hyne : y.1.1 ≠ parent := fun h => hxy.1 (Subtype.ext (Fin.ext (by
            have hv := congrArg (fun z : selectedVerts D sub => z.1.1) h2
            simp only [parSub, h, ↓reduceDIte] at hv; exact hv.symm.trans h.symm)))
          have hx_eq := congrArg (fun z : selectedVerts D sub => z.1.1) h2
          simp only [parSub, hyne, ↓reduceDIte] at hx_eq
          exact Or.inr ⟨hyne, hx_eq⟩
      rcases hT_sub_par _ _ hadj with ⟨_, hpu⟩ | ⟨hpar_ne, _⟩
      · have hur : u ≠ r := fun h => by
          have hle := bfsSubtree_depth_le htbl (fun _ h => h) huc
          rw [h, htbl.depth_root] at hle; omega
        have huV := ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp huc).1
        dsimp only at hpu
        have hst := (htbl.step u huV hur).2; rw [hpu] at hst
        obtain ⟨_, m, hm⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp huc
        have hdm := iter_bfsParent_depth htbl huV m; rw [hm] at hdm
        have hm0 : m = 0 := by omega
        subst hm0; exact hm
      · exact absurd rfl hpar_ne
    · intro hEq; rw [hEq]
      refine ⟨hch_ne_par, ?_⟩
      have hpar_sub : parent ∈ sub := List.mem_cons_self
      rcases hVedge child hchV hchr with h | h
      · rw [hchp] at h; exact Or.inl (List.mem_filter.mpr ⟨h, by simp [hch_sub, hpar_sub]⟩)
      · rw [hchp] at h; exact Or.inr (List.mem_filter.mpr ⟨h, by simp [hch_sub, hpar_sub]⟩)
  have hsub_len : sub.length = (bfsSubtree tbl V child).length + 1 := by simp [sub]
  have hres := pbstTwoSplit_spec hK hsub_nd hsub_b hTsub List.mem_cons_self hch_sub hch_ne_par hleaf
    (fun e he => hW e (hEsub e he).2.2) ha1 (by omega)
  dsimp only [pbstThreeSplitChild]
  refine ⟨hres.1, hres.2.1, hres.2.2.1, by rw [hres.2.2.2.1, hsub_len],
    hres.2.2.2.2.1, fun v hv => ?_, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hv_sub := hres.2.2.2.2.2.1 v hv
  exact (List.mem_cons.mp hv_sub).resolve_left fun h =>
    hres.2.2.2.2.2.2.2.1 v ⟨h ▸ hres.2.2.2.2.2.2.2.2.1, hv⟩

end Papers.arxiv_2111_05780

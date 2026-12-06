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

public import Papers.arxiv_2111_05780.PolyTimeMST

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Rooted Tree Operations (`bfsAncList`, `bfsSubtree`, `findTreeLeaf`)

This module provides shared uniform polynomial-time (`ComputableInPolyTime`) rooted-tree
primitives built on `PolyTimeBFS` and `PolyTimeMST` for the polynomial-time approximation
algorithms for $k$-DBST (**Theorem 3**) and $k$-PBST (**Theorem 8**):

* `IsValidBfsTable`: clean invariant satisfied by `bfsTable S edges root` on any tree.
* `bfsAncList`, `bfsSubtree`, `bfsChildren`, `bfsPickMinHeavy`: ancestor chains, rooted subtrees,
  children lists, and minimum heavy-subtree vertex selection.
* `findTreeLeaf`: locates a degree-`1` leaf vertex of any tree on `≥ 2` vertices.
* `pathTreeEdges`: builds a path spanning tree on an ordered vertex list.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Definitions -/

/-- One upward parent step on an ancestor chain, guarded by membership in `bfsVerts tbl`. -/
@[expose] def ancStep (tbl : List ((ℕ × ℕ) × ℕ)) (acc : List ℕ) : List ℕ :=
  let u := acc.headD 0
  if decide (u ∈ bfsVerts tbl) then bfsParent tbl u :: acc else acc

theorem ancStep_of_mem {tbl : List ((ℕ × ℕ) × ℕ)} {acc : List ℕ}
    (h : acc.headD 0 ∈ bfsVerts tbl) :
    ancStep tbl acc = bfsParent tbl (acc.headD 0) :: acc := by
  simp only [ancStep, h, decide_true, ↓reduceIte]

/-- All ancestors of `v` in `tbl` (computed by `tbl.length` upward parent steps). -/
@[expose] def bfsAncList (tbl : List ((ℕ × ℕ) × ℕ)) (v : ℕ) : List ℕ :=
  (ancStep tbl)^[tbl.length] [v]

/-- Vertices of `rem` lying in the rooted subtree of `v` under `tbl`. -/
@[expose] def bfsSubtree (tbl : List ((ℕ × ℕ) × ℕ)) (rem : List ℕ) (v : ℕ) : List ℕ :=
  rem.filter fun u => decide (v ∈ bfsAncList tbl u)

/-- Children of `v` in `rem` under `tbl` rooted at `root`. -/
@[expose] def bfsChildren (tbl : List ((ℕ × ℕ) × ℕ)) (rem : List ℕ) (root v : ℕ) : List ℕ :=
  rem.filter fun u => !decide (u = root) && decide (bfsParent tbl u = v)

theorem mem_bfsChildren {tbl : List ((ℕ × ℕ) × ℕ)} {rem : List ℕ} {root v u : ℕ} :
    u ∈ bfsChildren tbl rem root v ↔ u ∈ rem ∧ u ≠ root ∧ bfsParent tbl u = v := by
  simp only [bfsChildren, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]

/-- Pick a vertex `v ∈ rem` with `(bfsSubtree tbl rem v).length ≥ k` minimizing subtree size. -/
@[expose] def bfsPickMinHeavy (tbl : List ((ℕ × ℕ) × ℕ)) (rem : List ℕ) (k : ℕ) : ℕ :=
  let heavy := rem.filter fun v => decide (k ≤ (bfsSubtree tbl rem v).length)
  heavy.foldl
    (fun best v =>
      if (bfsSubtree tbl rem v).length < (bfsSubtree tbl rem best).length then v else best)
    (heavy.headD (rem.headD 0))

/-- Incident degree of `v` in undirected edge list `edges`. -/
@[expose] def edgeListDeg (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.filter fun e => decide (e.1 = v) || decide (e.2 = v)).length

/-- Locate a degree-`1` leaf vertex of `(S, edges)` (defaulting to `S.headD 0`). -/
@[expose] def findTreeLeaf (S : List ℕ) (edges : List (ℕ × ℕ)) : ℕ :=
  (S.filter fun v => decide (edgeListDeg edges v = 1)).headD (S.headD 0)

/-- Path edges connecting consecutive vertices of `vs`. -/
@[expose] def pathTreeEdges (vs : List ℕ) : List (ℕ × ℕ) :=
  vs.zip vs.tail

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

private theorem computableInPolyTime_ancStep :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => ancStep p.1 p.2)
      (encPair (encList encBfsEntry) (encList encNat)) (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encP := encPair encT encL
  have hT : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => p.1) encP encT :=
    fst encT encL
  have hA : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => p.2) encP encL :=
    snd encT encL
  have hu : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => p.2.headD 0) encP encNat :=
    (headD 0).comp hA
  have hV : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => bfsVerts p.1)
      encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsVerts.comp hT
  have hp : ComputableInPolyTime
      (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => bfsParent p.1 (p.2.headD 0)) encP encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsParent.comp (hT.prod hu)
  exact ite' (decide_mem hV hu) (cons' hp hA) hA

/-- `bfsAncList` is computable in polynomial time. -/
theorem computableInPolyTime_bfsAncList :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => bfsAncList p.1 p.2)
      (encPair (encList encBfsEntry) encNat) (encList encNat) := by
  let encT := encList encBfsEntry
  let encP := encPair encT encNat
  have hT : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => p.1) encP encT :=
    fst encT encNat
  have hcnt : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => p.1.length) encP encUnary :=
    (length encBfsEntry).comp hT
  have hinit :
      ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => [p.2]) encP (encList encNat) :=
    cons' (snd encT encNat) (const [])
  let growth : List ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun p => 2 * (encP p).length + 1
  have hpoly : PolyBounded (fun p => (encP p).length) growth :=
    PolyBounded.of_forall_le 2 1 (fun p => by dsimp only [growth]; simp only [pow_one]; omega)
  refine iterateWith_of_bounded_growth
    (par := fun p => p.1) (count := fun p => p.1.length) (init := fun p => [p.2])
    (step := fun tbl acc => ancStep tbl acc)
    hT hcnt hinit computableInPolyTime_ancStep hpoly (fun p acc => ?_)
  dsimp only [ancStep, growth]
  split_ifs with hmem
  · have huV : acc.headD 0 ∈ bfsVerts p.1 := of_decide_eq_true hmem
    have hp_le :
        (encNat (bfsParent p.1 (acc.headD 0))).length ≤ (encList encBfsEntry p.1).length :=
      length_encNat_bfsParent_le_of_mem huV
    have hT_le : (encList encBfsEntry p.1).length ≤ (encP p).length := by
      simp only [encP, encT, length_encPair]; omega
    simp only [encList_cons, List.length_append, length_frame]
    omega
  · omega

/-- `bfsSubtree` is computable in polynomial time. -/
theorem computableInPolyTime_bfsSubtree :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => bfsSubtree p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encNat) (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encP := encPair encTL encNat
  let encQ := encPair encP encNat
  have hrem : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => p.1.2) encP encL :=
    (snd encT encL).comp (fst encTL encNat)
  have qT : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQ encT := (fst encT encL).comp ((fst encTL encNat).comp (fst encP encNat))
  have qv : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
      encQ encNat := (snd encTL encNat).comp (fst encP encNat)
  have hanc : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => bfsAncList q.1.1.1 q.2) encQ encL := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsAncList.comp (qT.prod (snd encP encNat))
  exact filterWithInput (test := fun p u => decide (p.2 ∈ bfsAncList p.1.1 u))
    hrem (decide_mem hanc qv)

/-- `bfsChildren` is computable in polynomial time. -/
theorem computableInPolyTime_bfsChildren :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ) => bfsChildren p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) (encPair encNat encNat))
      (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encNN := encPair encNat encNat
  let encP := encPair encTL encNN
  let encQ := encPair encP encNat
  have hrem : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ) => p.1.2)
      encP encL := (snd encT encL).comp (fst encTL encNN)
  have qT : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1) encQ encT :=
    (fst encT encL).comp ((fst encTL encNN).comp (fst encP encNat))
  have qroot : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1) encQ encNat :=
    (fst encNat encNat).comp ((snd encTL encNN).comp (fst encP encNat))
  have qv : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2) encQ encNat :=
    (snd encNat encNat).comp ((snd encTL encNN).comp (fst encP encNat))
  have hpar : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => bfsParent q.1.1.1 q.2)
      encQ encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsParent.comp (qT.prod (snd encP encNat))
  exact filterWithInput
    (test := fun p u => !decide (u = p.2.1) && decide (bfsParent p.1.1 u = p.2.2))
    hrem (bool_and' (bool_not.comp (decide_eq' (snd encP encNat) qroot)) (decide_eq' hpar qv))

private theorem computableInPolyTime_bfsSubtreeSize :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => (bfsSubtree p.1.1 p.1.2 p.2).length)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encNat) encNat := by
  simpa only [Function.comp_def] using
    unary_to_binary.comp ((length encNat).comp computableInPolyTime_bfsSubtree)

/-- `bfsPickMinHeavy` is computable in polynomial time. -/
theorem computableInPolyTime_bfsPickMinHeavy :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => bfsPickMinHeavy p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encNat) encNat := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encP := encPair encTL encNat
  let encQ := encPair encP encNat
  have hTL : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => p.1) encP encTL :=
    fst encTL encNat
  have hrem : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => p.1.2) encP encL :=
    (snd encT encL).comp hTL
  have hheavy_test : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
        decide (q.1.2 ≤ (bfsSubtree q.1.1.1 q.1.1.2 q.2).length)) encQ encBool := by
    have qk : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
        encQ encNat := (snd encTL encNat).comp (fst encP encNat)
    have qsz : ComputableInPolyTime
        (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
          (bfsSubtree q.1.1.1 q.1.1.2 q.2).length) encQ encNat := by
      simpa only [Function.comp_def] using
        computableInPolyTime_bfsSubtreeSize.comp
          ((hTL.comp (fst encP encNat)).prod (snd encP encNat))
    exact computableInPolyTime_binary_le' qk qsz
  have hheavy : ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
        p.1.2.filter fun v => decide (p.2 ≤ (bfsSubtree p.1.1 p.1.2 v).length)) encP encL :=
    filterWithInput (test := fun p v => decide (p.2 ≤ (bfsSubtree p.1.1 p.1.2 v).length))
      hrem hheavy_test
  have hinit : ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
        (p.1.2.filter fun v => decide (p.2 ≤ (bfsSubtree p.1.1 p.1.2 v).length)).headD
          (p.1.2.headD 0)) encP encNat :=
    listHeadDWithInput hheavy ((headD 0).comp hrem)
  have hstep : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
        if (bfsSubtree q.1.1.1 q.1.1.2 q.2).length < (bfsSubtree q.1.1.1 q.1.1.2 q.1.2).length
        then q.2 else q.1.2)
      (encPair (encPair encTL encNat) encNat) encNat := by
    have qTL : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1)
        encQ encTL := (fst encTL encNat).comp (fst encP encNat)
    have qbest : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
        encQ encNat := (snd encTL encNat).comp (fst encP encNat)
    have qv : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.2)
        encQ encNat := snd encP encNat
    have hsv : ComputableInPolyTime
        (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
          (bfsSubtree q.1.1.1 q.1.1.2 q.2).length) encQ encNat := by
      simpa only [Function.comp_def] using
        computableInPolyTime_bfsSubtreeSize.comp (qTL.prod qv)
    have hsb : ComputableInPolyTime
        (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
          (bfsSubtree q.1.1.1 q.1.1.2 q.1.2).length) encQ encNat := by
      simpa only [Function.comp_def] using
        computableInPolyTime_bfsSubtreeSize.comp (qTL.prod qbest)
    exact ite_decide (binary_lt' hsv hsb) qv qbest
  refine foldlWith_of_bounded_growth
    (step := fun (tl : List ((ℕ × ℕ) × ℕ) × List ℕ) (best v : ℕ) =>
      if (bfsSubtree tl.1 tl.2 v).length < (bfsSubtree tl.1 tl.2 best).length then v else best)
    hTL hheavy hinit hstep
    (growth := fun p => (encP p).length)
    (PolyBounded.of_forall_le 1 1 (fun p => by
      change (encP p).length ≤ 1 * (encP p).length ^ 1 + 1; simp only [pow_one, one_mul]; omega))
    (fun p best v hv => ?_)
  split_ifs
  · have hv_rem : v ∈ p.1.2 := (List.mem_filter.mp hv).1
    have h1 := length_encNat_le_of_mem_encList p.1.2 hv_rem
    have h2 : (encList encNat p.1.2).length ≤ (encP p).length := by
      simp only [encP, encTL, encL, length_encPair]; omega
    omega
  · omega

private theorem computableInPolyTime_edgeListDeg :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => edgeListDeg p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encUnary := by
  let encEdge := encPair encNat encNat
  let encP := encPair (encList encEdge) encNat
  let encQ := encPair encP encEdge
  have qv : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2) encQ encNat :=
    (snd (encList encEdge) encNat).comp (fst encP encEdge)
  have qe1 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (fst encNat encNat).comp (snd encP encEdge)
  have qe2 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (snd encNat encNat).comp (snd encP encEdge)
  have hfilt := filterWithInput
    (test := fun p e => decide (e.1 = p.2) || decide (e.2 = p.2))
    (fst (encList encEdge) encNat) (bool_or' (decide_eq' qe1 qv) (decide_eq' qe2 qv))
  exact (length encEdge).comp hfilt

/-- `findTreeLeaf` is computable in polynomial time. -/
theorem computableInPolyTime_findTreeLeaf :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => findTreeLeaf p.1 p.2)
      encVertsEdges encNat := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encQ := encPair encVertsEdges encNat
  have hS : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => p.1) encVertsEdges encL :=
    fst encL (encList encEdge)
  have qE : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ => q.1.2)
      encQ (encList encEdge) := (snd encL (encList encEdge)).comp (fst encVertsEdges encNat)
  have hdeg : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ => edgeListDeg q.1.2 q.2)
      encQ encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_edgeListDeg.comp (qE.prod (snd encVertsEdges encNat))
  have htest : ComputableInPolyTime
      (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ => decide (edgeListDeg q.1.2 q.2 = 1)) encQ encBool :=
    decide_eq' (unary_to_binary.comp hdeg) (const 1)
  have hfilt := filterWithInput (test := fun p v => decide (edgeListDeg p.2 v = 1)) hS htest
  exact listHeadDWithInput hfilt ((headD 0).comp hS)

/-- `pathTreeEdges` is computable in polynomial time. -/
theorem computableInPolyTime_pathTreeEdges :
    ComputableInPolyTime pathTreeEdges (encList encNat) (encList (encPair encNat encNat)) := by
  change ComputableInPolyTime (fun vs : List ℕ => vs.zip vs.tail)
    (encList encNat) (encList (encPair encNat encNat))
  simpa only [Function.comp_def] using
    (ComputableInPolyTime.zip encNat encNat).comp (id'.prod (listTail encNat))

/-! ### Abstract BFS tree specification (`IsValidBfsTable`) and subtree/ancestor theorems -/

/-- Specification of a valid BFS rooted spanning-tree table `tbl` on vertex list `S` rooted at
`root`. -/
structure IsValidBfsTable (S : List ℕ) (root : ℕ) (tbl : List ((ℕ × ℕ) × ℕ)) : Prop where
  /-- `S` has no duplicates. -/
  nodup : S.Nodup
  /-- The table records every vertex of `S` (and no others). -/
  verts_eq : bfsVerts tbl = S
  /-- `root` belongs to `S`. -/
  root_mem : root ∈ S
  /-- `root` has depth `0`. -/
  depth_root : bfsDepth tbl root = 0
  /-- `root` is its own parent. -/
  parent_root : bfsParent tbl root = root
  /-- Every non-root vertex in `S` has parent in `S` at depth one smaller. -/
  step : ∀ v ∈ S, v ≠ root →
    bfsParent tbl v ∈ S ∧ bfsDepth tbl (bfsParent tbl v) + 1 = bfsDepth tbl v

/-- `bfsTable S edges root` yields a valid BFS table on any tree `(S, edges)` with `root ∈ S`. -/
theorem isValidBfsTable_of_isTree {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)}
    {root : ℕ} (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hT : (edgeListGraph D S edges).IsTree) (hroot : root ∈ S) :
    let tbl := bfsTable S edges root
    IsValidBfsTable (bfsVerts tbl) root tbl ∧
    (∀ v, v ∈ bfsVerts tbl ↔ v ∈ S) ∧
    (bfsVerts tbl).length = S.length ∧
    ∀ v ∈ bfsVerts tbl, v ≠ root →
      (v, bfsParent tbl v) ∈ edges ∨ (bfsParent tbl v, v) ∈ edges := by
  intro tbl
  let r0 : selectedVerts D S := ⟨⟨root, hSb root hroot⟩, mem_selectedVerts.mpr hroot⟩
  obtain ⟨hVnd, hVsub, hVreach, hd0, hp0, hVstep⟩ := bfsTable_spec hSnd hSb r0
  change (bfsVerts tbl).Nodup at hVnd
  have hmem_iff : ∀ v, v ∈ bfsVerts tbl ↔ v ∈ S := by
    intro v
    constructor
    · exact hVsub v
    · intro hv
      have hv_sel : (⟨v, hSb v hv⟩ : Fin D.length) ∈ selectedVerts D S := mem_selectedVerts.mpr hv
      exact (hVreach ⟨⟨v, hSb v hv⟩, hv_sel⟩).mpr (hT.1 r0 ⟨⟨v, hSb v hv⟩, hv_sel⟩)
  have hlen : (bfsVerts tbl).length = S.length := by
    rw [← List.toFinset_card_of_nodup hVnd, ← List.toFinset_card_of_nodup hSnd]
    congr 1; ext v; simp only [List.mem_toFinset, hmem_iff]
  exact ⟨⟨hVnd, rfl, (hmem_iff root).mpr hroot, hd0, hp0,
    fun v hv hne => ⟨(hVstep v hv hne).1, (hVstep v hv hne).2.1⟩⟩,
    hmem_iff, hlen, fun v hv hne => (hVstep v hv hne).2.2⟩

/-- Iterating `bfsParent tbl` preserves membership in `S`. -/
theorem iter_bfsParent_mem {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {v : ℕ} (hv : v ∈ S) :
    ∀ m, (bfsParent tbl)^[m] v ∈ S := by
  intro m
  induction m with
  | zero => exact hv
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases hr : (bfsParent tbl)^[m] v = root
    · rw [hr, htbl.parent_root]; exact htbl.root_mem
    · exact (htbl.step _ ih hr).1

/-- Iterating `bfsParent tbl` decreases depth by `1` at each step until reaching `0` at `root`. -/
theorem iter_bfsParent_depth {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {v : ℕ} (hv : v ∈ S) :
    ∀ m, bfsDepth tbl ((bfsParent tbl)^[m] v) = bfsDepth tbl v - m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases hr : (bfsParent tbl)^[m] v = root
    · rw [hr, htbl.parent_root, htbl.depth_root]
      rw [hr, htbl.depth_root] at ih
      omega
    · have hst := (htbl.step _ (iter_bfsParent_mem htbl hv m) hr).2
      omega

/-- A vertex in `S` has depth `0` iff it equals `root`. -/
theorem bfsDepth_eq_zero_iff {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {v : ℕ} (hv : v ∈ S) :
    bfsDepth tbl v = 0 ↔ v = root := by
  constructor
  · intro hd
    by_contra hne
    have := (htbl.step v hv hne).2
    omega
  · rintro rfl; exact htbl.depth_root

/-- Every vertex `v ∈ S` reaches `root` in `bfsDepth tbl v` parent steps. -/
theorem iter_bfsParent_depth_eq_root {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {v : ℕ} (hv : v ∈ S) :
    (bfsParent tbl)^[bfsDepth tbl v] v = root := by
  apply (bfsDepth_eq_zero_iff htbl (iter_bfsParent_mem htbl hv _)).mp
  rw [iter_bfsParent_depth htbl hv]
  omega

/-- Every vertex in `S` has depth strictly less than `S.length`. -/
theorem bfsDepth_lt_length {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {v : ℕ} (hv : v ∈ S) :
    bfsDepth tbl v < S.length := by
  let d := bfsDepth tbl v
  let f : Fin (d + 1) → ℕ := fun i => (bfsParent tbl)^[i.1] v
  have hinj : Function.Injective f := by
    intro i j hEq
    have hdi := iter_bfsParent_depth htbl hv i.1
    have hdj := iter_bfsParent_depth htbl hv j.1
    rw [show (bfsParent tbl)^[i.1] v = (bfsParent tbl)^[j.1] v from hEq] at hdi
    have hi := i.2; have hj := j.2
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image f ⊆ S.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (iter_bfsParent_mem htbl hv i.1)
  have hcard : d + 1 ≤ S.length := by
    calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.toFinset.card := Finset.card_le_card hsub
      _ = S.length := List.toFinset_card_of_nodup htbl.nodup
  omega

/-- Exact ancestor characterization of `bfsAncList tbl v` for `v ∈ S`. -/
theorem mem_bfsAncList_iff {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {v : ℕ} (hv : v ∈ S) (u : ℕ) :
    u ∈ bfsAncList tbl v ↔ ∃ m, (bfsParent tbl)^[m] v = u := by
  have hstep_inv : ∀ m,
      ((ancStep tbl)^[m] [v]).headD 0 = (bfsParent tbl)^[m] v ∧
      ∀ x, x ∈ (ancStep tbl)^[m] [v] ↔ ∃ j ≤ m, (bfsParent tbl)^[j] v = x := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, fun x => ?_⟩
      simp only [Function.iterate_zero, id_eq, List.mem_singleton, Nat.le_zero, exists_eq_left]
      exact eq_comm
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hhd, hmem⟩ := ih
      dsimp only [ancStep]
      have hcur : (bfsParent tbl)^[m] v ∈ bfsVerts tbl := by
        rw [htbl.verts_eq]; exact iter_bfsParent_mem htbl hv m
      rw [hhd]
      simp only [hcur, decide_true, ↓reduceIte, List.headD_cons]
      refine ⟨(Function.iterate_succ_apply' _ m v).symm, fun x => ?_⟩
      rw [List.mem_cons, hmem]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨m + 1, le_rfl, Function.iterate_succ_apply' _ m v⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hjm : j = m + 1
        · subst hjm; exact Or.inl (Function.iterate_succ_apply' _ m v)
        · exact Or.inr ⟨j, by omega, rfl⟩
  have hlen_tbl : tbl.length = S.length := by
    have := congrArg List.length htbl.verts_eq
    rwa [bfsVerts_length] at this
  have hlt : bfsDepth tbl v < tbl.length := hlen_tbl ▸ bfsDepth_lt_length htbl hv
  rw [bfsAncList, (hstep_inv tbl.length).2]
  constructor
  · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨m, rfl⟩
    by_cases hle : m ≤ tbl.length
    · exact ⟨m, hle, rfl⟩
    · refine ⟨bfsDepth tbl v, by omega, ?_⟩
      have h1 := iter_bfsParent_depth_eq_root htbl hv
      have h2 : (bfsParent tbl)^[m] v = root := by
        apply (bfsDepth_eq_zero_iff htbl (iter_bfsParent_mem htbl hv m)).mp
        rw [iter_bfsParent_depth htbl hv]; omega
      exact h1.trans h2.symm

/-- Membership characterization for `bfsSubtree`. -/
theorem mem_bfsSubtree_iff {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {rem : List ℕ} (hrem : ∀ x ∈ rem, x ∈ S) {v u : ℕ} :
    u ∈ bfsSubtree tbl rem v ↔ u ∈ rem ∧ ∃ m, (bfsParent tbl)^[m] u = v := by
  simp only [bfsSubtree, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hanc⟩; exact ⟨hu, (mem_bfsAncList_iff htbl (hrem u hu) v).mp hanc⟩
  · rintro ⟨hu, hanc⟩; exact ⟨hu, (mem_bfsAncList_iff htbl (hrem u hu) v).mpr hanc⟩

/-- Depth monotonicity inside `bfsSubtree`, and strict decrease along parents. -/
theorem bfsSubtree_depth_le {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {rem : List ℕ} (hrem : ∀ x ∈ rem, x ∈ S)
    {v u : ℕ} (hu : u ∈ bfsSubtree tbl rem v) :
    bfsDepth tbl v ≤ bfsDepth tbl u := by
  obtain ⟨hu_rem, m, rfl⟩ := (mem_bfsSubtree_iff htbl hrem).mp hu
  rw [iter_bfsParent_depth htbl (hrem u hu_rem)]
  omega

/-- Every element of `rem` lies in `bfsSubtree tbl rem root`. -/
theorem bfsSubtree_root_eq {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {rem : List ℕ} (hrem : ∀ x ∈ rem, x ∈ S) :
    bfsSubtree tbl rem root = rem := by
  refine List.filter_eq_self.mpr fun u hu => decide_eq_true ?_
  exact (mem_bfsAncList_iff htbl (hrem u hu) root).mpr
    ⟨bfsDepth tbl u, iter_bfsParent_depth_eq_root htbl (hrem u hu)⟩

/-- Metric distance along `m` parent steps is bounded by `m * W`. -/
theorem dist_iter_bfsParent_le {D : List (List ℕ)} {S : List ℕ} {root : ℕ}
    {tbl : List ((ℕ × ℕ) × ℕ)} (hK : KCenter.IsInstance D) (htbl : IsValidBfsTable S root tbl)
    (hSb : ∀ x ∈ S, x < D.length) {W : ℕ}
    (hW : ∀ x ∈ S, x ≠ root → matGet D x (bfsParent tbl x) ≤ W)
    {u : ℕ} (hu : u ∈ S) :
    ∀ m, matGet D u ((bfsParent tbl)^[m] u) ≤ m * W := by
  intro m
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mul]
    have h0 : matGet D u u = 0 := hK.dist_self u (hSb u hu)
    omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set a := (bfsParent tbl)^[m] u
    have ha : a ∈ S := iter_bfsParent_mem htbl hu m
    have hstep_w : matGet D a (bfsParent tbl a) ≤ W := by
      by_cases har : a = root
      · rw [har, htbl.parent_root]
        have h0 : matGet D root root = 0 := hK.dist_self root (hSb root htbl.root_mem)
        omega
      · exact hW a ha har
    have htri : matGet D u (bfsParent tbl a) ≤ matGet D u a + matGet D a (bfsParent tbl a) :=
      hK.isMetric.triangle u (hSb u hu) a (hSb a ha) (bfsParent tbl a)
        (hSb _ (iter_bfsParent_mem htbl ha 1))
    rw [Nat.succ_mul]
    omega

/-- Metric distance from any node `u` in `bfsSubtree tbl rem v` to `v` is at most
`(bfsDepth tbl u - bfsDepth tbl v) * W`. -/
theorem dist_to_subtree_root_le {D : List (List ℕ)} {S : List ℕ} {root : ℕ}
    {tbl : List ((ℕ × ℕ) × ℕ)} (hK : KCenter.IsInstance D) (htbl : IsValidBfsTable S root tbl)
    (hSb : ∀ x ∈ S, x < D.length) {W : ℕ}
    (hW : ∀ x ∈ S, x ≠ root → matGet D x (bfsParent tbl x) ≤ W)
    {rem : List ℕ} (hrem : ∀ x ∈ rem, x ∈ S) {v u : ℕ} (hu : u ∈ bfsSubtree tbl rem v) :
    matGet D u v ≤ (bfsDepth tbl u - bfsDepth tbl v) * W := by
  obtain ⟨hu_rem, m, hm⟩ := (mem_bfsSubtree_iff htbl hrem).mp hu
  have huS : u ∈ S := hrem u hu_rem
  have hd_le : bfsDepth tbl v ≤ bfsDepth tbl u := bfsSubtree_depth_le htbl hrem hu
  let k := bfsDepth tbl u - bfsDepth tbl v
  have hk_eq : (bfsParent tbl)^[k] u = v := by
    have hdm := iter_bfsParent_depth htbl huS m
    rw [hm] at hdm
    by_cases hvr : v = root
    · subst hvr
      dsimp only [k]
      rw [htbl.depth_root, Nat.sub_zero]
      exact iter_bfsParent_depth_eq_root htbl huS
    · have hv_pos : 0 < bfsDepth tbl v := by
        have hne0 : bfsDepth tbl v ≠ 0 := fun h => hvr ((bfsDepth_eq_zero_iff htbl
          (hm ▸ iter_bfsParent_mem htbl huS m)).mp h)
        omega
      have hmk : k = m := by omega
      rw [hmk]; exact hm
  have hdist := dist_iter_bfsParent_le hK htbl hSb hW huS k
  rw [hk_eq] at hdist
  exact hdist

/-- In an upward-closed remaining set `rem`, any node `u ∈ bfsSubtree tbl rem v` satisfies
`bfsDepth tbl u - bfsDepth tbl v < (bfsSubtree tbl rem v).length`. -/
theorem bfsSubtree_depth_diff_lt_length {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {rem : List ℕ} (hrem_nd : rem.Nodup)
    (hrem : ∀ x ∈ rem, x ∈ S) (hup : ∀ x ∈ rem, x ≠ root → bfsParent tbl x ∈ rem)
    {v u : ℕ} (hu : u ∈ bfsSubtree tbl rem v) :
    bfsDepth tbl u - bfsDepth tbl v < (bfsSubtree tbl rem v).length := by
  obtain ⟨hu_rem, m, hm⟩ := (mem_bfsSubtree_iff htbl hrem).mp hu
  have huS : u ∈ S := hrem u hu_rem
  have hvS : v ∈ S := hm ▸ iter_bfsParent_mem htbl huS m
  have hd_le : bfsDepth tbl v ≤ bfsDepth tbl u := bfsSubtree_depth_le htbl hrem hu
  let k := bfsDepth tbl u - bfsDepth tbl v
  have hiter_rem : ∀ j, (bfsParent tbl)^[j] u ∈ rem := by
    intro j; induction j with
    | zero => exact hu_rem
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      by_cases hr : (bfsParent tbl)^[j] u = root
      · rw [hr, htbl.parent_root]; exact hr ▸ ih
      · exact hup _ ih hr
  have hk_eq : (bfsParent tbl)^[k] u = v := by
    have hdm := iter_bfsParent_depth htbl huS m; rw [hm] at hdm
    by_cases hvr : v = root
    · subst hvr; dsimp only [k]; rw [htbl.depth_root, Nat.sub_zero]
      exact iter_bfsParent_depth_eq_root htbl huS
    · have hv_pos : 0 < bfsDepth tbl v := by
        have := (bfsDepth_eq_zero_iff htbl hvS).not.mpr hvr; omega
      have hmk : k = m := by omega
      rw [hmk]; exact hm
  let f : Fin (k + 1) → ℕ := fun i => (bfsParent tbl)^[i.1] u
  have hinj : Function.Injective f := by
    intro i j hEq
    have hdi := iter_bfsParent_depth htbl huS i.1
    have hdj := iter_bfsParent_depth htbl huS j.1
    rw [show (bfsParent tbl)^[i.1] u = (bfsParent tbl)^[j.1] u from hEq] at hdi
    have hi := i.2; have hj := j.2
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image f ⊆ (bfsSubtree tbl rem v).toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [List.mem_toFinset, mem_bfsSubtree_iff htbl hrem]
    refine ⟨hiter_rem i.1, k - i.1, ?_⟩
    rw [← Function.iterate_add_apply, show k - i.1 + i.1 = k by have := i.2; omega, hk_eq]
  have hnd_sub : (bfsSubtree tbl rem v).Nodup := hrem_nd.filter _
  have hcard : k + 1 ≤ (bfsSubtree tbl rem v).length := by
    calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (bfsSubtree tbl rem v).toFinset.card := Finset.card_le_card hsub
      _ = (bfsSubtree tbl rem v).length := List.toFinset_card_of_nodup hnd_sub
  omega

/-- Specification of `bfsPickMinHeavy`: selects `v ∈ rem` with `k ≤ |sub(v)|` such that every
strict descendant `c ∈ rem` has `|sub(c)| < k`, hence `depth u - depth v ≤ k - 1` for all
`u ∈ sub(v)`. -/
theorem bfsPickMinHeavy_spec {S : List ℕ} {root : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S root tbl) {rem : List ℕ} (hrem_nd : rem.Nodup)
    (hrem : ∀ x ∈ rem, x ∈ S) (hroot_rem : root ∈ rem)
    (hup : ∀ x ∈ rem, x ≠ root → bfsParent tbl x ∈ rem)
    {k : ℕ} (hk : 1 ≤ k) (hrem_ge : k ≤ rem.length) :
    let v := bfsPickMinHeavy tbl rem k
    v ∈ rem ∧
    k ≤ (bfsSubtree tbl rem v).length ∧
    (∀ w ∈ rem, k ≤ (bfsSubtree tbl rem w).length →
      (bfsSubtree tbl rem v).length ≤ (bfsSubtree tbl rem w).length) ∧
    (∀ u ∈ bfsSubtree tbl rem v, bfsDepth tbl u - bfsDepth tbl v ≤ k - 1) := by
  intro v
  set heavy := rem.filter fun w => decide (k ≤ (bfsSubtree tbl rem w).length)
  have hroot_heavy : root ∈ heavy := by
    refine List.mem_filter.mpr ⟨hroot_rem, decide_eq_true ?_⟩
    rw [bfsSubtree_root_eq htbl hrem]; exact hrem_ge
  have hfold : ∀ (L : List ℕ) (init : ℕ),
      let res := L.foldl (fun best w =>
        if (bfsSubtree tbl rem w).length < (bfsSubtree tbl rem best).length then w else best) init
      (res = init ∨ res ∈ L) ∧
      (bfsSubtree tbl rem res).length ≤ (bfsSubtree tbl rem init).length ∧
      ∀ w ∈ L, (bfsSubtree tbl rem res).length ≤ (bfsSubtree tbl rem w).length := by
    intro L; induction L with
    | nil => intro init; exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init; simp only [List.foldl_cons]
      set nxt :=
        if (bfsSubtree tbl rem a).length < (bfsSubtree tbl rem init).length then a else init
      obtain ⟨hmem, hle_n, hall⟩ := ih nxt
      have hn_i : (bfsSubtree tbl rem nxt).length ≤ (bfsSubtree tbl rem init).length := by
        dsimp only [nxt]; split_ifs <;> omega
      have hn_a : (bfsSubtree tbl rem nxt).length ≤ (bfsSubtree tbl rem a).length := by
        dsimp only [nxt]; split_ifs <;> omega
      refine ⟨?_, hle_n.trans hn_i, fun w hw => ?_⟩
      · rcases hmem with h | h
        · rw [h]; dsimp only [nxt]; split_ifs
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a h)
      · rcases List.mem_cons.mp hw with rfl | hwt
        · exact hle_n.trans hn_a
        · exact hall w hwt
  obtain ⟨hd, tl, hEq⟩ := List.exists_cons_of_ne_nil (l := heavy)
    (by intro h; rw [h] at hroot_heavy; simp at hroot_heavy)
  have hf := hfold (hd :: tl) hd
  have hv_mem : v ∈ heavy := by
    change heavy.foldl _ (heavy.headD (rem.headD 0)) ∈ heavy
    rw [hEq, List.headD_cons]
    rcases hf.1 with h | h
    · rw [h]; exact List.mem_cons_self
    · exact h
  have hv_rem : v ∈ rem := (List.mem_filter.mp hv_mem).1
  have hv_ge : k ≤ (bfsSubtree tbl rem v).length := of_decide_eq_true (List.mem_filter.mp hv_mem).2
  have hv_min : ∀ w ∈ rem, k ≤ (bfsSubtree tbl rem w).length →
      (bfsSubtree tbl rem v).length ≤ (bfsSubtree tbl rem w).length := by
    intro w hw hwk
    have hw_h : w ∈ heavy := List.mem_filter.mpr ⟨hw, decide_eq_true hwk⟩
    rw [hEq] at hw_h
    have := hf.2.2 w hw_h
    simpa [v, bfsPickMinHeavy, heavy, hEq] using this
  refine ⟨hv_rem, hv_ge, hv_min, fun u hu => ?_⟩
  by_cases huv : u = v
  · subst huv; omega
  · obtain ⟨hu_rem, m, hm⟩ := (mem_bfsSubtree_iff htbl hrem).mp hu
    have huS : u ∈ S := hrem u hu_rem
    have hvS : v ∈ S := hrem v hv_rem
    have hd_le : bfsDepth tbl v ≤ bfsDepth tbl u := bfsSubtree_depth_le htbl hrem hu
    have hd_lt : bfsDepth tbl v < bfsDepth tbl u := by
      by_contra hge
      have hdeq : bfsDepth tbl u = bfsDepth tbl v := by omega
      have hdm := iter_bfsParent_depth htbl huS m; rw [hm] at hdm
      by_cases hvr : v = root
      · subst hvr
        have hu0 : bfsDepth tbl u = 0 := by rw [hdeq, htbl.depth_root]
        exact huv ((bfsDepth_eq_zero_iff htbl huS).mp hu0)
      · have hv_pos : 0 < bfsDepth tbl v := by
          have := (bfsDepth_eq_zero_iff htbl hvS).not.mpr hvr; omega
        have hm0 : m = 0 := by omega
        subst hm0; exact huv hm
    let step := bfsDepth tbl u - bfsDepth tbl v - 1
    let c := (bfsParent tbl)^[step] u
    have hc_rem : c ∈ rem := by
      have hiter : ∀ j, (bfsParent tbl)^[j] u ∈ rem := by
        intro j; induction j with
        | zero => exact hu_rem
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          by_cases hr : (bfsParent tbl)^[j] u = root
          · rw [hr, htbl.parent_root]; exact hr ▸ ih
          · exact hup _ ih hr
      exact hiter step
    have hc_dep : bfsDepth tbl c = bfsDepth tbl v + 1 := by
      have h1 : bfsDepth tbl c = bfsDepth tbl u - step := iter_bfsParent_depth htbl huS step
      dsimp only [step] at h1; omega
    have hc_par : bfsParent tbl c = v := by
      have hstep1 : step + 1 = bfsDepth tbl u - bfsDepth tbl v := by omega
      have hpc : bfsParent tbl c = (bfsParent tbl)^[bfsDepth tbl u - bfsDepth tbl v] u := by
        dsimp only [c]
        rw [← Function.iterate_succ_apply' (bfsParent tbl) step u, Nat.succ_eq_add_one, hstep1]
      rw [hpc]
      have hdm := iter_bfsParent_depth htbl huS m; rw [hm] at hdm
      by_cases hvr : v = root
      · subst hvr; rw [htbl.depth_root, Nat.sub_zero]; exact iter_bfsParent_depth_eq_root htbl huS
      · have hv_pos : 0 < bfsDepth tbl v := by
          have := (bfsDepth_eq_zero_iff htbl hvS).not.mpr hvr; omega
        have : bfsDepth tbl u - bfsDepth tbl v = m := by omega
        rw [this]; exact hm
    have hc_sub_lt : (bfsSubtree tbl rem c).length < k := by
      by_contra hge
      have hle_vc := hv_min c hc_rem (by omega)
      have hsub_cc : (bfsSubtree tbl rem c).toFinset ⊂ (bfsSubtree tbl rem v).toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun hEq => ?_⟩
        · rw [List.mem_toFinset, mem_bfsSubtree_iff htbl hrem] at hx ⊢
          obtain ⟨hx_rem, j, hj⟩ := hx
          refine ⟨hx_rem, j + 1, ?_⟩
          rw [Function.iterate_succ_apply', hj, hc_par]
        · have hv_in : v ∈ (bfsSubtree tbl rem v).toFinset :=
            List.mem_toFinset.mpr ((mem_bfsSubtree_iff htbl hrem).mpr ⟨hv_rem, 0, rfl⟩)
          rw [← hEq, List.mem_toFinset] at hv_in
          have := bfsSubtree_depth_le htbl hrem hv_in
          omega
      have hnd_c : (bfsSubtree tbl rem c).Nodup := hrem_nd.filter _
      have hnd_v : (bfsSubtree tbl rem v).Nodup := hrem_nd.filter _
      have hlt_len : (bfsSubtree tbl rem c).length < (bfsSubtree tbl rem v).length := by
        rw [← List.toFinset_card_of_nodup hnd_c, ← List.toFinset_card_of_nodup hnd_v]
        exact Finset.card_lt_card hsub_cc
      omega
    have hu_in_c : u ∈ bfsSubtree tbl rem c :=
      (mem_bfsSubtree_iff htbl hrem).mpr ⟨hu_rem, step, rfl⟩
    have hdiff_c := bfsSubtree_depth_diff_lt_length htbl hrem_nd hrem hup hu_in_c
    omega

/-- `findTreeLeaf S edges` returns a vertex of `S` with unique neighbor in `edgeListGraph D S edges`
whenever `(S, edges)` is a tree on `≥ 2` vertices with duplicate-free oriented edges. -/
theorem findTreeLeaf_spec {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)}
    (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hE_in : ∀ e ∈ edges, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2) (hEnd : edges.Nodup)
    (hT : (edgeListGraph D S edges).IsTree) (h2 : 2 ≤ S.length) :
    let r := findTreeLeaf S edges
    r ∈ S ∧
    ∃ b ∈ S, b ≠ r ∧
      (∀ u ∈ S, (u ≠ r ∧ ((u, r) ∈ edges ∨ (r, u) ∈ edges)) ↔ u = b) := by
  classical
  intro r
  have hcard : 2 ≤ Fintype.card (selectedVerts D S) := by
    have hEq : Fintype.card (selectedVerts D S) = S.length := by
      rw [Fintype.card_coe, ← List.toFinset_card_of_nodup hSnd]
      have hfin : (selectedVerts D S).card = S.toFinset.card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => List.mem_toFinset.mpr (mem_selectedVerts.mp hx))
          (fun x₁ _ x₂ _ h => Fin.ext h)
          (fun v hv => ⟨⟨v, hSb v (List.mem_toFinset.mp hv)⟩,
            mem_selectedVerts.mpr (List.mem_toFinset.mp hv), rfl⟩)
      exact hfin
    omega
  have : Nontrivial (selectedVerts D S) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r0, hr0⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hdeg_eq : ∀ v : selectedVerts D S,
      edgeListDeg edges v.1.1 = ((edgeListGraph D S edges).neighborFinset v).card := by
    intro v
    set L := edges.filter fun e => decide (e.1 = v.1.1) || decide (e.2 = v.1.1)
    have hLnd : L.Nodup := hEnd.filter _
    rw [edgeListDeg, ← List.toFinset_card_of_nodup hLnd]
    refine Finset.card_bij
      (fun e he =>
        let other := if e.1 = v.1.1 then e.2 else e.1
        have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
        have hotherS : other ∈ S := by
          dsimp only [other]; split_ifs
          · exact (hE_in e hmem.1).2.1
          · exact (hE_in e hmem.1).1
        ⟨⟨other, hSb _ hotherS⟩, mem_selectedVerts.mpr hotherS⟩)
      (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hEq => ?_) (fun w hw => ?_)
    · have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
      have hcond := hmem.2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      have hlt := (hE_in e hmem.1).2.2
      rw [SimpleGraph.mem_neighborFinset, edgeListGraph_adj]
      rcases hcond with h1 | h2
      · refine ⟨fun h => ?_, Or.inl ?_⟩
        · have hv' := congrArg (fun z : selectedVerts D S => z.1.1) h
          simp only [h1, ↓reduceIte] at hv'; omega
        · simp only [h1, ↓reduceIte]; exact h1 ▸ hmem.1
      · have hne1 : e.1 ≠ v.1.1 := by omega
        refine ⟨fun h => ?_, Or.inr ?_⟩
        · have hv' := congrArg (fun z : selectedVerts D S => z.1.1) h
          simp only [hne1, ↓reduceIte] at hv'; omega
        · simp only [hne1, ↓reduceIte]; exact h2 ▸ hmem.1
    · have hval := congrArg (fun z : selectedVerts D S => z.1.1) hEq
      have hm1 := List.mem_filter.mp (List.mem_toFinset.mp he₁)
      have hm2 := List.mem_filter.mp (List.mem_toFinset.mp he₂)
      have hc1 := hm1.2; have hc2 := hm2.2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1 hc2
      have hlt1 := (hE_in e₁ hm1.1).2.2; have hlt2 := (hE_in e₂ hm2.1).2.2
      dsimp only at hval
      rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at hval; exact Prod.ext (h1.trans h2.symm) hval
      · have hne2 : e₂.1 ≠ v.1.1 := by omega
        simp only [h1, hne2, ↓reduceIte] at hval; omega
      · have hne1 : e₁.1 ≠ v.1.1 := by omega
        simp only [hne1, h2, ↓reduceIte] at hval; omega
      · have hne1 : e₁.1 ≠ v.1.1 := by omega
        have hne2 : e₂.1 ≠ v.1.1 := by omega
        simp only [hne1, hne2, ↓reduceIte] at hval; exact Prod.ext hval (h1.trans h2.symm)
    · rw [SimpleGraph.mem_neighborFinset, edgeListGraph_adj] at hw
      rcases hw.2 with h1 | h2
      · refine ⟨(v.1.1, w.1.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h1, by simp⟩), ?_⟩
        exact Subtype.ext (Fin.ext (by simp))
      · have hlt := (hE_in _ h2).2.2
        refine ⟨(w.1.1, v.1.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h2, by simp⟩), ?_⟩
        exact Subtype.ext (Fin.ext (by simp [Nat.ne_of_lt hlt]))
  have hr0_deg1 : edgeListDeg edges r0.1.1 = 1 := by
    rw [hdeg_eq r0]; exact hr0
  set leaves := S.filter fun v => decide (edgeListDeg edges v = 1)
  have hr0_leaf : r0.1.1 ∈ leaves :=
    List.mem_filter.mpr ⟨mem_selectedVerts.mp r0.2, decide_eq_true hr0_deg1⟩
  obtain ⟨hd, tl, hEq⟩ := List.exists_cons_of_ne_nil (l := leaves)
    (by intro h; rw [h] at hr0_leaf; simp at hr0_leaf)
  have hr_eq : r = hd := by simp [r, findTreeLeaf, leaves, hEq]
  have hr_leaf : r ∈ leaves := by rw [hr_eq, hEq]; exact List.mem_cons_self
  have hrS : r ∈ S := (List.mem_filter.mp hr_leaf).1
  have hr_deg1 : edgeListDeg edges r = 1 := of_decide_eq_true (List.mem_filter.mp hr_leaf).2
  let rv : selectedVerts D S := ⟨⟨r, hSb r hrS⟩, mem_selectedVerts.mpr hrS⟩
  have hcard1 : ((edgeListGraph D S edges).neighborFinset rv).card = 1 := by
    rw [← hdeg_eq rv]; exact hr_deg1
  obtain ⟨bv, hbv⟩ := Finset.card_eq_one.mp hcard1
  have hrb : (edgeListGraph D S edges).Adj rv bv :=
    (SimpleGraph.mem_neighborFinset (G := edgeListGraph D S edges) rv bv).mp
      (hbv ▸ Finset.mem_singleton_self bv)
  refine ⟨hrS, bv.1.1, mem_selectedVerts.mp bv.2,
    fun h => hrb.ne.symm (Subtype.ext (Fin.ext h)), fun u hu => ?_⟩
  let uv : selectedVerts D S := ⟨⟨u, hSb u hu⟩, mem_selectedVerts.mpr hu⟩
  have hadj_iff : (u ≠ r ∧ ((u, r) ∈ edges ∨ (r, u) ∈ edges)) ↔
      (edgeListGraph D S edges).Adj rv uv := by
    rw [edgeListGraph_adj]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · exact ⟨fun h => hne (congrArg (fun z : selectedVerts D S => z.1.1) h).symm, Or.inr h1⟩
      · exact ⟨fun h => hne (congrArg (fun z : selectedVerts D S => z.1.1) h).symm, Or.inl h2⟩
    · rintro ⟨hne, h1 | h2⟩
      · exact ⟨fun h => hne (Subtype.ext (Fin.ext h.symm)), Or.inr h1⟩
      · exact ⟨fun h => hne (Subtype.ext (Fin.ext h.symm)), Or.inl h2⟩
  rw [hadj_iff, ← SimpleGraph.mem_neighborFinset, hbv, Finset.mem_singleton]
  exact ⟨fun h => congrArg (fun z : selectedVerts D S => z.1.1) h,
    fun h => Subtype.ext (Fin.ext h)⟩

/-- `pathTreeEdges vs` forms a tree on `vs` whose edges connect consecutive vertices of `vs`. -/
theorem isTree_pathTreeEdges {D : List (List ℕ)} {vs : List ℕ}
    (hnd : vs.Nodup) (hne : vs ≠ []) (hb : ∀ v ∈ vs, v < D.length) :
    (edgeListGraph D vs (pathTreeEdges vs)).IsTree ∧
    ∀ u v : selectedVerts D vs, (edgeListGraph D vs (pathTreeEdges vs)).Adj u v →
      ∃ i, ∃ hi : i + 1 < vs.length,
        (u.1.1 = vs[i]'(by omega) ∧ v.1.1 = vs[i + 1]'hi) ∨
        (v.1.1 = vs[i]'(by omega) ∧ u.1.1 = vs[i + 1]'hi) := by
  have hmem_zip : ∀ a b : ℕ, (a, b) ∈ pathTreeEdges vs ↔
      ∃ i, ∃ hi : i + 1 < vs.length, a = vs[i]'(by omega) ∧ b = vs[i + 1]'hi := by
    intro a b
    rw [pathTreeEdges, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, hEq⟩
      have hlen : (vs.zip vs.tail).length = vs.length - 1 := by simp
      have hi1 : i + 1 < vs.length := by omega
      have hget : (vs.zip vs.tail)[i]'hi = (vs[i]'(by omega), vs[i + 1]'hi1) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [hget] at hEq
      exact ⟨i, hi1, (congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
    · rintro ⟨i, hi1, rfl, rfl⟩
      have hi : i < (vs.zip vs.tail).length := by simp; omega
      refine ⟨i, hi, ?_⟩
      simp [List.getElem_zip, List.getElem_tail]
  obtain ⟨r, tl, hvs_eq⟩ := List.exists_cons_of_ne_nil hne
  have hr_mem : r ∈ vs := hvs_eq ▸ List.mem_cons_self
  let r0 : selectedVerts D vs := ⟨⟨r, hb r hr_mem⟩, mem_selectedVerts.mpr hr_mem⟩
  let par : selectedVerts D vs → selectedVerts D vs := fun x =>
    let idx := vs.idxOf x.1.1
    if h : idx = 0 then r0
    else
      have hlt : idx - 1 < vs.length := by
        have := List.idxOf_lt_length_of_mem (mem_selectedVerts.mp x.2); omega
      ⟨⟨vs[idx - 1]'hlt, hb _ (List.getElem_mem hlt)⟩,
        mem_selectedVerts.mpr (List.getElem_mem hlt)⟩
  have hpar_tree : (SimpleGraph.parentGraph par).IsTree := by
    refine isTree_parentGraph_of_rank_lt r0 par (fun x => vs.idxOf x.1.1) ?_ ?_
    · have hr0 : vs.idxOf r0.1.1 = 0 := by simp [r0, hvs_eq]
      simp [par, hr0]
    · intro x hx
      have hidx_ne : vs.idxOf x.1.1 ≠ 0 := by
        intro h0
        have hx_eq : vs[0]'(by rw [hvs_eq]; simp) = x.1.1 := by
          have := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_selectedVerts.mp x.2))
          simpa [h0] using this
        have : x.1.1 = r := by simpa [hvs_eq] using hx_eq.symm
        exact hx (Subtype.ext (Fin.ext this))
      have hlt : vs.idxOf x.1.1 - 1 < vs.length := by
        have := List.idxOf_lt_length_of_mem (mem_selectedVerts.mp x.2); omega
      simp only [par, dite_eq_right hidx_ne]
      have hidx_par : vs.idxOf (vs[vs.idxOf x.1.1 - 1]'hlt) = vs.idxOf x.1.1 - 1 :=
        List.Nodup.idxOf_getElem hnd _ hlt
      omega
  have hgraph_eq : edgeListGraph D vs (pathTreeEdges vs) = SimpleGraph.parentGraph par := by
    have hdir : ∀ u v : selectedVerts D vs,
        (u.1.1, v.1.1) ∈ pathTreeEdges vs ↔ u ≠ v ∧ par v = u := by
      intro u v
      rw [hmem_zip]
      constructor
      · rintro ⟨i, hi1, hu_eq, hv_eq⟩
        have hiu : vs.idxOf u.1.1 = i := by
          rw [hu_eq]; exact List.Nodup.idxOf_getElem hnd i (by omega)
        have hiv : vs.idxOf v.1.1 = i + 1 := by
          rw [hv_eq]; exact List.Nodup.idxOf_getElem hnd (i + 1) hi1
        have hne : u ≠ v := fun h => by
          have := congrArg (fun z : selectedVerts D vs => vs.idxOf z.1.1) h; omega
        refine ⟨hne, Subtype.ext (Fin.ext ?_)⟩
        have hne0 : vs.idxOf v.1.1 ≠ 0 := by omega
        simp only [par, dite_eq_right hne0]
        simp [hiv, hu_eq]
      · rintro ⟨hne, hpar_eq⟩
        have hne0 : vs.idxOf v.1.1 ≠ 0 := by
          intro h0
          have hv_r : v = r0 := by
            have := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_selectedVerts.mp v.2))
            simp only [h0] at this
            exact Subtype.ext (Fin.ext (by simpa [hvs_eq] using this.symm))
          have hpar_r : par v = r0 := by simp [par, h0]
          exact hne (hpar_eq.symm.trans (hpar_r.trans hv_r.symm))
        have hlt_v : vs.idxOf v.1.1 < vs.length :=
          List.idxOf_lt_length_of_mem (mem_selectedVerts.mp v.2)
        have hu_eq : u.1.1 = vs[vs.idxOf v.1.1 - 1]'(by omega) := by
          have := congrArg (fun z : selectedVerts D vs => z.1.1) hpar_eq.symm
          simp only [par, hne0, ↓reduceDIte] at this
          exact this
        have hv_eq : v.1.1 = vs[vs.idxOf v.1.1 - 1 + 1]'(by omega) := by
          simp [show vs.idxOf v.1.1 - 1 + 1 = vs.idxOf v.1.1 by omega]
        exact ⟨vs.idxOf v.1.1 - 1, by omega, hu_eq, hv_eq⟩
    ext x y
    simp only [edgeListGraph_adj, SimpleGraph.parentGraph_adj, hdir]
    tauto
  refine ⟨hgraph_eq ▸ hpar_tree, fun u v huv => ?_⟩
  rcases (edgeListGraph_adj.mp huv).2 with h1 | h2
  · obtain ⟨i, hi, hu, hv⟩ := (hmem_zip u.1.1 v.1.1).mp h1
    exact ⟨i, hi, Or.inl ⟨hu, hv⟩⟩
  · obtain ⟨i, hi, hv, hu⟩ := (hmem_zip v.1.1 u.1.1).mp h2
    exact ⟨i, hi, Or.inr ⟨hv, hu⟩⟩

end Papers.arxiv_2111_05780

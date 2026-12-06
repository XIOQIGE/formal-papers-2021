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

public import Papers.arxiv_2111_05780.DyerFrieze
public import Papers.arxiv_2111_05780.PolyTime2GBSTPhase1
public import Papers.arxiv_2111_05780.PolyTimeTreeOps

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Encoded Metric $k$-DBST Model and Polynomial-Time MST Edge-Splitting Phase

This module defines the encoded metric $k$-DBST instance and feasibility predicates and implements
the MST longest-edge recursive splitting phase (`dbstFinalSubs`) for **Theorem 3**
(`\label{kDBST-thr}`, `main.tex:195-254`):

* `IsEncodedMetricDBSTInstance`, `IsFeasibleEncodedDBST`: encoded $k$-DBST model on
  `encGBSTInstance` and `encPBSTOutput`.
* `dbstFinalSubs`, `computableInPolyTime_dbstFinalSubs`: polynomial-time MST edge-splitting phase
  partitioning the point set into unsplittable subtrees.
* `dbstFinalSubs_spec`: certifies that every final subproblem `S` is a tree with the bottleneck cut
  property whose maximum MST edge weight is at most `pbstOutputBottleneckNat D opt` for every
  feasible $k$-DBST solution `opt`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoded metric $k$-DBST model -/

/-- A valid encoded metric $k$-DBST instance `(D, tuples)`: a metric distance matrix `D` whose
vertices `0, …, D.length - 1` are partitioned into `n ≥ 1` disjoint `k`-tuples (`k ≥ 1`). -/
def IsEncodedMetricDBSTInstance (k : ℕ) (D : List (List ℕ)) (tuples : List (List ℕ)) : Prop :=
  KCenter.IsInstance D ∧ 1 ≤ k ∧ 1 ≤ tuples.length ∧
    (∀ A ∈ tuples, A.length = k ∧ A.Nodup ∧ ∀ v ∈ A, v < D.length) ∧
    (∀ v < D.length, ∃! i : Fin tuples.length, v ∈ tuples[i])

/-- Characterization of `IsEncodedMetricDBSTInstance`. -/
theorem isEncodedMetricDBSTInstance_iff {k : ℕ} {D : List (List ℕ)} {tuples : List (List ℕ)} :
    IsEncodedMetricDBSTInstance k D tuples ↔
      KCenter.IsInstance D ∧ 1 ≤ k ∧ 1 ≤ tuples.length ∧
        (∀ A ∈ tuples, A.length = k ∧ A.Nodup ∧ ∀ v ∈ A, v < D.length) ∧
        (∀ v < D.length, ∃! i : Fin tuples.length, v ∈ tuples[i]) :=
  Iff.rfl

/-- Feasibility of a $k$-DBST output `parts` on `(D, tuples)`: `k` vertex-disjoint spanning trees
each containing a unique point from every tuple in `tuples`. -/
def IsFeasibleEncodedDBST (k : ℕ) (D : List (List ℕ)) (tuples : List (List ℕ))
    (parts : List (List ℕ × List (ℕ × ℕ))) : Prop :=
  parts.length = k ∧
    (∀ c : Fin parts.length, (edgeListGraph D parts[c].1 parts[c].2).IsTree) ∧
    Pairwise (fun c₁ c₂ : Fin parts.length =>
      Disjoint (selectedVerts D parts[c₁].1) (selectedVerts D parts[c₂].1)) ∧
    (∀ c : Fin parts.length, ∀ i : Fin tuples.length,
      ∃! x : Fin D.length, x ∈ selectedVerts D parts[c].1 ∧ (x : ℕ) ∈ tuples[i])

/-- Characterization of `IsFeasibleEncodedDBST`. -/
theorem isFeasibleEncodedDBST_iff {k : ℕ} {D : List (List ℕ)} {tuples : List (List ℕ)}
    {parts : List (List ℕ × List (ℕ × ℕ))} :
    IsFeasibleEncodedDBST k D tuples parts ↔
      parts.length = k ∧
        (∀ c : Fin parts.length, (edgeListGraph D parts[c].1 parts[c].2).IsTree) ∧
        Pairwise (fun c₁ c₂ : Fin parts.length =>
          Disjoint (selectedVerts D parts[c₁].1) (selectedVerts D parts[c₂].1)) ∧
        (∀ c : Fin parts.length, ∀ i : Fin tuples.length,
          ∃! x : Fin D.length, x ∈ selectedVerts D parts[c].1 ∧ (x : ℕ) ∈ tuples[i]) :=
  Iff.rfl

/-! ### Phase 1: MST longest-edge recursive splitting -/

/-- Left side obtained by cutting the longest induced MST edge of `S`. -/
@[expose] def dbstCutLeft (D : List (List ℕ)) (mst : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  let E := inducedEdges S mst
  treeCutLeft S E (longestEdgeOf D E)

/-- Test whether every tuple in `tuples` meets `S₁` in exactly `k₁` points. -/
@[expose] def allTupleCountEq (tuples : List (List ℕ)) (S₁ : List ℕ) (k₁ : ℕ) : Bool :=
  tuples.all fun A => decide ((A.filter fun v => decide (v ∈ S₁)).length = k₁)

/-- Test whether cutting the longest induced MST edge of `S` splits every tuple uniformly into
`(k₁, kS - k₁)` with `0 < k₁ < kS`. -/
@[expose] def dbstCanSplit (D : List (List ℕ)) (mst : List (ℕ × ℕ))
    (tuples : List (List ℕ)) (S : List ℕ) : Bool :=
  let E := inducedEdges S mst
  if E.isEmpty then false
  else
    let S₁ := dbstCutLeft D mst S
    let kS := ((tuples.headD []).filter fun v => decide (v ∈ S)).length
    let k₁ := ((tuples.headD []).filter fun v => decide (v ∈ S₁)).length
    decide (0 < k₁) && decide (k₁ < kS) && allTupleCountEq tuples S₁ k₁

/-- Split the first splittable vertex block `S ∈ subs` into `(S₁, S₂)` filtered from `V`. -/
@[expose] def dbstSplitStep (D : List (List ℕ)) (mst : List (ℕ × ℕ))
    (tuples : List (List ℕ)) (subs : List (List ℕ)) : List (List ℕ) :=
  (subs.find? fun S => dbstCanSplit D mst tuples S).elim subs fun S =>
    let V := List.range D.length
    let L := dbstCutLeft D mst S
    let S₁ := V.filter fun v => decide (v ∈ S) && decide (v ∈ L)
    let S₂ := V.filter fun v => decide (v ∈ S) && !decide (v ∈ S₁)
    S₁ :: S₂ :: subs.filter fun T => !decide (T = S)

/-- Final unsplittable vertex-block partition produced by running `dbstSplitStep` for `k` rounds. -/
@[expose] def dbstFinalSubs (D : List (List ℕ)) (mst : List (ℕ × ℕ))
    (tuples : List (List ℕ)) : List (List ℕ) :=
  (dbstSplitStep D mst tuples)^[(tuples.headD []).length] [List.range D.length]

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

private abbrev encDbstSplitPar :
    ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) ↪ List Bool :=
  encPair (encPair KCenter.encDistMatrix (encList (encPair encNat encNat)))
    (encList (encList encNat))

private theorem computableInPolyTime_dbstCutLeft :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => dbstCutLeft p.1.1 p.1.2 p.2)
      (encPair (encPair KCenter.encDistMatrix (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  let encP := encPair encDM encL
  have hD : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => p.1.1)
      encP KCenter.encDistMatrix :=
    (fst KCenter.encDistMatrix (encList encEdge)).comp (fst encDM encL)
  have hM : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => p.1.2)
      encP (encList encEdge) := (snd KCenter.encDistMatrix (encList encEdge)).comp (fst encDM encL)
  have hS : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => p.2)
      encP encL := snd encDM encL
  have hE : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => inducedEdges p.2 p.1.2)
      encP (encList encEdge) := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (hS.prod hM)
  have he : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ =>
        longestEdgeOf p.1.1 (inducedEdges p.2 p.1.2)) encP encEdge := by
    simpa only [Function.comp_def] using computableInPolyTime_longestEdgeOf.comp (hD.prod hE)
  simpa only [dbstCutLeft, Function.comp_def] using
    computableInPolyTime_treeCutLeft.comp ((hS.prod hE).prod he)

private theorem computableInPolyTime_filterCount :
    ComputableInPolyTime
      (fun p : List ℕ × List ℕ => (p.1.filter fun v => decide (v ∈ p.2)).length)
      (encPair (encList encNat) (encList encNat)) encNat := by
  let encL := encList encNat
  let encP := encPair encL encL
  have hfilt := filterWithInput (test := fun p v => decide (v ∈ p.2))
    (fst encL encL) (decide_mem ((snd encL encL).comp (fst encP encNat)) (snd encP encNat))
  exact unary_to_binary.comp ((length encNat).comp hfilt)

private theorem computableInPolyTime_allTupleCountEq :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => allTupleCountEq p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat) encBool := by
  let encL := encList encNat
  let encC := encList encL
  let encCL := encPair encC encL
  let encP := encPair encCL encNat
  let encQ := encPair encP encL
  have hC : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.1) encP encC :=
    (fst encC encL).comp (fst encCL encNat)
  have qS : ComputableInPolyTime (fun q : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ => q.1.1.2)
      encQ encL := (snd encC encL).comp ((fst encCL encNat).comp (fst encP encL))
  have qk : ComputableInPolyTime (fun q : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ => q.1.2)
      encQ encNat := (snd encCL encNat).comp (fst encP encL)
  have qcnt : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ =>
        (q.2.filter fun v => decide (v ∈ q.1.1.2)).length) encQ encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_filterCount.comp ((snd encP encL).prod qS)
  exact allWithInput
    (test := fun p A => decide ((A.filter fun v => decide (v ∈ p.1.2)).length = p.2))
    hC (decide_eq' qcnt qk)

private theorem computableInPolyTime_dbstCanSplit :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ =>
        dbstCanSplit p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encDbstSplitPar (encList encNat)) encBool := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encC := encList encL
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  let encQ := encPair encDbstSplitPar encL
  have hDM : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ => q.1.1) encQ encDM :=
    (fst encDM encC).comp (fst encDbstSplitPar encL)
  have hM : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ => q.1.1.2)
      encQ (encList encEdge) := (snd KCenter.encDistMatrix (encList encEdge)).comp hDM
  have hC : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ => q.1.2) encQ encC :=
    (snd encDM encC).comp (fst encDbstSplitPar encL)
  have hS : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ => q.2) encQ encL :=
    snd encDbstSplitPar encL
  have hE : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ =>
        inducedEdges q.2 q.1.1.2) encQ (encList encEdge) := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (hS.prod hM)
  have hS1 : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ =>
        dbstCutLeft q.1.1.1 q.1.1.2 q.2) encQ encL := by
    simpa only [Function.comp_def] using computableInPolyTime_dbstCutLeft.comp (hDM.prod hS)
  have hhd : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ => q.1.2.headD [])
      encQ encL := (headD []).comp hC
  have hkS : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ =>
        ((q.1.2.headD []).filter fun v => decide (v ∈ q.2)).length) encQ encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_filterCount.comp (hhd.prod hS)
  have hk1 : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ =>
        ((q.1.2.headD []).filter fun v => decide (v ∈ dbstCutLeft q.1.1.1 q.1.1.2 q.2)).length)
      encQ encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_filterCount.comp (hhd.prod hS1)
  have hall : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List ℕ =>
        allTupleCountEq q.1.2 (dbstCutLeft q.1.1.1 q.1.1.2 q.2)
          ((q.1.2.headD []).filter fun v => decide (v ∈ dbstCutLeft q.1.1.1 q.1.1.2 q.2)).length)
      encQ encBool := by
    simpa only [Function.comp_def] using
      computableInPolyTime_allTupleCountEq.comp ((hC.prod hS1).prod hk1)
  have hcond := bool_and' (bool_and' (binary_lt' (const 0) hk1) (binary_lt' hk1 hkS)) hall
  exact ite' ((listIsEmpty' encEdge).comp hE) (const false) hcond

private theorem computableInPolyTime_filterInter :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List ℕ =>
        p.1.1.filter fun v => decide (v ∈ p.1.2) && decide (v ∈ p.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) (encList encNat) := by
  let encL := encList encNat
  let encP := encPair (encPair encL encL) encL
  have hV : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List ℕ => p.1.1) encP encL :=
    (fst encL encL).comp (fst (encPair encL encL) encL)
  have h1 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.1.2))
      (encPair encP encNat) encBool :=
    decide_mem ((snd encL encL).comp ((fst (encPair encL encL) encL).comp (fst encP encNat)))
      (snd encP encNat)
  have h2 : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
      (encPair encP encNat) encBool :=
    decide_mem ((snd (encPair encL encL) encL).comp (fst encP encNat)) (snd encP encNat)
  exact filterWithInput (test := fun p v => decide (v ∈ p.1.2) && decide (v ∈ p.2))
    hV (bool_and' h1 h2)

private theorem computableInPolyTime_filterDiff :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List ℕ =>
        p.1.1.filter fun v => decide (v ∈ p.1.2) && !decide (v ∈ p.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) (encList encNat) := by
  let encL := encList encNat
  let encP := encPair (encPair encL encL) encL
  have hV : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List ℕ => p.1.1) encP encL :=
    (fst encL encL).comp (fst (encPair encL encL) encL)
  have h1 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.1.2))
      (encPair encP encNat) encBool :=
    decide_mem ((snd encL encL).comp ((fst (encPair encL encL) encL).comp (fst encP encNat)))
      (snd encP encNat)
  have h2 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => !decide (q.2 ∈ q.1.2))
      (encPair encP encNat) encBool :=
    bool_not.comp (decide_mem ((snd (encPair encL encL) encL).comp (fst encP encNat))
      (snd encP encNat))
  exact filterWithInput (test := fun p v => decide (v ∈ p.1.2) && !decide (v ∈ p.2))
    hV (bool_and' h1 h2)

private theorem computableInPolyTime_eraseBlock :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => p.1.filter fun T => !decide (T = p.2))
      (encPair (encList (encList encNat)) (encList encNat)) (encList (encList encNat)) := by
  let encL := encList encNat
  let encC := encList encL
  let encP := encPair encC encL
  have htest : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × List ℕ => !decide (q.2 = q.1.2))
      (encPair encP encL) encBool :=
    bool_not.comp (decide_eq' (snd encP encL) ((snd encC encL).comp (fst encP encL)))
  exact filterWithInput (test := fun p T => !decide (T = p.2)) (fst encC encL) htest

private theorem computableInPolyTime_dbstSplitStep :
    ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List (List ℕ) =>
        dbstSplitStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encDbstSplitPar (encList (encList encNat))) (encList (encList encNat)) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encC := encList encL
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  let encQ := encPair encDbstSplitPar encC
  have hpar : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List (List ℕ) => q.1)
      encQ encDbstSplitPar := fst encDbstSplitPar encC
  have hsubs : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List (List ℕ) => q.2)
      encQ encC := snd encDbstSplitPar encC
  have hfind_test : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List (List ℕ)) × List ℕ =>
        dbstCanSplit r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.2) (encPair encQ encL) encBool := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstCanSplit.comp ((hpar.comp (fst encQ encL)).prod (snd encQ encL))
  have hfind := findWithInput (test := fun q S => dbstCanSplit q.1.1.1 q.1.1.2 q.1.2 S)
    hsubs hfind_test
  have hbody : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List (List ℕ)) × List ℕ =>
        let V := List.range r.1.1.1.1.length
        let L := dbstCutLeft r.1.1.1.1 r.1.1.1.2 r.2
        let S₁ := V.filter fun v => decide (v ∈ r.2) && decide (v ∈ L)
        let S₂ := V.filter fun v => decide (v ∈ r.2) && !decide (v ∈ S₁)
        S₁ :: S₂ :: r.1.2.filter fun T => !decide (T = r.2))
      (encPair encQ encL) encC := by
    let encR := encPair encQ encL
    have rDM : ComputableInPolyTime (fun r : _ × List ℕ => r.1.1.1) encR encDM :=
      (fst encDM encC).comp (hpar.comp (fst encQ encL))
    have rD : ComputableInPolyTime (fun r : _ × List ℕ => r.1.1.1.1)
        encR KCenter.encDistMatrix := (fst KCenter.encDistMatrix (encList encEdge)).comp rDM
    have rSubs : ComputableInPolyTime (fun r : _ × List ℕ => r.1.2) encR encC :=
      hsubs.comp (fst encQ encL)
    have rS : ComputableInPolyTime (fun r : _ × List ℕ => r.2) encR encL := snd encQ encL
    have rV : ComputableInPolyTime
        (fun r : _ × List ℕ => List.range r.1.1.1.1.length) encR encL := by
      simpa only [Function.comp_def] using
        computableInPolyTime_rangeNat ((length encL).comp rD)
    have rL : ComputableInPolyTime
        (fun r : _ × List ℕ => dbstCutLeft r.1.1.1.1 r.1.1.1.2 r.2) encR encL := by
      simpa only [Function.comp_def] using computableInPolyTime_dbstCutLeft.comp (rDM.prod rS)
    have rS1 : ComputableInPolyTime
        (fun r : _ × List ℕ =>
          (List.range r.1.1.1.1.length).filter fun v =>
            decide (v ∈ r.2) && decide (v ∈ dbstCutLeft r.1.1.1.1 r.1.1.1.2 r.2)) encR encL := by
      simpa only [Function.comp_def] using
        computableInPolyTime_filterInter.comp ((rV.prod rS).prod rL)
    have rS2 : ComputableInPolyTime
        (fun r : _ × List ℕ =>
          (List.range r.1.1.1.1.length).filter fun v =>
            decide (v ∈ r.2) &&
              !decide (v ∈ (List.range r.1.1.1.1.length).filter fun v =>
                decide (v ∈ r.2) && decide (v ∈ dbstCutLeft r.1.1.1.1 r.1.1.1.2 r.2)))
        encR encL := by
      simpa only [Function.comp_def] using
        computableInPolyTime_filterDiff.comp ((rV.prod rS).prod rS1)
    have rRest : ComputableInPolyTime
        (fun r : _ × List ℕ => r.1.2.filter fun T => !decide (T = r.2)) encR encC := by
      simpa only [Function.comp_def] using computableInPolyTime_eraseBlock.comp (rSubs.prod rS)
    exact cons' rS1 (cons' rS2 rRest)
  have hstep := optionElimWithInput
    (body := fun (q : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) × List (List ℕ))
        (S : List ℕ) =>
      let V := List.range q.1.1.1.length
      let L := dbstCutLeft q.1.1.1 q.1.1.2 S
      let S₁ := V.filter fun v => decide (v ∈ S) && decide (v ∈ L)
      let S₂ := V.filter fun v => decide (v ∈ S) && !decide (v ∈ S₁)
      S₁ :: S₂ :: q.2.filter fun T => !decide (T = S))
    hfind hsubs hbody
  simpa only [dbstSplitStep] using hstep

/-- `dbstFinalSubs` is computable in polynomial time. -/
theorem computableInPolyTime_dbstFinalSubs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ) => dbstFinalSubs p.1.1 p.1.2 p.2)
      (encPair (encPair KCenter.encDistMatrix (encList (encPair encNat encNat)))
        (encList (encList encNat)))
      (encList (encList encNat)) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encC := encList encL
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  have hD : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ) => p.1.1)
      encDbstSplitPar KCenter.encDistMatrix :=
    (fst KCenter.encDistMatrix (encList encEdge)).comp (fst encDM encC)
  have hC : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ) => p.2)
      encDbstSplitPar encC := snd encDM encC
  have hcnt : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ) => (p.2.headD []).length)
      encDbstSplitPar encUnary := (length encNat).comp ((headD (encA := encL) []).comp hC)
  have hV : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ) => List.range p.1.1.length)
      encDbstSplitPar encL := by
    simpa only [Function.comp_def] using computableInPolyTime_rangeNat ((length encL).comp hD)
  have hinit : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ) => [List.range p.1.1.length])
      encDbstSplitPar encC := cons' hV (const [])
  let growth : ((List (List ℕ) × List (ℕ × ℕ)) × List (List ℕ)) → ℕ := fun p =>
    4 * (encList encNat (List.range p.1.1.length)).length + 4
  have hpoly : PolyBounded (fun p => (encDbstSplitPar p).length) growth :=
    ((PolyBounded.const 4).mul hV.polyBounded_length).add (.const 4)
  refine iterateWith_of_bounded_growth
    (par := id) (count := fun p => (p.2.headD []).length)
    (init := fun p => [List.range p.1.1.length])
    (step := fun p subs => dbstSplitStep p.1.1 p.1.2 p.2 subs)
    id' hcnt hinit computableInPolyTime_dbstSplitStep hpoly (fun p subs => ?_)
  dsimp only [id_eq, dbstSplitStep, growth]
  cases hf : subs.find? fun S => dbstCanSplit p.1.1 p.1.2 p.2 S with
  | none => simp only [Option.elim_none]; omega
  | some S =>
    simp only [Option.elim_some]
    have hsub1 : ((List.range p.1.1.length).filter fun v =>
        decide (v ∈ S) && decide (v ∈ dbstCutLeft p.1.1 p.1.2 S)).Sublist
        (List.range p.1.1.length) := List.filter_sublist
    have hsub2 : ((List.range p.1.1.length).filter fun v =>
        decide (v ∈ S) &&
          !decide (v ∈ (List.range p.1.1.length).filter fun v =>
            decide (v ∈ S) && decide (v ∈ dbstCutLeft p.1.1 p.1.2 S))).Sublist
        (List.range p.1.1.length) := List.filter_sublist
    have hsub3 : (subs.filter fun T => !decide (T = S)).Sublist subs := List.filter_sublist
    have hl1 := length_encList_sublist encNat hsub1
    have hl2 := length_encList_sublist encNat hsub2
    have hl3 := length_encList_sublist encL hsub3
    simp only [encC, encL, encList_cons, List.length_append, length_frame]
    dsimp only [encL] at hl3
    omega

/-! ### Correctness and global cut lower bound of `dbstFinalSubs` -/

private theorem length_filter_add_not {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem perm_filter_append_not {α : Type*} (xs : List α) (p : α → Bool) :
    xs.Perm (xs.filter p ++ xs.filter fun x => !p x) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

private theorem dbstFinalSubs_inv {k : ℕ} {D : List (List ℕ)} {tuples : List (List ℕ)}
    (hinst : IsEncodedMetricDBSTInstance k D tuples) :
    let mst := kruskalMST D (List.range D.length)
    let subs := dbstFinalSubs D mst tuples
    (∀ S ∈ subs,
      S.Nodup ∧ S ≠ [] ∧ (∀ v ∈ S, v < D.length) ∧
      (edgeListGraph D S (inducedEdges S mst)).IsTree ∧
      HasBottleneckCutProp D S (inducedEdges S mst) ∧
      (∃ kS, 1 ≤ kS ∧ kS ≤ k ∧
        ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ S)).length = kS) ∧
      (∀ e ∈ inducedEdges S mst, ∀ a ∈ S, ∀ b < D.length, b ∉ S →
        matGet D e.1 e.2 ≤ matGet D a b) ∧
      dbstCanSplit D mst tuples S = false) ∧
    (∀ v < D.length, ∃! i : Fin subs.length, v ∈ subs[i]) ∧
    (subs.map fun S => ((tuples.headD []).filter fun v => decide (v ∈ S)).length).sum = k := by
  intro mst subs
  obtain ⟨hK, hk1, htn1, hTup, hPart⟩ := isEncodedMetricDBSTInstance_iff.mp hinst
  have hDpos : 0 < D.length := by
    obtain ⟨A0, tl, hteq⟩ := List.exists_cons_of_ne_nil (l := tuples)
      (by intro h; rw [h] at htn1; simp at htn1)
    obtain ⟨hAlen, _, hAb⟩ := hTup A0 (hteq ▸ List.mem_cons_self)
    obtain ⟨v0, _, hv0⟩ := List.exists_cons_of_ne_nil (l := A0)
      (by intro h; rw [h] at hAlen; simp at hAlen; omega)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hAb v0 (hv0 ▸ List.mem_cons_self))
  have hVne : List.range D.length ≠ [] := by
    intro h; rw [List.range_eq_nil] at h; omega
  have hVb : ∀ v ∈ List.range D.length, v < D.length := fun v hv => List.mem_range.mp hv
  have hmst_tree := kruskalMST_isTree (D := D) hVne hVb
  have hmst_cut := hasBottleneckCutProp_kruskalMST (IsSymmetricDistMatrix.of_kCenter hK) hVne hVb
  have hmst_in : ∀ e ∈ mst, e.1 ∈ List.range D.length ∧ e.2 ∈ List.range D.length ∧ e.1 < e.2 :=
    fun _ he => kruskalMST_mem_verts hVb he
  have hhd_mem : tuples.headD [] ∈ tuples := by
    cases h : tuples with
    | nil => rw [h] at htn1; simp at htn1
    | cons A0 _ => simp
  have hhd_len : (tuples.headD []).length = k := (hTup _ hhd_mem).1
  -- Inductive invariant on `subs` at round `r`:
  let Inv (r : ℕ) (cur : List (List ℕ)) : Prop :=
    (∀ S ∈ cur,
      S.Nodup ∧ S ≠ [] ∧ (∀ v ∈ S, v < D.length) ∧
      (edgeListGraph D S (inducedEdges S mst)).IsTree ∧
      HasBottleneckCutProp D S (inducedEdges S mst) ∧
      (∃ kS, 1 ≤ kS ∧ kS ≤ k ∧
        ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ S)).length = kS) ∧
      (∀ e ∈ inducedEdges S mst, ∀ a ∈ S, ∀ b < D.length, b ∉ S →
        matGet D e.1 e.2 ≤ matGet D a b)) ∧
    (∀ v < D.length, ∃! i : Fin cur.length, v ∈ cur[i]) ∧
    (cur.map fun S => ((tuples.headD []).filter fun v => decide (v ∈ S)).length).sum = k ∧
    ((∀ S ∈ cur, dbstCanSplit D mst tuples S = false) ∨ r + 1 ≤ cur.length)
  have hInv : ∀ r, Inv r ((dbstSplitStep D mst tuples)^[r] [List.range D.length]) := by
    intro r
    induction r with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, Inv]
      refine ⟨?_, ?_, ?_, Or.inr (by simp)⟩
      · intro S hS
        rw [List.mem_singleton] at hS; subst hS
        have hind : inducedEdges (List.range D.length) mst = mst :=
          List.filter_eq_self.mpr fun e he => by
            have := hmst_in e he; simp [this.1, this.2.1]
        rw [hind]
        refine ⟨List.nodup_range, hVne, hVb, hmst_tree, hmst_cut, ⟨k, hk1, le_rfl, fun A hA => ?_⟩,
          fun _ _ _ _ b hb hnot => absurd (List.mem_range.mpr hb) hnot⟩
        rw [List.filter_eq_self.mpr fun v hv =>
          decide_eq_true (List.mem_range.mpr ((hTup A hA).2.2 v hv))]
        exact (hTup A hA).1
      · intro v hv
        refine ⟨⟨0, by simp⟩, by simp [hv], fun j _ =>
          Fin.ext (by have hj := j.2; simp only [List.length_singleton] at hj; dsimp only; omega)⟩
      · simp only [List.map_singleton, List.sum_singleton]
        rw [List.filter_eq_self.mpr fun v hv =>
          decide_eq_true (List.mem_range.mpr ((hTup _ hhd_mem).2.2 v hv))]
        exact hhd_len
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      set cur := (dbstSplitStep D mst tuples)^[r] [List.range D.length]
      obtain ⟨hblocks, hpart, hsum, hprog⟩ := ih
      dsimp only [Inv, dbstSplitStep]
      cases hf : cur.find? fun S => dbstCanSplit D mst tuples S with
      | none =>
        simp only [Option.elim_none]
        refine ⟨hblocks, hpart, hsum, Or.inl fun S hS => ?_⟩
        exact Bool.eq_false_iff.mpr (by simpa using List.find?_eq_none.mp hf S hS)
      | some S =>
        simp only [Option.elim_some]
        have hS_mem : S ∈ cur := List.mem_of_find?_eq_some hf
        have hS_can : dbstCanSplit D mst tuples S = true :=
          List.find?_some (p := fun T => dbstCanSplit D mst tuples T) hf
        obtain ⟨hSnd, hSne, hSb, hST, hScut, ⟨kS, hkS1, hkSk, hSkS⟩, hSglob⟩ := hblocks S hS_mem
        set E := inducedEdges S mst
        have hEne : E ≠ [] := by
          intro hE0
          have hE0' : inducedEdges S mst = [] := hE0
          simp only [dbstCanSplit, hE0', List.isEmpty_nil, ↓reduceIte,
            Bool.false_eq_true] at hS_can
        have hE_in : ∀ x ∈ E, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 := fun x hx => by
          obtain ⟨hxM, hx1, hx2⟩ := mem_inducedEdges.mp hx
          exact ⟨hx1, hx2, Nat.ne_of_lt (hmst_in x hxM).2.2⟩
        set e := longestEdgeOf D E
        obtain ⟨heE, he_max⟩ := longestEdgeOf_spec D hEne
        obtain ⟨hLnd, hRnd, hLsub, hRsub, hLRcov, hLRdisj, he1L, he2R, hELin, hERin,
          hLT, hRT, hLcut, hRcut, hLRcross⟩ := treeCut_spec hSnd hSb hE_in hST hScut heE
        set L := dbstCutLeft D mst S
        set S₁ := (List.range D.length).filter fun v => decide (v ∈ S) && decide (v ∈ L)
        set S₂ := (List.range D.length).filter fun v => decide (v ∈ S) && !decide (v ∈ S₁)
        have hS1_iff : ∀ v, v ∈ S₁ ↔ v ∈ L := fun v => by
          simp only [S₁, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h => h.2.2, fun h => ⟨hSb v (hLsub v h), hLsub v h, h⟩⟩
        have hS2_iff : ∀ v, v ∈ S₂ ↔ v ∈ S.filter fun u => !decide (u ∈ L) := fun v => by
          simp only [S₂, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not, hS1_iff]
          exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hSb v h.1, h.1, h.2⟩⟩
        have hS1_nd : S₁.Nodup := List.nodup_range.filter _
        have hS2_nd : S₂.Nodup := List.nodup_range.filter _
        have hS1_ne : S₁ ≠ [] := by
          intro h; have := (hS1_iff e.1).mpr he1L; rw [h] at this; simp at this
        have hS2_ne : S₂ ≠ [] := by
          intro h; have := (hS2_iff e.2).mpr he2R; rw [h] at this; simp at this
        have hS1_b : ∀ v ∈ S₁, v < D.length := fun v hv => hSb v (hLsub v ((hS1_iff v).mp hv))
        have hS2_b : ∀ v ∈ S₂, v < D.length := fun v hv => hSb v (hRsub v ((hS2_iff v).mp hv))
        have hind_eq : ∀ (A B : List ℕ), (∀ v, v ∈ A ↔ v ∈ B) →
            inducedEdges A mst = inducedEdges B mst := fun A B hiff =>
          inducedEdges_congr hiff
        have hind_sub : ∀ (A : List ℕ), (∀ v ∈ A, v ∈ S) →
            inducedEdges A mst = inducedEdges A E := fun A hA =>
          (inducedEdges_inducedEdges_of_subset hA).symm
        have hE1_eq : inducedEdges S₁ mst = inducedEdges L E := by
          rw [hind_sub S₁ (fun v hv => hLsub v ((hS1_iff v).mp hv))]
          exact inducedEdges_congr hS1_iff
        have hE2_eq : inducedEdges S₂ mst = inducedEdges (S.filter fun u => !decide (u ∈ L)) E := by
          rw [hind_sub S₂ (fun v hv => hRsub v ((hS2_iff v).mp hv))]
          exact inducedEdges_congr hS2_iff
        have hT1 := tree_and_cut_of_mem_iff (fun v => (hS1_iff v).symm) hLT hLcut
        have hT2 := tree_and_cut_of_mem_iff (fun v => (hS2_iff v).symm) hRT hRcut
        -- Tuple counts on `S₁` and `S₂`:
        have hcan' : 0 < ((tuples.headD []).filter fun v => decide (v ∈ L)).length ∧
            ((tuples.headD []).filter fun v => decide (v ∈ L)).length < kS ∧
            ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ L)).length =
              ((tuples.headD []).filter fun v => decide (v ∈ L)).length := by
          have hne_b : (inducedEdges S mst).isEmpty = false := List.isEmpty_eq_false_iff.mpr hEne
          simp only [dbstCanSplit, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq, allTupleCountEq, List.all_eq_true] at hS_can
          have hkS_eq : ((tuples.headD []).filter fun v => decide (v ∈ S)).length = kS :=
            hSkS _ hhd_mem
          rw [hkS_eq] at hS_can
          exact ⟨hS_can.1.1, hS_can.1.2, hS_can.2⟩
        set k₁ := ((tuples.headD []).filter fun v => decide (v ∈ L)).length
        have hS1_k : ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ S₁)).length = k₁ := fun A hA => by
          have hflt : A.filter (fun v => decide (v ∈ S₁)) = A.filter (fun v => decide (v ∈ L)) :=
            List.filter_congr fun v _ => by simp [hS1_iff]
          rw [hflt]; exact hcan'.2.2 A hA
        have hS2_k : ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ S₂)).length = kS - k₁ := by
          intro A hA
          have hA_S := hSkS A hA
          have hA_S1 := hS1_k A hA
          have hpart_A : (A.filter fun v => decide (v ∈ S₁)).length +
              (A.filter fun v => decide (v ∈ S₂)).length =
              (A.filter fun v => decide (v ∈ S)).length := by
            have h1 : A.filter (fun v => decide (v ∈ S₁)) =
                (A.filter fun v => decide (v ∈ S)).filter fun v => decide (v ∈ S₁) := by
              rw [List.filter_filter]
              exact List.filter_congr fun v _ => by
                by_cases hv : v ∈ S₁
                · simp [hv, hLsub v ((hS1_iff v).mp hv)]
                · simp [hv]
            have h2 : A.filter (fun v => decide (v ∈ S₂)) =
                (A.filter fun v => decide (v ∈ S)).filter fun v => !decide (v ∈ S₁) := by
              rw [List.filter_filter]
              exact List.filter_congr fun v _ => by
                by_cases hvS : v ∈ S <;> by_cases hv1 : v ∈ S₁
                · simp [S₂, hvS, hv1, List.mem_filter, List.mem_range]
                · simp [S₂, hvS, hv1, List.mem_filter, List.mem_range, hSb v hvS]
                · simp [S₂, hvS, hv1, List.mem_filter, List.mem_range]
                · simp [S₂, hvS, hv1, List.mem_filter, List.mem_range]
            rw [h1, h2]
            exact length_filter_add_not _ _
          omega
        -- Global cut bounds for `S₁` and `S₂`:
        have hS1_glob : ∀ x ∈ inducedEdges S₁ mst, ∀ a ∈ S₁, ∀ b < D.length, b ∉ S₁ →
            matGet D x.1 x.2 ≤ matGet D a b := by
          intro x hx a ha b hb hb_not
          rw [hE1_eq] at hx
          have hxE : x ∈ E := (hELin x hx).1
          have hxe : matGet D x.1 x.2 ≤ matGet D e.1 e.2 := he_max x hxE
          by_cases hbS : b ∈ S
          · have hbR : b ∈ S.filter fun u => !decide (u ∈ L) :=
              List.mem_filter.mpr
                ⟨hbS, by simp [show b ∉ L from fun h => hb_not ((hS1_iff b).mpr h)]⟩
            exact hxe.trans (hLRcross a ((hS1_iff a).mp ha) b hbR)
          · exact hxe.trans (hSglob e heE a (hLsub a ((hS1_iff a).mp ha)) b hb hbS)
        have hS2_glob : ∀ x ∈ inducedEdges S₂ mst, ∀ a ∈ S₂, ∀ b < D.length, b ∉ S₂ →
            matGet D x.1 x.2 ≤ matGet D a b := by
          intro x hx a ha b hb hb_not
          rw [hE2_eq] at hx
          have hxE : x ∈ E := (hERin x hx).1
          have hxe : matGet D x.1 x.2 ≤ matGet D e.1 e.2 := he_max x hxE
          by_cases hbS : b ∈ S
          · have hbL : b ∈ L := by
              rcases hLRcov b hbS with h | h
              · exact h
              · exact absurd ((hS2_iff b).mpr h) hb_not
            have hsym : matGet D b a = matGet D a b := hK.isMetric.symm b hb a (hS2_b a ha)
            exact hxe.trans (hsym ▸ hLRcross b hbL a ((hS2_iff a).mp ha))
          · exact hxe.trans (hSglob e heE a (hRsub a ((hS2_iff a).mp ha)) b hb hbS)
        -- `cur` is `Nodup` (since all blocks are nonempty and pairwise disjoint!).
        have hcur_nd : cur.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hEq
          have hi_ne := (hblocks cur[i] (List.getElem_mem i.2)).2.1
          obtain ⟨v, _, hv⟩ := List.exists_cons_of_ne_nil hi_ne
          have hvi : v ∈ cur[i] := hv ▸ List.mem_cons_self
          have hvj : v ∈ cur[j] := by
            have hEq' : cur[i] = cur[j] := hEq
            exact hEq' ▸ hvi
          have hvlt := (hblocks cur[i] (List.getElem_mem i.2)).2.2.1 v hvi
          obtain ⟨_, _, hu⟩ := hpart v hvlt
          exact (hu i hvi).trans (hu j hvj).symm
        set rest := cur.filter fun T => !decide (T = S)
        have hrest_perm : cur.Perm (S :: rest) := by
          have hfilt : cur.filter (fun T => decide (T = S)) = [S] := by
            have hnd_f : (cur.filter fun T => decide (T = S)).Nodup := hcur_nd.filter _
            have hmem_f : ∀ T, T ∈ cur.filter (fun T => decide (T = S)) ↔ T = S := fun T => by
              simp only [List.mem_filter, decide_eq_true_eq]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hS_mem, h⟩⟩
            cases hfl : cur.filter fun T => decide (T = S) with
            | nil => have := (hmem_f S).mpr rfl; rw [hfl] at this; simp at this
            | cons a t =>
              have ha : a = S := (hmem_f a).mp (hfl ▸ List.mem_cons_self)
              subst ha
              cases t with
              | nil => rfl
              | cons b _ =>
                have hb : b = a := (hmem_f b).mp (hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                rw [hfl, List.nodup_cons] at hnd_f
                exact absurd (hb ▸ List.mem_cons_self) hnd_f.1
          have h1 := perm_filter_append_not cur (fun T => decide (T = S))
          rw [hfilt, List.singleton_append] at h1
          exact h1
        have hlen_next : (S₁ :: S₂ :: rest).length = cur.length + 1 := by
          have := hrest_perm.length_eq; simp at this ⊢; omega
        change Inv (r + 1) (S₁ :: S₂ :: rest)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro T hT
          simp only [List.mem_cons] at hT
          rcases hT with rfl | rfl | hTr
          · exact ⟨hS1_nd, hS1_ne, hS1_b, hE1_eq ▸ hT1.1, hE1_eq ▸ hT1.2,
              ⟨k₁, hcan'.1, by omega, hS1_k⟩, hS1_glob⟩
          · exact ⟨hS2_nd, hS2_ne, hS2_b, hE2_eq ▸ hT2.1, hE2_eq ▸ hT2.2,
              ⟨kS - k₁, by omega, by omega, hS2_k⟩, hS2_glob⟩
          · exact hblocks T (List.mem_filter.mp hTr).1
        · intro v hv
          obtain ⟨i0, hv_i0, hu_i0⟩ := hpart v hv
          by_cases hvS : v ∈ S
          · rcases hLRcov v hvS with hvL | hvR
            · refine ⟨⟨0, by simp⟩, (hS1_iff v).mpr hvL, fun j hj => ?_⟩
              cases j with | mk jn hjn =>
              cases jn with
              | zero => rfl
              | succ jn' =>
                cases jn' with
                | zero =>
                  have := (hS2_iff v).mp (by simpa using hj)
                  exact absurd ⟨hvL, this⟩ (hLRdisj v)
                | succ jn'' =>
                  have hT_mem : rest[jn'']'(by simp at hjn; omega) ∈ rest := List.getElem_mem _
                  have hT_cur : rest[jn'']'(by simp at hjn; omega) ∈ cur :=
                    (List.mem_filter.mp hT_mem).1
                  have hT_ne : rest[jn'']'(by simp at hjn; omega) ≠ S := by
                    have := (List.mem_filter.mp hT_mem).2; simpa using this
                  obtain ⟨j0, hj0, hEqj⟩ := List.getElem_of_mem hT_cur
                  obtain ⟨iS, hiS, hEqS⟩ := List.getElem_of_mem hS_mem
                  have hvj0 : v ∈ cur[j0] := by simpa [hEqj] using hj
                  have hviS : v ∈ cur[iS] := hEqS.symm ▸ hvS
                  have hidx := (hu_i0 ⟨j0, hj0⟩ hvj0).trans (hu_i0 ⟨iS, hiS⟩ hviS).symm
                  exact absurd
                    (hEqj.symm.trans ((congrArg (fun idx : Fin cur.length => cur[idx]) hidx).trans
                      hEqS))
                    hT_ne
            · refine ⟨⟨1, by simp⟩, (hS2_iff v).mpr hvR, fun j hj => ?_⟩
              cases j with | mk jn hjn =>
              cases jn with
              | zero =>
                have := (hS1_iff v).mp (by simpa using hj)
                exact absurd ⟨this, hvR⟩ (hLRdisj v)
              | succ jn' =>
                cases jn' with
                | zero => rfl
                | succ jn'' =>
                  have hT_mem : rest[jn'']'(by simp at hjn; omega) ∈ rest := List.getElem_mem _
                  have hT_cur : rest[jn'']'(by simp at hjn; omega) ∈ cur :=
                    (List.mem_filter.mp hT_mem).1
                  have hT_ne : rest[jn'']'(by simp at hjn; omega) ≠ S := by
                    have := (List.mem_filter.mp hT_mem).2; simpa using this
                  obtain ⟨j0, hj0, hEqj⟩ := List.getElem_of_mem hT_cur
                  obtain ⟨iS, hiS, hEqS⟩ := List.getElem_of_mem hS_mem
                  have hvj0 : v ∈ cur[j0] := by simpa [hEqj] using hj
                  have hviS : v ∈ cur[iS] := hEqS.symm ▸ hvS
                  have hidx := (hu_i0 ⟨j0, hj0⟩ hvj0).trans (hu_i0 ⟨iS, hiS⟩ hviS).symm
                  exact absurd
                    (hEqj.symm.trans ((congrArg (fun idx : Fin cur.length => cur[idx]) hidx).trans
                      hEqS))
                    hT_ne
          · have hneS : cur[i0] ≠ S := fun h => hvS (h ▸ hv_i0)
            have hmem_r : cur[i0] ∈ rest :=
              List.mem_filter.mpr ⟨List.getElem_mem i0.2, by
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hneS⟩
            obtain ⟨j0, hj0, hEqj⟩ := List.getElem_of_mem hmem_r
            refine ⟨⟨j0 + 2, by simp; omega⟩, by simpa [hEqj] using hv_i0, fun j hj => ?_⟩
            cases j with | mk jn hjn =>
            cases jn with
            | zero => exact absurd (hLsub v ((hS1_iff v).mp (by simpa using hj))) hvS
            | succ jn' =>
              cases jn' with
              | zero => exact absurd (hRsub v ((hS2_iff v).mp (by simpa using hj))) hvS
              | succ jn'' =>
                have hT_cur : rest[jn'']'(by simp at hjn; omega) ∈ cur :=
                  (List.mem_filter.mp (List.getElem_mem _)).1
                obtain ⟨i1, hi1, hEqi1⟩ := List.getElem_of_mem hT_cur
                have hvi1 : v ∈ cur[i1] := by simpa [hEqi1] using hj
                have hi1_eq : (⟨i1, hi1⟩ : Fin cur.length) = i0 := hu_i0 ⟨i1, hi1⟩ hvi1
                have hrest_eq : rest[jn'']'(by simp at hjn; omega) = rest[j0]'hj0 := by
                  rw [← hEqi1, hEqj]; exact congrArg (fun idx : Fin cur.length => cur[idx]) hi1_eq
                have hnd_r : rest.Nodup := hcur_nd.filter _
                have hidx_eq := (List.nodup_iff_injective_getElem.mp hnd_r)
                  (a₁ := ⟨jn'', by simp at hjn; omega⟩) (a₂ := ⟨j0, hj0⟩) hrest_eq
                have hval : jn'' = j0 := congrArg Fin.val hidx_eq
                exact Fin.ext (by dsimp only; omega)
        · have hsum_perm :
              (cur.map fun T => ((tuples.headD []).filter fun v => decide (v ∈ T)).length).sum =
              ((S :: rest).map fun T =>
                ((tuples.headD []).filter fun v => decide (v ∈ T)).length).sum :=
            (hrest_perm.map _).sum_eq
          rw [hsum_perm, List.map_cons, List.sum_cons] at hsum
          simp only [List.map_cons, List.sum_cons]
          have h0 := hSkS _ hhd_mem
          have h1 := hS1_k _ hhd_mem
          have h2 := hS2_k _ hhd_mem
          omega
        · rcases hprog with hall | hlen
          · exact absurd hS_can (by rw [hall S hS_mem]; decide)
          · right; omega
  have hfinal : Inv k subs := by
    dsimp only [subs, dbstFinalSubs]
    rw [hhd_len]
    exact hInv k
  obtain ⟨hblocks, hpart, hsum, hprog⟩ := hfinal
  have hunsplittable : ∀ S ∈ subs, dbstCanSplit D mst tuples S = false := by
    rcases hprog with h | hlen
    · exact h
    · exfalso
      have hlen_le : subs.length ≤ k := by
        have hge1 : ∀ S ∈ subs, 1 ≤ ((tuples.headD []).filter fun v => decide (v ∈ S)).length := by
          intro S hS
          obtain ⟨_, _, _, _, _, ⟨kS, hkS1, _, hSkS⟩, _⟩ := hblocks S hS
          rw [hSkS _ hhd_mem]; exact hkS1
        have hsum_ge : ∀ (L : List (List ℕ)),
            (∀ S ∈ L, 1 ≤ ((tuples.headD []).filter fun v => decide (v ∈ S)).length) →
            L.length ≤
              (L.map fun S => ((tuples.headD []).filter fun v => decide (v ∈ S)).length).sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a t ih =>
            intro h
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have h1 := h a List.mem_cons_self
            have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
            omega
        have := hsum_ge subs hge1
        omega
      omega
  refine ⟨fun S hS => ?_, hpart, hsum⟩
  obtain ⟨hSnd, hSne, hSb, hST, hScut, hkS, hSglob⟩ := hblocks S hS
  exact ⟨hSnd, hSne, hSb, hST, hScut, hkS, hSglob, hunsplittable S hS⟩

/-- Specification of `dbstFinalSubs` on any valid metric $k$-DBST instance: partitions `range |D|`
into unsplittable subtrees whose induced MST edges all have weight `≤ pbstOutputBottleneckNat D opt`
for every feasible $k$-DBST solution `opt`. -/
theorem dbstFinalSubs_spec {k : ℕ} {D : List (List ℕ)} {tuples : List (List ℕ)}
    (hinst : IsEncodedMetricDBSTInstance k D tuples) :
    let mst := kruskalMST D (List.range D.length)
    let subs := dbstFinalSubs D mst tuples
    (∀ S ∈ subs,
      S.Nodup ∧ S ≠ [] ∧ (∀ v ∈ S, v < D.length) ∧
      (edgeListGraph D S (inducedEdges S mst)).IsTree ∧
      HasBottleneckCutProp D S (inducedEdges S mst) ∧
      (∃ kS, 1 ≤ kS ∧ kS ≤ k ∧
        ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ S)).length = kS) ∧
      (∀ parts, IsFeasibleEncodedDBST k D tuples parts →
        ∀ e ∈ inducedEdges S mst, matGet D e.1 e.2 ≤ pbstOutputBottleneckNat D parts)) ∧
    (∀ v < D.length, ∃! i : Fin subs.length, v ∈ subs[i]) ∧
    (subs.map fun S => ((tuples.headD []).filter fun v => decide (v ∈ S)).length).sum = k := by
  intro mst subs
  obtain ⟨hK, hk1, htn1, hTup, hPart⟩ := isEncodedMetricDBSTInstance_iff.mp hinst
  have hhd_mem : tuples.headD [] ∈ tuples := by
    cases h : tuples with
    | nil => rw [h] at htn1; simp at htn1
    | cons A0 _ => simp
  have hVb : ∀ v ∈ List.range D.length, v < D.length := fun v hv => List.mem_range.mp hv
  have hmst_in : ∀ e ∈ mst, e.1 ∈ List.range D.length ∧ e.2 ∈ List.range D.length ∧ e.1 < e.2 :=
    fun _ he => kruskalMST_mem_verts hVb he
  obtain ⟨hblocks, hpart, hsum⟩ := dbstFinalSubs_inv hinst
  refine ⟨fun S hS => ?_, hpart, hsum⟩
  obtain ⟨hSnd, hSne, hSb, hST, hScut, ⟨kS, hkS1, hkSk, hSkS⟩, hSglob, hSunspl⟩ := hblocks S hS
  refine ⟨hSnd, hSne, hSb, hST, hScut, ⟨kS, hkS1, hkSk, hSkS⟩, fun parts hfeas => ?_⟩
  set E := inducedEdges S mst
  by_cases hE0 : E = []
  · intro e he; rw [hE0] at he; simp at he
  · set e := longestEdgeOf D E
    obtain ⟨heE, he_max⟩ := longestEdgeOf_spec D hE0
    have hE_in : ∀ x ∈ E, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 := fun x hx => by
      obtain ⟨hxM, hx1, hx2⟩ := mem_inducedEdges.mp hx
      exact ⟨hx1, hx2, Nat.ne_of_lt (hmst_in x hxM).2.2⟩
    obtain ⟨_, _, hLsub, hRsub, _, hLRdisj, he1L, he2R, _, _, _, _, _, _, hLRcross⟩ :=
      treeCut_spec hSnd hSb hE_in hST hScut heE
    set L := dbstCutLeft D mst S
    have hcross_opt : ∃ c : Fin parts.length, ∃ a b : selectedVerts D parts[c].1,
        (edgeListGraph D parts[c].1 parts[c].2).Adj a b ∧ a.1.1 ∈ L ∧ b.1.1 ∉ L := by
      obtain ⟨hplen, hptree, hpdisj, hphit⟩ := isFeasibleEncodedDBST_iff.mp hfeas
      by_contra hno
      push Not at hno
      have htree_pure : ∀ c : Fin parts.length,
          (∀ x : selectedVerts D parts[c].1, x.1.1 ∈ L) ∨
          (∀ x : selectedVerts D parts[c].1, x.1.1 ∉ L) := by
        intro c
        obtain ⟨x0⟩ := (hptree c).1.nonempty
        by_cases hx0 : x0.1.1 ∈ L
        · left; intro y
          obtain ⟨w⟩ := (hptree c).1 x0 y
          have hstay : ∀ {u v : selectedVerts D parts[c].1}
              (q : (edgeListGraph D parts[c].1 parts[c].2).Walk u v), u.1.1 ∈ L → v.1.1 ∈ L := by
            intro u v q
            induction q with
            | nil => exact id
            | @cons u₁ v₁ _ huv _ ih => exact fun hu => ih (hno c u₁ v₁ huv hu)
          exact hstay w hx0
        · right; intro y hy
          obtain ⟨w⟩ := (hptree c).1 y x0
          have hstay : ∀ {u v : selectedVerts D parts[c].1}
              (q : (edgeListGraph D parts[c].1 parts[c].2).Walk u v), u.1.1 ∈ L → v.1.1 ∈ L := by
            intro u v q
            induction q with
            | nil => exact id
            | @cons u₁ v₁ _ huv _ ih => exact fun hu => ih (hno c u₁ v₁ huv hu)
          exact hx0 (hstay w hy)
      classical
      let inL : Finset (Fin parts.length) :=
        Finset.univ.filter fun c => ∀ x : selectedVerts D parts[c].1, x.1.1 ∈ L
      have hcount_eq : ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ L)).length = inL.card := by
        intro A hA
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hA
        have hAnd := (hTup _ hA).2.1
        have hex_c : ∀ v (hvA : v ∈ tuples[idx]),
            ∃ c : Fin parts.length,
              (⟨v, (hTup _ hA).2.2 v hvA⟩ : Fin D.length) ∈ selectedVerts D parts[c].1 := by
          intro v hvA
          let pick : Fin parts.length → Fin D.length := fun c => (hphit c ⟨idx, hidx⟩).choose
          have hpick_mem : ∀ c,
              pick c ∈ selectedVerts D parts[c].1 ∧ (pick c : ℕ) ∈ tuples[idx] :=
            fun c => (hphit c ⟨idx, hidx⟩).choose_spec.1
          have hpick_inj : Function.Injective pick := by
            intro c₁ c₂ hEq
            by_contra hne
            exact Finset.disjoint_left.mp (hpdisj hne)
              (hpick_mem c₁).1 (hEq ▸ (hpick_mem c₂).1)
          have hsub : Finset.univ.image (fun c => (pick c : ℕ)) ⊆ tuples[idx].toFinset := by
            intro x hx; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
            exact List.mem_toFinset.mpr (hpick_mem c).2
          have hcard_eq : (Finset.univ.image (fun c => (pick c : ℕ))).card =
              tuples[idx].toFinset.card := by
            rw [Finset.card_image_of_injective _ (fun a b h => hpick_inj (Fin.ext h)),
              Finset.card_univ, Fintype.card_fin, hplen, List.toFinset_card_of_nodup hAnd,
              (hTup _ hA).1]
          have heq_set := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hv_img : v ∈ Finset.univ.image (fun c => (pick c : ℕ)) :=
            heq_set ▸ List.mem_toFinset.mpr hvA
          obtain ⟨c, _, hcEq⟩ := Finset.mem_image.mp hv_img
          have hxEq : (⟨v, (hTup _ hA).2.2 v hvA⟩ : Fin D.length) = pick c := Fin.ext hcEq.symm
          exact ⟨c, hxEq.symm ▸ (hpick_mem c).1⟩
        rw [← List.toFinset_card_of_nodup (hAnd.filter _)]
        refine Finset.card_bij
          (fun v hv => (hex_c v (List.mem_filter.mp (List.mem_toFinset.mp hv)).1).choose)
          (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ hEq => ?_) (fun c hc => ?_)
        · simp only [inL, Finset.mem_filter, Finset.mem_univ, true_and]
          have hvm := List.mem_filter.mp (List.mem_toFinset.mp hv)
          have hspec := (hex_c v hvm.1).choose_spec
          rcases htree_pure _ with h | h
          · exact h
          · exact absurd (of_decide_eq_true hvm.2)
              (h ⟨⟨v, (hTup _ hA).2.2 v hvm.1⟩, hspec⟩)
        · have h1 := List.mem_filter.mp (List.mem_toFinset.mp hv₁)
          have h2 := List.mem_filter.mp (List.mem_toFinset.mp hv₂)
          have hs1 := (hex_c v₁ h1.1).choose_spec
          have hs2 := (hex_c v₂ h2.1).choose_spec
          rw [← hEq] at hs2
          have hu1 := (hphit _ ⟨idx, hidx⟩).choose_spec.2
            ⟨v₁, (hTup _ hA).2.2 v₁ h1.1⟩ ⟨hs1, h1.1⟩
          have hu2 := (hphit _ ⟨idx, hidx⟩).choose_spec.2
            ⟨v₂, (hTup _ hA).2.2 v₂ h2.1⟩ ⟨hs2, h2.1⟩
          exact congrArg Fin.val (hu1.trans hu2.symm)
        · obtain ⟨x, ⟨hxV, hxA⟩, _⟩ := hphit c ⟨idx, hidx⟩
          have hxL : (x : ℕ) ∈ L := (Finset.mem_filter.mp hc).2 ⟨x, hxV⟩
          refine ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hxA, decide_eq_true hxL⟩), ?_⟩
          have hspec := (hex_c x.1 hxA).choose_spec
          by_contra hne
          exact Finset.disjoint_left.mp (hpdisj hne) hspec hxV
      have hm_pos : 0 < inL.card := by
        obtain ⟨i1, hi1, _⟩ := hPart e.1 (hSb e.1 (hLsub e.1 he1L))
        have hmem_f : e.1 ∈ tuples[i1].filter fun v => decide (v ∈ L) :=
          List.mem_filter.mpr ⟨hi1, decide_eq_true he1L⟩
        have hpos := List.length_pos_of_mem hmem_f
        have hc1 : (tuples[i1].filter fun v => decide (v ∈ L)).length = inL.card :=
          hcount_eq tuples[i1] (List.getElem_mem i1.2)
        omega
      have hm_lt : inL.card < kS := by
        obtain ⟨i2, hi2, _⟩ := hPart e.2 (hSb e.2 (hRsub e.2 he2R))
        have hsub_f : (tuples[i2].filter fun v => decide (v ∈ L)).toFinset ⊂
            (tuples[i2].filter fun v => decide (v ∈ S)).toFinset := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun hEq => ?_⟩
          · rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
            exact ⟨hx.1, hLsub x hx.2⟩
          · have he2_in : e.2 ∈ (tuples[i2].filter fun v => decide (v ∈ S)).toFinset :=
              List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi2, decide_eq_true (hRsub e.2 he2R)⟩)
            rw [← hEq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he2_in
            exact hLRdisj e.2 ⟨he2_in.2, he2R⟩
        have hnd2 : tuples[i2].Nodup := (hTup tuples[i2] (List.getElem_mem i2.2)).2.1
        have hlt := Finset.card_lt_card hsub_f
        have hcard1 : (tuples[i2].filter fun v => decide (v ∈ L)).toFinset.card = inL.card := by
          rw [List.toFinset_card_of_nodup (hnd2.filter _)]
          exact hcount_eq tuples[i2] (List.getElem_mem i2.2)
        have hcard2 : (tuples[i2].filter fun v => decide (v ∈ S)).toFinset.card = kS := by
          rw [List.toFinset_card_of_nodup (hnd2.filter _)]
          exact hSkS tuples[i2] (List.getElem_mem i2.2)
        omega
      have hcan_true : dbstCanSplit D mst tuples S = true := by
        have hne_b : (inducedEdges S mst).isEmpty = false := List.isEmpty_eq_false_iff.mpr hE0
        simp only [dbstCanSplit, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq, allTupleCountEq, List.all_eq_true]
        rw [hSkS _ hhd_mem, hcount_eq _ hhd_mem]
        exact ⟨⟨hm_pos, hm_lt⟩, fun A hA => hcount_eq A hA⟩
      rw [hSunspl] at hcan_true
      simp at hcan_true
    obtain ⟨c, a, b, hab, haL, hb_not⟩ := hcross_opt
    have he_le_ab : matGet D e.1 e.2 ≤ matGet D a.1.1 b.1.1 := by
      by_cases hbS : b.1.1 ∈ S
      · have hbR : b.1.1 ∈ S.filter fun u => !decide (u ∈ L) :=
          List.mem_filter.mpr ⟨hbS, by simp [hb_not]⟩
        exact hLRcross a.1.1 haL b.1.1 hbR
      · exact hSglob e heE a.1.1 (hLsub a.1.1 haL) b.1.1 b.1.2 hbS
    have hab_le_opt : matGet D a.1.1 b.1.1 ≤ pbstOutputBottleneckNat D parts := by
      have h1 := pbstOutputBottleneckNat_le_iff.mp (le_refl (pbstOutputBottleneckNat D parts)) c
      exact graphBottleneckNat_le_iff.mp h1 a b hab
    intro x hx
    exact (he_max x hx).trans (he_le_ab.trans hab_le_opt)

end Papers.arxiv_2111_05780

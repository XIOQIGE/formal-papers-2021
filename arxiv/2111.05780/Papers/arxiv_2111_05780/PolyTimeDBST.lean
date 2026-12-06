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

public import Papers.arxiv_2111_05780.KonigLabeling
public import Papers.arxiv_2111_05780.PolyTimeDBSTSplit

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time $(3k-2)$-Approximation Algorithm for Metric $k$-DBST (Theorem 3)

This module gives a machine-checked uniform multi-tape Turing-machine polynomial-time
(`ComputableInPolyTime`) $(3k-2)$-approximation algorithm for the metric $k$-disjoint bottleneck
spanning tree problem (**Theorem 3**, `main.tex:188-254`), including the
Section 2.1 $4$-approximation for metric $2$-DBST (`3 * 2 - 2 = 4`):

* `dbstPeelBuckets`: bottom-up `k`-bucket peeling via descending-depth sorting of minimum heavy
  subtrees.
* `dbstSolveSub`: invokes `commonPartitionLabeling` (**Theorem 2**, `KonigLabeling.lean`) on each
  unsplittable MST block and links color-`c` vertices across parent buckets.
* `polyDBSTApprox`, `computableInPolyTime_polyDBSTApprox`: uniform polynomial-time algorithm.
* `exists_polytime_kDBST_approx` (**Theorem 3**) and `exists_polytime_twoDBST_approx` (Section 2.1).
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Phase 2 & 3: Bucket peeling, König coloring, and tree construction -/

/-- One peeling round producing a `kS`-vertex bucket `(B, v)` from `rem` using descending-depth
sorting of the minimum heavy subtree `bfsSubtree tbl rem v`. -/
@[expose] def dbstPeelStep (tbl : List ((ℕ × ℕ) × ℕ)) (kS : ℕ)
    (st : List ℕ × List (List ℕ × ℕ)) : List ℕ × List (List ℕ × ℕ) :=
  let rem := filterMemList (bfsVerts tbl) st.1
  let v := bfsPickMinHeavy tbl rem kS
  let sub := (bfsSubtree tbl rem v).insertionSort fun a b => bfsDepth tbl b ≤ bfsDepth tbl a
  let B := sub.take kS
  let rem' := rem.filter fun u => !decide (u ∈ B)
  (rem', (B, v) :: st.2)

/-- Peel `n` buckets `(B, rep)` from `tbl` of size `kS`. -/
@[expose] def dbstPeelBuckets (tbl : List ((ℕ × ℕ) × ℕ)) (kS n : ℕ) : List (List ℕ × ℕ) :=
  ((dbstPeelStep tbl kS)^[n] (bfsVerts tbl, [])).2

/-- Unique vertex of bucket `B` assigned color `c` in `lab` (defaulting to `0`). -/
@[expose] def dbstColorVert (lab : List (ℕ × ℕ)) (B : List ℕ) (c : ℕ) : ℕ :=
  (B.filter fun x => decide ((x, c) ∈ lab)).headD 0

/-- Bucket in `bLists` containing `x` (defaulting to `[]`). -/
@[expose] def dbstBucketOf (bLists : List (List ℕ)) (x : ℕ) : List ℕ :=
  (bLists.find? fun B => decide (x ∈ B)).getD []

/-- Construct the color-`c` spanning tree `(verts, edges)` from `bPairs` and `lab`. -/
@[expose] def dbstColorTree (tbl : List ((ℕ × ℕ) × ℕ)) (bPairs : List (List ℕ × ℕ))
    (lab : List (ℕ × ℕ)) (r c : ℕ) : List ℕ × List (ℕ × ℕ) :=
  let bLists := bPairs.map Prod.fst
  let verts := bLists.map fun B => dbstColorVert lab B c
  let edges := (bPairs.filter fun bp => !decide (r ∈ bp.1)).map fun bp =>
    let a := dbstColorVert lab bp.1 c
    let anc := if decide (bp.2 ∈ bp.1) then bfsParent tbl bp.2 else bp.2
    (a, dbstColorVert lab (dbstBucketOf bLists anc) c)
  (verts, edges)

/-- Solve one unsplittable MST vertex block `S`, returning `kS` disjoint spanning trees. -/
@[expose] def dbstSolveSub (mst : List (ℕ × ℕ)) (tuples : List (List ℕ)) (S : List ℕ) :
    List (List ℕ × List (ℕ × ℕ)) :=
  let E := inducedEdges S mst
  let tuplesS := gbstRestrictClusters tuples S
  let kS := (tuplesS.headD []).length
  if decide (kS ≤ 1) then [(S, E)]
  else
    let r := S.headD 0
    let tbl := bfsTable S E r
    let bPairs := dbstPeelBuckets tbl kS tuples.length
    let lab := commonPartitionLabeling (tuplesS, bPairs.map Prod.fst)
    (List.range kS).map fun c => dbstColorTree tbl bPairs lab r c

/-- Full uniform polynomial-time $(3k-2)$-approximation algorithm for metric $k$-DBST. -/
@[expose] def polyDBSTApprox (inst : List (List ℕ) × List (List ℕ)) :
    List (List ℕ × List (ℕ × ℕ)) :=
  let D := inst.1
  let tuples := inst.2
  let mst := kruskalMST D (List.range D.length)
  (dbstFinalSubs D mst tuples).flatMap fun S => dbstSolveSub mst tuples S

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

private abbrev encBucketPair : (List ℕ × ℕ) ↪ List Bool :=
  encPair (encList encNat) encNat

private abbrev encPeelDbstState : (List ℕ × List (List ℕ × ℕ)) ↪ List Bool :=
  encPair (encList encNat) (encList encBucketPair)

private theorem computableInPolyTime_filterNotMem :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.filter fun u => !decide (u ∈ p.2))
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  let encL := encList encNat
  let encP := encPair encL encL
  exact filterWithInput (test := fun p u => !decide (u ∈ p.2))
    (fst encL encL)
    (bool_not.comp (decide_mem ((snd encL encL).comp (fst encP encNat)) (snd encP encNat)))

private theorem computableInPolyTime_depthDescSort :
    ComputableInPolyTime
      (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ =>
        p.2.insertionSort fun a b => bfsDepth p.1 b ≤ bfsDepth p.1 a)
      (encPair (encList encBfsEntry) (encList encNat)) (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encP := encPair encT encL
  let encCmp := encCapturedComparison encP encNat
  have hT : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encCmp encT :=
    (fst encT encL).comp ((fst encP encNat).comp (fst (encPair encP encNat) encNat))
  have ha : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
      encCmp encNat := (snd encP encNat).comp (fst (encPair encP encNat) encNat)
  have hb : ComputableInPolyTime (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.2)
      encCmp encNat := snd (encPair encP encNat) encNat
  have hda : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => bfsDepth q.1.1.1 q.1.2)
      encCmp encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsDepth.comp (hT.prod ha)
  have hdb : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => bfsDepth q.1.1.1 q.2) encCmp encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsDepth.comp (hT.prod hb)
  have hrel : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
        decide (bfsDepth q.1.1.1 q.2 ≤ bfsDepth q.1.1.1 q.1.2)) encCmp encBool :=
    computableInPolyTime_binary_le' hdb hda
  exact insertionSortWithInput (r := fun p a b => bfsDepth p.1 b ≤ bfsDepth p.1 a)
    (snd encT encL) hrel

private theorem computableInPolyTime_dbstPeelStep :
    ComputableInPolyTime
      (fun q : (List ((ℕ × ℕ) × ℕ) × ℕ) × (List ℕ × List (List ℕ × ℕ)) =>
        dbstPeelStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encBfsEntry) encUnary) encPeelDbstState) encPeelDbstState := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encPar := encPair encT encUnary
  let encQ := encPair encPar encPeelDbstState
  have hT : ComputableInPolyTime (fun q : _ × _ => q.1.1) encQ encT :=
    (fst encT encUnary).comp (fst encPar encPeelDbstState)
  have hkU : ComputableInPolyTime (fun q : _ × _ => q.1.2) encQ encUnary :=
    (snd encT encUnary).comp (fst encPar encPeelDbstState)
  have hkB : ComputableInPolyTime (fun q : _ × _ => q.1.2) encQ encNat :=
    unary_to_binary.comp hkU
  have hst1 : ComputableInPolyTime (fun q : _ × _ => q.2.1) encQ encL :=
    (fst encL (encList encBucketPair)).comp (snd encPar encPeelDbstState)
  have hst2 : ComputableInPolyTime (fun q : _ × _ => q.2.2) encQ (encList encBucketPair) :=
    (snd encL (encList encBucketPair)).comp (snd encPar encPeelDbstState)
  have hV : ComputableInPolyTime (fun q : _ × _ => bfsVerts q.1.1) encQ encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsVerts.comp hT
  have hrem : ComputableInPolyTime
      (fun q : _ × _ => filterMemList (bfsVerts q.1.1) q.2.1) encQ encL := by
    simpa only [Function.comp_def] using computableInPolyTime_filterMemList.comp (hV.prod hst1)
  have hv : ComputableInPolyTime
      (fun q : _ × _ => bfsPickMinHeavy q.1.1 (filterMemList (bfsVerts q.1.1) q.2.1) q.1.2)
      encQ encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsPickMinHeavy.comp ((hT.prod hrem).prod hkB)
  have hsub0 : ComputableInPolyTime
      (fun q : _ × _ =>
        bfsSubtree q.1.1 (filterMemList (bfsVerts q.1.1) q.2.1)
          (bfsPickMinHeavy q.1.1 (filterMemList (bfsVerts q.1.1) q.2.1) q.1.2)) encQ encL := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsSubtree.comp ((hT.prod hrem).prod hv)
  have hsub : ComputableInPolyTime
      (fun q : _ × _ =>
        (bfsSubtree q.1.1 (filterMemList (bfsVerts q.1.1) q.2.1)
          (bfsPickMinHeavy q.1.1 (filterMemList (bfsVerts q.1.1) q.2.1) q.1.2)).insertionSort
            fun a b => bfsDepth q.1.1 b ≤ bfsDepth q.1.1 a) encQ encL := by
    simpa only [Function.comp_def] using computableInPolyTime_depthDescSort.comp (hT.prod hsub0)
  have hB := listTakeWithInput hsub hkU
  have hrem' : ComputableInPolyTime
      (fun q : _ × _ =>
        (filterMemList (bfsVerts q.1.1) q.2.1).filter fun u =>
          !decide (u ∈ ((bfsSubtree q.1.1 (filterMemList (bfsVerts q.1.1) q.2.1)
            (bfsPickMinHeavy q.1.1 (filterMemList (bfsVerts q.1.1) q.2.1) q.1.2)).insertionSort
              fun a b => bfsDepth q.1.1 b ≤ bfsDepth q.1.1 a).take q.1.2)) encQ encL := by
    simpa only [Function.comp_def] using computableInPolyTime_filterNotMem.comp (hrem.prod hB)
  exact hrem'.prod (cons' (hB.prod hv) hst2)

private theorem dbstPeelStep_enc_growth
    (p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (st : List ℕ × List (List ℕ × ℕ)) :
    (encPeelDbstState (dbstPeelStep p.1.1 p.1.2 st)).length ≤
      (encPeelDbstState st).length + (8 * (encList encNat (bfsVerts p.1.1)).length + 20) := by
  dsimp only [dbstPeelStep]
  set V := bfsVerts p.1.1
  set rem := filterMemList V st.1
  set v := bfsPickMinHeavy p.1.1 rem p.1.2
  set sub := (bfsSubtree p.1.1 rem v).insertionSort fun a b => bfsDepth p.1.1 b ≤ bfsDepth p.1.1 a
  set B := sub.take p.1.2
  have hrem_le : (encList encNat rem).length ≤ (encList encNat V).length :=
    length_encList_sublist encNat List.filter_sublist
  have hsub0_le :
      (encList encNat (bfsSubtree p.1.1 rem v)).length ≤ (encList encNat rem).length :=
    length_encList_sublist encNat List.filter_sublist
  have hperm_len :
      (encList encNat sub).length = (encList encNat (bfsSubtree p.1.1 rem v)).length := by
    have hperm := List.perm_insertionSort (fun a b => bfsDepth p.1.1 b ≤ bfsDepth p.1.1 a)
      (bfsSubtree p.1.1 rem v)
    exact (List.Perm.flatMap_right (Turing.MultiTapeTM.frame ∘ encNat) hperm).length_eq
  have hB_le : (encList encNat B).length ≤ (encList encNat V).length := by
    have h1 := length_encList_sublist encNat (List.take_sublist p.1.2 sub)
    dsimp only [B]; omega
  have hrem'_le : (encList encNat (rem.filter fun u => !decide (u ∈ B))).length ≤
      (encList encNat V).length :=
    (length_encList_sublist encNat List.filter_sublist).trans hrem_le
  have hv_le : (encNat v).length ≤ (encList encNat V).length + 2 := by
    have hfold_mem : ∀ (L : List ℕ) (init : ℕ),
        let res := L.foldl (fun best w =>
          if (bfsSubtree p.1.1 rem w).length < (bfsSubtree p.1.1 rem best).length
          then w else best) init
        res = init ∨ res ∈ L := by
      intro L; induction L with
      | nil => intro _; exact Or.inl rfl
      | cons a t ih =>
        intro init; simp only [List.foldl_cons]
        rcases ih (if (bfsSubtree p.1.1 rem a).length < (bfsSubtree p.1.1 rem init).length
            then a else init) with h | h
        · rw [h]; split_ifs
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a h)
    have hv_or : v = 0 ∨ v ∈ rem := by
      rcases hfold_mem (rem.filter fun w => decide (p.1.2 ≤ (bfsSubtree p.1.1 rem w).length))
          ((rem.filter fun w => decide (p.1.2 ≤ (bfsSubtree p.1.1 rem w).length)).headD
            (rem.headD 0)) with h | h
      · change v = _ at h
        rw [h]
        cases hfl : rem.filter fun w => decide (p.1.2 ≤ (bfsSubtree p.1.1 rem w).length) with
        | nil =>
          simp only [List.headD_nil]
          cases hr : rem with
          | nil => exact Or.inl rfl
          | cons a _ => simp only [List.headD_cons]; exact Or.inr List.mem_cons_self
        | cons a _ =>
          simp only [List.headD_cons]
          exact Or.inr (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).1
      · exact Or.inr (List.mem_filter.mp h).1
    rcases hv_or with hv0 | hv_rem
    · rw [hv0]; have := length_encNat_le_self 0; omega
    · have h1 := length_encNat_le_of_mem_encList rem hv_rem; omega
  simp only [encPeelDbstState, encBucketPair, length_encPair, encList_cons, List.length_append,
    length_frame]
  omega

private theorem computableInPolyTime_dbstPeelBuckets :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ => dbstPeelBuckets p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) encUnary) encUnary) (encList encBucketPair) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encPar := encPair encT encUnary
  let encIn := encPair encPar encUnary
  have hpar : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1) encIn encPar :=
    fst encPar encUnary
  have hT : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1) encIn encT :=
    (fst encT encUnary).comp hpar
  have hn : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2) encIn encUnary :=
    snd encPar encUnary
  have hV : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ => bfsVerts p.1.1)
      encIn encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsVerts.comp hT
  have hinit : ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (bfsVerts p.1.1, ([] : List (List ℕ × ℕ))))
      encIn encPeelDbstState := hV.prod (const [])
  have hpoly : PolyBounded (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (encIn p).length)
      (fun p => 8 * (encList encNat (bfsVerts p.1.1)).length + 20) :=
    ((PolyBounded.const 8).mul hV.polyBounded_length).add (.const 20)
  have hiter : ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (dbstPeelStep p.1.1 p.1.2)^[p.2] (bfsVerts p.1.1, []))
      encIn encPeelDbstState :=
    iterateWith_of_bounded_growth
      (encIn := encIn) (encPar := encPar) (encState := encPeelDbstState)
      (par := fun p => p.1) (count := fun p => p.2)
      (init := fun p => (bfsVerts p.1.1, []))
      (step := fun par st => dbstPeelStep par.1 par.2 st)
      (growth := fun p => 8 * (encList encNat (bfsVerts p.1.1)).length + 20)
      hpar hn hinit computableInPolyTime_dbstPeelStep hpoly dbstPeelStep_enc_growth
  simpa only [dbstPeelBuckets, Function.comp_def] using
    (snd encL (encList encBucketPair)).comp hiter

private theorem computableInPolyTime_dbstColorVert :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => dbstColorVert p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat) encNat := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encLL := encPair (encList encEdge) encL
  let encP := encPair encLL encNat
  let encQ := encPair encP encNat
  have hB : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => p.1.2) encP encL :=
    (snd (encList encEdge) encL).comp (fst encLL encNat)
  have qLab : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQ (encList encEdge) := (fst (encList encEdge) encL).comp ((fst encLL encNat).comp
        (fst encP encNat))
  have qc : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
      encQ encNat := (snd encLL encNat).comp (fst encP encNat)
  have hfilt := filterWithInput (test := fun p x => decide ((x, p.2) ∈ p.1.1))
    hB (decide_mem qLab ((snd encP encNat).prod qc))
  exact (headD 0).comp hfilt

private theorem computableInPolyTime_dbstBucketOf :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => dbstBucketOf p.1 p.2)
      (encPair (encList (encList encNat)) encNat) (encList encNat) := by
  let encL := encList encNat
  let encC := encList encL
  let encP := encPair encC encNat
  have hfind := findWithInput (test := fun p B => decide (p.2 ∈ B))
    (fst encC encNat) (decide_mem (snd encP encL) ((snd encC encNat).comp (fst encP encL)))
  exact optionGetDWithInput hfind (const [])

private abbrev encColorTreePar :
    (((List ((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ) ↪ List Bool :=
  encPair (encPair (encPair (encList encBfsEntry) (encList encBucketPair))
    (encList (encPair encNat encNat))) encNat

private theorem computableInPolyTime_dbstColorEdge :
    ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × (List (ℕ × ℕ) × ℕ)) × (List ℕ × ℕ) =>
        let a := dbstColorVert q.1.2.1 q.2.1 q.1.2.2
        let anc := if decide (q.2.2 ∈ q.2.1) then bfsParent q.1.1.1 q.2.2 else q.2.2
        (a, dbstColorVert q.1.2.1 (dbstBucketOf q.1.1.2 anc) q.1.2.2))
      (encPair (encPair (encPair (encList encBfsEntry) (encList (encList encNat)))
        (encPair (encList (encPair encNat encNat)) encNat)) encBucketPair)
      (encPair encNat encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encC := encList encL
  let encLab := encList (encPair encNat encNat)
  let encTC := encPair encT encC
  let encLN := encPair encLab encNat
  let encA := encPair encTC encLN
  let encQ := encPair encA encBucketPair
  have hT : ComputableInPolyTime (fun q : _ × _ => q.1.1.1) encQ encT :=
    (fst encT encC).comp ((fst encTC encLN).comp (fst encA encBucketPair))
  have hBL : ComputableInPolyTime (fun q : _ × _ => q.1.1.2) encQ encC :=
    (snd encT encC).comp ((fst encTC encLN).comp (fst encA encBucketPair))
  have hLab : ComputableInPolyTime (fun q : _ × _ => q.1.2.1) encQ encLab :=
    (fst encLab encNat).comp ((snd encTC encLN).comp (fst encA encBucketPair))
  have hc : ComputableInPolyTime (fun q : _ × _ => q.1.2.2) encQ encNat :=
    (snd encLab encNat).comp ((snd encTC encLN).comp (fst encA encBucketPair))
  have hB : ComputableInPolyTime (fun q : _ × _ => q.2.1) encQ encL :=
    (fst encL encNat).comp (snd encA encBucketPair)
  have hv : ComputableInPolyTime (fun q : _ × _ => q.2.2) encQ encNat :=
    (snd encL encNat).comp (snd encA encBucketPair)
  have ha : ComputableInPolyTime (fun q : _ × _ => dbstColorVert q.1.2.1 q.2.1 q.1.2.2)
      encQ encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstColorVert.comp ((hLab.prod hB).prod hc)
  have hpar : ComputableInPolyTime (fun q : _ × _ => bfsParent q.1.1.1 q.2.2) encQ encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsParent.comp (hT.prod hv)
  have hanc : ComputableInPolyTime
      (fun q : _ × _ => if decide (q.2.2 ∈ q.2.1) then bfsParent q.1.1.1 q.2.2 else q.2.2)
      encQ encNat := ite' (decide_mem hB hv) hpar hv
  have hbk : ComputableInPolyTime
      (fun q : _ × _ => dbstBucketOf q.1.1.2
        (if decide (q.2.2 ∈ q.2.1) then bfsParent q.1.1.1 q.2.2 else q.2.2)) encQ encL := by
    simpa only [Function.comp_def] using computableInPolyTime_dbstBucketOf.comp (hBL.prod hanc)
  have hb : ComputableInPolyTime
      (fun q : _ × _ => dbstColorVert q.1.2.1 (dbstBucketOf q.1.1.2
        (if decide (q.2.2 ∈ q.2.1) then bfsParent q.1.1.1 q.2.2 else q.2.2)) q.1.2.2)
      encQ encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstColorVert.comp ((hLab.prod hbk).prod hc)
  exact ha.prod hb

private theorem computableInPolyTime_dbstColorTree :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ) × ℕ =>
        dbstColorTree p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair encColorTreePar encNat) encGBSTOutput := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encC := encList encL
  let encLab := encList (encPair encNat encNat)
  let encTB := encPair encT (encList encBucketPair)
  let encTBL := encPair encTB encLab
  let encP := encPair encColorTreePar encNat
  have hT : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.1) encP encT :=
    (fst encT (encList encBucketPair)).comp ((fst encTB encLab).comp
      ((fst encTBL encNat).comp (fst encColorTreePar encNat)))
  have hBP : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.2) encP (encList encBucketPair) :=
    (snd encT (encList encBucketPair)).comp ((fst encTB encLab).comp
      ((fst encTBL encNat).comp (fst encColorTreePar encNat)))
  have hLab : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.2) encP encLab :=
    (snd encTB encLab).comp ((fst encTBL encNat).comp (fst encColorTreePar encNat))
  have hr : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encP encNat :=
    (snd encTBL encNat).comp (fst encColorTreePar encNat)
  have hc : ComputableInPolyTime (fun p : _ × ℕ => p.2) encP encNat := snd encColorTreePar encNat
  have hBL : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.2.map Prod.fst) encP encC :=
    mapWithInput (f := fun _ bp => bp.1) hBP ((fst encL encNat).comp (snd encP encBucketPair))
  have hv_inner : ComputableInPolyTime
      (fun q : ((((List ((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ) × ℕ) × List ℕ =>
        dbstColorVert q.1.1.1.2 q.2 q.1.2) (encPair encP encL) encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstColorVert.comp
        (((hLab.comp (fst encP encL)).prod (snd encP encL)).prod (hc.comp (fst encP encL)))
  have hverts := mapWithInput (f := fun p B => dbstColorVert p.1.1.2 B p.2) hBL hv_inner
  have hfilt_test : ComputableInPolyTime
      (fun q : ((((List ((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ) × ℕ) ×
          (List ℕ × ℕ) => !decide (q.1.1.2 ∈ q.2.1))
      (encPair encP encBucketPair) encBool :=
    bool_not.comp (decide_mem ((fst encL encNat).comp (snd encP encBucketPair))
      (hr.comp (fst encP encBucketPair)))
  have hfilt := filterWithInput (test := fun p bp => !decide (p.1.2 ∈ bp.1)) hBP hfilt_test
  have hparE := ((hT.prod hBL).prod (hLab.prod hc)).comp (fst encP encBucketPair)
  have he_inner : ComputableInPolyTime
      (fun q : ((((List ((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ) × ℕ) ×
          (List ℕ × ℕ) =>
        let a := dbstColorVert q.1.1.1.2 q.2.1 q.1.2
        let anc := if decide (q.2.2 ∈ q.2.1) then bfsParent q.1.1.1.1.1 q.2.2 else q.2.2
        (a, dbstColorVert q.1.1.1.2 (dbstBucketOf (q.1.1.1.1.2.map Prod.fst) anc) q.1.2))
      (encPair encP encBucketPair) (encPair encNat encNat) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstColorEdge.comp (hparE.prod (snd encP encBucketPair))
  have hedges := mapWithInput
    (f := fun (p : (((List ((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ) × ℕ)
        (bp : List ℕ × ℕ) =>
      let a := dbstColorVert p.1.1.2 bp.1 p.2
      let anc := if decide (bp.2 ∈ bp.1) then bfsParent p.1.1.1.1 bp.2 else bp.2
      (a, dbstColorVert p.1.1.2 (dbstBucketOf (p.1.1.1.2.map Prod.fst) anc) p.2))
    hfilt he_inner
  exact hverts.prod hedges

private theorem computableInPolyTime_dbstSolveSub :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List (List ℕ)) × List ℕ => dbstSolveSub p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))
        (encList encNat))
      encPBSTOutput := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encC := encList encL
  let encMC := encPair (encList encEdge) encC
  let encP := encPair encMC encL
  have hM : ComputableInPolyTime (fun p : _ × _ => p.1.1) encP (encList encEdge) :=
    (fst (encList encEdge) encC).comp (fst encMC encL)
  have hC : ComputableInPolyTime (fun p : _ × _ => p.1.2) encP encC :=
    (snd (encList encEdge) encC).comp (fst encMC encL)
  have hS : ComputableInPolyTime (fun p : _ × _ => p.2) encP encL := snd encMC encL
  have hE : ComputableInPolyTime
      (fun p : _ × _ => inducedEdges p.2 p.1.1) encP (encList encEdge) := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (hS.prod hM)
  have hTupS : ComputableInPolyTime
      (fun p : _ × _ => gbstRestrictClusters p.1.2 p.2) encP encC := by
    simpa only [Function.comp_def] using computableInPolyTime_gbstRestrictClusters.comp (hC.prod hS)
  have hkU : ComputableInPolyTime
      (fun p : _ × _ => ((gbstRestrictClusters p.1.2 p.2).headD []).length)
      encP encUnary := (length encNat).comp ((headD (encA := encL) []).comp hTupS)
  have hkB : ComputableInPolyTime
      (fun p : _ × _ => ((gbstRestrictClusters p.1.2 p.2).headD []).length)
      encP encNat := unary_to_binary.comp hkU
  have hr : ComputableInPolyTime (fun p : _ × _ => p.2.headD 0) encP encNat := (headD 0).comp hS
  have htbl : ComputableInPolyTime
      (fun p : _ × _ => bfsTable p.2 (inducedEdges p.2 p.1.1) (p.2.headD 0))
      encP (encList encBfsEntry) := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsTable.comp ((hS.prod hE).prod hr)
  have hnU : ComputableInPolyTime (fun p : _ × _ => p.1.2.length) encP encUnary :=
    (length encL).comp hC
  have hBP : ComputableInPolyTime
      (fun p : _ × _ =>
        dbstPeelBuckets (bfsTable p.2 (inducedEdges p.2 p.1.1) (p.2.headD 0))
          ((gbstRestrictClusters p.1.2 p.2).headD []).length p.1.2.length)
      encP (encList encBucketPair) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstPeelBuckets.comp ((htbl.prod hkU).prod hnU)
  have hBLists : ComputableInPolyTime
      (fun p : _ × _ =>
        (dbstPeelBuckets (bfsTable p.2 (inducedEdges p.2 p.1.1) (p.2.headD 0))
          ((gbstRestrictClusters p.1.2 p.2).headD []).length p.1.2.length).map Prod.fst)
      encP encC :=
    mapWithInput (f := fun _ bp => bp.1) hBP ((fst encL encNat).comp (snd encP encBucketPair))
  have hLab : ComputableInPolyTime
      (fun p : _ × _ =>
        commonPartitionLabeling
          (gbstRestrictClusters p.1.2 p.2,
            (dbstPeelBuckets (bfsTable p.2 (inducedEdges p.2 p.1.1) (p.2.headD 0))
              ((gbstRestrictClusters p.1.2 p.2).headD []).length p.1.2.length).map Prod.fst))
      encP (encList encEdge) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_commonPartitionLabeling.comp (hTupS.prod hBLists)
  have hRange : ComputableInPolyTime
      (fun p : _ × _ => List.range ((gbstRestrictClusters p.1.2 p.2).headD []).length)
      encP encL := computableInPolyTime_rangeNat hkU
  have hTreePar := (((htbl.prod hBP).prod hLab).prod hr).comp (fst encP encNat)
  have hMapBody : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        dbstColorTree (bfsTable q.1.2 (inducedEdges q.1.2 q.1.1.1) (q.1.2.headD 0))
          (dbstPeelBuckets (bfsTable q.1.2 (inducedEdges q.1.2 q.1.1.1) (q.1.2.headD 0))
            ((gbstRestrictClusters q.1.1.2 q.1.2).headD []).length q.1.1.2.length)
          (commonPartitionLabeling
            (gbstRestrictClusters q.1.1.2 q.1.2,
              (dbstPeelBuckets (bfsTable q.1.2 (inducedEdges q.1.2 q.1.1.1) (q.1.2.headD 0))
                ((gbstRestrictClusters q.1.1.2 q.1.2).headD []).length q.1.1.2.length).map
                Prod.fst))
          (q.1.2.headD 0) q.2)
      (encPair encP encNat) encGBSTOutput := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstColorTree.comp (hTreePar.prod (snd encP encNat))
  have hElse := mapWithInput
    (f := fun (p : (List (ℕ × ℕ) × List (List ℕ)) × List ℕ) (c : ℕ) =>
      dbstColorTree (bfsTable p.2 (inducedEdges p.2 p.1.1) (p.2.headD 0))
        (dbstPeelBuckets (bfsTable p.2 (inducedEdges p.2 p.1.1) (p.2.headD 0))
          ((gbstRestrictClusters p.1.2 p.2).headD []).length p.1.2.length)
        (commonPartitionLabeling
          (gbstRestrictClusters p.1.2 p.2,
            (dbstPeelBuckets (bfsTable p.2 (inducedEdges p.2 p.1.1) (p.2.headD 0))
              ((gbstRestrictClusters p.1.2 p.2).headD []).length p.1.2.length).map
              Prod.fst))
        (p.2.headD 0) c)
    hRange hMapBody
  have hThen : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List (List ℕ)) × List ℕ => [(p.2, inducedEdges p.2 p.1.1)])
      encP encPBSTOutput := cons' (hS.prod hE) (const [])
  exact ite' (computableInPolyTime_binary_le' hkB (const 1)) hThen hElse

/-- `polyDBSTApprox` is computable in polynomial time on `encGBSTInstance`. -/
theorem computableInPolyTime_polyDBSTApprox :
    ComputableInPolyTime polyDBSTApprox encGBSTInstance encPBSTOutput := by
  let encD := KCenter.encDistMatrix
  let encL := encList encNat
  let encC := encList encL
  let encEdge := encPair encNat encNat
  have hD : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) => inst.1)
      encGBSTInstance encD := fst encD encC
  have hC : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) => inst.2)
      encGBSTInstance encC := snd encD encC
  have hV : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      List.range inst.1.length) encGBSTInstance encL := by
    simpa only [Function.comp_def] using computableInPolyTime_rangeNat ((length encL).comp hD)
  have hmst : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      kruskalMST inst.1 (List.range inst.1.length)) encGBSTInstance (encList encEdge) := by
    simpa only [Function.comp_def] using computableInPolyTime_kruskalMST.comp (hD.prod hV)
  have hsubs : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      dbstFinalSubs inst.1 (kruskalMST inst.1 (List.range inst.1.length)) inst.2)
      encGBSTInstance encC := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstFinalSubs.comp ((hD.prod hmst).prod hC)
  have hinner : ComputableInPolyTime
      (fun q : (List (List ℕ) × List (List ℕ)) × List ℕ =>
        dbstSolveSub (kruskalMST q.1.1 (List.range q.1.1.length)) q.1.2 q.2)
      (encPair encGBSTInstance encL) encPBSTOutput := by
    simpa only [Function.comp_def] using
      computableInPolyTime_dbstSolveSub.comp
        ((((hmst.prod hC).comp (fst encGBSTInstance encL)).prod (snd encGBSTInstance encL)))
  change ComputableInPolyTime
    (fun inst : List (List ℕ) × List (List ℕ) =>
      List.flatMap (fun S => dbstSolveSub (kruskalMST inst.1 (List.range inst.1.length)) inst.2 S)
        (dbstFinalSubs inst.1 (kruskalMST inst.1 (List.range inst.1.length)) inst.2))
    encGBSTInstance (encList (encPair (encList encNat) (encList (encPair encNat encNat))))
  exact flatMapWithInput
    (f := fun (inst : List (List ℕ) × List (List ℕ)) (S : List ℕ) =>
      dbstSolveSub (kruskalMST inst.1 (List.range inst.1.length)) inst.2 S)
    hsubs hinner

/-! ### Correctness and $(3k-2)$-Approximation Ratio -/

private theorem length_filter_add_not_dbst {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem dbstPeelBuckets_spec {S : List ℕ} {r : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable S r tbl) {kS n : ℕ} (hkS : 2 ≤ kS)
    (hSlen : S.length = n * kS) :
    let bPairs := dbstPeelBuckets tbl kS n
    bPairs.length = n ∧
    (∀ bp ∈ bPairs, bp.1.length = kS ∧ bp.1.Nodup ∧ (∀ u ∈ bp.1, u ∈ S) ∧
      bp.2 ∈ S ∧
      ∀ u ∈ bp.1, u ∈ bfsSubtree tbl S bp.2 ∧ bfsDepth tbl u - bfsDepth tbl bp.2 ≤ kS - 1) ∧
    (∀ u ∈ S, ∃! i : Fin bPairs.length, u ∈ bPairs[i].1) ∧
    (∀ i : Fin bPairs.length, r ∉ bPairs[i].1 →
      let anc := if decide (bPairs[i].2 ∈ bPairs[i].1)
        then bfsParent tbl bPairs[i].2 else bPairs[i].2
      ∃ j : Fin bPairs.length, j.1 < i.1 ∧ anc ∈ bPairs[j].1) := by
  intro bPairs
  let Inv (t : ℕ) (st : List ℕ × List (List ℕ × ℕ)) : Prop :=
    let rem := st.1
    let acc := st.2
    rem.Sublist S ∧ rem.Nodup ∧ (∀ x ∈ rem, x ∈ S) ∧ rem.length + t * kS = n * kS ∧
    (t < n → r ∈ rem) ∧
    (∀ x ∈ rem, x ≠ r → bfsParent tbl x ∈ rem) ∧
    acc.length = t ∧
    (∀ bp ∈ acc, bp.1.length = kS ∧ bp.1.Nodup ∧ (∀ u ∈ bp.1, u ∈ S) ∧
      bp.2 ∈ S ∧
      ∀ u ∈ bp.1, u ∈ bfsSubtree tbl S bp.2 ∧ bfsDepth tbl u - bfsDepth tbl bp.2 ≤ kS - 1) ∧
    (∀ u ∈ S, (u ∈ rem ∧ ∀ bp ∈ acc, u ∉ bp.1) ∨
      (u ∉ rem ∧ ∃! i : Fin acc.length, u ∈ acc[i].1)) ∧
    (∀ i : Fin acc.length, r ∉ acc[i].1 →
      let anc := if decide (acc[i].2 ∈ acc[i].1) then bfsParent tbl acc[i].2 else acc[i].2
      anc ∈ rem ∨ ∃ j : Fin acc.length, j.1 < i.1 ∧ anc ∈ acc[j].1)
  have hInv : ∀ t ≤ n, Inv t ((dbstPeelStep tbl kS)^[t] (bfsVerts tbl, [])) := by
    intro t ht
    induction t with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, Inv]
      rw [htbl.verts_eq]
      exact ⟨List.Sublist.refl S, htbl.nodup, fun _ h => h, by omega, fun _ => htbl.root_mem,
        fun x hx hne => (htbl.step x hx hne).1, rfl, fun _ h => by simp at h,
        fun u hu => Or.inl ⟨hu, fun _ h => by simp at h⟩, fun i => Fin.elim0 i⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set st := (dbstPeelStep tbl kS)^[t] (bfsVerts tbl, [])
      obtain ⟨hrem_sub, hrem_nd, hrem_S, hrem_len, hr_rem, hup, hacc_len, hacc_ok, hcov, hanc⟩ :=
        ih (by omega)
      have htn : t < n := by omega
      have hroot_rem : r ∈ st.1 := hr_rem htn
      have hrem_ge : kS ≤ st.1.length := by nlinarith
      have hfm_eq : filterMemList (bfsVerts tbl) st.1 = st.1 := by
        rw [htbl.verts_eq]; exact filterMemList_eq_of_sublist htbl.nodup hrem_sub
      dsimp only [Inv, dbstPeelStep]
      rw [hfm_eq]
      set v := bfsPickMinHeavy tbl st.1 kS
      set sub := (bfsSubtree tbl st.1 v).insertionSort fun a b => bfsDepth tbl b ≤ bfsDepth tbl a
      set B := sub.take kS
      set rem' := st.1.filter fun u => !decide (u ∈ B)
      obtain ⟨hv_rem, hv_ge, _, hv_dep⟩ :=
        bfsPickMinHeavy_spec htbl hrem_nd hrem_S hroot_rem hup (by omega) hrem_ge
      have hsub_perm : sub.Perm (bfsSubtree tbl st.1 v) :=
        List.perm_insertionSort _ (bfsSubtree tbl st.1 v)
      have hsub_pw : sub.Pairwise (fun a b => bfsDepth tbl b ≤ bfsDepth tbl a) :=
        List.pairwise_insertionSort _ (bfsSubtree tbl st.1 v)
      have hsub_nd : sub.Nodup := hsub_perm.nodup_iff.mpr (hrem_nd.filter _)
      have hsub_len : kS ≤ sub.length := by rw [hsub_perm.length_eq]; exact hv_ge
      have hB_len : B.length = kS := List.length_take_of_le hsub_len
      have hB_nd : B.Nodup := hsub_nd.sublist (List.take_sublist kS sub)
      have hB_sub_v : ∀ u ∈ B, u ∈ bfsSubtree tbl st.1 v := fun u hu =>
        hsub_perm.subset (List.take_sublist kS sub |>.subset hu)
      have hB_rem : ∀ u ∈ B, u ∈ st.1 := fun u hu => (List.mem_filter.mp (hB_sub_v u hu)).1
      have hB_ok : B.length = kS ∧ B.Nodup ∧ (∀ u ∈ B, u ∈ S) ∧ v ∈ S ∧
          ∀ u ∈ B, u ∈ bfsSubtree tbl S v ∧ bfsDepth tbl u - bfsDepth tbl v ≤ kS - 1 := by
        refine ⟨hB_len, hB_nd, fun u hu => hrem_S u (hB_rem u hu), hrem_S v hv_rem,
          fun u hu => ⟨?_, hv_dep u (hB_sub_v u hu)⟩⟩
        obtain ⟨hu_rem, m, hm⟩ := (mem_bfsSubtree_iff htbl hrem_S).mp (hB_sub_v u hu)
        exact (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hrem_S u hu_rem, m, hm⟩
      have hrem'_sub : rem'.Sublist S := List.filter_sublist.trans hrem_sub
      have hrem'_nd : rem'.Nodup := hrem_nd.filter _
      have hrem'_S : ∀ x ∈ rem', x ∈ S := fun x hx => hrem_S x (List.mem_filter.mp hx).1
      have hrem'_len : rem'.length + (t + 1) * kS = n * kS := by
        have hadd := length_filter_add_not_dbst st.1 (fun u => decide (u ∈ B))
        have hEq_set : (st.1.filter fun u => decide (u ∈ B)).toFinset = B.toFinset := by
          ext u; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hB_rem u h, h⟩⟩
        have hflen : (st.1.filter fun u => decide (u ∈ B)).length = kS := by
          rw [← List.toFinset_card_of_nodup (hrem_nd.filter _), hEq_set,
            List.toFinset_card_of_nodup hB_nd, hB_len]
        have hadd' : (st.1.filter fun u => decide (u ∈ B)).length + rem'.length = st.1.length :=
          hadd
        nlinarith
      have hup' : ∀ x ∈ rem', x ≠ r → bfsParent tbl x ∈ rem' := by
        intro x hx hxr
        have hxm := List.mem_filter.mp hx
        have hx_rem : x ∈ st.1 := hxm.1
        have hx_nB : x ∉ B := by simpa using hxm.2
        have hpx_rem : bfsParent tbl x ∈ st.1 := hup x hx_rem hxr
        refine List.mem_filter.mpr ⟨hpx_rem, ?_⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hpx_B
        obtain ⟨_, m, hm⟩ := (mem_bfsSubtree_iff htbl hrem_S).mp (hB_sub_v _ hpx_B)
        have hx_sub : x ∈ sub := hsub_perm.symm.subset <|
          (mem_bfsSubtree_iff htbl hrem_S).mpr ⟨hx_rem, m + 1, by
            rw [Function.iterate_succ_apply, hm]⟩
        have hx_drop : x ∈ sub.drop kS := by
          have hcat := List.take_append_drop kS sub
          rw [← hcat, List.mem_append] at hx_sub
          exact hx_sub.resolve_left hx_nB
        have hpw_cat :
            (B ++ sub.drop kS).Pairwise (fun a b => bfsDepth tbl b ≤ bfsDepth tbl a) := by
          rwa [List.take_append_drop]
        have hle := (List.pairwise_append.mp hpw_cat).2.2 _ hpx_B x hx_drop
        have hstep := (htbl.step x (hrem_S x hx_rem) hxr).2
        omega
      have hr_rem' : t + 1 < n → r ∈ rem' := by
        intro hlt
        have hpos : 0 < rem'.length := by nlinarith
        obtain ⟨x0, _, hx0⟩ := List.exists_cons_of_ne_nil (l := rem')
          (by intro h; rw [h] at hpos; simp at hpos)
        have hx0_mem : x0 ∈ rem' := hx0 ▸ List.mem_cons_self
        have hiter : ∀ m, (bfsParent tbl)^[m] x0 ∈ rem' := by
          intro m; induction m with
          | zero => exact hx0_mem
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            by_cases hr0 : (bfsParent tbl)^[m] x0 = r
            · rw [hr0, htbl.parent_root]; exact hr0 ▸ ihm
            · exact hup' _ ihm hr0
        have heq := iter_bfsParent_depth_eq_root htbl (hrem'_S x0 hx0_mem)
        exact heq ▸ hiter (bfsDepth tbl x0)
      have hcov' : ∀ u ∈ S, (u ∈ rem' ∧ ∀ bp ∈ (B, v) :: st.2, u ∉ bp.1) ∨
          (u ∉ rem' ∧ ∃! i : Fin ((B, v) :: st.2).length, u ∈ ((B, v) :: st.2)[i].1) := by
        intro u huS
        by_cases huB : u ∈ B
        · right
          refine ⟨fun h => by have := (List.mem_filter.mp h).2; simp [huB] at this,
            ⟨⟨0, by simp⟩, huB, fun j hj => ?_⟩⟩
          cases j with | mk jn hjn =>
          cases jn with
          | zero => rfl
          | succ jn' =>
            exfalso
            have hu_st1 : u ∈ st.1 := hB_rem u huB
            rcases hcov u huS with ⟨_, hall⟩ | ⟨hnot, _⟩
            · exact hall _ (List.getElem_mem (by simp at hjn; omega)) (by simpa using hj)
            · exact hnot hu_st1
        · rcases hcov u huS with ⟨hu_st1, hall⟩ | ⟨hu_nst1, ⟨i0, hi0, huniq⟩⟩
          · left
            refine ⟨List.mem_filter.mpr ⟨hu_st1, by simp [huB]⟩, fun bp hbp => ?_⟩
            rcases List.mem_cons.mp hbp with rfl | hbp'
            · exact huB
            · exact hall bp hbp'
          · right
            refine ⟨fun h => hu_nst1 (List.mem_filter.mp h).1,
              ⟨⟨i0.1 + 1, by simp⟩, by simpa using hi0, fun j hj => ?_⟩⟩
            cases j with | mk jn hjn =>
            cases jn with
            | zero => exact absurd (by simpa using hj) huB
            | succ jn' =>
              have hEq := huniq ⟨jn', by simp at hjn; omega⟩ (by simpa using hj)
              have hval : jn' = i0.1 := congrArg Fin.val hEq
              exact Fin.ext (by dsimp only; omega)
      have hanc' : ∀ i : Fin ((B, v) :: st.2).length, r ∉ ((B, v) :: st.2)[i].1 →
          let anc := if decide (((B, v) :: st.2)[i].2 ∈ ((B, v) :: st.2)[i].1)
            then bfsParent tbl ((B, v) :: st.2)[i].2 else ((B, v) :: st.2)[i].2
          anc ∈ rem' ∨ ∃ j : Fin ((B, v) :: st.2).length, j.1 < i.1 ∧
            anc ∈ ((B, v) :: st.2)[j].1 := by
        intro i hri
        cases i with | mk idx hidx =>
        cases idx with
        | zero =>
          simp only [Fin.getElem_fin, List.getElem_cons_zero] at hri ⊢
          left
          by_cases hvB : v ∈ B
          · simp only [hvB, decide_true, ↓reduceIte]
            have hvr : v ≠ r := fun h => hri (h ▸ hvB)
            have hpv_rem : bfsParent tbl v ∈ st.1 := hup v hv_rem hvr
            refine List.mem_filter.mpr ⟨hpv_rem, ?_⟩
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            intro hpv_B
            have hle := bfsSubtree_depth_le htbl hrem_S (hB_sub_v _ hpv_B)
            have hstep := (htbl.step v (hrem_S v hv_rem) hvr).2
            omega
          · simp only [hvB, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_filter.mpr ⟨hv_rem, by simp [hvB]⟩
        | succ idx' =>
          have hidx' : idx' < st.2.length := by simp at hidx; omega
          dsimp only [List.getElem_cons_succ] at hri ⊢
          rcases hanc ⟨idx', hidx'⟩ hri with hmem_st1 | ⟨j, hjl, hj_mem⟩
          · by_cases hBmem : (if decide ((st.2[idx']'hidx').2 ∈ (st.2[idx']'hidx').1)
                then bfsParent tbl (st.2[idx']'hidx').2 else (st.2[idx']'hidx').2) ∈ B
            · exact Or.inr ⟨⟨0, by simp⟩, Nat.zero_lt_succ idx', hBmem⟩
            · exact Or.inl (List.mem_filter.mpr ⟨hmem_st1, by
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hBmem⟩)
          · exact Or.inr ⟨⟨j.1 + 1, by simp⟩, Nat.succ_lt_succ hjl, by simpa using hj_mem⟩
      refine ⟨hrem'_sub, hrem'_nd, hrem'_S, hrem'_len, hr_rem', hup', by simp [hacc_len],
        fun bp hbp => ?_, hcov', hanc'⟩
      rcases List.mem_cons.mp hbp with rfl | hbp'
      · exact hB_ok
      · exact hacc_ok bp hbp'
  obtain ⟨_, _, _, hrem0, _, _, hacc_len, hacc_ok, hcov, hanc⟩ := hInv n le_rfl
  have hrem_nil : ((dbstPeelStep tbl kS)^[n] (bfsVerts tbl, [])).1 = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨hacc_len, hacc_ok, fun u hu => ?_, fun i hri => ?_⟩
  · rcases hcov u hu with ⟨hmem, _⟩ | ⟨_, huniq⟩
    · rw [hrem_nil] at hmem; simp at hmem
    · exact huniq
  · rcases hanc i hri with hmem | hex
    · rw [hrem_nil] at hmem; simp at hmem
    · exact hex

private theorem dbstColorTree_spec {D : List (List ℕ)} {S : List ℕ} {r : ℕ}
    {tbl : List ((ℕ × ℕ) × ℕ)} {bPairs : List (List ℕ × ℕ)} {lab : List (ℕ × ℕ)}
    {kS n W : ℕ} (hK : KCenter.IsInstance D) (htbl : IsValidBfsTable S r tbl)
    (hSb : ∀ x ∈ S, x < D.length) (hW : ∀ x ∈ S, x ≠ r → matGet D x (bfsParent tbl x) ≤ W)
    (hkS : 2 ≤ kS) (hn : 1 ≤ n)
    (hbp_len : bPairs.length = n)
    (hbp_ok : ∀ bp ∈ bPairs, bp.1.length = kS ∧ bp.1.Nodup ∧ (∀ u ∈ bp.1, u ∈ S) ∧
      bp.2 ∈ S ∧
      ∀ u ∈ bp.1, u ∈ bfsSubtree tbl S bp.2 ∧ bfsDepth tbl u - bfsDepth tbl bp.2 ≤ kS - 1)
    (hbp_part : ∀ u ∈ S, ∃! i : Fin bPairs.length, u ∈ bPairs[i].1)
    (hbp_anc : ∀ i : Fin bPairs.length, r ∉ bPairs[i].1 →
      let anc := if decide (bPairs[i].2 ∈ bPairs[i].1)
        then bfsParent tbl bPairs[i].2 else bPairs[i].2
      ∃ j : Fin bPairs.length, j.1 < i.1 ∧ anc ∈ bPairs[j].1)
    (hlab_B : ∀ bp ∈ bPairs, ∀ c < kS, ∃! x, x ∈ bp.1 ∧ (x, c) ∈ lab)
    {c : ℕ} (hc : c < kS) :
    let ct := dbstColorTree tbl bPairs lab r c
    (edgeListGraph D ct.1 ct.2).IsTree ∧
    (∀ x : Fin D.length, x ∈ selectedVerts D ct.1 ↔
      ∃ i : Fin bPairs.length, (x : ℕ) ∈ bPairs[i].1 ∧ ((x : ℕ), c) ∈ lab) ∧
    graphBottleneckNat D (edgeListGraph D ct.1 ct.2) ≤ (3 * kS - 2) * W := by
  intro ct
  set bLists := bPairs.map Prod.fst
  have hcol_spec : ∀ bp ∈ bPairs,
      dbstColorVert lab bp.1 c ∈ bp.1 ∧ (dbstColorVert lab bp.1 c, c) ∈ lab ∧
      ∀ x ∈ bp.1, (x, c) ∈ lab → x = dbstColorVert lab bp.1 c := by
    intro bp hbp
    obtain ⟨x, ⟨hxB, hxc⟩, huniq⟩ := hlab_B bp hbp c hc
    have hfl : bp.1.filter (fun y => decide ((y, c) ∈ lab)) = [x] := by
      have hnd := (hbp_ok bp hbp).2.1.filter (fun y => decide ((y, c) ∈ lab))
      have hmem : ∀ y, y ∈ bp.1.filter (fun y => decide ((y, c) ∈ lab)) ↔ y = x := fun y => by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => huniq y h, fun h => h ▸ ⟨hxB, hxc⟩⟩
      cases h : bp.1.filter (fun y => decide ((y, c) ∈ lab)) with
      | nil => have := (hmem x).mpr rfl; rw [h] at this; simp at this
      | cons a t =>
        have ha : a = x := (hmem a).mp (h ▸ List.mem_cons_self)
        subst ha
        cases t with
        | nil => rfl
        | cons b _ =>
          have hb : b = a := (hmem b).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [h, List.nodup_cons] at hnd
          exact absurd (hb ▸ List.mem_cons_self) hnd.1
    have hEq : dbstColorVert lab bp.1 c = x := by simp [dbstColorVert, hfl]
    rw [hEq]
    exact ⟨hxB, hxc, fun y hyB hyc => huniq y ⟨hyB, hyc⟩⟩
  have hmem_ct1 : ∀ v, v ∈ ct.1 ↔ ∃ i : Fin bPairs.length, v ∈ bPairs[i].1 ∧ (v, c) ∈ lab := by
    intro v
    simp only [ct, dbstColorTree, List.mem_map]
    constructor
    · rintro ⟨B, ⟨bp, hbp, rfl⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbp
      have hcs := hcol_spec _ hbp
      exact ⟨⟨i, hi⟩, hcs.1, hcs.2.1⟩
    · rintro ⟨i, hvB, hvc⟩
      refine ⟨bPairs[i].1, ⟨bPairs[i], List.getElem_mem i.2, rfl⟩, ?_⟩
      exact ((hcol_spec _ (List.getElem_mem i.2)).2.2 v hvB hvc).symm
  have hmem_sel : ∀ x : Fin D.length, x ∈ selectedVerts D ct.1 ↔
      ∃ i : Fin bPairs.length, (x : ℕ) ∈ bPairs[i].1 ∧ ((x : ℕ), c) ∈ lab := fun x => by
    rw [mem_selectedVerts, hmem_ct1]
  -- Bijection between `selectedVerts D ct.1` and `Fin bPairs.length`:
  have hpick_mem : ∀ i : Fin bPairs.length,
      (⟨dbstColorVert lab bPairs[i].1 c,
        hSb _ ((hbp_ok _ (List.getElem_mem i.2)).2.2.1 _
          (hcol_spec _ (List.getElem_mem i.2)).1)⟩ : Fin D.length) ∈ selectedVerts D ct.1 := by
    intro i
    rw [hmem_sel]
    have hcs := hcol_spec _ (List.getElem_mem i.2)
    exact ⟨i, hcs.1, hcs.2.1⟩
  let toV : Fin bPairs.length → selectedVerts D ct.1 := fun i => ⟨_, hpick_mem i⟩
  have htoV_bij : Function.Bijective toV := by
    constructor
    · intro i j hEq
      have hval : dbstColorVert lab bPairs[i].1 c = dbstColorVert lab bPairs[j].1 c :=
        congrArg (fun z : selectedVerts D ct.1 => z.1.1) hEq
      have hci := (hcol_spec _ (List.getElem_mem i.2)).1
      have hcj := (hcol_spec _ (List.getElem_mem j.2)).1
      have hS := (hbp_ok _ (List.getElem_mem i.2)).2.2.1 _ hci
      obtain ⟨_, _, hu⟩ := hbp_part _ hS
      exact (hu i hci).trans (hu j (hval ▸ hcj)).symm
    · intro x
      obtain ⟨i, hxi, hxc⟩ := (hmem_sel x.1).mp x.2
      refine ⟨i, Subtype.ext (Fin.ext ?_)⟩
      exact ((hcol_spec _ (List.getElem_mem i.2)).2.2 x.1.1 hxi hxc).symm
  -- Bucket lookup `dbstBucketOf bLists u`:
  have hbk_eq : ∀ i : Fin bPairs.length, ∀ u ∈ bPairs[i].1,
      dbstBucketOf bLists u = bPairs[i].1 := by
    intro i u hu
    dsimp only [dbstBucketOf]
    cases hf : bLists.find? fun B => decide (u ∈ B) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf bPairs[i].1
        (List.mem_map.mpr ⟨bPairs[i], List.getElem_mem i.2, rfl⟩)
      simp only [decide_eq_true_eq] at hnone
      exact hnone hu
    | some B =>
      simp only [Option.getD_some]
      have hB_mem : B ∈ bLists := List.mem_of_find?_eq_some hf
      have huB : u ∈ B := of_decide_eq_true (List.find?_some (p := fun B => decide (u ∈ B)) hf)
      obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hB_mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbp
      have huS := (hbp_ok _ (List.getElem_mem i.2)).2.2.1 u hu
      obtain ⟨_, _, huniq⟩ := hbp_part u huS
      have hji : (⟨j, hj⟩ : Fin bPairs.length) = i := (huniq ⟨j, hj⟩ huB).trans (huniq i hu).symm
      exact congrArg (fun idx : Fin bPairs.length => bPairs[idx].1) hji
  -- `r` lies in `bPairs[0].1` (since `i = 0` cannot have `j < 0`).
  have hr0 : r ∈ (bPairs[0]'(by omega)).1 := by
    by_contra hrn
    obtain ⟨j, hlt, _⟩ := hbp_anc ⟨0, by omega⟩ hrn
    dsimp only at hlt
    omega
  have hr_uniq : ∀ i : Fin bPairs.length, r ∈ bPairs[i].1 ↔ i.1 = 0 := by
    intro i
    constructor
    · intro hi
      obtain ⟨_, _, huniq⟩ := hbp_part r htbl.root_mem
      exact congrArg Fin.val ((huniq i hi).trans (huniq ⟨0, by omega⟩ hr0).symm)
    · intro h0; have hEq : i = ⟨0, by omega⟩ := Fin.ext h0; exact hEq.symm ▸ hr0
  -- Parent index `parIdx : Fin bPairs.length → Fin bPairs.length` with `parIdx i < i` for `i ≠ 0`.
  have hpar_ex : ∀ i : Fin bPairs.length, i.1 ≠ 0 →
      ∃ j : Fin bPairs.length, j.1 < i.1 ∧
        (if decide (bPairs[i].2 ∈ bPairs[i].1) then bfsParent tbl bPairs[i].2 else bPairs[i].2) ∈
          bPairs[j].1 := fun i hi0 => hbp_anc i (fun hr => hi0 ((hr_uniq i).mp hr))
  classical
  let parIdx : Fin bPairs.length → Fin bPairs.length := fun i =>
    if h : i.1 = 0 then ⟨0, by omega⟩ else (hpar_ex i h).choose
  have hpar_spec : ∀ i : Fin bPairs.length, i.1 ≠ 0 →
      (parIdx i).1 < i.1 ∧
      (if decide (bPairs[i].2 ∈ bPairs[i].1) then bfsParent tbl bPairs[i].2 else bPairs[i].2) ∈
        bPairs[parIdx i].1 := by
    intro i hi0
    dsimp only [parIdx]
    simp only [hi0, ↓reduceDIte]
    exact (hpar_ex i hi0).choose_spec
  -- Distance bound along every tree edge `(toV i, toV (parIdx i))` (`i ≠ 0`):
  have hedge_dist : ∀ i : Fin bPairs.length, i.1 ≠ 0 →
      matGet D (toV i).1.1 (toV (parIdx i)).1.1 ≤ (3 * kS - 2) * W := by
    intro i hi0
    set j := parIdx i
    obtain ⟨_, hanc_j⟩ := hpar_spec i hi0
    set a := (toV i).1.1
    set b := (toV j).1.1
    set vi := bPairs[i].2
    set vj := bPairs[j].2
    set anc := if decide (vi ∈ bPairs[i].1) then bfsParent tbl vi else vi
    have hbi := hbp_ok _ (List.getElem_mem i.2)
    have hbj := hbp_ok _ (List.getElem_mem j.2)
    have ha_bi : a ∈ bPairs[i].1 := (hcol_spec _ (List.getElem_mem i.2)).1
    have hb_bj : b ∈ bPairs[j].1 := (hcol_spec _ (List.getElem_mem j.2)).1
    have haS : a ∈ S := hbi.2.2.1 a ha_bi
    have hbS : b ∈ S := hbj.2.2.1 b hb_bj
    have hviS : vi ∈ S := hbi.2.2.2.1
    have hvjS : vj ∈ S := hbj.2.2.2.1
    have hancS : anc ∈ S := hbj.2.2.1 anc hanc_j
    have h1 : matGet D a vi ≤ (kS - 1) * W :=
      (dist_to_subtree_root_le hK htbl hSb hW (fun _ h => h) (hbi.2.2.2.2 a ha_bi).1).trans
        (Nat.mul_le_mul_right W (hbi.2.2.2.2 a ha_bi).2)
    have h2 : matGet D vi anc ≤ W := by
      dsimp only [anc]
      by_cases hvi_in : vi ∈ bPairs[i].1
      · simp only [hvi_in, decide_true, ↓reduceIte]
        have hvi_ne_r : vi ≠ r := fun h => hi0 ((hr_uniq i).mp (h ▸ hvi_in))
        exact hW vi hviS hvi_ne_r
      · simp only [hvi_in, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h0 : matGet D vi vi = 0 := hK.dist_self vi (hSb vi hviS)
        rw [h0]; exact Nat.zero_le W
    have h3 : matGet D anc vj ≤ (kS - 1) * W :=
      (dist_to_subtree_root_le hK htbl hSb hW (fun _ h => h) (hbj.2.2.2.2 anc hanc_j).1).trans
        (Nat.mul_le_mul_right W (hbj.2.2.2.2 anc hanc_j).2)
    have h4 : matGet D vj b ≤ (kS - 1) * W := by
      have hsym : matGet D vj b = matGet D b vj := hK.isMetric.symm vj (hSb vj hvjS) b (hSb b hbS)
      rw [hsym]
      exact (dist_to_subtree_root_le hK htbl hSb hW (fun _ h => h) (hbj.2.2.2.2 b hb_bj).1).trans
        (Nat.mul_le_mul_right W (hbj.2.2.2.2 b hb_bj).2)
    have ht1 : matGet D a anc ≤ matGet D a vi + matGet D vi anc :=
      hK.isMetric.triangle a (hSb a haS) vi (hSb vi hviS) anc (hSb anc hancS)
    have ht2 : matGet D a vj ≤ matGet D a anc + matGet D anc vj :=
      hK.isMetric.triangle a (hSb a haS) anc (hSb anc hancS) vj (hSb vj hvjS)
    have ht3 : matGet D a b ≤ matGet D a vj + matGet D vj b :=
      hK.isMetric.triangle a (hSb a haS) vj (hSb vj hvjS) b (hSb b hbS)
    have hmul : (kS - 1) * W + W + (kS - 1) * W + (kS - 1) * W = (3 * kS - 2) * W := by
      have hks : (kS - 1) + 1 + (kS - 1) + (kS - 1) = 3 * kS - 2 := by omega
      calc (kS - 1) * W + W + (kS - 1) * W + (kS - 1) * W
          = ((kS - 1) + 1 + (kS - 1) + (kS - 1)) * W := by ring
        _ = (3 * kS - 2) * W := by rw [hks]
    omega
  -- Graph isomorphism between `SimpleGraph.parentGraph parIdx` and `edgeListGraph D ct.1 ct.2`:
  have hedges_iff : ∀ i j : Fin bPairs.length,
      ((toV i).1.1, (toV j).1.1) ∈ ct.2 ↔ i.1 ≠ 0 ∧ parIdx i = j := by
    intro i j
    simp only [ct, dbstColorTree, List.mem_map, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨bp, ⟨hbp_mem, hnr⟩, hpair⟩
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hbp_mem
      have hi'_ne : i' ≠ 0 := fun h => hnr ((hr_uniq ⟨i', hi'⟩).mpr h)
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
      have hii' : i = ⟨i', hi'⟩ := htoV_bij.1 (Subtype.ext (Fin.ext h1.symm))
      subst hii'
      refine ⟨hi'_ne, ?_⟩
      have hanc_mem := (hpar_spec ⟨i', hi'⟩ hi'_ne).2
      have hbk := hbk_eq (parIdx ⟨i', hi'⟩) _ hanc_mem
      simp only [bLists, Fin.getElem_fin] at hbk
      rw [hbk] at h2
      exact htoV_bij.1 (Subtype.ext (Fin.ext h2))
    · rintro ⟨hi0, rfl⟩
      refine ⟨bPairs[i], ⟨List.getElem_mem i.2, fun hr => hi0 ((hr_uniq i).mp hr)⟩, ?_⟩
      have hanc_mem := (hpar_spec i hi0).2
      have hbk := hbk_eq (parIdx i) _ hanc_mem
      dsimp only [bLists] at hbk
      rw [hbk]
  let iso : SimpleGraph.parentGraph parIdx ≃g edgeListGraph D ct.1 ct.2 :=
    { toEquiv := Equiv.ofBijective toV htoV_bij
      map_rel_iff' := by
        intro i j
        simp only [Equiv.ofBijective_apply, edgeListGraph_adj, SimpleGraph.parentGraph_adj]
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · refine ⟨fun hEq => hne (congrArg toV hEq), Or.inl ((hedges_iff i j).mp h1).2⟩
          · refine ⟨fun hEq => hne (congrArg toV hEq), Or.inr ((hedges_iff j i).mp h2).2⟩
        · rintro ⟨hne, h1 | h2⟩
          · have hi0 : i.1 ≠ 0 := fun h => hne (by
              have hpi : parIdx i = ⟨0, by omega⟩ := by simp [parIdx, h]
              exact Fin.ext (by rw [← h1, hpi]; dsimp; omega))
            exact ⟨fun hEq => hne (htoV_bij.1 hEq), Or.inl ((hedges_iff i j).mpr ⟨hi0, h1⟩)⟩
          · have hj0 : j.1 ≠ 0 := fun h => hne (by
              have hpj : parIdx j = ⟨0, by omega⟩ := by simp [parIdx, h]
              exact (Fin.ext (by rw [← h2, hpj]; dsimp; omega)).symm)
            exact ⟨fun hEq => hne (htoV_bij.1 hEq), Or.inr ((hedges_iff j i).mpr ⟨hj0, h2⟩)⟩ }
  have hT_par : (SimpleGraph.parentGraph parIdx).IsTree :=
    isTree_parentGraph_of_rank_lt ⟨0, by omega⟩ parIdx Fin.val
      (by dsimp only [parIdx]; simp)
      (fun i hi => (hpar_spec i (fun h => hi (Fin.ext h))).1)
  have hT_ct : (edgeListGraph D ct.1 ct.2).IsTree := by
    have : Nonempty (selectedVerts D ct.1) := ⟨iso ⟨0, by omega⟩⟩
    refine ⟨⟨fun x y => ?_⟩, fun x cy hcy =>
      hT_par.2 (cy.map iso.symm.toHom) (hcy.map iso.symm.injective)⟩
    obtain ⟨w⟩ := hT_par.1 (iso.symm x) (iso.symm y)
    exact ⟨(w.map iso.toHom).copy (iso.apply_symm_apply x) (iso.apply_symm_apply y)⟩
  refine ⟨hT_ct, hmem_sel, ?_⟩
  rw [graphBottleneckNat_le_iff]
  intro x y hxy
  obtain ⟨i, rfl⟩ := htoV_bij.2 x
  obtain ⟨j, rfl⟩ := htoV_bij.2 y
  rw [← matGet_eq_finDist]
  rcases (edgeListGraph_adj.mp hxy).2 with h1 | h2
  · obtain ⟨hi0, rfl⟩ := (hedges_iff i j).mp h1
    exact hedge_dist i hi0
  · obtain ⟨hj0, rfl⟩ := (hedges_iff j i).mp h2
    have hsym : matGet D (toV (parIdx j)).1.1 (toV j).1.1 =
        matGet D (toV j).1.1 (toV (parIdx j)).1.1 :=
      hK.isMetric.symm (toV (parIdx j)).1.1 (toV (parIdx j)).1.2 (toV j).1.1 (toV j).1.2
    rw [hsym]
    exact hedge_dist j hj0

private theorem dbstSolveSub_spec {k : ℕ} {D : List (List ℕ)} {tuples : List (List ℕ)}
    {mst : List (ℕ × ℕ)} {S : List ℕ} {kS W : ℕ}
    (hinst : IsEncodedMetricDBSTInstance k D tuples)
    (hSnd : S.Nodup) (hSne : S ≠ []) (hSb : ∀ v ∈ S, v < D.length)
    (hST : (edgeListGraph D S (inducedEdges S mst)).IsTree)
    (hkS1 : 1 ≤ kS) (hSkS : ∀ A ∈ tuples, (A.filter fun v => decide (v ∈ S)).length = kS)
    (hW : ∀ e ∈ inducedEdges S mst, matGet D e.1 e.2 ≤ W) :
    let trees := dbstSolveSub mst tuples S
    trees.length = kS ∧
    (∀ c : Fin trees.length, (edgeListGraph D trees[c].1 trees[c].2).IsTree) ∧
    (∀ c : Fin trees.length, ∀ x : Fin D.length, x ∈ selectedVerts D trees[c].1 → (x : ℕ) ∈ S) ∧
    Pairwise (fun c₁ c₂ : Fin trees.length =>
      Disjoint (selectedVerts D trees[c₁].1) (selectedVerts D trees[c₂].1)) ∧
    (∀ c : Fin trees.length, ∀ i : Fin tuples.length,
      ∃! x : Fin D.length, x ∈ selectedVerts D trees[c].1 ∧ (x : ℕ) ∈ tuples[i]) ∧
    ∀ c : Fin trees.length,
      graphBottleneckNat D (edgeListGraph D trees[c].1 trees[c].2) ≤ (3 * kS - 2) * W := by
  intro trees
  obtain ⟨hK, hk1, htn1, hTup, hPart⟩ := isEncodedMetricDBSTInstance_iff.mp hinst
  set E := inducedEdges S mst
  set tuplesS := gbstRestrictClusters tuples S
  have hhd_mem : tuples.headD [] ∈ tuples := by
    cases h : tuples with
    | nil => rw [h] at htn1; simp at htn1
    | cons _ _ => simp
  have hkS_eq : (tuplesS.headD []).length = kS := by
    cases h : tuples with
    | nil => rw [h] at htn1; simp at htn1
    | cons A0 tl =>
      have hA0 : A0 ∈ tuples := h ▸ List.mem_cons_self
      simpa only [tuplesS, h, gbstRestrictClusters_cons, List.headD_cons] using hSkS A0 hA0
  by_cases hkS_le1 : kS ≤ 1
  · have hkS_one : kS = 1 := by omega
    have htrees_eq : trees = [(S, E)] := by
      simp only [trees, dbstSolveSub, E, tuplesS, hkS_eq, decide_eq_true hkS_le1, ↓reduceIte]
    have htrees_len : trees.length = 1 := by rw [htrees_eq]; rfl
    have htree0 : ∀ c : Fin trees.length, trees[c] = (S, E) := fun c => by
      have hc0 : c.1 = 0 := by have := c.2; omega
      have h1 : trees[c.1]'c.2 = ([(S, E)])[c.1]'(by have := c.2; simp; omega) :=
        List.getElem_of_eq htrees_eq c.2
      simpa only [Fin.getElem_fin, hc0, List.getElem_cons_zero] using h1
    refine ⟨by omega, fun c => by rw [htree0 c]; exact hST, fun c x hx => ?_, fun c₁ c₂ hne => ?_,
      fun c i => ?_, fun c => ?_⟩
    · rw [htree0 c] at hx
      exact mem_selectedVerts.mp hx
    · exfalso; have h1 := c₁.2; have h2 := c₂.2; exact hne (Fin.ext (by omega))
    · rw [htree0 c]
      have h1 := hSkS tuples[i] (List.getElem_mem i.2)
      rw [hkS_one] at h1
      cases hfl : tuples[i].filter fun v => decide (v ∈ S) with
      | nil => rw [hfl] at h1; simp at h1
      | cons v tl =>
        have htl : tl = [] := by rw [hfl] at h1; simpa using h1
        subst htl
        have hv := List.mem_filter.mp (hfl ▸ List.mem_cons_self)
        refine ⟨⟨v, hSb v (of_decide_eq_true hv.2)⟩,
          ⟨mem_selectedVerts.mpr (of_decide_eq_true hv.2), hv.1⟩, ?_⟩
        rintro y ⟨hyS, hyT⟩
        have hyf : y.1 ∈ tuples[i].filter fun u => decide (u ∈ S) :=
          List.mem_filter.mpr ⟨hyT, decide_eq_true (mem_selectedVerts.mp hyS)⟩
        rw [hfl, List.mem_singleton] at hyf
        exact Fin.ext hyf
    · rw [htree0 c, hkS_one, graphBottleneckNat_le_iff]
      intro u v huv
      rw [← matGet_eq_finDist]
      rcases (edgeListGraph_adj.mp huv).2 with h1 | h2
      · exact (hW _ h1).trans (by omega)
      · have hsym : matGet D u.1.1 v.1.1 = matGet D v.1.1 u.1.1 :=
          hK.isMetric.symm u.1.1 u.1.2 v.1.1 v.1.2
        rw [hsym]; exact (hW _ h2).trans (by omega)
  · have hkS2 : 2 ≤ kS := by omega
    set r := S.headD 0
    have hr_S : r ∈ S := by
      cases h : S with
      | nil => exact absurd h hSne
      | cons a _ => simp [r, h]
    set tbl := bfsTable S E r
    obtain ⟨htbl, hViff, hVlen, hVedge⟩ := isValidBfsTable_of_isTree hSnd hSb hST hr_S
    have hVb : ∀ v ∈ bfsVerts tbl, v < D.length := fun v hv => hSb v ((hViff v).mp hv)
    have hVW : ∀ v ∈ bfsVerts tbl, v ≠ r → matGet D v (bfsParent tbl v) ≤ W := by
      intro v hv hne
      rcases hVedge v hv hne with h1 | h2
      · exact hW _ h1
      · have hsym : matGet D v (bfsParent tbl v) = matGet D (bfsParent tbl v) v :=
          hK.isMetric.symm v (hVb v hv) (bfsParent tbl v) (hVb _ (htbl.step v hv hne).1)
        rw [hsym]
        exact hW _ h2
    -- Prove `S.length = tuples.length * kS` via `tuplesS.flatten`.
    have hTupS_nd : tuplesS.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun A hA => ?_, ?_⟩
      · obtain ⟨A0, hA0, rfl⟩ := List.mem_map.mp hA
        exact (hTup A0 hA0).2.1.filter _
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij x hxi hxj
        have hi' : i < tuples.length := by rwa [gbstRestrictClusters_length] at hi
        have hj' : j < tuples.length := by rwa [gbstRestrictClusters_length] at hj
        rw [gbstRestrictClusters_getElem tuples S hi, List.mem_filter, decide_eq_true_eq] at hxi
        rw [gbstRestrictClusters_getElem tuples S hj, List.mem_filter, decide_eq_true_eq] at hxj
        obtain ⟨_, _, huniq⟩ := hPart x (hSb x hxi.2)
        have hEq := (huniq ⟨i, hi'⟩ hxi.1).trans (huniq ⟨j, hj'⟩ hxj.1).symm
        have := congrArg Fin.val hEq; dsimp only at this; omega
    have hTupS_iff : ∀ v, v ∈ tuplesS.flatten ↔ v ∈ S := by
      intro v
      rw [mem_flatten_gbstRestrictClusters]
      constructor
      · exact fun h => h.2
      · intro hvS
        obtain ⟨i, hvi, _⟩ := hPart v (hSb v hvS)
        exact ⟨⟨tuples[i], List.getElem_mem i.2, hvi⟩, hvS⟩
    have hTupS_len : tuplesS.flatten.length = tuples.length * kS := by
      rw [List.length_flatten]
      have hmap : tuplesS.map List.length = List.replicate tuples.length kS := by
        apply List.ext_getElem
          (by rw [List.length_map, gbstRestrictClusters_length, List.length_replicate])
        intro i hi _
        have hiS : i < tuplesS.length := by rwa [List.length_map] at hi
        have hiT : i < tuples.length := by rwa [gbstRestrictClusters_length] at hiS
        rw [List.getElem_map, gbstRestrictClusters_getElem tuples S hiS, List.getElem_replicate]
        exact hSkS tuples[i] (List.getElem_mem hiT)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hSlen : (bfsVerts tbl).length = tuples.length * kS := by
      rw [hVlen, ← List.toFinset_card_of_nodup hSnd, ← hTupS_len,
        ← List.toFinset_card_of_nodup hTupS_nd]
      congr 1; ext v; simp only [List.mem_toFinset, hTupS_iff]
    set bPairs := dbstPeelBuckets tbl kS tuples.length
    obtain ⟨hbp_len, hbp_ok, hbp_part, hbp_anc⟩ := dbstPeelBuckets_spec htbl hkS2 hSlen
    set bLists := bPairs.map Prod.fst
    have hEqPair : IsListEquipartitionPair tuples.length kS tuplesS bLists := by
      rw [isListEquipartitionPair_iff]
      refine ⟨gbstRestrictClusters_length tuples S, by rw [List.length_map]; exact hbp_len,
        fun l hl => ?_, fun l hl => ?_, hTupS_nd, ?_, fun x => ?_⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hl; exact hSkS A hA
      · obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hl; exact (hbp_ok bp hbp).1
      · rw [List.nodup_flatten]
        refine ⟨fun l hl => ?_, ?_⟩
        · obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hl; exact (hbp_ok bp hbp).2.1
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij x hxi hxj
          simp only [bLists, List.length_map] at hi hj
          simp only [bLists, List.getElem_map] at hxi hxj
          have hxV := (hbp_ok _ (List.getElem_mem hi)).2.2.1 x hxi
          obtain ⟨_, _, huniq⟩ := hbp_part x hxV
          have hEq := (huniq ⟨i, hi⟩ hxi).trans (huniq ⟨j, hj⟩ hxj).symm
          have := congrArg Fin.val hEq; dsimp only at this; omega
      · rw [hTupS_iff, ← hViff]
        constructor
        · intro hxV
          obtain ⟨i, hxi, _⟩ := hbp_part x hxV
          exact List.mem_flatten.mpr
            ⟨bPairs[i].1, List.mem_map.mpr ⟨bPairs[i], List.getElem_mem i.2, rfl⟩, hxi⟩
        · intro hxB
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hxB
          obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hl
          exact (hbp_ok bp hbp).2.2.1 x hxl
    set lab := commonPartitionLabeling (tuplesS, bLists)
    obtain ⟨hlab_x, hlab_A, hlab_B⟩ := commonPartitionLabeling_correct htn1 hEqPair
    have hlab_B' : ∀ bp ∈ bPairs, ∀ c < kS, ∃! x, x ∈ bp.1 ∧ (x, c) ∈ lab := fun bp hbp c hc =>
      hlab_B bp.1 (List.mem_map.mpr ⟨bp, hbp, rfl⟩) c hc
    have htrees_eq : trees = (List.range kS).map fun c => dbstColorTree tbl bPairs lab r c := by
      have hfls : decide (kS ≤ 1) = false := decide_eq_false hkS_le1
      simp only [trees, dbstSolveSub, E, tuplesS, hkS_eq, hfls, Bool.false_eq_true, ↓reduceIte,
        r, tbl, bPairs, lab, bLists]
    have htrees_len : trees.length = kS := by rw [htrees_eq]; simp
    have htree_at : ∀ c : Fin trees.length,
        trees[c] = dbstColorTree tbl bPairs lab r c.1 := fun c => by
      have hc : c.1 < kS := by rw [← htrees_len]; exact c.2
      have h1 : trees[c.1]'c.2 =
          ((List.range kS).map fun i => dbstColorTree tbl bPairs lab r i)[c.1]'(by
            simp only [List.length_map, List.length_range]; exact hc) :=
        List.getElem_of_eq htrees_eq c.2
      simpa only [Fin.getElem_fin, List.getElem_map, List.getElem_range] using h1
    have hct := fun (c : Fin trees.length) =>
      dbstColorTree_spec hK htbl hVb hVW hkS2 htn1 hbp_len hbp_ok hbp_part hbp_anc hlab_B'
        (by rw [← htrees_len]; exact c.2)
    refine ⟨htrees_len, fun c => by rw [htree_at c]; exact (hct c).1, fun c x hx => ?_,
      fun c₁ c₂ hne => ?_, fun c i => ?_, fun c => by rw [htree_at c]; exact (hct c).2.2⟩
    · rw [htree_at c] at hx
      obtain ⟨j, hxj, _⟩ := ((hct c).2.1 x).mp hx
      exact (hViff x.1).mp ((hbp_ok _ (List.getElem_mem j.2)).2.2.1 x.1 hxj)
    · dsimp only; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [htree_at c₁] at hx1; rw [htree_at c₂] at hx2
      obtain ⟨j₁, hx1j, hx1c⟩ := ((hct c₁).2.1 x).mp hx1
      obtain ⟨_, _, hx2c⟩ := ((hct c₂).2.1 x).mp hx2
      have hx_inA : (x : ℕ) ∈ tuplesS.flatten :=
        (hTupS_iff x.1).mpr ((hViff x.1).mp ((hbp_ok _ (List.getElem_mem j₁.2)).2.2.1 x.1 hx1j))
      obtain ⟨_, _, huniq⟩ := hlab_x x.1 hx_inA
      have hc1 : c₁.1 < kS := by rw [← htrees_len]; exact c₁.2
      have hc2 : c₂.1 < kS := by rw [← htrees_len]; exact c₂.2
      have hEq := (huniq c₁.1 ⟨hc1, hx1c⟩).trans (huniq c₂.1 ⟨hc2, hx2c⟩).symm
      exact hne (Fin.ext hEq)
    · rw [htree_at c]
      have hAi_mem : tuples[i].filter (fun v => decide (v ∈ S)) ∈ tuplesS :=
        List.mem_map.mpr ⟨tuples[i], List.getElem_mem i.2, rfl⟩
      obtain ⟨x, ⟨hxAi, hxc⟩, huniq⟩ := hlab_A _ hAi_mem c.1 (by rw [← htrees_len]; exact c.2)
      obtain ⟨hxT, hxS⟩ := List.mem_filter.mp hxAi
      have hxV : x ∈ bfsVerts tbl := (hViff x).mpr (of_decide_eq_true hxS)
      obtain ⟨j, hxj, _⟩ := hbp_part x hxV
      refine ⟨⟨x, hSb x (of_decide_eq_true hxS)⟩,
        ⟨((hct c).2.1 _).mpr ⟨j, hxj, hxc⟩, hxT⟩, ?_⟩
      rintro y ⟨hy_sel, hyT⟩
      obtain ⟨j', hyj', hyc⟩ := ((hct c).2.1 y).mp hy_sel
      have hyS : (y : ℕ) ∈ S := (hViff y.1).mp ((hbp_ok _ (List.getElem_mem j'.2)).2.2.1 y.1 hyj')
      exact Fin.ext (huniq y.1 ⟨List.mem_filter.mpr ⟨hyT, decide_eq_true hyS⟩, hyc⟩)

/-- **Theorem 3 (`\label{kDBST-thr}`, `main.tex:188-254`)**: There exists a uniform multi-tape
Turing-machine polynomial-time (`ComputableInPolyTime`) $(3k-2)$-approximation algorithm for the
metric $k$-disjoint bottleneck spanning tree problem on encoded metric instances. -/
theorem exists_polytime_kDBST_approx :
    ∃ A : List (List ℕ) × List (List ℕ) → List (List ℕ × List (ℕ × ℕ)),
      ComputableInPolyTime A encGBSTInstance encPBSTOutput ∧
      ∀ k D tuples, IsEncodedMetricDBSTInstance k D tuples →
        IsFeasibleEncodedDBST k D tuples (A (D, tuples)) ∧
        ∀ parts, IsFeasibleEncodedDBST k D tuples parts →
          pbstOutputBottleneckNat D (A (D, tuples)) ≤
            (3 * k - 2) * pbstOutputBottleneckNat D parts := by
  refine ⟨polyDBSTApprox, computableInPolyTime_polyDBSTApprox, fun k D tuples hinst => ?_⟩
  obtain ⟨hK, hk1, htn1, hTup, hPart⟩ := isEncodedMetricDBSTInstance_iff.mp hinst
  set mst := kruskalMST D (List.range D.length)
  set subs := dbstFinalSubs D mst tuples
  obtain ⟨hblocks, hpart, hsum⟩ := dbstFinalSubs_spec hinst
  have hhd_mem : tuples.headD [] ∈ tuples := by
    cases h : tuples with
    | nil => rw [h] at htn1; simp at htn1
    | cons _ _ => simp
  have hsub_props : ∀ S ∈ subs, ∃ kS, 1 ≤ kS ∧ kS ≤ k ∧
      (dbstSolveSub mst tuples S).length = kS ∧
      (∀ c : Fin (dbstSolveSub mst tuples S).length,
        (edgeListGraph D (dbstSolveSub mst tuples S)[c].1
          (dbstSolveSub mst tuples S)[c].2).IsTree) ∧
      (∀ c : Fin (dbstSolveSub mst tuples S).length,
        ∀ x : Fin D.length, x ∈ selectedVerts D (dbstSolveSub mst tuples S)[c].1 → (x : ℕ) ∈ S) ∧
      Pairwise (fun c₁ c₂ : Fin (dbstSolveSub mst tuples S).length =>
        Disjoint (selectedVerts D (dbstSolveSub mst tuples S)[c₁].1)
          (selectedVerts D (dbstSolveSub mst tuples S)[c₂].1)) ∧
      (∀ c : Fin (dbstSolveSub mst tuples S).length, ∀ i : Fin tuples.length,
        ∃! x : Fin D.length, x ∈ selectedVerts D (dbstSolveSub mst tuples S)[c].1 ∧
          (x : ℕ) ∈ tuples[i]) ∧
      (∀ parts, IsFeasibleEncodedDBST k D tuples parts →
        ∀ c : Fin (dbstSolveSub mst tuples S).length,
          graphBottleneckNat D
            (edgeListGraph D (dbstSolveSub mst tuples S)[c].1 (dbstSolveSub mst tuples S)[c].2) ≤
            (3 * k - 2) * pbstOutputBottleneckNat D parts) ∧
      ((tuples.headD []).filter fun v => decide (v ∈ S)).length = kS := by
    intro S hS
    obtain ⟨hSnd, hSne, hSb, hST, _, ⟨kS, hkS1, hkSk, hSkS⟩, hopt_bd⟩ := hblocks S hS
    set W0 := (inducedEdges S mst).foldl (fun acc e => max acc (matGet D e.1 e.2)) 0
    have hW0_ge : ∀ e ∈ inducedEdges S mst, matGet D e.1 e.2 ≤ W0 := by
      have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ),
          init ≤ L.foldl (fun acc e => max acc (matGet D e.1 e.2)) init ∧
          ∀ e ∈ L, matGet D e.1 e.2 ≤ L.foldl (fun acc e => max acc (matGet D e.1 e.2)) init := by
        intro L; induction L with
        | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
        | cons a t ih =>
          intro init; simp only [List.foldl_cons]
          obtain ⟨h1, h2⟩ := ih (max init (matGet D a.1 a.2))
          refine ⟨(le_max_left _ _).trans h1, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | ht
          · exact (le_max_right _ _).trans h1
          · exact h2 e ht
      exact (hgen _ 0).2
    have hW0_le : ∀ parts, IsFeasibleEncodedDBST k D tuples parts →
        W0 ≤ pbstOutputBottleneckNat D parts := by
      intro parts hfeas
      have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ),
          init ≤ pbstOutputBottleneckNat D parts →
          (∀ e ∈ L, matGet D e.1 e.2 ≤ pbstOutputBottleneckNat D parts) →
          L.foldl (fun acc e => max acc (matGet D e.1 e.2)) init ≤
            pbstOutputBottleneckNat D parts := by
        intro L; induction L with
        | nil => intro _ hi _; exact hi
        | cons a t ih =>
          intro init hi hall; simp only [List.foldl_cons]
          exact ih _ (max_le hi (hall a List.mem_cons_self))
            (fun e he => hall e (List.mem_cons_of_mem a he))
      exact hgen _ 0 (Nat.zero_le _) (hopt_bd parts hfeas)
    obtain ⟨hlen, htr, hsub, hdisj, hhit, hbot⟩ :=
      dbstSolveSub_spec hinst hSnd hSne hSb hST hkS1 hSkS hW0_ge
    refine ⟨kS, hkS1, hkSk, hlen, htr, hsub, hdisj, hhit, fun parts hfeas c => ?_, hSkS _ hhd_mem⟩
    have h1 := hbot c
    have h2 : (3 * kS - 2) * W0 ≤ (3 * k - 2) * pbstOutputBottleneckNat D parts :=
      Nat.mul_le_mul (by omega) (hW0_le parts hfeas)
    exact h1.trans h2
  -- Flatten all block solutions:
  set out := polyDBSTApprox (D, tuples)
  have hout_eq : out = subs.flatMap fun S => dbstSolveSub mst tuples S := rfl
  -- Helper: track flatMap indices back to `(block index, local tree index)`.
  have hflat : ∀ (L : List (List ℕ)), (∀ S ∈ L, S ∈ subs) →
      (L.flatMap fun S => dbstSolveSub mst tuples S).length =
        (L.map fun S => ((tuples.headD []).filter fun v => decide (v ∈ S)).length).sum ∧
      (∀ idx : Fin (L.flatMap fun S => dbstSolveSub mst tuples S).length,
        ∃ (bi : Fin L.length) (ci : Fin (dbstSolveSub mst tuples L[bi]).length),
          (L.flatMap fun S => dbstSolveSub mst tuples S)[idx] =
            (dbstSolveSub mst tuples L[bi])[ci]) ∧
      Pairwise (fun i j : Fin (L.flatMap fun S => dbstSolveSub mst tuples S).length =>
        (∀ b₁ b₂ : Fin L.length, b₁ ≠ b₂ →
          ∀ v, v ∈ L[b₁] → v ∉ L[b₂]) →
        Disjoint
          (selectedVerts D (L.flatMap fun S => dbstSolveSub mst tuples S)[i].1)
          (selectedVerts D (L.flatMap fun S => dbstSolveSub mst tuples S)[j].1)) := by
    intro L
    induction L with
    | nil =>
      intro _; refine ⟨by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | cons S0 tl ih =>
      intro hL
      have hS0 := hsub_props S0 (hL S0 List.mem_cons_self)
      obtain ⟨k0, _, _, hlen0, _, hsub0, hdisj0, _, _, hk0_eq⟩ := hS0
      obtain ⟨hlen_tl, hidx_tl, hdisj_tl⟩ := ih (fun S hS => hL S (List.mem_cons_of_mem S0 hS))
      set A := dbstSolveSub mst tuples S0
      set B := tl.flatMap fun S => dbstSolveSub mst tuples S
      have hcat : ((S0 :: tl).flatMap fun S => dbstSolveSub mst tuples S) = A ++ B := rfl
      have hlen_cat : ((S0 :: tl).flatMap fun S => dbstSolveSub mst tuples S).length =
          A.length + B.length := by rw [hcat, List.length_append]
      have hget_left : ∀ (i : ℕ) (hi : i < A.length)
          (hi2 : i < ((S0 :: tl).flatMap fun S => dbstSolveSub mst tuples S).length),
          ((S0 :: tl).flatMap fun S => dbstSolveSub mst tuples S)[i]'hi2 = A[i]'hi := by
        intro i hi hi2; simp only [List.flatMap_cons]; exact List.getElem_append_left hi
      have hget_right : ∀ (i : ℕ) (hge : A.length ≤ i)
          (hi2 : i < ((S0 :: tl).flatMap fun S => dbstSolveSub mst tuples S).length),
          ((S0 :: tl).flatMap fun S => dbstSolveSub mst tuples S)[i]'hi2 =
            B[i - A.length]'(by omega) := by
        intro i hge hi2; simp only [List.flatMap_cons]; exact List.getElem_append_right hge
      refine ⟨?_, ?_, ?_⟩
      · rw [hlen_cat, hlen0, hlen_tl, List.map_cons, List.sum_cons, hk0_eq]
      · intro idx
        by_cases hlt : idx.1 < A.length
        · refine ⟨⟨0, by simp⟩, ⟨idx.1, hlt⟩, ?_⟩
          exact hget_left idx.1 hlt idx.2
        · have hge : A.length ≤ idx.1 := Nat.le_of_not_lt hlt
          have hltB : idx.1 - A.length < B.length := by have := idx.2; omega
          obtain ⟨bi, ci, hEq⟩ := hidx_tl ⟨idx.1 - A.length, hltB⟩
          refine ⟨⟨bi.1 + 1, by simp⟩, ci, ?_⟩
          exact (hget_right idx.1 hge idx.2).trans hEq
      · intro i j hij hLdisj
        have hdisj_tl' : ∀ b₁ b₂ : Fin tl.length, b₁ ≠ b₂ → ∀ v, v ∈ tl[b₁] → v ∉ tl[b₂] :=
          fun b₁ b₂ hne v hv => hLdisj ⟨b₁.1 + 1, by simp⟩ ⟨b₂.1 + 1, by simp⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) v hv
        have hcross : ∀ (iA : Fin A.length) (jB : Fin B.length),
            Disjoint (selectedVerts D A[iA].1) (selectedVerts D B[jB].1) := by
          intro iA jB
          obtain ⟨bi, ci, hEq⟩ := hidx_tl jB
          have hEq' : B[jB] = (dbstSolveSub mst tuples tl[bi])[ci] := hEq
          rw [hEq', Finset.disjoint_left]
          intro x hxA hxB
          obtain ⟨_, _, _, _, _, hsub_b, _, _, _, _⟩ :=
            hsub_props tl[bi] (hL _ (List.mem_cons_of_mem S0 (List.getElem_mem bi.2)))
          exact hLdisj ⟨0, by simp⟩ ⟨bi.1 + 1, by simp⟩
            (fun h => by have := congrArg Fin.val h; simp at this) x.1
            (hsub0 iA x hxA) (hsub_b ci x hxB)
        by_cases hi : i.1 < A.length <;> by_cases hj : j.1 < A.length
        · simp only [Fin.getElem_fin]
          rw [hget_left i.1 hi i.2, hget_left j.1 hj j.2]
          have hneA : (⟨i.1, hi⟩ : Fin A.length) ≠ ⟨j.1, hj⟩ :=
            fun h => hij (Fin.ext (Fin.mk.inj h))
          exact hdisj0 hneA
        · have hge : A.length ≤ j.1 := Nat.le_of_not_lt hj
          have hltB : j.1 - A.length < B.length := by have := j.2; omega
          simp only [Fin.getElem_fin]
          rw [hget_left i.1 hi i.2, hget_right j.1 hge j.2]
          exact hcross ⟨i.1, hi⟩ ⟨j.1 - A.length, hltB⟩
        · have hge : A.length ≤ i.1 := Nat.le_of_not_lt hi
          have hltB : i.1 - A.length < B.length := by have := i.2; omega
          simp only [Fin.getElem_fin]
          rw [hget_right i.1 hge i.2, hget_left j.1 hj j.2]
          exact (hcross ⟨j.1, hj⟩ ⟨i.1 - A.length, hltB⟩).symm
        · have hgei : A.length ≤ i.1 := Nat.le_of_not_lt hi
          have hgej : A.length ≤ j.1 := Nat.le_of_not_lt hj
          have hltBi : i.1 - A.length < B.length := by have := i.2; omega
          have hltBj : j.1 - A.length < B.length := by have := j.2; omega
          simp only [Fin.getElem_fin]
          rw [hget_right i.1 hgei i.2, hget_right j.1 hgej j.2]
          have hneB : (⟨i.1 - A.length, hltBi⟩ : Fin B.length) ≠ ⟨j.1 - A.length, hltBj⟩ :=
            fun h => hij (Fin.ext (by
              have hv : i.1 - A.length = j.1 - A.length := Fin.mk.inj h
              omega))
          exact hdisj_tl hneB hdisj_tl'
  obtain ⟨hout_len, hout_idx, hout_disj⟩ := hflat subs (fun _ h => h)
  have hsubs_disj : ∀ b₁ b₂ : Fin subs.length, b₁ ≠ b₂ → ∀ v, v ∈ subs[b₁] → v ∉ subs[b₂] := by
    intro b₁ b₂ hne v hv1 hv2
    have hvlt := (hblocks subs[b₁] (List.getElem_mem b₁.2)).2.2.1 v hv1
    obtain ⟨_, _, huniq⟩ := hpart v hvlt
    exact hne ((huniq b₁ hv1).trans (huniq b₂ hv2).symm)
  refine ⟨isFeasibleEncodedDBST_iff.mpr ⟨?_, ?_, ?_, ?_⟩, fun parts hfeas => ?_⟩
  · exact hout_len.trans hsum
  · intro c; obtain ⟨bi, ci, hEq⟩ := hout_idx c
    obtain ⟨_, _, _, _, htr, _, _, _, _, _⟩ := hsub_props subs[bi] (List.getElem_mem bi.2)
    have hEq' : out[c] = (dbstSolveSub mst tuples subs[bi])[ci] := hEq
    rw [hEq']; exact htr ci
  · intro c₁ c₂ hne; exact hout_disj hne hsubs_disj
  · intro c i; obtain ⟨bi, ci, hEq⟩ := hout_idx c
    obtain ⟨_, _, _, _, _, _, _, hhit, _, _⟩ := hsub_props subs[bi] (List.getElem_mem bi.2)
    have hEq' : out[c] = (dbstSolveSub mst tuples subs[bi])[ci] := hEq
    rw [hEq']; exact hhit ci i
  · rw [pbstOutputBottleneckNat_le_iff]
    intro c; obtain ⟨bi, ci, hEq⟩ := hout_idx c
    obtain ⟨_, _, _, _, _, _, _, _, hbot, _⟩ := hsub_props subs[bi] (List.getElem_mem bi.2)
    have hEq' : out[c] = (dbstSolveSub mst tuples subs[bi])[ci] := hEq
    rw [hEq']; exact hbot parts hfeas ci

/-- **Section 2.1 (`main.tex:195-217`)**: Specializing **Theorem 3** to `k = 2` yields a uniform
polynomial-time (`ComputableInPolyTime`) $4$-approximation algorithm for metric $2$-DBST
(`3 * 2 - 2 = 4`). -/
theorem exists_polytime_twoDBST_approx :
    ∃ A : List (List ℕ) × List (List ℕ) → List (List ℕ × List (ℕ × ℕ)),
      ComputableInPolyTime A encGBSTInstance encPBSTOutput ∧
      ∀ D tuples, IsEncodedMetricDBSTInstance 2 D tuples →
        IsFeasibleEncodedDBST 2 D tuples (A (D, tuples)) ∧
        ∀ parts, IsFeasibleEncodedDBST 2 D tuples parts →
          pbstOutputBottleneckNat D (A (D, tuples)) ≤
            4 * pbstOutputBottleneckNat D parts := by
  obtain ⟨A, hpoly, hspec⟩ := exists_polytime_kDBST_approx
  exact ⟨A, hpoly, fun D tuples hinst => hspec 2 D tuples hinst⟩

end Papers.arxiv_2111_05780

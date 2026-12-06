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

public import Papers.arxiv_2111_05780.PolyTimePBSTThreeHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-Time Subcase B3 for the $k = 3$ Tree Partitioner (Theorem 8)

This module implements and certifies the two main remaining-tree partition subcases of the $k = 3$
balanced tree partitioner (`main.tex:500-528`):

* `pbstThreeCaseB2`: splits `G` and `B` when `|Sv| > n` (`main.tex:526-527`).
* `pbstThreeCaseB3`: climbs `bfsAncList tbl v` to the lowest ancestor `w` with `|sub_rem2(w)| ≥ n`
  and splits `G` and `B` when `|Sv| < n` (`main.tex:515-525`).
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Subcase B3 (`|Sv| < n`) -/

/-- Encoding for `pbstThreeCaseB3` input `(((tbl, V), E), (((r, v), n), (R, Sv)))` (`n` unary). -/
abbrev encB3In :
    (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
      (((ℕ × ℕ) × ℕ) × ((List ℕ × List (ℕ × ℕ)) × (List ℕ × List (ℕ × ℕ))))) ↪ List Bool :=
  encPair
    (encPair (encPair (encList encBfsEntry) (encList encNat)) (encList (encPair encNat encNat)))
    (encPair (encPair (encPair encNat encNat) encUnary) (encPair encVertsEdges encVertsEdges))

/-- Helper: finds the lowest ancestor `w` of `v` with `n ≤ |bfsSubtree tbl rem2 w|`. -/
@[expose] def pbstFindHeavyAnc (tbl : List ((ℕ × ℕ) × ℕ)) (rem2 : List ℕ) (r v n : ℕ) : ℕ :=
  ((bfsAncList tbl v).reverse.filter fun u =>
    decide (n ≤ (bfsSubtree tbl rem2 u).length)).headD r

/-- Helper: finds the unique child `w₁` of `w` whose subtree contains `v`. -/
@[expose] def pbstChildToward (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (r w v : ℕ) : ℕ :=
  ((bfsChildren tbl V r w).filter fun c => decide (v ∈ bfsSubtree tbl V c)).headD v

/-- Helper: builds the remaining tree `(W₁', EW₁')` inside `sub(w₁) \ R`. -/
@[expose] def pbstBuildW1Prime (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (E : List (ℕ × ℕ))
    (v w1 : ℕ) (Sv : List ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  if decide (w1 = v) then Sv
  else
    let uTop := (bfsSubtree tbl V w1).filter fun u => !decide (u ∈ bfsSubtree tbl V v)
    (uTop ++ Sv.1, (bfsParent tbl v, v) :: (inducedEdges uTop E ++ Sv.2))

/-- Subcase B3 of `pbstThreeSplit` (`|Sv| < n`, `main.tex:515-525`): climbs to the lowest
ancestor `w` of `v` with `|sub_rem2(w)| ≥ n` and splits `V \ R` into `(G, B)` of size `n` with
bottleneck weight at most `2 * W`. -/
@[expose] def pbstThreeCaseB3 (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (E : List (ℕ × ℕ))
    (r v n : ℕ) (R Sv : List ℕ × List (ℕ × ℕ)) :
    (List ℕ × List (ℕ × ℕ)) × (List ℕ × List (ℕ × ℕ)) :=
  let rem2 := V.filter fun u => !decide (u ∈ R.1)
  let w := pbstFindHeavyAnc tbl rem2 r v n
  let w1 := pbstChildToward tbl V r w v
  let W1' := pbstBuildW1Prime tbl V E v w1 Sv
  let ws := (bfsChildren tbl V r w).filter fun c => !decide (c = w1)
  let topW := V.filter fun u => !decide (u ∈ bfsSubtree tbl V w)
  let topWE := (topW, inducedEdges topW E)
  if decide ((bfsSubtree tbl rem2 w).length = n) then
    let G0 := ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2))
    (glueSubtreeList tbl V E w G0 ws, topWE)
  else
    let kIdx := prefixSplitIdx tbl V ws (n - W1'.1.length)
    let preW := ws.take kIdx
    let uk := ws.getD kIdx 0
    let sufW := ws.drop (kIdx + 1)
    let nG := n - (W1'.1.length + (preW.flatMap (bfsSubtree tbl V)).length)
    let nB := (bfsSubtree tbl V uk).length + 1 - nG
    let sp := pbstThreeSplitChild tbl V E w uk nB
    let G0 := (sp.2.1 ++ W1'.1, (uk, w1) :: (sp.2.2 ++ W1'.2))
    let B0 := (topW ++ sp.1.1, (bfsParent tbl w, w) :: (topWE.2 ++ sp.1.2))
    (glueSubtreeList tbl V E uk G0 preW,
     glueSubtreeList tbl V E w B0 sufW)

private theorem computableInPolyTime_pbstFindHeavyAnc :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        pbstFindHeavyAnc p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat))
        (encPair (encPair encNat encNat) encUnary)) encNat := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encNN := encPair encNat encNat
  let encR := encPair encNN encUnary
  let encP := encPair encTL encR
  let encQ := encPair encP encNat
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1) encP encTL := fst encTL encR
  have hT : ComputableInPolyTime (fun p : _ × _ => p.1.1) encP encT := (fst encT encL).comp hTL
  have hr : ComputableInPolyTime (fun p : _ × _ => p.2.1.1) encP encNat :=
    (fst encNat encNat).comp ((fst encNN encUnary).comp (snd encTL encR))
  have hv : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encP encNat :=
    (snd encNat encNat).comp ((fst encNN encUnary).comp (snd encTL encR))
  have hn : ComputableInPolyTime (fun p : _ × _ => p.2.2) encP encUnary :=
    (snd encNN encUnary).comp (snd encTL encR)
  have hanc : ComputableInPolyTime (fun p : _ × _ => (bfsAncList p.1.1 p.2.1.2).reverse)
      encP encL := by
    simpa only [Function.comp_def] using
      (listReverse encNat).comp (computableInPolyTime_bfsAncList.comp (hT.prod hv))
  have qSub : ComputableInPolyTime (fun q : _ × ℕ => bfsSubtree q.1.1.1 q.1.1.2 q.2) encQ encL := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsSubtree.comp ((hTL.comp (fst encP encNat)).prod (snd encP encNat))
  have hfilt := filterWithInput
    (test := fun p u => decide (p.2.2 ≤ (bfsSubtree p.1.1 p.1.2 u).length))
    hanc (unary_le' (hn.comp (fst encP encNat)) ((length encNat).comp qSub))
  simpa only [pbstFindHeavyAnc, Function.comp_def] using listHeadDWithInput hfilt hr

private theorem computableInPolyTime_pbstChildToward :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        pbstChildToward p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encNat := by
  let encL := encList encNat
  let encTL := encPair (encList encBfsEntry) encL
  let encNN := encPair encNat encNat
  let encR := encPair encNN encNat
  let encP := encPair encTL encR
  let encQ := encPair encP encNat
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1) encP encTL := fst encTL encR
  have hrw : ComputableInPolyTime (fun p : _ × _ => p.2.1) encP encNN :=
    (fst encNN encNat).comp (snd encTL encR)
  have hv : ComputableInPolyTime (fun p : _ × _ => p.2.2) encP encNat :=
    (snd encNN encNat).comp (snd encTL encR)
  have hch : ComputableInPolyTime
      (fun p : _ × _ => bfsChildren p.1.1 p.1.2 p.2.1.1 p.2.1.2) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsChildren.comp (hTL.prod hrw)
  have qSub : ComputableInPolyTime (fun q : _ × ℕ => bfsSubtree q.1.1.1 q.1.1.2 q.2) encQ encL := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsSubtree.comp ((hTL.comp (fst encP encNat)).prod (snd encP encNat))
  have qv : ComputableInPolyTime (fun q : _ × ℕ => q.1.2.2) encQ encNat :=
    hv.comp (fst encP encNat)
  have qTest : ComputableInPolyTime
      (fun q : _ × ℕ => decide (q.1.2.2 ∈ bfsSubtree q.1.1.1 q.1.1.2 q.2)) encQ encBool :=
    decide_mem qSub qv
  have hfilt := filterWith (encA := encNat) (encP := encP) qTest id' hch
  simpa only [pbstChildToward, Function.comp_def, id_eq] using listHeadDWithInput hfilt hv

private theorem computableInPolyTime_pbstBuildW1Prime :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
          ((ℕ × ℕ) × (List ℕ × List (ℕ × ℕ)))) =>
        pbstBuildW1Prime p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair (encList encBfsEntry) (encList encNat))
        (encList (encPair encNat encNat))) (encPair (encPair encNat encNat) encVertsEdges))
      encVertsEdges := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encTL := encPair (encList encBfsEntry) encL
  let encTLE := encPair encTL encE
  let encNN := encPair encNat encNat
  let encR := encPair encNN encVertsEdges
  let encP := encPair encTLE encR
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1.1) encP encTL :=
    (fst encTL encE).comp (fst encTLE encR)
  have hT : ComputableInPolyTime (fun p : _ × _ => p.1.1.1) encP (encList encBfsEntry) :=
    (fst (encList encBfsEntry) encL).comp hTL
  have hE : ComputableInPolyTime (fun p : _ × _ => p.1.2) encP encE :=
    (snd encTL encE).comp (fst encTLE encR)
  have hv : ComputableInPolyTime (fun p : _ × _ => p.2.1.1) encP encNat :=
    (fst encNat encNat).comp ((fst encNN encVertsEdges).comp (snd encTLE encR))
  have hw1 : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encP encNat :=
    (snd encNat encNat).comp ((fst encNN encVertsEdges).comp (snd encTLE encR))
  have hSv : ComputableInPolyTime (fun p : _ × _ => p.2.2) encP encVertsEdges :=
    (snd encNN encVertsEdges).comp (snd encTLE encR)
  have hSv1 : ComputableInPolyTime (fun p : _ × _ => p.2.2.1) encP encL := (fst encL encE).comp hSv
  have hSv2 : ComputableInPolyTime (fun p : _ × _ => p.2.2.2) encP encE := (snd encL encE).comp hSv
  have hsubW1 : ComputableInPolyTime (fun p : _ × _ => bfsSubtree p.1.1.1 p.1.1.2 p.2.1.2)
      encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsSubtree.comp (hTL.prod hw1)
  have hsubV : ComputableInPolyTime (fun p : _ × _ => bfsSubtree p.1.1.1 p.1.1.2 p.2.1.1)
      encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsSubtree.comp (hTL.prod hv)
  have hsubV' : ComputableInPolyTime
      (fun q : _ × ℕ => bfsSubtree q.1.1.1.1 q.1.1.1.2 q.1.2.1.1) (encPair encP encNat) encL := by
    simpa only [Function.comp_def] using hsubV.comp (fst encP encNat)
  have huTop := filterWithInput
    (test := fun p u => !decide (u ∈ bfsSubtree p.1.1.1 p.1.1.2 p.2.1.1))
    hsubW1 (bool_not.comp (decide_mem hsubV' (snd encP encNat)))
  have huTopE := computableInPolyTime_inducedEdges.comp (huTop.prod hE)
  have hpv : ComputableInPolyTime (fun p : _ × _ => bfsParent p.1.1.1 p.2.1.1) encP encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsParent.comp (hT.prod hv)
  have hElse := ((listAppend encNat).comp (huTop.prod hSv1)).prod
    (cons' (hpv.prod hv) ((listAppend encEdge).comp (huTopE.prod hSv2)))
  simpa only [pbstBuildW1Prime, Function.comp_def] using ite' (decide_eq' hw1 hv) hSv hElse

/-- `pbstThreeCaseB3` is computable in polynomial time (with `n` in unary). -/
theorem computableInPolyTime_pbstThreeCaseB3 :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
          (((ℕ × ℕ) × ℕ) × ((List ℕ × List (ℕ × ℕ)) × (List ℕ × List (ℕ × ℕ))))) =>
        pbstThreeCaseB3 p.1.1.1 p.1.1.2 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2.1 p.2.2.2)
      encB3In (encPair encVertsEdges encVertsEdges) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encTL := encPair (encList encBfsEntry) encL
  let encTLE := encPair encTL encE
  let encNN := encPair encNat encNat
  let encRVN := encPair encNN encUnary
  let encRS := encPair encVertsEdges encVertsEdges
  let encR := encPair encRVN encRS
  have hTLE : ComputableInPolyTime (fun p : _ × _ => p.1) encB3In encTLE := fst encTLE encR
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1.1) encB3In encTL :=
    (fst encTL encE).comp hTLE
  have hT : ComputableInPolyTime (fun p : _ × _ => p.1.1.1) encB3In (encList encBfsEntry) :=
    (fst (encList encBfsEntry) encL).comp hTL
  have hV : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encB3In encL :=
    (snd (encList encBfsEntry) encL).comp hTL
  have hE : ComputableInPolyTime (fun p : _ × _ => p.1.2) encB3In encE :=
    (snd encTL encE).comp hTLE
  have hR' : ComputableInPolyTime (fun p : _ × _ => p.2) encB3In encR := snd encTLE encR
  have hrv : ComputableInPolyTime (fun p : _ × _ => p.2.1.1) encB3In encNN :=
    (fst encNN encUnary).comp ((fst encRVN encRS).comp hR')
  have hr : ComputableInPolyTime (fun p : _ × _ => p.2.1.1.1) encB3In encNat :=
    (fst encNat encNat).comp hrv
  have hv : ComputableInPolyTime (fun p : _ × _ => p.2.1.1.2) encB3In encNat :=
    (snd encNat encNat).comp hrv
  have hn : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encB3In encUnary :=
    (snd encNN encUnary).comp ((fst encRVN encRS).comp hR')
  have hRR : ComputableInPolyTime (fun p : _ × _ => p.2.2.1) encB3In encVertsEdges :=
    (fst encVertsEdges encVertsEdges).comp ((snd encRVN encRS).comp hR')
  have hRR1 : ComputableInPolyTime (fun p : _ × _ => p.2.2.1.1) encB3In encL :=
    (fst encL encE).comp hRR
  have hSv : ComputableInPolyTime (fun p : _ × _ => p.2.2.2) encB3In encVertsEdges :=
    (snd encVertsEdges encVertsEdges).comp ((snd encRVN encRS).comp hR')
  have hrem2 := filterWithInput
    (test := fun p u => !decide (u ∈ p.2.2.1.1))
    hV (bool_not.comp (decide_mem (hRR1.comp (fst encB3In encNat)) (snd encB3In encNat)))
  have hw : ComputableInPolyTime
      (fun p : _ × _ => pbstFindHeavyAnc p.1.1.1 (p.1.1.2.filter fun u => !decide (u ∈ p.2.2.1.1))
        p.2.1.1.1 p.2.1.1.2 p.2.1.2) encB3In encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_pbstFindHeavyAnc.comp ((hT.prod hrem2).prod (hrv.prod hn))
  have hw1 : ComputableInPolyTime
      (fun p : _ × _ => pbstChildToward p.1.1.1 p.1.1.2 p.2.1.1.1
        (pbstFindHeavyAnc p.1.1.1 (p.1.1.2.filter fun u => !decide (u ∈ p.2.2.1.1))
          p.2.1.1.1 p.2.1.1.2 p.2.1.2) p.2.1.1.2) encB3In encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_pbstChildToward.comp (hTL.prod ((hr.prod hw).prod hv))
  have hW1' : ComputableInPolyTime
      (fun p : _ × _ => pbstBuildW1Prime p.1.1.1 p.1.1.2 p.1.2 p.2.1.1.2
        (pbstChildToward p.1.1.1 p.1.1.2 p.2.1.1.1
          (pbstFindHeavyAnc p.1.1.1 (p.1.1.2.filter fun u => !decide (u ∈ p.2.2.1.1))
            p.2.1.1.1 p.2.1.1.2 p.2.1.2) p.2.1.1.2) p.2.2.2) encB3In encVertsEdges := by
    simpa only [Function.comp_def] using
      computableInPolyTime_pbstBuildW1Prime.comp (hTLE.prod ((hv.prod hw1).prod hSv))
  have hW1'1 := (fst encL encE).comp hW1'
  have hW1'2 := (snd encL encE).comp hW1'
  have hwch := computableInPolyTime_bfsChildren.comp (hTL.prod (hr.prod hw))
  have hws := filterWith
    (bool_not.comp (decide_eq' (snd encB3In encNat) (hw1.comp (fst encB3In encNat)))) id' hwch
  have hsubW := computableInPolyTime_bfsSubtree.comp (hTL.prod hw)
  have htopW := filterWith
    (bool_not.comp (decide_mem (hsubW.comp (fst encB3In encNat)) (snd encB3In encNat))) id' hV
  have htopWE := htopW.prod (computableInPolyTime_inducedEdges.comp (htopW.prod hE))
  have htopE := (snd encL encE).comp htopWE
  have hsubRemW := computableInPolyTime_bfsSubtree.comp ((hT.prod hrem2).prod hw)
  have hcond := decide_eq' (unary_to_binary.comp ((length encNat).comp hsubRemW))
    (unary_to_binary.comp hn)
  have hG0_then := ((listAppend encNat).comp ((cons' hw (const [])).prod hW1'1)).prod
    (cons' (hw.prod hw1) ((listAppend encEdge).comp ((const []).prod hW1'2)))
  have hG_then :=
    computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((hw.prod hG0_then).prod hws))
  have hkTarg := unary_sub.comp (hn.prod ((length encNat).comp hW1'1))
  have hkIdx := computableInPolyTime_prefixSplitIdx.comp ((hTL.prod hws).prod hkTarg)
  have hpreW := listTakeWithInput hws hkIdx
  have huk := listGetDWithInput hws hkIdx 0
  have hk1 := unary_add.comp (hkIdx.prod (const 1))
  have hsufW := listDropWithInput hws hk1
  have hpreFlat := flatMapWith computableInPolyTime_bfsSubtree hTL hpreW
  have hnG := unary_sub.comp
    (hn.prod (unary_add.comp (((length encNat).comp hW1'1).prod ((length encNat).comp hpreFlat))))
  have hsubUk := computableInPolyTime_bfsSubtree.comp (hTL.prod huk)
  have hnB :=
    unary_sub.comp ((unary_add.comp (((length encNat).comp hsubUk).prod (const 1))).prod hnG)
  have hsp := computableInPolyTime_pbstThreeSplitChild.comp (hTLE.prod ((hw.prod huk).prod hnB))
  have hsp1 := (fst encVertsEdges encVertsEdges).comp hsp
  have hsp2 := (snd encVertsEdges encVertsEdges).comp hsp
  have hG0_else := ((listAppend encNat).comp (((fst encL encE).comp hsp2).prod hW1'1)).prod
    (cons' (huk.prod hw1) ((listAppend encEdge).comp (((snd encL encE).comp hsp2).prod hW1'2)))
  have hpw := computableInPolyTime_bfsParent.comp (hT.prod hw)
  have hB0_else := ((listAppend encNat).comp (htopW.prod ((fst encL encE).comp hsp1))).prod
    (cons' (hpw.prod hw) ((listAppend encEdge).comp (htopE.prod ((snd encL encE).comp hsp1))))
  have hG_else :=
    computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((huk.prod hG0_else).prod hpreW))
  have hB_else :=
    computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((hw.prod hB0_else).prod hsufW))
  simpa only [pbstThreeCaseB3, Function.comp_def, id_eq] using
    ite' hcond (hG_then.prod htopWE) (hG_else.prod hB_else)

private theorem bfsAncList_reverse_eq {V : List ℕ} {r : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable V r tbl) {v : ℕ} (hv : v ∈ V) :
    (bfsAncList tbl v).reverse =
      (List.range (tbl.length + 1)).map fun j => (bfsParent tbl)^[j] v := by
  have hinv : ∀ t,
      ((ancStep tbl)^[t] [v]).headD 0 = (bfsParent tbl)^[t] v ∧
      ((ancStep tbl)^[t] [v]).reverse =
        (List.range (t + 1)).map fun j => (bfsParent tbl)^[j] v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hhd, hrev⟩ := ih
      have hcur : (bfsParent tbl)^[t] v ∈ bfsVerts tbl := by
        rw [htbl.verts_eq]; exact iter_bfsParent_mem htbl hv t
      rw [ancStep_of_mem (hhd.symm ▸ hcur), hhd]
      simp only [List.headD_cons, List.reverse_cons]
      refine ⟨(Function.iterate_succ_apply' _ t v).symm, ?_⟩
      rw [hrev]
      conv_rhs => rw [List.range_succ]
      rw [List.map_append, List.map_singleton, Function.iterate_succ_apply']
  exact (hinv tbl.length).2

/-- Specification of `pbstThreeCaseB3`: produces `(G, B)` partitioning `V \ R` into two
vertex-disjoint spanning trees of size `n` with bottleneck weight at most `2 * W`. -/
theorem pbstThreeCaseB3_spec {D : List (List ℕ)} {S : List ℕ} {E : List (ℕ × ℕ)}
    {r b v n W : ℕ} {R Sv : List ℕ × List (ℕ × ℕ)}
    (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ x ∈ S, x < D.length)
    (hT : (edgeListGraph D S E).IsTree) (hrS : r ∈ S) (hbS : b ∈ S) (hbr : b ≠ r)
    (hleaf : ∀ u ∈ S, (u ≠ r ∧ ((u, r) ∈ E ∨ (r, u) ∈ E)) ↔ u = b)
    (hW : ∀ e ∈ E, matGet D e.1 e.2 ≤ W)
    (hSlen : S.length = 3 * n) (hn : 2 ≤ n)
    (hvV : v ∈ bfsVerts (bfsTable S E r)) (hvr : v ≠ r)
    (hR_len : R.1.length = n) (hR_nd : R.1.Nodup)
    (hR_sub_v : ∀ x ∈ R.1, x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) v)
    (hSv_nd : Sv.1.Nodup) (hSv_v : v ∈ Sv.1) (hSv_lt : Sv.1.length < n)
    (hSv_tree : (edgeListGraph D Sv.1 Sv.2).IsTree)
    (hSv_E : ∀ e ∈ Sv.2, e.1 ∈ Sv.1 ∧ e.2 ∈ Sv.1 ∧ matGet D e.1 e.2 ≤ 2 * W)
    (hSv_disj_R : ∀ x ∈ R.1, x ∉ Sv.1)
    (hSv_sub_v : ∀ x ∈ Sv.1, x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) v)
    (hR_Sv_cov : ∀ x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) v,
      x ∈ R.1 ∨ x ∈ Sv.1) :
    let tbl := bfsTable S E r
    let V := bfsVerts tbl
    let res := pbstThreeCaseB3 tbl V E r v n R Sv
    res.1.1.Nodup ∧ res.2.1.Nodup ∧
    res.1.1.length = n ∧ res.2.1.length = n ∧
    (∀ x ∈ res.1.1, x ∈ S) ∧ (∀ x ∈ res.2.1, x ∈ S) ∧
    (∀ x ∈ R.1, x ∉ res.1.1) ∧ (∀ x ∈ R.1, x ∉ res.2.1) ∧ (∀ x ∈ res.1.1, x ∉ res.2.1) ∧
    (edgeListGraph D res.1.1 res.1.2).IsTree ∧ (edgeListGraph D res.2.1 res.2.2).IsTree ∧
    (∀ e ∈ res.1.2, e.1 ∈ res.1.1 ∧ e.2 ∈ res.1.1 ∧ matGet D e.1 e.2 ≤ 2 * W) ∧
    (∀ e ∈ res.2.2, e.1 ∈ res.2.1 ∧ e.2 ∈ res.2.1 ∧ matGet D e.1 e.2 ≤ 2 * W) := by
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  obtain ⟨htbl, hViff, hVlen, hVedge⟩ := isValidBfsTable_of_isTree hSnd hSb hT hrS
  change IsValidBfsTable V r tbl at htbl
  change ∀ x, x ∈ V ↔ x ∈ S at hViff
  change V.length = S.length at hVlen
  change ∀ x ∈ V, x ≠ r → (x, bfsParent tbl x) ∈ E ∨ (bfsParent tbl x, x) ∈ E at hVedge
  have hVb : ∀ x ∈ V, x < D.length := fun x hx => hSb x ((hViff x).mp hx)
  have hVW : ∀ x ∈ V, x ≠ r → matGet D x (bfsParent tbl x) ≤ W := by
    intro x hx hne
    rcases hVedge x hx hne with h1 | h2
    · exact hW _ h1
    · rw [matGet_symm hK (hVb x hx) (hVb _ (htbl.step x hx hne).1)]; exact hW _ h2
  have hbV : b ∈ V := (hViff b).mpr hbS
  have hdep1_iff : ∀ u ∈ V, bfsDepth tbl u = 1 ↔ u = b := by
    intro u hu
    constructor
    · intro hd1
      have hur : u ≠ r := fun h => by rw [h, htbl.depth_root] at hd1; omega
      have hst := htbl.step u hu hur
      have hpr : bfsParent tbl u = r := (bfsDepth_eq_zero_iff htbl hst.1).mp (by omega)
      exact (hleaf u ((hViff u).mp hu)).mp ⟨hur, hpr ▸ hVedge u hu hur⟩
    · intro hEq; rw [hEq]
      let d := bfsDepth tbl b
      have hdpos : 0 < d := by have := (bfsDepth_eq_zero_iff htbl hbV).not.mpr hbr; omega
      set u1 := (bfsParent tbl)^[d - 1] b
      have hu1V : u1 ∈ V := iter_bfsParent_mem htbl hbV (d - 1)
      have hu1d : bfsDepth tbl u1 = 1 := by
        have := iter_bfsParent_depth htbl hbV (d - 1)
        change bfsDepth tbl u1 = d - (d - 1) at this; omega
      have hu1r : u1 ≠ r := fun h => by rw [h, htbl.depth_root] at hu1d; omega
      have hpu1 : bfsParent tbl u1 = r :=
        (bfsDepth_eq_zero_iff htbl (htbl.step u1 hu1V hu1r).1).mp (by
          have := (htbl.step u1 hu1V hu1r).2; omega)
      have hu1b : u1 = b := (hleaf u1 ((hViff u1).mp hu1V)).mp ⟨hu1r, hpu1 ▸ hVedge u1 hu1V hu1r⟩
      exact hu1b ▸ hu1d
  let rem2 := V.filter fun u => !decide (u ∈ R.1)
  have hrem2_nd : rem2.Nodup := htbl.nodup.filter _
  have hrem2_sub : ∀ x ∈ rem2, x ∈ V := fun x hx => (List.mem_filter.mp hx).1
  have hsub_rem2_iff : ∀ u x, x ∈ bfsSubtree tbl rem2 u ↔ x ∈ bfsSubtree tbl V u ∧ x ∉ R.1 := by
    intro u x
    rw [mem_bfsSubtree_iff htbl hrem2_sub, mem_bfsSubtree_iff htbl (fun _ h => h)]
    simp only [rem2, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    tauto
  have hsub_rem2_v_len : (bfsSubtree tbl rem2 v).length = Sv.1.length := by
    have hnd1 : (bfsSubtree tbl rem2 v).Nodup := hrem2_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hSv_nd]
    congr 1; ext x; simp only [List.mem_toFinset, hsub_rem2_iff]
    exact ⟨fun ⟨h1, h2⟩ => (hR_Sv_cov x h1).resolve_left h2,
      fun h => ⟨hSv_sub_v x h, fun hR => hSv_disj_R x hR h⟩⟩
  have hsub_b_iff : ∀ x, x ∈ bfsSubtree tbl V b ↔ x ∈ V ∧ x ≠ r := by
    intro x
    rw [mem_bfsSubtree_iff htbl (fun _ h => h)]
    constructor
    · rintro ⟨hxV, m, hm⟩
      refine ⟨hxV, fun hxr => ?_⟩
      have hdm := iter_bfsParent_depth htbl hxV m
      rw [hm, hxr, htbl.depth_root, (hdep1_iff b hbV).mpr rfl] at hdm; omega
    · rintro ⟨hxV, hxr⟩
      have hdpos : 0 < bfsDepth tbl x := by
        have := (bfsDepth_eq_zero_iff htbl hxV).not.mpr hxr; omega
      refine ⟨hxV, bfsDepth tbl x - 1, ?_⟩
      apply (hdep1_iff _ (iter_bfsParent_mem htbl hxV _)).mp
      rw [iter_bfsParent_depth htbl hxV]; omega
  have hsub_rem2_b_len : (bfsSubtree tbl rem2 b).length = 2 * n - 1 := by
    have hnd1 : (bfsSubtree tbl rem2 b).Nodup := hrem2_nd.filter _
    have hr_not_R : r ∉ R.1 := fun hrR => by
      have h1 := bfsSubtree_depth_le htbl (fun _ h => h) (hR_sub_v r hrR)
      have := (bfsDepth_eq_zero_iff htbl hvV).not.mpr hvr
      rw [htbl.depth_root] at h1; omega
    have hR_sub_V : ∀ x ∈ R.1, x ∈ V := fun x hx =>
      ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hR_sub_v x hx)).1
    have hsum : (bfsSubtree tbl rem2 b).length + (r :: R.1).length = V.length := by
      have hcons_nd : (r :: R.1).Nodup := List.nodup_cons.mpr ⟨hr_not_R, hR_nd⟩
      rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hcons_nd,
        ← List.toFinset_card_of_nodup htbl.nodup, ← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, List.mem_toFinset, hsub_rem2_iff, hsub_b_iff, List.mem_cons]
        constructor
        · rintro (⟨⟨h, _⟩, _⟩ | rfl | hR)
          · exact h
          · exact htbl.root_mem
          · exact hR_sub_V x hR
        · intro hxV
          by_cases hxr : x = r
          · exact Or.inr (Or.inl hxr)
          · by_cases hxR : x ∈ R.1
            · exact Or.inr (Or.inr hxR)
            · exact Or.inl ⟨⟨hxV, hxr⟩, hxR⟩
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [List.mem_toFinset, hsub_rem2_iff, hsub_b_iff, List.mem_cons] at h1 h2
        rcases h2 with rfl | hR
        · exact h1.1.2 rfl
        · exact h1.2 hR
    simp only [List.length_cons] at hsum; omega
  -- Locate `w = (bfsParent tbl)^[m] v` for the smallest `m` with `n ≤ |sub_rem2(w)|`.
  have hdv_pos : 0 < bfsDepth tbl v := by
    have := (bfsDepth_eq_zero_iff htbl hvV).not.mpr hvr; omega
  have htbl_len : tbl.length = V.length := (bfsVerts_length tbl).symm
  have hdv_lt : bfsDepth tbl v < tbl.length := htbl_len ▸ bfsDepth_lt_length htbl hvV
  have hb_anc : (bfsParent tbl)^[bfsDepth tbl v - 1] v = b := by
    apply (hdep1_iff _ (iter_bfsParent_mem htbl hvV _)).mp
    rw [iter_bfsParent_depth htbl hvV]; omega
  let w := pbstFindHeavyAnc tbl rem2 r v n
  have hw_spec : ∃ m, 1 ≤ m ∧ m ≤ bfsDepth tbl v - 1 ∧
      w = (bfsParent tbl)^[m] v ∧
      n ≤ (bfsSubtree tbl rem2 w).length ∧
      (bfsSubtree tbl rem2 ((bfsParent tbl)^[m - 1] v)).length < n := by
    have hrev := bfsAncList_reverse_eq htbl hvV
    set goodIdx := (List.range (tbl.length + 1)).filter fun j =>
      decide (n ≤ (bfsSubtree tbl rem2 ((bfsParent tbl)^[j] v)).length)
    have hgood_b : bfsDepth tbl v - 1 ∈ goodIdx :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        decide_eq_true (by rw [hb_anc, hsub_rem2_b_len]; omega)⟩
    obtain ⟨m, tl, hgood_eq⟩ := List.exists_cons_of_ne_nil (l := goodIdx)
      (by intro h; rw [h] at hgood_b; simp at hgood_b)
    have hm_mem : m ∈ goodIdx := hgood_eq ▸ List.mem_cons_self
    have hm_ge : n ≤ (bfsSubtree tbl rem2 ((bfsParent tbl)^[m] v)).length :=
      of_decide_eq_true (List.mem_filter.mp hm_mem).2
    have hpw : goodIdx.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hm_le : m ≤ bfsDepth tbl v - 1 := by
      rw [hgood_eq, List.mem_cons] at hgood_b
      rcases hgood_b with hEq | htl
      · omega
      · rw [hgood_eq, List.pairwise_cons] at hpw; have := hpw.1 _ htl; omega
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0; simp only [Function.iterate_zero, id_eq] at hm_ge; omega
    have hm_prev : (bfsSubtree tbl rem2 ((bfsParent tbl)^[m - 1] v)).length < n := by
      by_contra hge
      have hp_good : m - 1 ∈ goodIdx :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩
      rw [hgood_eq, List.mem_cons] at hp_good
      rcases hp_good with hEq | htl
      · omega
      · rw [hgood_eq, List.pairwise_cons] at hpw; have := hpw.1 _ htl; omega
    have hw_eq : w = (bfsParent tbl)^[m] v := by
      dsimp only [w, pbstFindHeavyAnc]
      rw [hrev, List.filter_map]
      have hfg : ((List.range (tbl.length + 1)).filter fun j =>
          decide (n ≤ (bfsSubtree tbl rem2 ((bfsParent tbl)^[j] v)).length)) = m :: tl := hgood_eq
      change ((List.range (tbl.length + 1)).filter
        (fun j => decide (n ≤ (bfsSubtree tbl rem2 ((bfsParent tbl)^[j] v)).length)) |>.map
        fun j => (bfsParent tbl)^[j] v).headD r = _
      rw [hfg, List.map_cons, List.headD_cons]
    exact ⟨m, hm_pos, hm_le, hw_eq, hw_eq ▸ hm_ge, hm_prev⟩
  obtain ⟨m, hm1, hm_le, hw_eq, hw_ge_n, hm_prev_lt⟩ := hw_spec
  have hwV : w ∈ V := hw_eq ▸ iter_bfsParent_mem htbl hvV m
  have hwd : bfsDepth tbl w = bfsDepth tbl v - m := by
    rw [hw_eq, iter_bfsParent_depth htbl hvV m]
  have hwr : w ≠ r := fun h => by rw [h, htbl.depth_root] at hwd; omega
  obtain ⟨hwch_nd, hwch_ok, hmem_w, hdisj_w, hw_not, _⟩ := bfsSubtree_children_decomp htbl hwV
  set w1_spec := (bfsParent tbl)^[m - 1] v
  have hw1s_V : w1_spec ∈ V := iter_bfsParent_mem htbl hvV (m - 1)
  have hw1s_d : bfsDepth tbl w1_spec = bfsDepth tbl w + 1 := by
    have := iter_bfsParent_depth htbl hvV (m - 1)
    change bfsDepth tbl w1_spec = bfsDepth tbl v - (m - 1) at this; omega
  have hw1s_r : w1_spec ≠ r := fun h => by rw [h, htbl.depth_root] at hw1s_d; omega
  have hw1s_p : bfsParent tbl w1_spec = w := by
    dsimp only [w1_spec]; rw [← Function.iterate_succ_apply' (bfsParent tbl) (m - 1) v,
      Nat.succ_eq_add_one, show m - 1 + 1 = m by omega, ← hw_eq]
  have hw1s_ch : w1_spec ∈ bfsChildren tbl V r w :=
    List.mem_filter.mpr ⟨hw1s_V, by simp [hw1s_r, hw1s_p]⟩
  have hv_in_w1s : v ∈ bfsSubtree tbl V w1_spec :=
    (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hvV, m - 1, rfl⟩
  let w1 := pbstChildToward tbl V r w v
  have hw1_eq : w1 = w1_spec := by
    dsimp only [w1, pbstChildToward]
    have hfl : (bfsChildren tbl V r w).filter (fun c => decide (v ∈ bfsSubtree tbl V c)) =
        [w1_spec] := by
      have hnd := hwch_nd.filter (fun c => decide (v ∈ bfsSubtree tbl V c))
      have hm : ∀ c, c ∈ (bfsChildren tbl V r w).filter (fun c => decide (v ∈ bfsSubtree tbl V c)) ↔
          c = w1_spec := fun c => by
        simp only [List.mem_filter, decide_eq_true_eq]
        refine ⟨fun ⟨hc, hvc⟩ => ?_, fun h => h ▸ ⟨hw1s_ch, hv_in_w1s⟩⟩
        by_contra hne; exact hdisj_w c hc w1_spec hw1s_ch hne v hvc hv_in_w1s
      cases h : (bfsChildren tbl V r w).filter fun c => decide (v ∈ bfsSubtree tbl V c) with
      | nil => have := (hm w1_spec).mpr rfl; rw [h] at this; simp at this
      | cons a t =>
        have ha : a = w1_spec := (hm a).mp (h ▸ List.mem_cons_self)
        subst ha
        cases t with
        | nil => rfl
        | cons c _ =>
          have hc : c = w1_spec := (hm c).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [h, List.nodup_cons] at hnd; exact absurd (hc ▸ List.mem_cons_self) hnd.1
    rw [hfl, List.headD_cons]
  have hw1_ch : w1 ∈ bfsChildren tbl V r w := hw1_eq ▸ hw1s_ch
  have hw1_V : w1 ∈ V := hw1_eq ▸ hw1s_V
  have hv_in_w1 : v ∈ bfsSubtree tbl V w1 := hw1_eq ▸ hv_in_w1s
  have hsub_v_sub_w1 : ∀ x ∈ bfsSubtree tbl V v, x ∈ bfsSubtree tbl V w1 := fun x hx => by
    obtain ⟨hxV, j, hj⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hx
    obtain ⟨_, k, hk⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hv_in_w1
    exact (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr
      ⟨hxV, k + j, by rw [Function.iterate_add_apply, hj, hk]⟩
  have hR_sub_w1 : ∀ x ∈ R.1, x ∈ bfsSubtree tbl V w1 := fun x hx => hsub_v_sub_w1 x (hR_sub_v x hx)
  -- Build `(W1', EW1')` on `bfsSubtree tbl rem2 w1` containing `w1`:
  let W1' := pbstBuildW1Prime tbl V E v w1 Sv
  have hW1'_spec : W1'.1.Nodup ∧ (∀ x, x ∈ W1'.1 ↔ x ∈ bfsSubtree tbl rem2 w1) ∧
      W1'.1.length < n ∧ w1 ∈ W1'.1 ∧ (edgeListGraph D W1'.1 W1'.2).IsTree ∧
      ∀ e ∈ W1'.2, e.1 ∈ W1'.1 ∧ e.2 ∈ W1'.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
    by_cases hw1v : w1 = v
    · have hEq : W1' = Sv := by simp only [W1', pbstBuildW1Prime, decide_eq_true hw1v, ↓reduceIte]
      rw [hEq]
      refine ⟨hSv_nd, fun x => ?_, hSv_lt, hw1v ▸ hSv_v, hSv_tree, hSv_E⟩
      rw [hw1v, hsub_rem2_iff]
      exact ⟨fun h => ⟨hSv_sub_v x h, fun hR => hSv_disj_R x hR h⟩,
        fun ⟨h1, h2⟩ => (hR_Sv_cov x h1).resolve_left h2⟩
    · let uTop := (bfsSubtree tbl V w1).filter fun u => !decide (u ∈ bfsSubtree tbl V v)
      have hEq : W1' = (uTop ++ Sv.1, (bfsParent tbl v, v) :: (inducedEdges uTop E ++ Sv.2)) := by
        simp only [W1', pbstBuildW1Prime, decide_eq_false hw1v, Bool.false_eq_true, ↓reduceIte,
          uTop]
      rw [hEq]
      have huTop_nd : uTop.Nodup := (htbl.nodup.filter _).filter _
      have huTop_sub : ∀ u ∈ uTop, u ∈ bfsSubtree tbl V w1 := fun u hu => (List.mem_filter.mp hu).1
      have huTop_b : ∀ u ∈ uTop, u < D.length := fun u hu =>
        hVb u ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (huTop_sub u hu)).1
      have hSv_b : ∀ u ∈ Sv.1, u < D.length := fun u hu =>
        hVb u ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hSv_sub_v u hu)).1
      have hw1_uTop : w1 ∈ uTop := List.mem_filter.mpr
        ⟨(mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hw1_V, 0, rfl⟩, by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h1
          have hle1 := bfsSubtree_depth_le htbl (fun _ h => h) h1
          have hle2 := bfsSubtree_depth_le htbl (fun _ h => h) hv_in_w1
          obtain ⟨_, j, hj⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hv_in_w1
          have hdj := iter_bfsParent_depth htbl hvV j; rw [hj] at hdj
          have hj0 : j = 0 := by omega
          subst hj0; exact hw1v hj.symm⟩
      have hpv_uTop : bfsParent tbl v ∈ uTop := by
        obtain ⟨_, j, hj⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hv_in_w1
        have hj_pos : 0 < j := by
          cases j with | zero => exact absurd hj.symm hw1v | succ _ => omega
        have hpv_in_w1 : bfsParent tbl v ∈ bfsSubtree tbl V w1 :=
          (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨(htbl.step v hvV hvr).1, j - 1, by
            rw [← Function.iterate_succ_apply (bfsParent tbl) (j - 1) v, Nat.succ_eq_add_one,
              show j - 1 + 1 = j by omega]; exact hj⟩
        refine List.mem_filter.mpr ⟨hpv_in_w1, ?_⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h1; have := bfsSubtree_depth_le htbl (fun _ h => h) h1
        have := (htbl.step v hvV hvr).2; omega
      have huTop_cl : ∀ u ∈ uTop, u ≠ w1 → bfsParent tbl u ∈ uTop := by
        intro u hu huw1
        have hu_w1 := (List.mem_filter.mp hu).1
        have hu_nv : u ∉ bfsSubtree tbl V v := by
          have := (List.mem_filter.mp hu).2; simpa using this
        obtain ⟨huV, j, hj⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hu_w1
        have hj_pos : 0 < j := by
          cases j with | zero => exact absurd hj huw1 | succ _ => omega
        have hur : u ≠ r := fun h => by
          have h1 := bfsSubtree_depth_le htbl (fun _ h => h) hu_w1
          have h2 : bfsDepth tbl w1 = bfsDepth tbl w + 1 := hw1_eq ▸ hw1s_d
          rw [h, htbl.depth_root] at h1; omega
        have hp_w1 : bfsParent tbl u ∈ bfsSubtree tbl V w1 :=
          (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨(htbl.step u huV hur).1, j - 1, by
            rw [← Function.iterate_succ_apply (bfsParent tbl) (j - 1) u, Nat.succ_eq_add_one,
              show j - 1 + 1 = j by omega]; exact hj⟩
        refine List.mem_filter.mpr ⟨hp_w1, ?_⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hp_v
        obtain ⟨_, t, ht⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hp_v
        exact hu_nv ((mem_bfsSubtree_iff htbl (fun _ h => h)).mpr
          ⟨huV, t + 1, by rw [Function.iterate_succ_apply, ht]⟩)
      obtain ⟨huTop_tree, huTop_E⟩ := isTree_induced_of_subtree_parent_closed hSnd hSb hT hrS
        huTop_sub hw1_uTop huTop_cl
      have hdisj_uS : ∀ x ∈ uTop, x ∉ Sv.1 := fun x hx1 hx2 => by
        have hnot : x ∉ bfsSubtree tbl V v := by
          have := (List.mem_filter.mp hx1).2; simpa using this
        exact hnot (hSv_sub_v x hx2)
      have hW1_nd : (uTop ++ Sv.1).Nodup := List.nodup_append.mpr
        ⟨huTop_nd, hSv_nd, fun x hx y hy hxy => hdisj_uS x hx (hxy ▸ hy)⟩
      have hW1_iff : ∀ x, x ∈ uTop ++ Sv.1 ↔ x ∈ bfsSubtree tbl rem2 w1 := by
        intro x
        rw [List.mem_append, hsub_rem2_iff]
        simp only [uTop, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro (⟨h1, h2⟩ | hSv)
          · exact ⟨h1, fun hR => h2 (hR_sub_v x hR)⟩
          · exact ⟨hsub_v_sub_w1 x (hSv_sub_v x hSv), fun hR => hSv_disj_R x hR hSv⟩
        · rintro ⟨h1, h2⟩
          by_cases hxv : x ∈ bfsSubtree tbl V v
          · exact Or.inr ((hR_Sv_cov x hxv).resolve_left h2)
          · exact Or.inl ⟨h1, hxv⟩
      have hW1_len : (uTop ++ Sv.1).length < n := by
        have hrem2_sub_nd : (bfsSubtree tbl rem2 w1).Nodup := hrem2_nd.filter _
        have hEqL : (uTop ++ Sv.1).length = (bfsSubtree tbl rem2 w1).length := by
          rw [← List.toFinset_card_of_nodup hW1_nd, ← List.toFinset_card_of_nodup hrem2_sub_nd]
          congr 1; ext x; simp only [List.mem_toFinset, hW1_iff]
        rw [hEqL, hw1_eq]; exact hm_prev_lt
      have hW1_tree : (edgeListGraph D (uTop ++ Sv.1)
          ((bfsParent tbl v, v) :: (inducedEdges uTop E ++ Sv.2))).IsTree :=
        (isTree_glue_two hK huTop_nd hSv_nd huTop_b hSv_b hdisj_uS
          (fun e he => ⟨(huTop_E e he).1, (huTop_E e he).2.1⟩)
          (fun e he => ⟨(hSv_E e he).1, (hSv_E e he).2.1⟩)
          huTop_tree hSv_tree hpv_uTop hSv_v).1
      have hW1_E : ∀ e ∈ (bfsParent tbl v, v) :: (inducedEdges uTop E ++ Sv.2),
          e.1 ∈ uTop ++ Sv.1 ∧ e.2 ∈ uTop ++ Sv.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
        intro e he
        simp only [List.mem_cons, List.mem_append] at he
        rcases he with rfl | h1 | h2
        · refine ⟨List.mem_append_left _ hpv_uTop, List.mem_append_right _ hSv_v, ?_⟩
          rw [matGet_symm hK (hVb _ (htbl.step v hvV hvr).1) (hVb v hvV)]
          have := hVW v hvV hvr; omega
        · exact ⟨List.mem_append_left _ (huTop_E e h1).1, List.mem_append_left _ (huTop_E e h1).2.1,
            by have := hW e (huTop_E e h1).2.2; omega⟩
        · exact ⟨List.mem_append_right _ (hSv_E e h2).1, List.mem_append_right _ (hSv_E e h2).2.1,
            (hSv_E e h2).2.2⟩
      exact ⟨hW1_nd, hW1_iff, hW1_len, List.mem_append_left _ hw1_uTop, hW1_tree, hW1_E⟩
  obtain ⟨hW1'_nd, hW1'_iff, hW1'_lt, hw1_W1', hW1'_tree, hW1'_E⟩ := hW1'_spec
  have hW1'_b : ∀ x ∈ W1'.1, x < D.length := fun x hx =>
    hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp
      ((hsub_rem2_iff w1 x).mp ((hW1'_iff x).mp hx)).1).1
  let ws := (bfsChildren tbl V r w).filter fun c => !decide (c = w1)
  have hws_nd : ws.Nodup := hwch_nd.filter _
  have hws_ch : ∀ c ∈ ws, c ∈ bfsChildren tbl V r w := fun c hc => (List.mem_filter.mp hc).1
  have hws_ne_w1 : ∀ c ∈ ws, c ≠ w1 := fun c hc => by
    have := (List.mem_filter.mp hc).2; simpa using this
  -- `topW = V \ bfsSubtree tbl V w` is a tree containing `bfsParent tbl w`:
  let topW := V.filter fun u => !decide (u ∈ bfsSubtree tbl V w)
  let topWE := (topW, inducedEdges topW E)
  have htopW_nd : topW.Nodup := htbl.nodup.filter _
  have htopW_b : ∀ x ∈ topW, x < D.length := fun x hx => hVb x (List.mem_filter.mp hx).1
  have hr_topW : r ∈ topW := List.mem_filter.mpr ⟨htbl.root_mem, by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hrw; have h1 := bfsSubtree_depth_le htbl (fun _ h => h) hrw
    rw [htbl.depth_root] at h1
    have h2 := (bfsDepth_eq_zero_iff htbl hwV).not.mpr hwr; omega⟩
  have hpw_V : bfsParent tbl w ∈ V := (htbl.step w hwV hwr).1
  have hpw_topW : bfsParent tbl w ∈ topW := List.mem_filter.mpr ⟨hpw_V, by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro h1; have := bfsSubtree_depth_le htbl (fun _ h => h) h1
    have := (htbl.step w hwV hwr).2; omega⟩
  have htopW_cl : ∀ u ∈ topW, u ≠ r → bfsParent tbl u ∈ topW := by
    intro u hu hur
    have huV := (List.mem_filter.mp hu).1
    have hu_not : u ∉ bfsSubtree tbl V w := by have := (List.mem_filter.mp hu).2; simpa using this
    refine List.mem_filter.mpr ⟨(htbl.step u huV hur).1, ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hp_sub
    obtain ⟨_, j, hj⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hp_sub
    exact hu_not ((mem_bfsSubtree_iff htbl (fun _ h => h)).mpr
      ⟨huV, j + 1, by rw [Function.iterate_succ_apply, hj]⟩)
  obtain ⟨htopW_tree, htopW_E⟩ := isTree_induced_of_subtree_parent_closed hSnd hSb hT hrS
    (fun u hu => by rw [bfsSubtree_root_eq htbl (fun _ h => h)]; exact (List.mem_filter.mp hu).1)
    hr_topW htopW_cl
  have htopW_E2 : ∀ e ∈ topWE.2, e.1 ∈ topWE.1 ∧ e.2 ∈ topWE.1 ∧ matGet D e.1 e.2 ≤ 2 * W :=
    fun e he => ⟨(htopW_E e he).1, (htopW_E e he).2.1, by have := hW e (htopW_E e he).2.2; omega⟩
  have hR_sub_w : ∀ x ∈ R.1, x ∈ bfsSubtree tbl V w := fun x hx =>
    (hmem_w x).mpr (Or.inr ⟨w1, hw1_ch, hR_sub_w1 x hx⟩)
  have hR_disj_ws : ∀ c ∈ ws, ∀ x ∈ R.1, x ∉ bfsSubtree tbl V c := fun c hc x hxR hxc =>
    hdisj_w w1 hw1_ch c (hws_ch c hc) (hws_ne_w1 c hc).symm x (hR_sub_w1 x hxR) hxc
  have hW1'_disj_ws : ∀ c ∈ ws, ∀ x ∈ W1'.1, x ∉ bfsSubtree tbl V c := fun c hc x hxW hxc =>
    hdisj_w w1 hw1_ch c (hws_ch c hc) (hws_ne_w1 c hc).symm x
      ((hsub_rem2_iff w1 x).mp ((hW1'_iff x).mp hxW)).1 hxc
  have hsub_rem2_w_iff : ∀ x, x ∈ bfsSubtree tbl rem2 w ↔
      x = w ∨ x ∈ W1'.1 ∨ ∃ c ∈ ws, x ∈ bfsSubtree tbl V c := by
    intro x
    rw [hsub_rem2_iff, hmem_w, hW1'_iff, hsub_rem2_iff]
    constructor
    · rintro ⟨rfl | ⟨c, hc, hxc⟩, hxR⟩
      · exact Or.inl rfl
      · by_cases hcw1 : c = w1
        · subst hcw1; exact Or.inr (Or.inl ⟨hxc, hxR⟩)
        · exact Or.inr (Or.inr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hcw1]⟩, hxc⟩)
    · rintro (rfl | ⟨hxw1, hxR⟩ | ⟨c, hc, hxc⟩)
      · exact ⟨Or.inl rfl, fun hR => hw_not w1 hw1_ch (hR_sub_w1 w hR)⟩
      · exact ⟨Or.inr ⟨w1, hw1_ch, hxw1⟩, hxR⟩
      · exact ⟨Or.inr ⟨c, hws_ch c hc, hxc⟩, fun hR => hR_disj_ws c hc x hR hxc⟩
  have hdist_wc : ∀ c ∈ bfsChildren tbl V r w, matGet D w c ≤ 2 * W := fun c hc => by
    obtain ⟨hcV, hcr, hcp, _⟩ := hwch_ok c hc
    rw [matGet_symm hK (hVb w hwV) (hVb c hcV)]
    have := hcp ▸ hVW c hcV hcr; omega
  have hdist_cc : ∀ c₁ ∈ bfsChildren tbl V r w, ∀ c₂ ∈ bfsChildren tbl V r w,
      matGet D c₁ c₂ ≤ 2 * W := fun c₁ h₁ c₂ h₂ => by
    obtain ⟨hc1V, hc1r, hc1p, _⟩ := hwch_ok c₁ h₁
    obtain ⟨hc2V, hc2r, hc2p, _⟩ := hwch_ok c₂ h₂
    have d1 : matGet D c₁ w ≤ W := hc1p ▸ hVW c₁ hc1V hc1r
    have d2 : matGet D w c₂ ≤ W := by
      rw [matGet_symm hK (hVb w hwV) (hVb c₂ hc2V)]; exact hc2p ▸ hVW c₂ hc2V hc2r
    have htri := matGet_tri hK (hVb c₁ hc1V) (hVb w hwV) (hVb c₂ hc2V)
    omega
  have hB_len_of_cover : ∀ (G B : List ℕ), G.Nodup → B.Nodup → G.length = n →
      (∀ x ∈ G, x ∈ V) → (∀ x ∈ B, x ∈ V) →
      (∀ x ∈ R.1, x ∉ G) → (∀ x ∈ R.1, x ∉ B) → (∀ x ∈ G, x ∉ B) →
      (∀ x ∈ V, x ∈ R.1 ∨ x ∈ G ∨ x ∈ B) → B.length = n := by
    intro G B hGnd hBnd hGlen hGV hBV hRG hRB hGB hcov
    have hR_V : ∀ x ∈ R.1, x ∈ V := fun x hx =>
      ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hR_sub_v x hx)).1
    have hsum : R.1.length + G.length + B.length = V.length := by
      rw [← List.toFinset_card_of_nodup hR_nd, ← List.toFinset_card_of_nodup hGnd,
        ← List.toFinset_card_of_nodup hBnd, ← List.toFinset_card_of_nodup htbl.nodup,
        ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          hRG x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)),
        ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases Finset.mem_union.mp h1 with hR | hG
          · exact hRB x (List.mem_toFinset.mp hR) (List.mem_toFinset.mp h2)
          · exact hGB x (List.mem_toFinset.mp hG) (List.mem_toFinset.mp h2))]
      congr 1; ext x
      simp only [Finset.mem_union, List.mem_toFinset]
      exact ⟨fun h => h.elim (fun h' => h'.elim (hR_V x) (hGV x)) (hBV x),
        fun hx => by rcases hcov x hx with h | h | h <;> tauto⟩
    omega
  -- Common `G0 = ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2))` for `|sub_rem2(w)| = n` and size eq:
  have hsing_tree : (edgeListGraph D [w] []).IsTree := by
    have hnd : ([w] : List ℕ).Nodup := List.nodup_singleton w
    obtain ⟨h1, _⟩ := isTree_pathTreeEdges hnd (List.cons_ne_nil w [])
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hVb w hwV)
    exact h1
  have hw_not_W1' : w ∉ W1'.1 := fun h =>
    hw_not w1 hw1_ch ((hsub_rem2_iff w1 w).mp ((hW1'_iff w).mp h)).1
  have hG0_then_tree : (edgeListGraph D ([w] ++ W1'.1) ((w, w1) :: ([] ++ W1'.2))).IsTree :=
    (isTree_glue_two hK (List.nodup_singleton w) hW1'_nd
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hVb w hwV) hW1'_b
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hw_not_W1')
      (fun _ h => by simp at h) (fun e he => ⟨(hW1'_E e he).1, (hW1'_E e he).2.1⟩)
      hsing_tree hW1'_tree List.mem_cons_self hw1_W1').1
  have hG0_then_nd : ([w] ++ W1'.1).Nodup := List.nodup_cons.mpr ⟨hw_not_W1', hW1'_nd⟩
  have hG0_then_b : ∀ x ∈ [w] ++ W1'.1, x < D.length := fun x hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ hVb w hwV) (hW1'_b x)
  have hG0_then_E : ∀ e ∈ (w, w1) :: ([] ++ W1'.2),
      e.1 ∈ [w] ++ W1'.1 ∧ e.2 ∈ [w] ++ W1'.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
    intro e he
    simp only [List.mem_cons, List.nil_append] at he
    rcases he with rfl | h1
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hw1_W1', hdist_wc w1 hw1_ch⟩
    · exact ⟨List.mem_cons_of_mem _ (hW1'_E e h1).1, List.mem_cons_of_mem _ (hW1'_E e h1).2.1,
        (hW1'_E e h1).2.2⟩
  obtain ⟨hGw_nd, hGw_iff, hGw_len, hGw_tree, hGw_E⟩ :=
    glueSubtreeList_spec (base := ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)))
      hK hSnd hSb hT hrS hW
      hG0_then_nd hG0_then_b hG0_then_E hG0_then_tree List.mem_cons_self hws_nd
      (fun c hc => (hwch_ok c (hws_ch c hc)).1)
      (fun c hc x hx => by
        rcases List.mem_cons.mp hx with rfl | h1
        · exact hw_not c (hws_ch c hc)
        · exact hW1'_disj_ws c hc x h1)
      (fun c₁ h₁ c₂ h₂ hne => hdisj_w c₁ (hws_ch c₁ h₁) c₂ (hws_ch c₂ h₂) hne)
      (fun c hc => hdist_wc c (hws_ch c hc))
  change (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws).1.length =
    ([w] ++ W1'.1).length + (ws.map fun c => (bfsSubtree tbl V c).length).sum at hGw_len
  have hsub_rem2_w_len :
      (bfsSubtree tbl rem2 w).length =
        1 + W1'.1.length + (ws.flatMap (bfsSubtree tbl V)).length := by
    have hrem2_w_nd : (bfsSubtree tbl rem2 w).Nodup := hrem2_nd.filter _
    have h1 : (bfsSubtree tbl rem2 w).length =
        (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws).1.length := by
      rw [← List.toFinset_card_of_nodup hrem2_w_nd, ← List.toFinset_card_of_nodup hGw_nd]
      congr 1; ext x; simp only [List.mem_toFinset, hsub_rem2_w_iff, hGw_iff, List.mem_append,
        List.mem_singleton]; exact or_assoc.symm
    rw [h1, hGw_len, List.length_append, List.length_singleton, ← List.length_flatMap]
  by_cases hweq : (bfsSubtree tbl rem2 w).length = n
  · have hres_eq : pbstThreeCaseB3 tbl V E r v n R Sv =
        (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws, topWE) := by
      simp only [pbstThreeCaseB3, rem2, w, w1, W1', ws, topW, topWE,
        decide_eq_true hweq, ↓reduceIte]
    dsimp only
    rw [hres_eq]
    have hGlen_eq :
        (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws).1.length = n := by
      rw [hGw_len, List.length_append, List.length_singleton, ← List.length_flatMap]; omega
    have hGV : ∀ x ∈ (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws).1,
        x ∈ V := fun x hx => by
      have h1 : x ∈ bfsSubtree tbl rem2 w := by
        rw [hsub_rem2_w_iff]
        rcases (hGw_iff x).mp hx with h | h
        · exact (List.mem_cons.mp h).elim Or.inl (fun h1' => Or.inr (Or.inl h1'))
        · exact Or.inr (Or.inr h)
      exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp ((hsub_rem2_iff w x).mp h1).1).1
    have hBV : ∀ x ∈ topW, x ∈ V := fun x hx => (List.mem_filter.mp hx).1
    have hRG : ∀ x ∈ R.1,
        x ∉ (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws).1 :=
      fun x hxR hxG => by
        have h1 : x ∈ bfsSubtree tbl rem2 w := by
          rw [hsub_rem2_w_iff]
          rcases (hGw_iff x).mp hxG with h | h
          · exact (List.mem_cons.mp h).elim Or.inl (fun h1' => Or.inr (Or.inl h1'))
          · exact Or.inr (Or.inr h)
        exact ((hsub_rem2_iff w x).mp h1).2 hxR
    have hRB : ∀ x ∈ R.1, x ∉ topW := fun x hxR hxB => by
      have hnot : x ∉ bfsSubtree tbl V w := by have := (List.mem_filter.mp hxB).2; simpa using this
      exact hnot (hR_sub_w x hxR)
    have hGB : ∀ x ∈ (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws).1,
        x ∉ topW := fun x hxG hxB => by
      have hnot : x ∉ bfsSubtree tbl V w := by have := (List.mem_filter.mp hxB).2; simpa using this
      have h1 : x ∈ bfsSubtree tbl rem2 w := by
        rw [hsub_rem2_w_iff]
        rcases (hGw_iff x).mp hxG with h | h
        · exact (List.mem_cons.mp h).elim Or.inl (fun h1' => Or.inr (Or.inl h1'))
        · exact Or.inr (Or.inr h)
      exact hnot ((hsub_rem2_iff w x).mp h1).1
    have hcov : ∀ x ∈ V, x ∈ R.1 ∨
        x ∈ (glueSubtreeList tbl V E w ([w] ++ W1'.1, (w, w1) :: ([] ++ W1'.2)) ws).1 ∨
        x ∈ topW := fun x hxV => by
      by_cases hxw : x ∈ bfsSubtree tbl V w
      · by_cases hxR : x ∈ R.1
        · exact Or.inl hxR
        · right; left
          have h1 : x ∈ bfsSubtree tbl rem2 w := (hsub_rem2_iff w x).mpr ⟨hxw, hxR⟩
          rw [hsub_rem2_w_iff] at h1
          rw [hGw_iff]
          rcases h1 with rfl | hW1 | hws'
          · exact Or.inl List.mem_cons_self
          · exact Or.inl (List.mem_cons_of_mem _ hW1)
          · exact Or.inr hws'
      · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hxV, by simp [hxw]⟩))
    exact ⟨hGw_nd, htopW_nd, hGlen_eq,
      hB_len_of_cover _ _ hGw_nd htopW_nd hGlen_eq hGV hBV hRG hRB hGB hcov,
      fun x hx => (hViff x).mp (hGV x hx), fun x hx => (hViff x).mp (hBV x hx),
      hRG, hRB, hGB, hGw_tree, htopW_tree, hGw_E, htopW_E2⟩
  · -- Sub-subcase `|sub_rem2(w)| > n`:
    have hw_gt_n : n < (bfsSubtree tbl rem2 w).length := by omega
    let kIdx := prefixSplitIdx tbl V ws (n - W1'.1.length)
    obtain ⟨hk_lt, hws_split, hpreW_lt, hpreW_ge⟩ :=
      prefixSplitIdx_spec tbl V ws (target := n - W1'.1.length) (by omega) (by omega)
    let preW := ws.take kIdx
    let uk := ws.getD kIdx 0
    let sufW := ws.drop (kIdx + 1)
    change (preW.flatMap (bfsSubtree tbl V)).length < n - W1'.1.length at hpreW_lt
    change n - W1'.1.length ≤ (preW.flatMap (bfsSubtree tbl V)).length +
      (bfsSubtree tbl V uk).length at hpreW_ge
    have hpreW_nd : preW.Nodup := by rw [hws_split, List.nodup_append] at hws_nd; exact hws_nd.1
    have hsufW_nd : sufW.Nodup := by
      rw [hws_split, List.nodup_append] at hws_nd; exact (List.nodup_cons.mp hws_nd.2.1).2
    have huk_ws : uk ∈ ws := by
      rw [hws_split]; exact List.mem_append_right _ List.mem_cons_self
    have hpreW_ws : ∀ c ∈ preW, c ∈ ws := fun c hc => by
      rw [hws_split]; exact List.mem_append_left _ hc
    have hsufW_ws : ∀ c ∈ sufW, c ∈ ws := fun c hc => by
      rw [hws_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
    have huk_npre : uk ∉ preW := by
      rw [hws_split, List.nodup_append] at hws_nd
      exact fun h => hws_nd.2.2 uk h uk List.mem_cons_self rfl
    have huk_nsuf : uk ∉ sufW := by
      rw [hws_split, List.nodup_append] at hws_nd; exact (List.nodup_cons.mp hws_nd.2.1).1
    have hpreW_sufW : ∀ c ∈ preW, c ∉ sufW := by
      rw [hws_split, List.nodup_append] at hws_nd
      exact fun c hc hcs => hws_nd.2.2 c hc c (List.mem_cons_of_mem _ hcs) rfl
    let nG := n - (W1'.1.length + (preW.flatMap (bfsSubtree tbl V)).length)
    let nB := (bfsSubtree tbl V uk).length + 1 - nG
    let sp := pbstThreeSplitChild tbl V E w uk nB
    let G0 := (sp.2.1 ++ W1'.1, (uk, w1) :: (sp.2.2 ++ W1'.2))
    let B0 := (topW ++ sp.1.1, (bfsParent tbl w, w) :: (topWE.2 ++ sp.1.2))
    have hres_eq : pbstThreeCaseB3 tbl V E r v n R Sv =
        (glueSubtreeList tbl V E uk G0 preW, glueSubtreeList tbl V E w B0 sufW) := by
      simp only [pbstThreeCaseB3, rem2, w, w1, W1', ws, topW, topWE, decide_eq_false hweq,
        Bool.false_eq_true, ↓reduceIte, kIdx, preW, uk, sufW, nG, nB, sp, G0, B0]
    dsimp only
    rw [hres_eq]
    obtain ⟨hT''k_nd, hT'k_nd, hT''k_len, hT'k_len, hT''k_sub, hT'k_sub, hTk_cov, hTk_disj,
      hw_T''k, huk_T'k, hT''k_tree, hT'k_tree, hT''k_E, hT'k_E⟩ :=
      pbstThreeSplitChild_spec (a := nB) hK hSnd hSb hT hrS hW hwV (hws_ch uk huk_ws)
        (by omega) (by change nB < (bfsSubtree tbl V uk).length + 1; omega)
    have hT''k_b : ∀ x ∈ sp.1.1, x < D.length := fun x hx => by
      rcases List.mem_cons.mp (hT''k_sub x hx) with hEq | hxu
      · rw [hEq]; exact hVb w hwV
      · exact hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxu).1
    have hT'k_b : ∀ x ∈ sp.2.1, x < D.length := fun x hx =>
      hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT'k_sub x hx)).1
    have hT'k_disj_W1' : ∀ x ∈ sp.2.1, x ∉ W1'.1 := fun x hx1 hx2 =>
      hW1'_disj_ws uk huk_ws x hx2 (hT'k_sub x hx1)
    have hG0_nd : G0.1.Nodup := List.nodup_append.mpr
      ⟨hT'k_nd, hW1'_nd, fun x hx y hy hxy => hT'k_disj_W1' x hx (hxy ▸ hy)⟩
    have hG0_b : ∀ x ∈ G0.1, x < D.length := fun x hx =>
      (List.mem_append.mp hx).elim (hT'k_b x) (hW1'_b x)
    have hG0_E : ∀ e ∈ G0.2, e.1 ∈ G0.1 ∧ e.2 ∈ G0.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
      intro e he
      simp only [G0, List.mem_cons, List.mem_append] at he
      rcases he with rfl | h1 | h2
      · exact ⟨List.mem_append_left _ huk_T'k, List.mem_append_right _ hw1_W1',
          hdist_cc uk (hws_ch uk huk_ws) w1 hw1_ch⟩
      · exact ⟨List.mem_append_left _ (hT'k_E e h1).1, List.mem_append_left _ (hT'k_E e h1).2.1,
          (hT'k_E e h1).2.2⟩
      · exact ⟨List.mem_append_right _ (hW1'_E e h2).1, List.mem_append_right _ (hW1'_E e h2).2.1,
          (hW1'_E e h2).2.2⟩
    have hG0_tree : (edgeListGraph D G0.1 G0.2).IsTree :=
      (isTree_glue_two hK hT'k_nd hW1'_nd hT'k_b hW1'_b hT'k_disj_W1'
        (fun e he => ⟨(hT'k_E e he).1, (hT'k_E e he).2.1⟩)
        (fun e he => ⟨(hW1'_E e he).1, (hW1'_E e he).2.1⟩) hT'k_tree hW1'_tree huk_T'k hw1_W1').1
    have hG0_disj_pre : ∀ c ∈ preW, ∀ x ∈ G0.1, x ∉ bfsSubtree tbl V c := fun c hc x hx hxc => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hdisj_w uk (hws_ch uk huk_ws) c (hws_ch c (hpreW_ws c hc))
          (fun h => huk_npre (h ▸ hc)) x (hT'k_sub x h1) hxc
      · exact hW1'_disj_ws c (hpreW_ws c hc) x h2 hxc
    obtain ⟨hGnd, hGiff, hGlen, hGtree, hGE⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      hG0_nd hG0_b hG0_E hG0_tree (List.mem_append_left _ huk_T'k) hpreW_nd
      (fun c hc => (hwch_ok c (hws_ch c (hpreW_ws c hc))).1) hG0_disj_pre
      (fun c₁ h₁ c₂ h₂ hne => hdisj_w c₁ (hws_ch c₁ (hpreW_ws c₁ h₁)) c₂
        (hws_ch c₂ (hpreW_ws c₂ h₂)) hne)
      (fun c hc => hdist_cc uk (hws_ch uk huk_ws) c (hws_ch c (hpreW_ws c hc)))
    have hT''k_sub_w : ∀ x ∈ sp.1.1, x ∈ bfsSubtree tbl V w := fun x hx => by
      rcases List.mem_cons.mp (hT''k_sub x hx) with rfl | hxu
      · exact (hmem_w w).mpr (Or.inl rfl)
      · exact (hmem_w x).mpr (Or.inr ⟨uk, hws_ch uk huk_ws, hxu⟩)
    have htopW_disj_T''k : ∀ x ∈ topW, x ∉ sp.1.1 := fun x hx1 hx2 => by
      have hnot : x ∉ bfsSubtree tbl V w := by have := (List.mem_filter.mp hx1).2; simpa using this
      exact hnot (hT''k_sub_w x hx2)
    have hB0_nd : B0.1.Nodup := List.nodup_append.mpr
      ⟨htopW_nd, hT''k_nd, fun x hx y hy hxy => htopW_disj_T''k x hx (hxy ▸ hy)⟩
    have hB0_b : ∀ x ∈ B0.1, x < D.length := fun x hx =>
      (List.mem_append.mp hx).elim (htopW_b x) (hT''k_b x)
    have hB0_E : ∀ e ∈ B0.2, e.1 ∈ B0.1 ∧ e.2 ∈ B0.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
      intro e he
      simp only [B0, List.mem_cons, List.mem_append] at he
      rcases he with rfl | h1 | h2
      · refine ⟨List.mem_append_left _ hpw_topW, List.mem_append_right _ hw_T''k, ?_⟩
        rw [matGet_symm hK (hVb _ hpw_V) (hVb w hwV)]
        have := hVW w hwV hwr; omega
      · exact ⟨List.mem_append_left _ (htopW_E2 e h1).1, List.mem_append_left _ (htopW_E2 e h1).2.1,
          (htopW_E2 e h1).2.2⟩
      · exact ⟨List.mem_append_right _ (hT''k_E e h2).1, List.mem_append_right _ (hT''k_E e h2).2.1,
          (hT''k_E e h2).2.2⟩
    have hB0_tree : (edgeListGraph D B0.1 B0.2).IsTree :=
      (isTree_glue_two hK htopW_nd hT''k_nd htopW_b hT''k_b htopW_disj_T''k
        (fun e he => ⟨(htopW_E2 e he).1, (htopW_E2 e he).2.1⟩)
        (fun e he => ⟨(hT''k_E e he).1, (hT''k_E e he).2.1⟩)
        htopW_tree hT''k_tree hpw_topW hw_T''k).1
    have hB0_disj_suf : ∀ c ∈ sufW, ∀ x ∈ B0.1, x ∉ bfsSubtree tbl V c := fun c hc x hx hxc => by
      rcases List.mem_append.mp hx with h1 | h2
      · have hnot : x ∉ bfsSubtree tbl V w := by have := (List.mem_filter.mp h1).2; simpa using this
        exact hnot ((hmem_w x).mpr (Or.inr ⟨c, hws_ch c (hsufW_ws c hc), hxc⟩))
      · rcases List.mem_cons.mp (hT''k_sub x h2) with rfl | hxu
        · exact hw_not c (hws_ch c (hsufW_ws c hc)) hxc
        · exact hdisj_w uk (hws_ch uk huk_ws) c (hws_ch c (hsufW_ws c hc))
            (fun h => huk_nsuf (h ▸ hc)) x hxu hxc
    obtain ⟨hBnd, hBiff, _, hBtree, hBE⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      hB0_nd hB0_b hB0_E hB0_tree (List.mem_append_right _ hw_T''k) hsufW_nd
      (fun c hc => (hwch_ok c (hws_ch c (hsufW_ws c hc))).1) hB0_disj_suf
      (fun c₁ h₁ c₂ h₂ hne => hdisj_w c₁ (hws_ch c₁ (hsufW_ws c₁ h₁)) c₂
        (hws_ch c₂ (hsufW_ws c₂ h₂)) hne)
      (fun c hc => hdist_wc c (hws_ch c (hsufW_ws c hc)))
    have hGlen_eq : (glueSubtreeList tbl V E uk G0 preW).1.length = n := by
      change (glueSubtreeList tbl V E uk G0 preW).1.length =
        (sp.2.1 ++ W1'.1).length + (preW.map fun c => (bfsSubtree tbl V c).length).sum at hGlen
      change sp.2.1.length = (bfsSubtree tbl V uk).length + 1 - nB at hT'k_len
      rw [hGlen, List.length_append, hT'k_len, ← List.length_flatMap]; omega
    have hGV : ∀ x ∈ (glueSubtreeList tbl V E uk G0 preW).1, x ∈ V := fun x hx => by
      rcases (hGiff x).mp hx with h | ⟨c, _, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT'k_sub x h1)).1
        · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp ((hsub_rem2_iff w1 x).mp
            ((hW1'_iff x).mp h2)).1).1
      · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxc).1
    have hBV : ∀ x ∈ (glueSubtreeList tbl V E w B0 sufW).1, x ∈ V := fun x hx => by
      rcases (hBiff x).mp hx with h | ⟨c, _, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · exact (List.mem_filter.mp h1).1
        · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT''k_sub_w x h2)).1
      · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxc).1
    have hRG : ∀ x ∈ R.1, x ∉ (glueSubtreeList tbl V E uk G0 preW).1 := fun x hxR hxG => by
      rcases (hGiff x).mp hxG with h | ⟨c, hc, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · exact hR_disj_ws uk huk_ws x hxR (hT'k_sub x h1)
        · exact ((hsub_rem2_iff w1 x).mp ((hW1'_iff x).mp h2)).2 hxR
      · exact hR_disj_ws c (hpreW_ws c hc) x hxR hxc
    have hRB : ∀ x ∈ R.1, x ∉ (glueSubtreeList tbl V E w B0 sufW).1 := fun x hxR hxB => by
      rcases (hBiff x).mp hxB with h | ⟨c, hc, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · have hnot : x ∉ bfsSubtree tbl V w := by
            have := (List.mem_filter.mp h1).2; simpa using this
          exact hnot (hR_sub_w x hxR)
        · rcases List.mem_cons.mp (hT''k_sub x h2) with hEq | hxu
          · exact hw_not w1 hw1_ch (hR_sub_w1 w (hEq ▸ hxR))
          · exact hR_disj_ws uk huk_ws x hxR hxu
      · exact hR_disj_ws c (hsufW_ws c hc) x hxR hxc
    have hGB : ∀ x ∈ (glueSubtreeList tbl V E uk G0 preW).1,
        x ∉ (glueSubtreeList tbl V E w B0 sufW).1 := fun x hxG hxB => by
      have hx_in_w : x ∈ bfsSubtree tbl V w := by
        rcases (hGiff x).mp hxG with h | ⟨c, hc, hxc⟩
        · rcases List.mem_append.mp h with h1 | h2
          · exact (hmem_w x).mpr (Or.inr ⟨uk, hws_ch uk huk_ws, hT'k_sub x h1⟩)
          · exact (hmem_w x).mpr (Or.inr ⟨w1, hw1_ch, ((hsub_rem2_iff w1 x).mp
              ((hW1'_iff x).mp h2)).1⟩)
        · exact (hmem_w x).mpr (Or.inr ⟨c, hws_ch c (hpreW_ws c hc), hxc⟩)
      rcases (hBiff x).mp hxB with h | ⟨c, hc, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · have hnot : x ∉ bfsSubtree tbl V w := by
            have := (List.mem_filter.mp h1).2; simpa using this
          exact hnot hx_in_w
        · rcases (hGiff x).mp hxG with hG0' | ⟨c, hc, hxc⟩
          · rcases List.mem_append.mp hG0' with h1' | h2'
            · exact hTk_disj x ⟨h2, h1'⟩
            · rcases List.mem_cons.mp (hT''k_sub x h2) with hEq | hxu
              · exact hw_not_W1' (hEq ▸ h2')
              · exact hW1'_disj_ws uk huk_ws x h2' hxu
          · rcases List.mem_cons.mp (hT''k_sub x h2) with hEq | hxu
            · exact hw_not c (hws_ch c (hpreW_ws c hc)) (hEq ▸ hxc)
            · exact hdisj_w uk (hws_ch uk huk_ws) c (hws_ch c (hpreW_ws c hc))
                (fun h => huk_npre (h ▸ hc)) x hxu hxc
      · rcases (hGiff x).mp hxG with hG0' | ⟨c', hc', hxc'⟩
        · rcases List.mem_append.mp hG0' with h1' | h2'
          · exact hdisj_w uk (hws_ch uk huk_ws) c (hws_ch c (hsufW_ws c hc))
              (fun h => huk_nsuf (h ▸ hc)) x (hT'k_sub x h1') hxc
          · exact hW1'_disj_ws c (hsufW_ws c hc) x h2' hxc
        · exact hdisj_w c' (hws_ch c' (hpreW_ws c' hc')) c (hws_ch c (hsufW_ws c hc))
            (fun h => hpreW_sufW c' hc' (h ▸ hc)) x hxc' hxc
    have hcov : ∀ x ∈ V, x ∈ R.1 ∨ x ∈ (glueSubtreeList tbl V E uk G0 preW).1 ∨
        x ∈ (glueSubtreeList tbl V E w B0 sufW).1 := fun x hxV => by
      by_cases hxw : x ∈ bfsSubtree tbl V w
      · by_cases hxR : x ∈ R.1
        · exact Or.inl hxR
        · have h1 : x ∈ bfsSubtree tbl rem2 w := (hsub_rem2_iff w x).mpr ⟨hxw, hxR⟩
          rw [hsub_rem2_w_iff] at h1
          rcases h1 with hEq | hW1 | ⟨c, hc, hxc⟩
          · rw [hEq]
            exact Or.inr (Or.inr ((hBiff w).mpr (Or.inl (List.mem_append_right _ hw_T''k))))
          · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inl (List.mem_append_right _ hW1))))
          · rw [hws_split, List.mem_append, List.mem_cons] at hc
            rcases hc with hpre | rfl | hsuf
            · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inr ⟨c, hpre, hxc⟩)))
            · rcases hTk_cov x (List.mem_cons_of_mem _ hxc) with hT''k | hT'k
              · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inl (List.mem_append_right _ hT''k))))
              · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inl (List.mem_append_left _ hT'k))))
            · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inr ⟨c, hsuf, hxc⟩)))
      · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inl
          (List.mem_append_left _ (List.mem_filter.mpr ⟨hxV, by simp [hxw]⟩)))))
    exact ⟨hGnd, hBnd, hGlen_eq, hB_len_of_cover _ _ hGnd hBnd hGlen_eq hGV hBV hRG hRB hGB hcov,
      fun x hx => (hViff x).mp (hGV x hx), fun x hx => (hViff x).mp (hBV x hx),
      hRG, hRB, hGB, hGtree, hBtree, hGE, hBE⟩

end Papers.arxiv_2111_05780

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

public import Papers.arxiv_2111_05780.PolyTimePBSTThreeB2
public import Papers.arxiv_2111_05780.PolyTimePBSTThreeB3

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-Time $k = 3$ Balanced Tree Partitioner (`pbstThreeSplit`, Theorem 8 & Theorem 9)

This module assembles the full polynomial-time (`ComputableInPolyTime`) $k = 3$ balanced tree
partitioner (`main.tex:486-528`): given any tree `(S, E)` on `3 * n` vertices (`n ≥ 2`) with
duplicate-free oriented edges of weight `≤ W`, `pbstThreeSplit S E n` partitions `S` into 3
vertex-disjoint spanning trees of size `n`, each with bottleneck weight at most `2 * W`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Case A and Case B dispatchers (`pbstThreeSplit`) -/

/-- Encoding for `pbstThreeCaseA` / `pbstThreeCaseB` input `(((tbl, V), E), ((r, v), n))`. -/
abbrev encThreeCaseIn :
    (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) ↪ List Bool :=
  encPair
    (encPair (encPair (encList encBfsEntry) (encList encNat)) (encList (encPair encNat encNat)))
    (encPair (encPair encNat encNat) encUnary)

/-- Case A of `pbstThreeSplit` (`|sub(v)| = n`, `main.tex:496-498`): takes `sub(v)` as the first
tree and calls `pbstTwoSplit` on `V \ sub(v)`. -/
@[expose] def pbstThreeCaseA (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (E : List (ℕ × ℕ))
    (r v n : ℕ) : List (List ℕ × List (ℕ × ℕ)) :=
  let subV := bfsSubtree tbl V v
  let rem := V.filter fun u => !decide (u ∈ subV)
  let sp := pbstTwoSplit rem (inducedEdges rem E) r n
  [(subV, inducedEdges subV E), sp.1, sp.2]

/-- Case B of `pbstThreeSplit` (`|sub(v)| > n`, `main.tex:500-528`): builds `R` of size `n` and
dispatches to `|Sv| = n`, `pbstThreeCaseB2`, or `pbstThreeCaseB3`. -/
@[expose] def pbstThreeCaseB (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (E : List (ℕ × ℕ))
    (r v n : ℕ) : List (List ℕ × List (ℕ × ℕ)) :=
  let kids := bfsChildren tbl V r v
  let jIdx := prefixSplitIdx tbl V kids n
  let preKids := kids.take jIdx
  let uj := kids.getD jIdx 0
  let sufKids := kids.drop (jIdx + 1)
  let n1 := n - (preKids.flatMap (bfsSubtree tbl V)).length
  let a1 := (bfsSubtree tbl V uj).length + 1 - n1
  let sp := pbstThreeSplitChild tbl V E v uj a1
  let R := glueSubtreeList tbl V E uj sp.2 preKids
  let Sv := glueSubtreeList tbl V E v sp.1 sufKids
  if decide (Sv.1.length = n) then
    let topV := V.filter fun u => !decide (u ∈ bfsSubtree tbl V v)
    [R, Sv, (topV, inducedEdges topV E)]
  else if decide (n < Sv.1.length) then
    let gb := pbstThreeCaseB2 tbl V E v n sp.1 sufKids
    [R, gb.1, gb.2]
  else
    let gb := pbstThreeCaseB3 tbl V E r v n R Sv
    [R, gb.1, gb.2]

/-- Polynomial-time $k = 3$ balanced tree partitioner (`main.tex:486-528`): splits a tree `(S, E)`
on `3 * n` vertices (`n ≥ 2`) into 3 vertex-disjoint spanning trees of size `n` with bottleneck
weight at most `2 * W`. -/
@[expose] def pbstThreeSplit (S : List ℕ) (E : List (ℕ × ℕ)) (n : ℕ) :
    List (List ℕ × List (ℕ × ℕ)) :=
  let r := findTreeLeaf S E
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  let v := bfsPickMinHeavy tbl V n
  if decide ((bfsSubtree tbl V v).length = n) then
    pbstThreeCaseA tbl V E r v n
  else
    pbstThreeCaseB tbl V E r v n

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

private theorem computableInPolyTime_pbstThreeCaseA :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) =>
        pbstThreeCaseA p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      encThreeCaseIn (encList encVertsEdges) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encTL := encPair (encList encBfsEntry) encL
  let encTLE := encPair encTL encE
  let encNN := encPair encNat encNat
  let encR := encPair encNN encUnary
  have hTLE : ComputableInPolyTime (fun p : _ × _ => p.1) encThreeCaseIn encTLE := fst encTLE encR
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1.1) encThreeCaseIn encTL :=
    (fst encTL encE).comp hTLE
  have hV : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encThreeCaseIn encL :=
    (snd (encList encBfsEntry) encL).comp hTL
  have hE : ComputableInPolyTime (fun p : _ × _ => p.1.2) encThreeCaseIn encE :=
    (snd encTL encE).comp hTLE
  have hR : ComputableInPolyTime (fun p : _ × _ => p.2) encThreeCaseIn encR := snd encTLE encR
  have hr : ComputableInPolyTime (fun p : _ × _ => p.2.1.1) encThreeCaseIn encNat :=
    (fst encNat encNat).comp ((fst encNN encUnary).comp hR)
  have hv : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encThreeCaseIn encNat :=
    (snd encNat encNat).comp ((fst encNN encUnary).comp hR)
  have hn : ComputableInPolyTime (fun p : _ × _ => p.2.2) encThreeCaseIn encUnary :=
    (snd encNN encUnary).comp hR
  have hsubV : ComputableInPolyTime
      (fun p : _ × _ => bfsSubtree p.1.1.1 p.1.1.2 p.2.1.2) encThreeCaseIn encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsSubtree.comp (hTL.prod hv)
  have hsubV' : ComputableInPolyTime
      (fun q : _ × ℕ => bfsSubtree q.1.1.1.1 q.1.1.1.2 q.1.2.1.2)
      (encPair encThreeCaseIn encNat) encL := by
    simpa only [Function.comp_def] using hsubV.comp (fst encThreeCaseIn encNat)
  have hrem := filterWithInput
    (test := fun p u => !decide (u ∈ bfsSubtree p.1.1.1 p.1.1.2 p.2.1.2))
    hV (bool_not.comp (decide_mem hsubV' (snd encThreeCaseIn encNat)))
  have hEsub := computableInPolyTime_inducedEdges.comp (hsubV.prod hE)
  have hErem := computableInPolyTime_inducedEdges.comp (hrem.prod hE)
  have hsp := computableInPolyTime_pbstTwoSplit.comp ((hrem.prod hErem).prod (hr.prod hn))
  simpa only [pbstThreeCaseA, Function.comp_def] using
    cons' (hsubV.prod hEsub) (cons' ((fst encVertsEdges encVertsEdges).comp hsp)
      (cons' ((snd encVertsEdges encVertsEdges).comp hsp) (const [])))

private theorem computableInPolyTime_pbstThreeCaseB :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) =>
        pbstThreeCaseB p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      encThreeCaseIn (encList encVertsEdges) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encTL := encPair (encList encBfsEntry) encL
  let encTLE := encPair encTL encE
  let encNN := encPair encNat encNat
  let encR := encPair encNN encUnary
  have hTLE : ComputableInPolyTime (fun p : _ × _ => p.1) encThreeCaseIn encTLE := fst encTLE encR
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1.1) encThreeCaseIn encTL :=
    (fst encTL encE).comp hTLE
  have hV : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encThreeCaseIn encL :=
    (snd (encList encBfsEntry) encL).comp hTL
  have hE : ComputableInPolyTime (fun p : _ × _ => p.1.2) encThreeCaseIn encE :=
    (snd encTL encE).comp hTLE
  have hR' : ComputableInPolyTime (fun p : _ × _ => p.2) encThreeCaseIn encR := snd encTLE encR
  have hrv : ComputableInPolyTime (fun p : _ × _ => p.2.1) encThreeCaseIn encNN :=
    (fst encNN encUnary).comp hR'
  have hv : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encThreeCaseIn encNat :=
    (snd encNat encNat).comp hrv
  have hn : ComputableInPolyTime (fun p : _ × _ => p.2.2) encThreeCaseIn encUnary :=
    (snd encNN encUnary).comp hR'
  have hkids := computableInPolyTime_bfsChildren.comp (hTL.prod hrv)
  have hjIdx := computableInPolyTime_prefixSplitIdx.comp ((hTL.prod hkids).prod hn)
  have hpre := listTakeWithInput hkids hjIdx
  have huj := listGetDWithInput hkids hjIdx 0
  have hj1 := unary_add.comp (hjIdx.prod (const 1))
  have hsuf := listDropWithInput hkids hj1
  have hpreFlat := flatMapWith computableInPolyTime_bfsSubtree hTL hpre
  have hn1 := unary_sub.comp (hn.prod ((length encNat).comp hpreFlat))
  have hsubUj := computableInPolyTime_bfsSubtree.comp (hTL.prod huj)
  have ha1 :=
    unary_sub.comp ((unary_add.comp (((length encNat).comp hsubUj).prod (const 1))).prod hn1)
  have hsp := computableInPolyTime_pbstThreeSplitChild.comp (hTLE.prod ((hv.prod huj).prod ha1))
  have hsp1 := (fst encVertsEdges encVertsEdges).comp hsp
  have hsp2 := (snd encVertsEdges encVertsEdges).comp hsp
  have hRR := computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((huj.prod hsp2).prod hpre))
  have hSv := computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((hv.prod hsp1).prod hsuf))
  have hSvLen := (length encNat).comp ((fst encL encE).comp hSv)
  have hcond1 := decide_eq' (unary_to_binary.comp hSvLen) (unary_to_binary.comp hn)
  have hcond2 := unary_lt' hn hSvLen
  have hsubV := computableInPolyTime_bfsSubtree.comp (hTL.prod hv)
  have htopV := filterWith
    (bool_not.comp (decide_mem (hsubV.comp (fst encThreeCaseIn encNat))
      (snd encThreeCaseIn encNat))) id' hV
  have htopVE := htopV.prod (computableInPolyTime_inducedEdges.comp (htopV.prod hE))
  have hBranch1 := cons' hRR (cons' hSv (cons' htopVE (const [])))
  have hB2 :=
    computableInPolyTime_pbstThreeCaseB2.comp (hTLE.prod ((hv.prod hn).prod (hsp1.prod hsuf)))
  have hBranch2 := cons' hRR (cons' ((fst encVertsEdges encVertsEdges).comp hB2)
    (cons' ((snd encVertsEdges encVertsEdges).comp hB2) (const [])))
  have hB3 := computableInPolyTime_pbstThreeCaseB3.comp (hTLE.prod (hR'.prod (hRR.prod hSv)))
  have hBranch3 := cons' hRR (cons' ((fst encVertsEdges encVertsEdges).comp hB3)
    (cons' ((snd encVertsEdges encVertsEdges).comp hB3) (const [])))
  simpa only [pbstThreeCaseB, Function.comp_def, id_eq] using
    ite' hcond1 hBranch1 (ite' hcond2 hBranch2 hBranch3)

/-- `pbstThreeSplit` is computable in polynomial time (with target size `n` in unary). -/
theorem computableInPolyTime_pbstThreeSplit :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => pbstThreeSplit p.1.1 p.1.2 p.2)
      (encPair encVertsEdges encUnary) (encList encVertsEdges) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encP := encPair encVertsEdges encUnary
  have hVE : ComputableInPolyTime (fun p : _ × ℕ => p.1) encP encVertsEdges :=
    fst encVertsEdges encUnary
  have hE : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encP encE := (snd encL encE).comp hVE
  have hn : ComputableInPolyTime (fun p : _ × ℕ => p.2) encP encUnary := snd encVertsEdges encUnary
  have hr : ComputableInPolyTime (fun p : _ × ℕ => findTreeLeaf p.1.1 p.1.2) encP encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_findTreeLeaf.comp hVE
  have htbl : ComputableInPolyTime
      (fun p : _ × ℕ => bfsTable p.1.1 p.1.2 (findTreeLeaf p.1.1 p.1.2))
      encP (encList encBfsEntry) := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsTable.comp (hVE.prod hr)
  have hV : ComputableInPolyTime
      (fun p : _ × ℕ => bfsVerts (bfsTable p.1.1 p.1.2 (findTreeLeaf p.1.1 p.1.2))) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsVerts.comp htbl
  have hTL := htbl.prod hV
  have hv : ComputableInPolyTime
      (fun p : _ × ℕ => bfsPickMinHeavy (bfsTable p.1.1 p.1.2 (findTreeLeaf p.1.1 p.1.2))
        (bfsVerts (bfsTable p.1.1 p.1.2 (findTreeLeaf p.1.1 p.1.2))) p.2) encP encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsPickMinHeavy.comp (hTL.prod (unary_to_binary.comp hn))
  have hsubV := computableInPolyTime_bfsSubtree.comp (hTL.prod hv)
  have hcond := decide_eq' (unary_to_binary.comp ((length encNat).comp hsubV))
    (unary_to_binary.comp hn)
  have hArg := (hTL.prod hE).prod ((hr.prod hv).prod hn)
  have hA := computableInPolyTime_pbstThreeCaseA.comp hArg
  have hB := computableInPolyTime_pbstThreeCaseB.comp hArg
  simpa only [pbstThreeSplit, Function.comp_def] using ite' hcond hA hB

/-! ### Correctness of `pbstThreeSplit` -/

private theorem mk_three_spec {D : List (List ℕ)} {S : List ℕ} {n W : ℕ}
    {R G B : List ℕ × List (ℕ × ℕ)} (hK : KCenter.IsInstance D)
    (hRnd : R.1.Nodup) (hGnd : G.1.Nodup) (hBnd : B.1.Nodup)
    (hRlen : R.1.length = n) (hGlen : G.1.length = n) (hBlen : B.1.length = n)
    (hRS : ∀ x ∈ R.1, x ∈ S) (hGS : ∀ x ∈ G.1, x ∈ S) (hBS : ∀ x ∈ B.1, x ∈ S)
    (hRG : ∀ x ∈ R.1, x ∉ G.1) (hRB : ∀ x ∈ R.1, x ∉ B.1) (hGB : ∀ x ∈ G.1, x ∉ B.1)
    (hTR : (edgeListGraph D R.1 R.2).IsTree) (hTG : (edgeListGraph D G.1 G.2).IsTree)
    (hTB : (edgeListGraph D B.1 B.2).IsTree)
    (hER : ∀ e ∈ R.2, matGet D e.1 e.2 ≤ 2 * W)
    (hEG : ∀ e ∈ G.2, matGet D e.1 e.2 ≤ 2 * W)
    (hEB : ∀ e ∈ B.2, matGet D e.1 e.2 ≤ 2 * W) :
    let parts : List (List ℕ × List (ℕ × ℕ)) := [R, G, B]
    parts.length = 3 ∧
    (∀ i : Fin parts.length,
      parts[i].1.Nodup ∧ parts[i].1.length = n ∧ (∀ v ∈ parts[i].1, v ∈ S) ∧
      (edgeListGraph D parts[i].1 parts[i].2).IsTree ∧
      graphBottleneckNat D (edgeListGraph D parts[i].1 parts[i].2) ≤ 2 * W) ∧
    (Pairwise fun i j : Fin parts.length =>
      Disjoint (selectedVerts D parts[i].1) (selectedVerts D parts[j].1)) := by
  have hbot : ∀ (P : List ℕ × List (ℕ × ℕ)),
      (∀ e ∈ P.2, matGet D e.1 e.2 ≤ 2 * W) →
      graphBottleneckNat D (edgeListGraph D P.1 P.2) ≤ 2 * W := by
    intro P hP
    rw [graphBottleneckNat_le_iff]
    intro x y hxy; rw [← matGet_eq_finDist]
    rcases (edgeListGraph_adj.mp hxy).2 with h1 | h2
    · exact hP _ h1
    · rw [matGet_symm hK x.1.2 y.1.2]; exact hP _ h2
  refine ⟨rfl, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨hRnd, hRlen, hRS, hTR, hbot R hER⟩
    · exact ⟨hGnd, hGlen, hGS, hTG, hbot G hEG⟩
    · exact ⟨hBnd, hBlen, hBS, hTB, hbot B hEB⟩
  · dsimp only; rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_selectedVerts] at hx1 hx2
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hRG x.1 hx1 hx2
    · exact hRB x.1 hx1 hx2
    · exact hRG x.1 hx2 hx1
    · exact absurd rfl hij
    · exact hGB x.1 hx1 hx2
    · exact hRB x.1 hx2 hx1
    · exact hGB x.1 hx2 hx1
    · exact absurd rfl hij

/-- Specification of `pbstThreeSplit`: on any tree `(S, E)` with `|S| = 3 * n` (`2 ≤ n`),
duplicate-free oriented edges of weight `≤ W`, produces 3 vertex-disjoint spanning trees
partitioning `S`, each of size `n` with bottleneck weight at most `2 * W`. -/
theorem pbstThreeSplit_spec {D : List (List ℕ)} {S : List ℕ} {E : List (ℕ × ℕ)} {n W : ℕ}
    (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hE_in : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2) (hEnd : E.Nodup)
    (hT : (edgeListGraph D S E).IsTree) (hn : 2 ≤ n) (hSlen : S.length = 3 * n)
    (hW : ∀ e ∈ E, matGet D e.1 e.2 ≤ W) :
    let parts := pbstThreeSplit S E n
    parts.length = 3 ∧
    (∀ i : Fin parts.length,
      parts[i].1.Nodup ∧ parts[i].1.length = n ∧ (∀ v ∈ parts[i].1, v ∈ S) ∧
      (edgeListGraph D parts[i].1 parts[i].2).IsTree ∧
      graphBottleneckNat D (edgeListGraph D parts[i].1 parts[i].2) ≤ 2 * W) ∧
    (Pairwise fun i j : Fin parts.length =>
      Disjoint (selectedVerts D parts[i].1) (selectedVerts D parts[j].1)) := by
  intro parts
  let r := findTreeLeaf S E
  obtain ⟨hrS, b, hbS, hbr, hleaf⟩ := findTreeLeaf_spec hSnd hSb hE_in hEnd hT (by omega)
  change r ∈ S at hrS
  change b ≠ r at hbr
  change ∀ u ∈ S, (u ≠ r ∧ ((u, r) ∈ E ∨ (r, u) ∈ E)) ↔ u = b at hleaf
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  obtain ⟨htbl, hViff, hVlen, hVedge⟩ := isValidBfsTable_of_isTree hSnd hSb hT hrS
  change IsValidBfsTable V r tbl at htbl
  change ∀ v, v ∈ V ↔ v ∈ S at hViff
  change V.length = S.length at hVlen
  change ∀ v ∈ V, v ≠ r → (v, bfsParent tbl v) ∈ E ∨ (bfsParent tbl v, v) ∈ E at hVedge
  have hVb : ∀ v ∈ V, v < D.length := fun v hv => hSb v ((hViff v).mp hv)
  have hVW : ∀ v ∈ V, v ≠ r → matGet D v (bfsParent tbl v) ≤ W := by
    intro v hv hne
    rcases hVedge v hv hne with h1 | h2
    · exact hW _ h1
    · rw [matGet_symm hK (hVb v hv) (hVb _ (htbl.step v hv hne).1)]; exact hW _ h2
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
        (bfsDepth_eq_zero_iff htbl (htbl.step u1 hu1V hu1r).1).mp
          (by have := (htbl.step u1 hu1V hu1r).2; omega)
      have hu1b : u1 = b := (hleaf u1 ((hViff u1).mp hu1V)).mp ⟨hu1r, hpu1 ▸ hVedge u1 hu1V hu1r⟩
      exact hu1b ▸ hu1d
  have hsub_b_len : (bfsSubtree tbl V b).length = 3 * n - 1 := by
    have hiff : ∀ x, x ∈ bfsSubtree tbl V b ↔ x ∈ V ∧ x ≠ r := by
      intro x; rw [mem_bfsSubtree_iff htbl (fun _ h => h)]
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
    have hnd_b : (bfsSubtree tbl V b).Nodup := htbl.nodup.filter _
    have hsum : (bfsSubtree tbl V b).length + 1 = V.length := by
      rw [← List.toFinset_card_of_nodup hnd_b, ← List.toFinset_card_of_nodup htbl.nodup]
      have hcard : ({r} : Finset ℕ).card = 1 := Finset.card_singleton r
      rw [← hcard, ← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, hiff]
        exact ⟨fun h => h.elim And.left (fun hEq => hEq ▸ htbl.root_mem),
          fun h => if hxr : x = r then Or.inr hxr else Or.inl ⟨h, hxr⟩⟩
      · rw [Finset.disjoint_left]; intro x h1 h2
        rw [List.mem_toFinset, hiff] at h1; rw [Finset.mem_singleton] at h2; exact h1.2 h2
    omega
  let v := bfsPickMinHeavy tbl V n
  obtain ⟨hvV, hv_ge, hv_min, _⟩ := bfsPickMinHeavy_spec (k := n) htbl htbl.nodup (fun _ h => h)
    htbl.root_mem (fun x hx hxr => (htbl.step x hx hxr).1) (by omega) (by omega)
  change v ∈ V at hvV
  change n ≤ (bfsSubtree tbl V v).length at hv_ge
  change ∀ w ∈ V, n ≤ (bfsSubtree tbl V w).length →
    (bfsSubtree tbl V v).length ≤ (bfsSubtree tbl V w).length at hv_min
  have hvr : v ≠ r := by
    intro hEq
    have h1 := hv_min b hbV (by omega)
    rw [hEq, bfsSubtree_root_eq htbl (fun _ h => h)] at h1; omega
  have hsub_v_tree : (edgeListGraph D (bfsSubtree tbl V v)
      (inducedEdges (bfsSubtree tbl V v) E)).IsTree ∧
      ∀ e ∈ inducedEdges (bfsSubtree tbl V v) E,
        e.1 ∈ bfsSubtree tbl V v ∧ e.2 ∈ bfsSubtree tbl V v ∧ matGet D e.1 e.2 ≤ W := by
    have hself : v ∈ bfsSubtree tbl V v :=
      (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hvV, 0, rfl⟩
    have hcl : ∀ u ∈ bfsSubtree tbl V v, u ≠ v → bfsParent tbl u ∈ bfsSubtree tbl V v := by
      intro u hu hne
      obtain ⟨huV, m, hm⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hu
      have hm_pos : 0 < m := by cases m with | zero => exact absurd hm hne | succ _ => omega
      have hur : u ≠ r := fun h => by
        have h1 := bfsSubtree_depth_le htbl (fun _ h => h) hu
        rw [h, htbl.depth_root] at h1
        have h2 := (bfsDepth_eq_zero_iff htbl hvV).not.mpr hvr; omega
      exact (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨(htbl.step u huV hur).1, m - 1, by
        rw [← Function.iterate_succ_apply (bfsParent tbl) (m - 1) u, Nat.succ_eq_add_one,
          show m - 1 + 1 = m by omega]; exact hm⟩
    obtain ⟨h1, h2⟩ := isTree_induced_of_subtree_parent_closed hSnd hSb hT hrS
      (fun _ h => h) hself hcl
    exact ⟨h1, fun e he => ⟨(h2 e he).1, (h2 e he).2.1, hW e (h2 e he).2.2⟩⟩
  let topV := V.filter fun u => !decide (u ∈ bfsSubtree tbl V v)
  have htop_nd : topV.Nodup := htbl.nodup.filter _
  have htop_b : ∀ x ∈ topV, x < D.length := fun x hx => hVb x (List.mem_filter.mp hx).1
  have hr_top : r ∈ topV := List.mem_filter.mpr ⟨htbl.root_mem, by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hrv; have h1 := bfsSubtree_depth_le htbl (fun _ h => h) hrv
    rw [htbl.depth_root] at h1
    have h2 := (bfsDepth_eq_zero_iff htbl hvV).not.mpr hvr; omega⟩
  have htop_cl : ∀ u ∈ topV, u ≠ r → bfsParent tbl u ∈ topV := by
    intro u hu hur
    have huV := (List.mem_filter.mp hu).1
    have hu_not : u ∉ bfsSubtree tbl V v := by have := (List.mem_filter.mp hu).2; simpa using this
    refine List.mem_filter.mpr ⟨(htbl.step u huV hur).1, ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hp_sub
    obtain ⟨_, m, hm⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hp_sub
    exact hu_not ((mem_bfsSubtree_iff htbl (fun _ h => h)).mpr
      ⟨huV, m + 1, by rw [Function.iterate_succ_apply, hm]⟩)
  obtain ⟨htop_tree, htop_E⟩ := isTree_induced_of_subtree_parent_closed hSnd hSb hT hrS
    (fun u hu => by rw [bfsSubtree_root_eq htbl (fun _ h => h)]; exact (List.mem_filter.mp hu).1)
    hr_top htop_cl
  have htop_len : (bfsSubtree tbl V v).length + topV.length = V.length := by
    have hnd_v : (bfsSubtree tbl V v).Nodup := htbl.nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd_v, ← List.toFinset_card_of_nodup htop_nd,
      ← List.toFinset_card_of_nodup htbl.nodup, ← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_union, List.mem_toFinset, topV, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun h => h.elim
        (fun h1 => ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp h1).1) And.left,
        fun h => by tauto⟩
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [List.mem_toFinset, topV, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not] at h1 h2; exact h2.2 h1
  have h_of_eq : ∀ P : List (List ℕ × List (ℕ × ℕ)), P = parts →
      (P.length = 3 ∧
        (∀ i : Fin P.length, P[i].1.Nodup ∧ P[i].1.length = n ∧ (∀ v ∈ P[i].1, v ∈ S) ∧
          (edgeListGraph D P[i].1 P[i].2).IsTree ∧
          graphBottleneckNat D (edgeListGraph D P[i].1 P[i].2) ≤ 2 * W) ∧
        Pairwise fun i j : Fin P.length =>
          Disjoint (selectedVerts D P[i].1) (selectedVerts D P[j].1)) →
      parts.length = 3 ∧
        (∀ i : Fin parts.length, parts[i].1.Nodup ∧ parts[i].1.length = n ∧
          (∀ v ∈ parts[i].1, v ∈ S) ∧ (edgeListGraph D parts[i].1 parts[i].2).IsTree ∧
          graphBottleneckNat D (edgeListGraph D parts[i].1 parts[i].2) ≤ 2 * W) ∧
        Pairwise fun i j : Fin parts.length =>
          Disjoint (selectedVerts D parts[i].1) (selectedVerts D parts[j].1) := by
    rintro _ rfl h; exact h
  by_cases hveq : (bfsSubtree tbl V v).length = n
  · -- **Case A (`|sub(v)| = n`)**:
    have hparts_eq : parts = pbstThreeCaseA tbl V E r v n := by
      simp only [parts, pbstThreeSplit, r, tbl, V, v, decide_eq_true hveq, ↓reduceIte]
    apply h_of_eq _ hparts_eq.symm
    dsimp only [pbstThreeCaseA]
    have hvb : v ≠ b := fun h => by rw [h, hsub_b_len] at hveq; omega
    have hb_top : b ∈ topV := List.mem_filter.mpr ⟨hbV, by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hbv
      have h1 := bfsSubtree_depth_le htbl (fun _ h => h) hbv
      have h2 := (hdep1_iff b hbV).mpr rfl
      have hdv_pos : 0 < bfsDepth tbl v := by
        have := (bfsDepth_eq_zero_iff htbl hvV).not.mpr hvr; omega
      have hdv_ne1 : bfsDepth tbl v ≠ 1 := fun h => hvb ((hdep1_iff v hvV).mp h)
      omega⟩
    have hleaf_top : ∀ u ∈ topV, (u ≠ r ∧ ((u, r) ∈ inducedEdges topV E ∨
        (r, u) ∈ inducedEdges topV E)) ↔ u = b := by
      intro u hu
      have huS : u ∈ S := (hViff u).mp (List.mem_filter.mp hu).1
      constructor
      · rintro ⟨hur, h1 | h2⟩
        · exact (hleaf u huS).mp ⟨hur, Or.inl (htop_E _ h1).2.2⟩
        · exact (hleaf u huS).mp ⟨hur, Or.inr (htop_E _ h2).2.2⟩
      · intro hEq; rw [hEq]
        refine ⟨hbr, ?_⟩
        rcases ((hleaf b hbS).mpr rfl).2 with h1 | h2
        · exact Or.inl (List.mem_filter.mpr ⟨h1, by simp [hb_top, hr_top]⟩)
        · exact Or.inr (List.mem_filter.mpr ⟨h2, by simp [hb_top, hr_top]⟩)
    have hsp := pbstTwoSplit_spec (a := n) hK htop_nd htop_b htop_tree hr_top hb_top hbr hleaf_top
      (fun e he => hW e (htop_E e he).2.2) (by omega) (by omega)
    exact mk_three_spec hK (htbl.nodup.filter _) hsp.1 hsp.2.1 hveq hsp.2.2.1
      (by rw [hsp.2.2.2.1]; omega)
      (fun x hx => (hViff x).mp ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hx).1)
      (fun x hx => (hViff x).mp (List.mem_filter.mp (hsp.2.2.2.2.1 x hx)).1)
      (fun x hx => (hViff x).mp (List.mem_filter.mp (hsp.2.2.2.2.2.1 x hx)).1)
      (fun x hx1 hx2 => by
        have h := (List.mem_filter.mp (hsp.2.2.2.2.1 x hx2)).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h hx1)
      (fun x hx1 hx2 => by
        have h := (List.mem_filter.mp (hsp.2.2.2.2.2.1 x hx2)).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h hx1)
      (fun x hx1 hx2 => hsp.2.2.2.2.2.2.2.1 x ⟨hx1, hx2⟩)
      hsub_v_tree.1 hsp.2.2.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.2.2.1
      (fun e he => by have := (hsub_v_tree.2 e he).2.2; omega)
      (fun e he => (hsp.2.2.2.2.2.2.2.2.2.2.2.2.1 e he).2.2)
      (fun e he => (hsp.2.2.2.2.2.2.2.2.2.2.2.2.2 e he).2.2)
  · -- **Case B (`|sub(v)| > n`)**:
    have hv_gt : n < (bfsSubtree tbl V v).length := by omega
    have hparts_eq : parts = pbstThreeCaseB tbl V E r v n := by
      simp only [parts, pbstThreeSplit, r, tbl, V, v, decide_eq_false hveq,
        Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hkids_nd, hkids_ok, hmem_v, hdisj_v, hv_not, hsum_v⟩ :=
      bfsSubtree_children_decomp htbl hvV
    let kids := bfsChildren tbl V r v
    change kids.Nodup at hkids_nd
    change (bfsSubtree tbl V v).length =
      1 + (kids.map fun c => (bfsSubtree tbl V c).length).sum at hsum_v
    change ∀ x, x ∈ bfsSubtree tbl V v ↔ x = v ∨ ∃ c ∈ kids, x ∈ bfsSubtree tbl V c at hmem_v
    have hkids_sub_lt : ∀ c ∈ kids, (bfsSubtree tbl V c).length < n := by
      intro c hc
      by_contra hge
      have hle := hv_min c (hkids_ok c hc).1 (by omega)
      have hle_sum : (bfsSubtree tbl V c).length ≤
          (kids.map fun u => (bfsSubtree tbl V u).length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
      omega
    have hkids_tot : n ≤ (kids.flatMap (bfsSubtree tbl V)).length := by
      rw [List.length_flatMap]; omega
    let jIdx := prefixSplitIdx tbl V kids n
    obtain ⟨hj_lt, hkids_split, hpre_lt, hpre_ge⟩ :=
      prefixSplitIdx_spec tbl V kids (target := n) (by omega) hkids_tot
    let preKids := kids.take jIdx
    let uj := kids.getD jIdx 0
    let sufKids := kids.drop (jIdx + 1)
    change (preKids.flatMap (bfsSubtree tbl V)).length < n at hpre_lt
    change n ≤ (preKids.flatMap (bfsSubtree tbl V)).length +
      (bfsSubtree tbl V uj).length at hpre_ge
    have hpre_nd : preKids.Nodup := by
      rw [hkids_split, List.nodup_append] at hkids_nd; exact hkids_nd.1
    have hsuf_nd : sufKids.Nodup := by
      rw [hkids_split, List.nodup_append] at hkids_nd; exact (List.nodup_cons.mp hkids_nd.2.1).2
    have huj_ch : uj ∈ kids := by
      rw [hkids_split]; exact List.mem_append_right _ List.mem_cons_self
    have hpre_ch : ∀ c ∈ preKids, c ∈ kids := fun c hc => by
      rw [hkids_split]; exact List.mem_append_left _ hc
    have hsuf_ch : ∀ c ∈ sufKids, c ∈ kids := fun c hc => by
      rw [hkids_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
    have huj_npre : uj ∉ preKids := by
      rw [hkids_split, List.nodup_append] at hkids_nd
      exact fun h => hkids_nd.2.2 uj h uj List.mem_cons_self rfl
    have huj_nsuf : uj ∉ sufKids := by
      rw [hkids_split, List.nodup_append] at hkids_nd; exact (List.nodup_cons.mp hkids_nd.2.1).1
    have hpre_suf : ∀ c ∈ preKids, c ∉ sufKids := by
      rw [hkids_split, List.nodup_append] at hkids_nd
      exact fun c hc hcs => hkids_nd.2.2 c hc c (List.mem_cons_of_mem _ hcs) rfl
    let n1 := n - (preKids.flatMap (bfsSubtree tbl V)).length
    let a1 := (bfsSubtree tbl V uj).length + 1 - n1
    let sp := pbstThreeSplitChild tbl V E v uj a1
    obtain ⟨hT''_nd, hT'_nd, hT''_len, hT'_len, hT''_sub, hT'_sub, hT_cov, hT_disj,
      hv_T'', huj_T', hT''_tree, hT'_tree, hT''_E, hT'_E⟩ :=
      pbstThreeSplitChild_spec (a := a1) hK hSnd hSb hT hrS hW hvV huj_ch
        (by omega) (by change a1 < (bfsSubtree tbl V uj).length + 1; omega)
    have hT''_b : ∀ x ∈ sp.1.1, x < D.length := fun x hx => by
      rcases List.mem_cons.mp (hT''_sub x hx) with hEq | hxu
      · rw [hEq]; exact hVb v hvV
      · exact hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxu).1
    have hT'_b : ∀ x ∈ sp.2.1, x < D.length := fun x hx =>
      hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT'_sub x hx)).1
    have hdist_vc : ∀ c ∈ kids, matGet D v c ≤ 2 * W := fun c hc => by
      obtain ⟨hcV, hcr, hcp, _⟩ := hkids_ok c hc
      rw [matGet_symm hK (hVb v hvV) (hVb c hcV)]; have := hcp ▸ hVW c hcV hcr; omega
    have hdist_cc : ∀ c₁ ∈ kids, ∀ c₂ ∈ kids, matGet D c₁ c₂ ≤ 2 * W := fun c₁ h₁ c₂ h₂ => by
      obtain ⟨hc1V, hc1r, hc1p, _⟩ := hkids_ok c₁ h₁
      obtain ⟨hc2V, hc2r, hc2p, _⟩ := hkids_ok c₂ h₂
      have d1 : matGet D c₁ v ≤ W := hc1p ▸ hVW c₁ hc1V hc1r
      have d2 : matGet D v c₂ ≤ W := by
        rw [matGet_symm hK (hVb v hvV) (hVb c₂ hc2V)]; exact hc2p ▸ hVW c₂ hc2V hc2r
      have htri := matGet_tri hK (hVb c₁ hc1V) (hVb v hvV) (hVb c₂ hc2V)
      omega
    -- Build `R` and `Sv`:
    let R := glueSubtreeList tbl V E uj sp.2 preKids
    let Sv := glueSubtreeList tbl V E v sp.1 sufKids
    obtain ⟨hRnd, hRiff, hRlen, hRtree, hRE⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      hT'_nd hT'_b hT'_E hT'_tree huj_T' hpre_nd (fun c hc => (hkids_ok c (hpre_ch c hc)).1)
      (fun c hc x hx => hdisj_v uj huj_ch c (hpre_ch c hc) (fun h => huj_npre (h ▸ hc)) x
        (hT'_sub x hx))
      (fun c₁ h₁ c₂ h₂ hne => hdisj_v c₁ (hpre_ch c₁ h₁) c₂ (hpre_ch c₂ h₂) hne)
      (fun c hc => hdist_cc uj huj_ch c (hpre_ch c hc))
    have hT''_disj_suf : ∀ c ∈ sufKids, ∀ x ∈ sp.1.1, x ∉ bfsSubtree tbl V c :=
      fun c hc x hx hxc => by
        rcases List.mem_cons.mp (hT''_sub x hx) with rfl | hxu
        · exact hv_not c (hsuf_ch c hc) hxc
        · exact hdisj_v uj huj_ch c (hsuf_ch c hc) (fun h => huj_nsuf (h ▸ hc)) x hxu hxc
    obtain ⟨hSv_nd, hSv_iff, hSv_len, hSv_tree, hSv_E⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      hT''_nd hT''_b hT''_E hT''_tree hv_T'' hsuf_nd (fun c hc => (hkids_ok c (hsuf_ch c hc)).1)
      hT''_disj_suf
      (fun c₁ h₁ c₂ h₂ hne => hdisj_v c₁ (hsuf_ch c₁ h₁) c₂ (hsuf_ch c₂ h₂) hne)
      (fun c hc => hdist_vc c (hsuf_ch c hc))
    change R.1.Nodup at hRnd
    change Sv.1.Nodup at hSv_nd
    change ∀ x, x ∈ R.1 ↔ x ∈ sp.2.1 ∨ ∃ c ∈ preKids, x ∈ bfsSubtree tbl V c at hRiff
    change ∀ x, x ∈ Sv.1 ↔ x ∈ sp.1.1 ∨ ∃ c ∈ sufKids, x ∈ bfsSubtree tbl V c at hSv_iff
    change R.1.length =
      sp.2.1.length + (preKids.map fun c => (bfsSubtree tbl V c).length).sum at hRlen
    change Sv.1.length =
      sp.1.1.length + (sufKids.map fun c => (bfsSubtree tbl V c).length).sum at hSv_len
    change sp.1.1.length = a1 at hT''_len
    change sp.2.1.length = (bfsSubtree tbl V uj).length + 1 - a1 at hT'_len
    have hRlen_n : R.1.length = n := by rw [hRlen, hT'_len, ← List.length_flatMap]; omega
    have hT''_sub_v : ∀ x ∈ sp.1.1, x ∈ bfsSubtree tbl V v := fun x hx => by
      rcases List.mem_cons.mp (hT''_sub x hx) with hEq | hxu
      · rw [hEq]; exact (hmem_v v).mpr (Or.inl rfl)
      · exact (hmem_v x).mpr (Or.inr ⟨uj, huj_ch, hxu⟩)
    have hR_sub_v : ∀ x ∈ R.1, x ∈ bfsSubtree tbl V v := fun x hx => by
      rcases (hRiff x).mp hx with h | ⟨c, hc, hxc⟩
      · exact (hmem_v x).mpr (Or.inr ⟨uj, huj_ch, hT'_sub x h⟩)
      · exact (hmem_v x).mpr (Or.inr ⟨c, hpre_ch c hc, hxc⟩)
    have hSv_sub_v : ∀ x ∈ Sv.1, x ∈ bfsSubtree tbl V v := fun x hx => by
      rcases (hSv_iff x).mp hx with h | ⟨c, hc, hxc⟩
      · exact hT''_sub_v x h
      · exact (hmem_v x).mpr (Or.inr ⟨c, hsuf_ch c hc, hxc⟩)
    have hR_disj_T'' : ∀ x ∈ R.1, x ∉ sp.1.1 := fun x hxR hxT'' => by
      rcases (hRiff x).mp hxR with h | ⟨c, hc, hxc⟩
      · exact hT_disj x ⟨hxT'', h⟩
      · rcases List.mem_cons.mp (hT''_sub x hxT'') with rfl | hxu
        · exact hv_not c (hpre_ch c hc) hxc
        · exact hdisj_v uj huj_ch c (hpre_ch c hc) (fun h => huj_npre (h ▸ hc)) x hxu hxc
    have hR_disj_suf : ∀ c ∈ sufKids, ∀ x ∈ R.1, x ∉ bfsSubtree tbl V c :=
      fun c hc x hxR hxc => by
        rcases (hRiff x).mp hxR with h | ⟨c', hc', hxc'⟩
        · exact hdisj_v uj huj_ch c (hsuf_ch c hc) (fun h => huj_nsuf (h ▸ hc)) x (hT'_sub x h) hxc
        · exact hdisj_v c' (hpre_ch c' hc') c (hsuf_ch c hc)
            (fun h => hpre_suf c' hc' (h ▸ hc)) x hxc' hxc
    have hR_disj_Sv : ∀ x ∈ R.1, x ∉ Sv.1 := fun x hxR hxSv => by
      rcases (hSv_iff x).mp hxSv with h | ⟨c, hc, hxc⟩
      · exact hR_disj_T'' x hxR h
      · exact hR_disj_suf c hc x hxR hxc
    have hV_cov : ∀ x ∈ bfsSubtree tbl V v, x ∈ R.1 ∨ x ∈ sp.1.1 ∨
        ∃ c ∈ sufKids, x ∈ bfsSubtree tbl V c := fun x hxv => by
      rcases (hmem_v x).mp hxv with rfl | ⟨c, hc, hxc⟩
      · exact Or.inr (Or.inl hv_T'')
      · rw [hkids_split, List.mem_append, List.mem_cons] at hc
        rcases hc with hpre | rfl | hsuf
        · exact Or.inl ((hRiff x).mpr (Or.inr ⟨c, hpre, hxc⟩))
        · rcases hT_cov x (List.mem_cons_of_mem _ hxc) with hT'' | hT'
          · exact Or.inr (Or.inl hT'')
          · exact Or.inl ((hRiff x).mpr (Or.inl hT'))
        · exact Or.inr (Or.inr ⟨c, hsuf, hxc⟩)
    have hR_S : ∀ x ∈ R.1, x ∈ S := fun x hx =>
      (hViff x).mp ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hR_sub_v x hx)).1
    by_cases hSv_eq : Sv.1.length = n
    · -- **Subcase B1 (`|Sv| = n`)**:
      have hB_eq : pbstThreeCaseB tbl V E r v n = [R, Sv, (topV, inducedEdges topV E)] := by
        simp only [pbstThreeCaseB, kids, jIdx, preKids, uj, sufKids, n1, a1, sp, R, Sv, topV,
          decide_eq_true hSv_eq, ↓reduceIte]
      apply h_of_eq _ (hparts_eq.trans hB_eq).symm
      have hsub_v_eq : (bfsSubtree tbl V v).length = R.1.length + Sv.1.length := by
        have hnd_v : (bfsSubtree tbl V v).Nodup := htbl.nodup.filter _
        rw [← List.toFinset_card_of_nodup hnd_v, ← List.toFinset_card_of_nodup hRnd,
          ← List.toFinset_card_of_nodup hSv_nd, ← Finset.card_union_of_disjoint]
        · apply congrArg Finset.card; ext x
          simp only [Finset.mem_union, List.mem_toFinset]
          exact ⟨fun h => by
            rcases hV_cov x h with hR | hT'' | hSuf
            · exact Or.inl hR
            · exact Or.inr ((hSv_iff x).mpr (Or.inl hT''))
            · exact Or.inr ((hSv_iff x).mpr (Or.inr hSuf)),
            fun h => h.elim (hR_sub_v x) (hSv_sub_v x)⟩
        · rw [Finset.disjoint_left]; intro x h1 h2
          exact hR_disj_Sv x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
      exact mk_three_spec hK hRnd hSv_nd htop_nd hRlen_n hSv_eq (by dsimp only; omega) hR_S
        (fun x hx => (hViff x).mp ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hSv_sub_v x hx)).1)
        (fun x hx => (hViff x).mp (List.mem_filter.mp hx).1)
        hR_disj_Sv
        (fun x hxR hxT => by
          have h := (List.mem_filter.mp hxT).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h (hR_sub_v x hxR))
        (fun x hxS hxT => by
          have h := (List.mem_filter.mp hxT).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h (hSv_sub_v x hxS))
        hRtree hSv_tree htop_tree
        (fun e he => (hRE e he).2.2) (fun e he => (hSv_E e he).2.2)
        (fun e he => by have := hW e (htop_E e he).2.2; omega)
    · by_cases hSv_gt : n < Sv.1.length
      · -- **Subcase B2 (`|Sv| > n`)**:
        have hB_eq : pbstThreeCaseB tbl V E r v n =
            let gb := pbstThreeCaseB2 tbl V E v n sp.1 sufKids
            [R, gb.1, gb.2] := by
          simp only [pbstThreeCaseB, kids, jIdx, preKids, uj, sufKids, n1, a1, sp, R, Sv,
            decide_eq_false hSv_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true hSv_gt]
        apply h_of_eq _ (hparts_eq.trans hB_eq).symm
        have hT''_lt : sp.1.1.length < n := by have := hkids_sub_lt uj huj_ch; omega
        have hSv_gt' : n < sp.1.1.length + (sufKids.flatMap (bfsSubtree tbl V)).length := by
          rw [List.length_flatMap]; omega
        have hgb := pbstThreeCaseB2_spec hK hSnd hSb hT hrS hW hSlen hvV hvr
          hT''_nd hv_T'' hT''_sub_v hT''_lt hT''_tree hT''_E hsuf_nd hsuf_ch hT''_disj_suf
          hRlen_n hRnd hR_sub_v hR_disj_T'' hR_disj_suf hV_cov hSv_gt'
        exact mk_three_spec hK hRnd hgb.1 hgb.2.1 hRlen_n hgb.2.2.1 hgb.2.2.2.1 hR_S
          hgb.2.2.2.2.1 hgb.2.2.2.2.2.1 hgb.2.2.2.2.2.2.1 hgb.2.2.2.2.2.2.2.1
          hgb.2.2.2.2.2.2.2.2.1 hRtree hgb.2.2.2.2.2.2.2.2.2.1 hgb.2.2.2.2.2.2.2.2.2.2.1
          (fun e he => (hRE e he).2.2)
          (fun e he => (hgb.2.2.2.2.2.2.2.2.2.2.2.1 e he).2.2)
          (fun e he => (hgb.2.2.2.2.2.2.2.2.2.2.2.2 e he).2.2)
      · -- **Subcase B3 (`|Sv| < n`)**:
        have hSv_lt : Sv.1.length < n := by omega
        have hB_eq : pbstThreeCaseB tbl V E r v n =
            let gb := pbstThreeCaseB3 tbl V E r v n R Sv
            [R, gb.1, gb.2] := by
          simp only [pbstThreeCaseB, kids, jIdx, preKids, uj, sufKids, n1, a1, sp, R, Sv,
            decide_eq_false hSv_eq, decide_eq_false hSv_gt, Bool.false_eq_true, ↓reduceIte]
        apply h_of_eq _ (hparts_eq.trans hB_eq).symm
        have hR_Sv_cov : ∀ x ∈ bfsSubtree tbl V v, x ∈ R.1 ∨ x ∈ Sv.1 := fun x hx => by
          rcases hV_cov x hx with hR | hT'' | hSuf
          · exact Or.inl hR
          · exact Or.inr ((hSv_iff x).mpr (Or.inl hT''))
          · exact Or.inr ((hSv_iff x).mpr (Or.inr hSuf))
        have hgb := pbstThreeCaseB3_spec hK hSnd hSb hT hrS hbS hbr hleaf hW hSlen hn hvV hvr
          hRlen_n hRnd hR_sub_v hSv_nd ((hSv_iff v).mpr (Or.inl hv_T'')) hSv_lt hSv_tree hSv_E
          hR_disj_Sv hSv_sub_v hR_Sv_cov
        exact mk_three_spec hK hRnd hgb.1 hgb.2.1 hRlen_n hgb.2.2.1 hgb.2.2.2.1 hR_S
          hgb.2.2.2.2.1 hgb.2.2.2.2.2.1 hgb.2.2.2.2.2.2.1 hgb.2.2.2.2.2.2.2.1
          hgb.2.2.2.2.2.2.2.2.1 hRtree hgb.2.2.2.2.2.2.2.2.2.1 hgb.2.2.2.2.2.2.2.2.2.2.1
          (fun e he => (hRE e he).2.2)
          (fun e he => (hgb.2.2.2.2.2.2.2.2.2.2.2.1 e he).2.2)
          (fun e he => (hgb.2.2.2.2.2.2.2.2.2.2.2.2 e he).2.2)

end Papers.arxiv_2111_05780

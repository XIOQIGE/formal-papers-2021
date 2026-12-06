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

public import Papers.arxiv_2111_05780.PolyTimePBSTSplit
public import Papers.arxiv_2111_05780.PolyTimePBSTThreeSplit
public import Papers.arxiv_2111_05780.TreePartition

import Papers.arxiv_2111_05780.PolyTime2GBSTPhase1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time $\alpha(k)$-Approximation for Metric $k$-PBST (Theorem 8)

This module assembles the full uniform multi-tape Turing-machine polynomial-time approximation
algorithm for the metric $k$-partitioned bottleneck spanning tree problem (**Theorem 8**,
`main.tex:438-441`):

* `pbstSolveSub`: partitions an unsplittable MST subtree `S` of size `kS * n` (`1 ≤ kS ≤ k`)
  using `[(S, E)]` (`kS = 1`), `pbstTwoSplit` (`kS = 2`), `pbstThreeSplit` (`kS = 3`), or
  `pbstSekaninaSplit` (`kS ≥ 4`).
* `polyPBSTApprox`: computes a Kruskal MST, splits along longest edges via `pbstFinalSubs`, and
  flattens `pbstSolveSub` across all unsplittable blocks.
* `computableInPolyTime_polyPBSTApprox`: certifies `ComputableInPolyTime (polyPBSTApprox k)
  KCenter.encDistMatrix encPBSTOutput` for every `k : ℕ`.
* `exists_polytime_kPBST_approx`: **Theorem 8**, achieving approximation
  factor `pbstApproxFactor k` (`2` for `k ∈ {2, 3}` and `3` for `k ≥ 4`).
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Algorithm definitions (`binToUnaryBounded`, `pbstSolveSub`, `polyPBSTApprox`) -/

/-- Convert a binary natural `m` bounded by unary `bound` into unary via range filtering. -/
@[expose] def binToUnaryBounded (bound m : ℕ) : ℕ :=
  ((List.range bound).filter fun i => decide (i < m)).length

/-- Partition one unsplittable MST subtree `S` of size `kS * n` into `kS` vertex-disjoint trees of
size `n`, achieving edge-weight factor `2` for `kS ≤ 3` and `3` for `kS ≥ 4`. -/
@[expose] def pbstSolveSub (mst : List (ℕ × ℕ)) (S : List ℕ) (kS n : ℕ) :
    List (List ℕ × List (ℕ × ℕ)) :=
  let E := inducedEdges S mst
  if decide (kS ≤ 1) then [(S, E)]
  else if decide (kS = 2) then
    let r := findTreeLeaf S E
    let sp := pbstTwoSplit S E r n
    [sp.1, sp.2]
  else if decide (kS = 3) then
    pbstThreeSplit S E n
  else
    pbstSekaninaSplit S E kS n

/-- Polynomial-time $\alpha(k)$-approximation algorithm for metric $k$-PBST (**Theorem 8**). -/
@[expose] def polyPBSTApprox (k : ℕ) (D : List (List ℕ)) : List (List ℕ × List (ℕ × ℕ)) :=
  let mst := kruskalMST D (List.range D.length)
  let subs := pbstFinalSubs k D mst
  let nBin := D.length / k
  let nU := binToUnaryBounded D.length nBin
  subs.flatMap fun S =>
    let kSU := binToUnaryBounded S.length (S.length / nBin)
    pbstSolveSub mst S kSU nU

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

private theorem computableInPolyTime_binToUnaryBounded :
    ComputableInPolyTime (fun p : ℕ × ℕ => binToUnaryBounded p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  let encP := encPair encUnary encNat
  let encQ := encPair encP encUnary
  have hRng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1) encP (encList encUnary) :=
    range.comp (fst encUnary encNat)
  have qI : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encQ encNat :=
    unary_to_binary.comp (snd encP encUnary)
  have qM : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encQ encNat :=
    (snd encUnary encNat).comp (fst encP encUnary)
  have hfilt := filterWithInput (encA := encUnary) (test := fun p i => decide (i < p.2))
    hRng (binary_lt' qI qM)
  exact (length encUnary).comp hfilt

private theorem computableInPolyTime_pbstSolveSub :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => pbstSolveSub p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        (encPair encUnary encUnary))
      encPBSTOutput := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encMS := encPair encE encL
  let encUU := encPair encUnary encUnary
  let encP := encPair encMS encUU
  have hM : ComputableInPolyTime (fun p : _ × _ => p.1.1) encP encE :=
    (fst encE encL).comp (fst encMS encUU)
  have hS : ComputableInPolyTime (fun p : _ × _ => p.1.2) encP encL :=
    (snd encE encL).comp (fst encMS encUU)
  have hUU : ComputableInPolyTime (fun p : _ × _ => p.2) encP encUU := snd encMS encUU
  have hkS : ComputableInPolyTime (fun p : _ × _ => p.2.1) encP encUnary :=
    (fst encUnary encUnary).comp hUU
  have hn : ComputableInPolyTime (fun p : _ × _ => p.2.2) encP encUnary :=
    (snd encUnary encUnary).comp hUU
  have hInd : ComputableInPolyTime (fun p : _ × _ => inducedEdges p.1.2 p.1.1) encP encE := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (hS.prod hM)
  have hSE := hS.prod hInd
  have hBr1 := cons' hSE (const [])
  have hr := computableInPolyTime_findTreeLeaf.comp hSE
  have hTwo := computableInPolyTime_pbstTwoSplit.comp (hSE.prod (hr.prod hn))
  have hBr2 := cons' ((fst encVertsEdges encVertsEdges).comp hTwo)
    (cons' ((snd encVertsEdges encVertsEdges).comp hTwo) (const []))
  have hBr3 := computableInPolyTime_pbstThreeSplit.comp (hSE.prod hn)
  have hBr4 := computableInPolyTime_pbstSekaninaSplit.comp (hSE.prod hUU)
  have hc1 := unary_le' hkS (const 1)
  have hc2 := decide_eq' (unary_to_binary.comp hkS) (const 2)
  have hc3 := decide_eq' (unary_to_binary.comp hkS) (const 3)
  simpa only [pbstSolveSub, Function.comp_def] using
    ite' hc1 hBr1 (ite' hc2 hBr2 (ite' hc3 hBr3 hBr4))

/-- `polyPBSTApprox k` is computable in polynomial time on `KCenter.encDistMatrix` for any fixed
`k : ℕ`. -/
theorem computableInPolyTime_polyPBSTApprox (k : ℕ) :
    ComputableInPolyTime (polyPBSTApprox k) KCenter.encDistMatrix encPBSTOutput := by
  let encD := KCenter.encDistMatrix
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encQ := encPair encD encL
  have hDlenU : ComputableInPolyTime (fun D : List (List ℕ) => D.length) encD encUnary :=
    length encL
  have hDlenB : ComputableInPolyTime (fun D : List (List ℕ) => D.length) encD encNat :=
    unary_to_binary.comp hDlenU
  have hV : ComputableInPolyTime (fun D : List (List ℕ) => List.range D.length) encD encL := by
    simpa only [Function.comp_def] using computableInPolyTime_rangeNat hDlenU
  have hmst : ComputableInPolyTime
      (fun D : List (List ℕ) => kruskalMST D (List.range D.length)) encD encE := by
    simpa only [Function.comp_def] using computableInPolyTime_kruskalMST.comp (id'.prod hV)
  have hsubs : ComputableInPolyTime
      (fun D : List (List ℕ) => pbstFinalSubs k D (kruskalMST D (List.range D.length)))
      encD (encList encL) := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_pbstFinalSubs k).comp (id'.prod hmst)
  have hnBin : ComputableInPolyTime (fun D : List (List ℕ) => D.length / k) encD encNat := by
    simpa only [Function.comp_def] using binary_div.comp (hDlenB.prod (const k))
  have hnU : ComputableInPolyTime
      (fun D : List (List ℕ) => binToUnaryBounded D.length (D.length / k)) encD encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_binToUnaryBounded.comp (hDlenU.prod hnBin)
  have qM : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ => kruskalMST q.1 (List.range q.1.length)) encQ encE :=
    hmst.comp (fst encD encL)
  have qS : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.2) encQ encL :=
    snd encD encL
  have qSlenU : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.2.length)
      encQ encUnary := (length encNat).comp qS
  have qSlenB : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.2.length)
      encQ encNat := unary_to_binary.comp qSlenU
  have qnBin : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.1.length / k)
      encQ encNat := hnBin.comp (fst encD encL)
  have qkSBin : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ => q.2.length / (q.1.length / k)) encQ encNat := by
    simpa only [Function.comp_def] using binary_div.comp (qSlenB.prod qnBin)
  have qkSU : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ =>
        binToUnaryBounded q.2.length (q.2.length / (q.1.length / k))) encQ encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_binToUnaryBounded.comp (qSlenU.prod qkSBin)
  have qnU : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ => binToUnaryBounded q.1.length (q.1.length / k))
      encQ encUnary := hnU.comp (fst encD encL)
  have hinner : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ =>
        pbstSolveSub (kruskalMST q.1 (List.range q.1.length)) q.2
          (binToUnaryBounded q.2.length (q.2.length / (q.1.length / k)))
          (binToUnaryBounded q.1.length (q.1.length / k))) encQ encPBSTOutput := by
    simpa only [Function.comp_def] using
      computableInPolyTime_pbstSolveSub.comp ((qM.prod qS).prod (qkSU.prod qnU))
  change ComputableInPolyTime
    (fun D : List (List ℕ) =>
      List.flatMap
        (fun S => pbstSolveSub (kruskalMST D (List.range D.length)) S
          (binToUnaryBounded S.length (S.length / (D.length / k)))
          (binToUnaryBounded D.length (D.length / k)))
        (pbstFinalSubs k D (kruskalMST D (List.range D.length))))
    encD (encList (encPair (encList encNat) (encList (encPair encNat encNat))))
  exact flatMapWithInput
    (f := fun (D : List (List ℕ)) (S : List ℕ) =>
      pbstSolveSub (kruskalMST D (List.range D.length)) S
        (binToUnaryBounded S.length (S.length / (D.length / k)))
        (binToUnaryBounded D.length (D.length / k)))
    hsubs hinner

/-! ### Correctness and $\alpha(k)$-Approximation Ratio (Theorem 8) -/

private theorem binToUnaryBounded_eq {bound m : ℕ} (hle : m ≤ bound) :
    binToUnaryBounded bound m = m := by
  dsimp only [binToUnaryBounded]
  have hnd : ((List.range bound).filter fun i => decide (i < m)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  conv_rhs => rw [← List.length_range (n := m), ← List.toFinset_card_of_nodup List.nodup_range]
  apply congrArg Finset.card; ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

private theorem pbstSolveSub_spec {D : List (List ℕ)} {mst : List (ℕ × ℕ)} {S : List ℕ}
    {k kS n W : ℕ} (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hmst_nd : mst.Nodup) (hmst_in : ∀ e ∈ mst, e.1 < e.2)
    (hST : (edgeListGraph D S (inducedEdges S mst)).IsTree)
    (hkS1 : 1 ≤ kS) (hkSk : kS ≤ k) (hn : 2 ≤ n) (hSlen : S.length = kS * n)
    (hW : ∀ e ∈ inducedEdges S mst, matGet D e.1 e.2 ≤ W) :
    let parts := pbstSolveSub mst S kS n
    parts.length = kS ∧
    (∀ i : Fin parts.length,
      parts[i].1.Nodup ∧ parts[i].1.length = n ∧ (∀ v ∈ parts[i].1, v ∈ S) ∧
      (edgeListGraph D parts[i].1 parts[i].2).IsTree ∧
      graphBottleneckNat D (edgeListGraph D parts[i].1 parts[i].2) ≤ pbstApproxFactor k * W) ∧
    (Pairwise fun i j : Fin parts.length =>
      Disjoint (selectedVerts D parts[i].1) (selectedVerts D parts[j].1)) := by
  intro parts
  let E := inducedEdges S mst
  have hE_nd : E.Nodup := hmst_nd.filter _
  have hE_in : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := fun e he => by
    obtain ⟨heM, he1, he2⟩ := mem_inducedEdges.mp he
    exact ⟨he1, he2, hmst_in e heM⟩
  have hfac2 : 2 ≤ pbstApproxFactor k := two_le_pbstApproxFactor k
  by_cases hk1 : kS ≤ 1
  · have hkS_eq : kS = 1 := by omega
    have hpeq : parts = [(S, E)] := by
      simp only [parts, pbstSolveSub, E, decide_eq_true hk1, ↓reduceIte]
    have hplen : parts.length = 1 := by rw [hpeq]; rfl
    have hpat : ∀ i : Fin parts.length, parts[i] = (S, E) := fun i => by
      have hi0 : i.1 = 0 := by have := i.2; omega
      have h1 := List.getElem_of_eq hpeq i.2
      simpa only [Fin.getElem_fin, hi0, List.getElem_cons_zero] using h1
    refine ⟨by omega, fun i => ?_, fun i j hij => ?_⟩
    · rw [hpat i]
      refine ⟨hSnd, by rw [hSlen, hkS_eq, Nat.one_mul], fun _ h => h, hST, ?_⟩
      rw [graphBottleneckNat_le_iff]
      intro x y hxy; rw [← matGet_eq_finDist]
      have h1 : matGet D x.1.1 y.1.1 ≤ W := by
        rcases (edgeListGraph_adj.mp hxy).2 with h | h
        · exact hW _ h
        · rw [matGet_symm hK x.1.2 y.1.2]; exact hW _ h
      have h2 : 1 * W ≤ pbstApproxFactor k * W := Nat.mul_le_mul_right W (by omega)
      omega
    · exfalso; have h1 := i.2; have h2 := j.2; exact hij (Fin.ext (by omega))
  · by_cases hk2 : kS = 2
    · let r := findTreeLeaf S E
      let sp := pbstTwoSplit S E r n
      have hpeq : parts = [sp.1, sp.2] := by
        simp only [parts, pbstSolveSub, E, decide_eq_false hk1, decide_eq_true hk2,
          Bool.false_eq_true, ↓reduceIte, r, sp]
      obtain ⟨hrS, b, hbS, hbr, hleaf⟩ :=
        findTreeLeaf_spec hSnd hSb hE_in hE_nd hST (by rw [hSlen, hk2]; omega)
      have hsp := pbstTwoSplit_spec (a := n) hK hSnd hSb hST hrS hbS hbr hleaf hW
        (by omega) (by rw [hSlen, hk2]; omega)
      have hplen : parts.length = 2 := by rw [hpeq]; rfl
      have hbot : ∀ (P : List ℕ × List (ℕ × ℕ)),
          (∀ e ∈ P.2, matGet D e.1 e.2 ≤ 2 * W) →
          graphBottleneckNat D (edgeListGraph D P.1 P.2) ≤ pbstApproxFactor k * W := by
        intro P hP
        rw [graphBottleneckNat_le_iff]
        intro x y hxy; rw [← matGet_eq_finDist]
        have h1 : matGet D x.1.1 y.1.1 ≤ 2 * W := by
          rcases (edgeListGraph_adj.mp hxy).2 with h | h
          · exact hP _ h
          · rw [matGet_symm hK x.1.2 y.1.2]; exact hP _ h
        exact h1.trans (Nat.mul_le_mul_right W hfac2)
      have hpat0 : ∀ i : Fin parts.length, i.1 = 0 → parts[i] = sp.1 := fun i hi0 => by
        have h1 := List.getElem_of_eq hpeq i.2
        simpa only [Fin.getElem_fin, hi0, List.getElem_cons_zero] using h1
      have hpat1 : ∀ i : Fin parts.length, i.1 = 1 → parts[i] = sp.2 := fun i hi1 => by
        have h1 := List.getElem_of_eq hpeq i.2
        simpa only [Fin.getElem_fin, hi1, List.getElem_cons_succ, List.getElem_cons_zero] using h1
      refine ⟨by omega, fun i => ?_, fun i j hij => ?_⟩
      · have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
        rcases hi with h0 | h1
        · rw [hpat0 i h0]
          exact ⟨hsp.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1,
            hbot sp.1 fun e he => (hsp.2.2.2.2.2.2.2.2.2.2.2.2.1 e he).2.2⟩
        · rw [hpat1 i h1]
          exact ⟨hsp.2.1, by rw [hsp.2.2.2.1, hSlen, hk2]; omega, hsp.2.2.2.2.2.1,
            hsp.2.2.2.2.2.2.2.2.2.2.2.1,
            hbot sp.2 fun e he => (hsp.2.2.2.2.2.2.2.2.2.2.2.2.2 e he).2.2⟩
      · dsimp only; rw [Finset.disjoint_left]; intro x hxi hxj
        have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
        have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
        rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
        · exact hij (Fin.ext (by omega))
        · rw [hpat0 i hi0, mem_selectedVerts] at hxi
          rw [hpat1 j hj1, mem_selectedVerts] at hxj
          exact hsp.2.2.2.2.2.2.2.1 x.1 ⟨hxi, hxj⟩
        · rw [hpat1 i hi1, mem_selectedVerts] at hxi
          rw [hpat0 j hj0, mem_selectedVerts] at hxj
          exact hsp.2.2.2.2.2.2.2.1 x.1 ⟨hxj, hxi⟩
        · exact hij (Fin.ext (by omega))
    · by_cases hk3 : kS = 3
      · have hpeq : parts = pbstThreeSplit S E n := by
          simp only [parts, pbstSolveSub, E, decide_eq_false hk1, decide_eq_false hk2,
            decide_eq_true hk3, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlen, hE3, hdisj⟩ :=
          pbstThreeSplit_spec hK hSnd hSb hE_in hE_nd hST hn (by rw [hSlen, hk3]) hW
        have hplen : parts.length = 3 := hpeq ▸ hlen
        have hpat : ∀ i : Fin parts.length,
            parts[i] = (pbstThreeSplit S E n)[i.1]'(by rw [hlen, ← hplen]; exact i.2) := fun i =>
          List.getElem_of_eq hpeq i.2
        refine ⟨by omega, fun i => ?_, fun i j hij => ?_⟩
        · rw [hpat i]
          obtain ⟨a, b, c, d, e⟩ := hE3 ⟨i.1, by rw [hlen, ← hplen]; exact i.2⟩
          exact ⟨a, b, c, d, e.trans (Nat.mul_le_mul_right W hfac2)⟩
        · dsimp only; rw [hpat i, hpat j]
          exact @hdisj ⟨i.1, by rw [hlen, ← hplen]; exact i.2⟩
            ⟨j.1, by rw [hlen, ← hplen]; exact j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · have hkS4 : 4 ≤ kS := by omega
        have hfac3 : pbstApproxFactor k = 3 := pbstApproxFactor_of_four_le (by omega)
        have hpeq : parts = pbstSekaninaSplit S E kS n := by
          simp only [parts, pbstSolveSub, E, decide_eq_false hk1, decide_eq_false hk2,
            decide_eq_false hk3, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlen, hE4, hdisj⟩ :=
          pbstSekaninaSplit_spec hK hSnd hSb hST hkS1 (by omega) hSlen hW
        have hplen : parts.length = kS := hpeq ▸ hlen
        have hpat : ∀ i : Fin parts.length,
            parts[i] = (pbstSekaninaSplit S E kS n)[i.1]'(by rw [hlen, ← hplen]; exact i.2) :=
          fun i => List.getElem_of_eq hpeq i.2
        refine ⟨hplen, fun i => ?_, fun i j hij => ?_⟩
        · rw [hpat i, hfac3]
          exact hE4 ⟨i.1, by rw [hlen, ← hplen]; exact i.2⟩
        · dsimp only; rw [hpat i, hpat j]
          exact @hdisj ⟨i.1, by rw [hlen, ← hplen]; exact i.2⟩
            ⟨j.1, by rw [hlen, ← hplen]; exact j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))

private theorem kruskalMST_nodup_of_nodup (D : List (List ℕ)) {S : List ℕ} (hSnd : S.Nodup) :
    (kruskalMST D S).Nodup := by
  have hpairs_nd : (kruskalPairs S).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ =>
      (hSnd.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact hSnd.imp fun {u v} huv => List.disjoint_left.mpr fun e he1 he2 => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he1
      obtain ⟨_, _, h2⟩ := List.mem_map.mp he2
      exact huv (Prod.mk.inj h2).1.symm
  have hsort_nd : (kruskalSorted D S).Nodup :=
    ((List.perm_insertionSort _ (kruskalPairs S)).nodup_iff).mpr hpairs_nd
  have hgen : ∀ (L acc : List (ℕ × ℕ)), L.Nodup → acc.Nodup → (∀ e ∈ L, e ∉ acc) →
      (L.foldl (fun a e => if decide (e.2 ∈ bfsReach S a e.1) then a else e :: a) acc).Nodup := by
    intro L
    induction L with
    | nil => intro acc _ hacc _; exact hacc
    | cons e tl ih =>
      intro acc hLnd hacc hdisj
      rw [List.nodup_cons] at hLnd
      simp only [List.foldl_cons]
      split_ifs
      · exact ih acc hLnd.2 hacc fun x hx => hdisj x (List.mem_cons_of_mem e hx)
      · exact ih (e :: acc) hLnd.2 (List.nodup_cons.mpr ⟨hdisj e List.mem_cons_self, hacc⟩)
          fun x hx hmem => (List.mem_cons.mp hmem).elim
            (fun hEq => hLnd.1 (hEq ▸ hx)) (hdisj x (List.mem_cons_of_mem e hx))
  exact hgen (kruskalSorted D S) [] hsort_nd List.nodup_nil (fun _ _ => by simp)

private theorem flatMap_blocks_spec {D : List (List ℕ)} {n : ℕ}
    {solveB : List ℕ → List (List ℕ × List (ℕ × ℕ))} (L : List (List ℕ))
    (hL : ∀ S ∈ L, S.length = (solveB S).length * n ∧
      (∀ c : Fin (solveB S).length, ∀ v ∈ (solveB S)[c].1, v ∈ S) ∧
      Pairwise fun c₁ c₂ : Fin (solveB S).length =>
        Disjoint (selectedVerts D (solveB S)[c₁].1) (selectedVerts D (solveB S)[c₂].1)) :
    (L.flatMap solveB).length * n = (L.map List.length).sum ∧
    (∀ idx : Fin (L.flatMap solveB).length,
      ∃ (bi : Fin L.length) (ci : Fin (solveB L[bi]).length),
        (L.flatMap solveB)[idx] = (solveB L[bi])[ci]) ∧
    Pairwise (fun i j : Fin (L.flatMap solveB).length =>
      (∀ b₁ b₂ : Fin L.length, b₁ ≠ b₂ → ∀ v ∈ L[b₁], v ∉ L[b₂]) →
      Disjoint (selectedVerts D (L.flatMap solveB)[i].1)
        (selectedVerts D (L.flatMap solveB)[j].1)) := by
  induction L with
  | nil => refine ⟨by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons S0 tl ih =>
    obtain ⟨hS0len, hsub0, hdisj0⟩ := hL S0 List.mem_cons_self
    obtain ⟨hlen_tl, hidx_tl, hdisj_tl⟩ := ih (fun S hS => hL S (List.mem_cons_of_mem S0 hS))
    set A := solveB S0
    set B := tl.flatMap solveB
    have hlen_cat : ((S0 :: tl).flatMap solveB).length = A.length + B.length := by
      simp only [List.flatMap_cons, List.length_append, A, B]
    have hget_left : ∀ (i : ℕ) (hi : i < A.length)
        (hi2 : i < ((S0 :: tl).flatMap solveB).length),
        ((S0 :: tl).flatMap solveB)[i]'hi2 = A[i]'hi := fun i hi hi2 => by
      simp only [List.flatMap_cons]; exact List.getElem_append_left hi
    have hget_right : ∀ (i : ℕ) (hge : A.length ≤ i)
        (hi2 : i < ((S0 :: tl).flatMap solveB).length),
        ((S0 :: tl).flatMap solveB)[i]'hi2 = B[i - A.length]'(by omega) := fun i hge hi2 => by
      simp only [List.flatMap_cons]; exact List.getElem_append_right hge
    refine ⟨?_, ?_, ?_⟩
    · rw [hlen_cat, Nat.add_mul, hlen_tl, List.map_cons, List.sum_cons, hS0len]
    · intro idx
      by_cases hlt : idx.1 < A.length
      · exact ⟨⟨0, by simp⟩, ⟨idx.1, hlt⟩, hget_left idx.1 hlt idx.2⟩
      · have hge : A.length ≤ idx.1 := Nat.le_of_not_lt hlt
        have hltB : idx.1 - A.length < B.length := by have := idx.2; omega
        obtain ⟨bi, ci, hEq⟩ := hidx_tl ⟨idx.1 - A.length, hltB⟩
        exact ⟨⟨bi.1 + 1, by simp⟩, ci, (hget_right idx.1 hge idx.2).trans hEq⟩
    · intro i j hij hLdisj
      have hdisj_tl' : ∀ b₁ b₂ : Fin tl.length, b₁ ≠ b₂ → ∀ v ∈ tl[b₁], v ∉ tl[b₂] :=
        fun b₁ b₂ hne v hv => hLdisj ⟨b₁.1 + 1, by simp⟩ ⟨b₂.1 + 1, by simp⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) v hv
      have hcross : ∀ (iA : Fin A.length) (jB : Fin B.length),
          Disjoint (selectedVerts D A[iA].1) (selectedVerts D B[jB].1) := by
        intro iA jB
        obtain ⟨bi, ci, hEq⟩ := hidx_tl jB
        have hEq' : B[jB] = (solveB tl[bi])[ci] := hEq
        rw [hEq', Finset.disjoint_left]; intro x hxA hxB
        obtain ⟨_, hsub_b, _⟩ := hL tl[bi] (List.mem_cons_of_mem S0 (List.getElem_mem bi.2))
        exact hLdisj ⟨0, by simp⟩ ⟨bi.1 + 1, by simp⟩
          (fun h => by have := congrArg Fin.val h; simp at this) x.1
          (hsub0 iA x.1 (mem_selectedVerts.mp hxA))
          (hsub_b ci x.1 (mem_selectedVerts.mp hxB))
      by_cases hi : i.1 < A.length <;> by_cases hj : j.1 < A.length
      · simp only [Fin.getElem_fin]; rw [hget_left i.1 hi i.2, hget_left j.1 hj j.2]
        exact @hdisj0 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · have hge : A.length ≤ j.1 := Nat.le_of_not_lt hj
        have hltB : j.1 - A.length < B.length := by have := j.2; omega
        simp only [Fin.getElem_fin]; rw [hget_left i.1 hi i.2, hget_right j.1 hge j.2]
        exact hcross ⟨i.1, hi⟩ ⟨j.1 - A.length, hltB⟩
      · have hge : A.length ≤ i.1 := Nat.le_of_not_lt hi
        have hltB : i.1 - A.length < B.length := by have := i.2; omega
        simp only [Fin.getElem_fin]; rw [hget_right i.1 hge i.2, hget_left j.1 hj j.2]
        exact (hcross ⟨j.1, hj⟩ ⟨i.1 - A.length, hltB⟩).symm
      · have hgei : A.length ≤ i.1 := Nat.le_of_not_lt hi
        have hgej : A.length ≤ j.1 := Nat.le_of_not_lt hj
        have hltBi : i.1 - A.length < B.length := by have := i.2; omega
        have hltBj : j.1 - A.length < B.length := by have := j.2; omega
        simp only [Fin.getElem_fin]; rw [hget_right i.1 hgei i.2, hget_right j.1 hgej j.2]
        have hneB : (⟨i.1 - A.length, hltBi⟩ : Fin B.length) ≠ ⟨j.1 - A.length, hltBj⟩ :=
          fun h => hij (Fin.ext (by
            have hv : i.1 - A.length = j.1 - A.length := Fin.mk.inj h; omega))
        exact @hdisj_tl ⟨i.1 - A.length, hltBi⟩ ⟨j.1 - A.length, hltBj⟩ hneB hdisj_tl'

/-- **Theorem 8 (`\label{PBST-thr}`, `main.tex:438-441`)**: For every `k ≥ 2`, there exists a
uniform multi-tape Turing-machine polynomial-time (`ComputableInPolyTime`) algorithm that
approximates the metric $k$-PBST problem (`n ≥ 3`) within factor `pbstApproxFactor k` (`2` for
`k ∈ {2, 3}` and `3` for `k ≥ 4`). Together with **Theorem 7** (`P_eq_NP_of_metric_kPBST_approx`),
this achieves the best possible polynomial-time approximation factor for `k ∈ {2, 3}`. -/
theorem exists_polytime_kPBST_approx (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : List (List ℕ) → List (List ℕ × List (ℕ × ℕ)),
      ComputableInPolyTime A KCenter.encDistMatrix encPBSTOutput ∧
      ∀ D, IsEncodedMetricPBSTInstance k D →
        IsFeasibleEncodedPBST k D (A D) ∧
        ∀ parts, IsFeasibleEncodedPBST k D parts →
          pbstOutputBottleneckNat D (A D) ≤
            pbstApproxFactor k * pbstOutputBottleneckNat D parts := by
  refine ⟨polyPBSTApprox k, computableInPolyTime_polyPBSTApprox k, fun D hinst => ?_⟩
  obtain ⟨hK, n, hn3, hDlen⟩ := isEncodedMetricPBSTInstance_iff.mp hinst
  set mst := kruskalMST D (List.range D.length)
  set subs := pbstFinalSubs k D mst
  have hVb : ∀ v ∈ List.range D.length, v < D.length := fun v hv => List.mem_range.mp hv
  have hmst_nd : mst.Nodup := kruskalMST_nodup_of_nodup D List.nodup_range
  have hmst_in : ∀ e ∈ mst, e.1 < e.2 := fun e he => (kruskalMST_mem_verts hVb he).2.2
  obtain ⟨hblocks, hpart, hsum⟩ := pbstFinalSubs_spec hK (by omega : 1 ≤ k) (by omega : 1 ≤ n) hDlen
  have hnBin_eq : D.length / k = n := by rw [hDlen, Nat.mul_div_cancel_left n (by omega)]
  have hnU_eq : binToUnaryBounded D.length (D.length / k) = n := by
    rw [hnBin_eq]; exact binToUnaryBounded_eq (by nlinarith)
  let solveB : List ℕ → List (List ℕ × List (ℕ × ℕ)) := fun S =>
    pbstSolveSub mst S (binToUnaryBounded S.length (S.length / (D.length / k)))
      (binToUnaryBounded D.length (D.length / k))
  have hsub_props : ∀ S ∈ subs, ∃ kS, 1 ≤ kS ∧ kS ≤ k ∧ S.length = kS * n ∧
      (solveB S).length = kS ∧
      (∀ c : Fin (solveB S).length,
        (solveB S)[c].1.Nodup ∧ (solveB S)[c].1.length = n ∧
        (∀ v ∈ (solveB S)[c].1, v ∈ S) ∧
        (edgeListGraph D (solveB S)[c].1 (solveB S)[c].2).IsTree) ∧
      (Pairwise fun c₁ c₂ : Fin (solveB S).length =>
        Disjoint (selectedVerts D (solveB S)[c₁].1) (selectedVerts D (solveB S)[c₂].1)) ∧
      (∀ parts, IsFeasibleEncodedPBST k D parts →
        ∀ c : Fin (solveB S).length,
          graphBottleneckNat D (edgeListGraph D (solveB S)[c].1 (solveB S)[c].2) ≤
            pbstApproxFactor k * pbstOutputBottleneckNat D parts) := by
    intro S hS
    obtain ⟨hSnd, _, hSb, hST, _, ⟨kS, hkS1, hkSk, hSlen⟩, hopt_bd⟩ := hblocks S hS
    have hkS_div : S.length / (D.length / k) = kS := by
      rw [hnBin_eq, hSlen, Nat.mul_div_cancel kS (by omega)]
    have hkSU_eq : binToUnaryBounded S.length (S.length / (D.length / k)) = kS := by
      rw [hkS_div]; exact binToUnaryBounded_eq (by nlinarith)
    have hsolve_eq : solveB S = pbstSolveSub mst S kS n := by
      simp only [solveB, hkSU_eq, hnU_eq]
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
    have hW0_le : ∀ parts, IsFeasibleEncodedPBST k D parts →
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
    obtain ⟨hlen, htr, hdisj⟩ :=
      pbstSolveSub_spec hK hSnd hSb hmst_nd hmst_in hST hkS1 hkSk (by omega) hSlen hW0_ge
    have hlen' : (solveB S).length = kS := hsolve_eq ▸ hlen
    have hpat : ∀ c : Fin (solveB S).length,
        (solveB S)[c] = (pbstSolveSub mst S kS n)[c.1]'(by rw [hlen, ← hlen']; exact c.2) :=
      fun c => List.getElem_of_eq hsolve_eq c.2
    refine ⟨kS, hkS1, hkSk, hSlen, hlen', fun c => ?_, fun c₁ c₂ hne => ?_, fun parts hfeas c => ?_⟩
    · rw [hpat c]
      obtain ⟨a, b, c', d, _⟩ := htr ⟨c.1, by rw [hlen, ← hlen']; exact c.2⟩
      exact ⟨a, b, c', d⟩
    · dsimp only; rw [hpat c₁, hpat c₂]
      exact @hdisj ⟨c₁.1, by rw [hlen, ← hlen']; exact c₁.2⟩
        ⟨c₂.1, by rw [hlen, ← hlen']; exact c₂.2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
    · rw [hpat c]
      obtain ⟨_, _, _, _, hbot⟩ := htr ⟨c.1, by rw [hlen, ← hlen']; exact c.2⟩
      exact hbot.trans (Nat.mul_le_mul_left _ (hW0_le parts hfeas))
  -- Flatten all block solutions:
  set out := subs.flatMap solveB
  have hout_eq : polyPBSTApprox k D = out := by simp only [polyPBSTApprox, out, subs, mst, solveB]
  rw [hout_eq]
  obtain ⟨hout_mul, hout_idx, hout_disj⟩ := flatMap_blocks_spec subs fun S hS => by
    obtain ⟨kS, _, _, hSlen, hlen, htr, hdisj, _⟩ := hsub_props S hS
    exact ⟨hlen ▸ hSlen, fun c => (htr c).2.2.1, hdisj⟩
  have hsubs_disj : ∀ b₁ b₂ : Fin subs.length, b₁ ≠ b₂ → ∀ v ∈ subs[b₁], v ∉ subs[b₂] := by
    intro b₁ b₂ hne v hv1 hv2
    have hvlt := (hblocks subs[b₁] (List.getElem_mem b₁.2)).2.2.1 v hv1
    obtain ⟨_, _, huniq⟩ := hpart v hvlt
    exact hne ((huniq b₁ hv1).trans (huniq b₂ hv2).symm)
  refine ⟨isFeasibleEncodedPBST_iff.mpr ⟨?_, ?_, ?_, ?_⟩, fun parts hfeas => ?_⟩
  · have : out.length * n = k * n := by rw [hout_mul, hsum, hDlen]
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · intro c; obtain ⟨bi, ci, hEq⟩ := hout_idx c
    obtain ⟨_, _, _, _, _, htr, _, _⟩ := hsub_props subs[bi] (List.getElem_mem bi.2)
    have hEq' : out[c] = (solveB subs[bi])[ci] := hEq
    rw [hEq']; exact (htr ci).2.2.2
  · intro c; obtain ⟨bi, ci, hEq⟩ := hout_idx c
    obtain ⟨_, _, _, _, _, htr, _, _⟩ := hsub_props subs[bi] (List.getElem_mem bi.2)
    have hSb := (hblocks subs[bi] (List.getElem_mem bi.2)).2.2.1
    have hEq' : out[c] = (solveB subs[bi])[ci] := hEq
    rw [hEq']
    obtain ⟨hnd, hlen, hsub, _⟩ := htr ci
    have hcard : (selectedVerts D (solveB subs[bi])[ci].1).card = n := by
      rw [← hlen, ← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => List.mem_toFinset.mpr
        (mem_selectedVerts.mp hx)) (fun _ _ _ _ h => Fin.ext h) (fun v hv => ?_)
      have hv1 := List.mem_toFinset.mp hv
      exact ⟨⟨v, hSb v (hsub v hv1)⟩, mem_selectedVerts.mpr hv1, rfl⟩
    rw [hcard, hDlen, Nat.mul_comm]
  · intro c₁ c₂ hne; exact hout_disj hne hsubs_disj
  · rw [pbstOutputBottleneckNat_le_iff]
    intro c; obtain ⟨bi, ci, hEq⟩ := hout_idx c
    obtain ⟨_, _, _, _, _, _, _, hbot⟩ := hsub_props subs[bi] (List.getElem_mem bi.2)
    have hEq' : out[c] = (solveB subs[bi])[ci] := hEq
    rw [hEq']; exact hbot parts hfeas ci

end Papers.arxiv_2111_05780

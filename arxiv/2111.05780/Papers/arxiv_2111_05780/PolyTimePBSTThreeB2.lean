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
# Polynomial-Time Subcases B2 & B3 for the $k = 3$ Tree Partitioner (Theorem 8)

This module implements and certifies the two main remaining-tree partition subcases of the $k = 3$
balanced tree partitioner (`main.tex:500-528`):

* `pbstThreeCaseB2`: splits `G` and `B` when `|Sv| > n` (`main.tex:526-527`).
* `pbstThreeCaseB3`: climbs `bfsAncList tbl v` to the lowest ancestor `w` with `|sub_rem2(w)| ≥ n`
  and splits `G` and `B` when `|Sv| < n` (`main.tex:515-525`).
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Subcase B2 (`|Sv| > n`) -/

/-- Encoding for `pbstThreeCaseB2` input `(((tbl, V), E), ((v, n), (T''j, sufKids)))`
(`n` unary). -/
abbrev encB2In :
    (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
      ((ℕ × ℕ) × ((List ℕ × List (ℕ × ℕ)) × List ℕ))) ↪ List Bool :=
  encPair
    (encPair (encPair (encList encBfsEntry) (encList encNat)) (encList (encPair encNat encNat)))
    (encPair (encPair encNat encUnary) (encPair encVertsEdges (encList encNat)))

/-- Subcase B2 of `pbstThreeSplit` (`|Sv| > n`, `main.tex:526-527`): produces `(G, B)` both of
size `n` with bottleneck weight at most `2 * W`. -/
@[expose] def pbstThreeCaseB2 (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (E : List (ℕ × ℕ))
    (v n : ℕ) (T''j : List ℕ × List (ℕ × ℕ)) (sufKids : List ℕ) :
    (List ℕ × List (ℕ × ℕ)) × (List ℕ × List (ℕ × ℕ)) :=
  let lIdx := prefixSplitIdx tbl V sufKids (n - T''j.1.length)
  let midKids := sufKids.take lIdx
  let ul := sufKids.getD lIdx 0
  let tailKids := sufKids.drop (lIdx + 1)
  let s2 := T''j.1.length + (midKids.flatMap (bfsSubtree tbl V)).length
  let topV := V.filter fun u => !decide (u ∈ bfsSubtree tbl V v)
  let topVE := (topV, inducedEdges topV E)
  let pv := bfsParent tbl v
  if decide (s2 + (bfsSubtree tbl V ul).length = n) then
    (glueSubtreeList tbl V E v T''j (midKids ++ [ul]),
     glueSubtreeList tbl V E pv topVE tailKids)
  else
    let nG2 := n - s2 + 1
    let sp := pbstThreeSplitChild tbl V E v ul nG2
    let G0 := (T''j.1 ++ sp.1.1.filter fun x => !decide (x = v), T''j.2 ++ sp.1.2)
    let B0 := (topV ++ sp.2.1, (pv, ul) :: (topVE.2 ++ sp.2.2))
    (glueSubtreeList tbl V E v G0 midKids,
     glueSubtreeList tbl V E pv B0 tailKids)

/-- `pbstThreeCaseB2` is computable in polynomial time (with `n` in unary). -/
theorem computableInPolyTime_pbstThreeCaseB2 :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ)) ×
          ((ℕ × ℕ) × ((List ℕ × List (ℕ × ℕ)) × List ℕ))) =>
        pbstThreeCaseB2 p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      encB2In (encPair encVertsEdges encVertsEdges) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encE := encList encEdge
  let encTL := encPair (encList encBfsEntry) encL
  let encTLE := encPair encTL encE
  let encVN := encPair encNat encUnary
  let encTS := encPair encVertsEdges encL
  let encR := encPair encVN encTS
  have hTLE : ComputableInPolyTime (fun p : _ × _ => p.1) encB2In encTLE := fst encTLE encR
  have hTL : ComputableInPolyTime (fun p : _ × _ => p.1.1) encB2In encTL :=
    (fst encTL encE).comp hTLE
  have hT : ComputableInPolyTime (fun p : _ × _ => p.1.1.1) encB2In (encList encBfsEntry) :=
    (fst (encList encBfsEntry) encL).comp hTL
  have hV : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encB2In encL :=
    (snd (encList encBfsEntry) encL).comp hTL
  have hE : ComputableInPolyTime (fun p : _ × _ => p.1.2) encB2In encE :=
    (snd encTL encE).comp hTLE
  have hR : ComputableInPolyTime (fun p : _ × _ => p.2) encB2In encR := snd encTLE encR
  have hv : ComputableInPolyTime (fun p : _ × _ => p.2.1.1) encB2In encNat :=
    (fst encNat encUnary).comp ((fst encVN encTS).comp hR)
  have hn : ComputableInPolyTime (fun p : _ × _ => p.2.1.2) encB2In encUnary :=
    (snd encNat encUnary).comp ((fst encVN encTS).comp hR)
  have hT'' : ComputableInPolyTime (fun p : _ × _ => p.2.2.1) encB2In encVertsEdges :=
    (fst encVertsEdges encL).comp ((snd encVN encTS).comp hR)
  have hT''1 : ComputableInPolyTime (fun p : _ × _ => p.2.2.1.1) encB2In encL :=
    (fst encL encE).comp hT''
  have hT''2 : ComputableInPolyTime (fun p : _ × _ => p.2.2.1.2) encB2In encE :=
    (snd encL encE).comp hT''
  have hsuf : ComputableInPolyTime (fun p : _ × _ => p.2.2.2) encB2In encL :=
    (snd encVertsEdges encL).comp ((snd encVN encTS).comp hR)
  have hSubTarg : ComputableInPolyTime (fun p : _ × _ => p.2.1.2 - p.2.2.1.1.length)
      encB2In encUnary := by
    simpa only [Function.comp_def] using unary_sub.comp (hn.prod ((length encNat).comp hT''1))
  have hlIdx : ComputableInPolyTime
      (fun p : _ × _ => prefixSplitIdx p.1.1.1 p.1.1.2 p.2.2.2 (p.2.1.2 - p.2.2.1.1.length))
      encB2In encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_prefixSplitIdx.comp ((hTL.prod hsuf).prod hSubTarg)
  have hmid := listTakeWithInput hsuf hlIdx
  have hul := listGetDWithInput hsuf hlIdx 0
  have hl1 : ComputableInPolyTime
      (fun p : _ × _ => prefixSplitIdx p.1.1.1 p.1.1.2 p.2.2.2 (p.2.1.2 - p.2.2.1.1.length) + 1)
      encB2In encUnary := by
    simpa only [Function.comp_def] using unary_add.comp (hlIdx.prod (const 1))
  have htail := listDropWithInput hsuf hl1
  have hmidFlat : ComputableInPolyTime
      (fun p : _ × _ => (p.2.2.2.take (prefixSplitIdx p.1.1.1 p.1.1.2 p.2.2.2
        (p.2.1.2 - p.2.2.1.1.length))).flatMap (bfsSubtree p.1.1.1 p.1.1.2)) encB2In encL :=
    flatMapWith computableInPolyTime_bfsSubtree hTL hmid
  have hs2 : ComputableInPolyTime
      (fun p : _ × _ => p.2.2.1.1.length +
        ((p.2.2.2.take (prefixSplitIdx p.1.1.1 p.1.1.2 p.2.2.2
          (p.2.1.2 - p.2.2.1.1.length))).flatMap (bfsSubtree p.1.1.1 p.1.1.2)).length)
      encB2In encUnary := by
    simpa only [Function.comp_def] using
      unary_add.comp (((length encNat).comp hT''1).prod ((length encNat).comp hmidFlat))
  have hsubV : ComputableInPolyTime (fun p : _ × _ => bfsSubtree p.1.1.1 p.1.1.2 p.2.1.1)
      encB2In encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsSubtree.comp (hTL.prod hv)
  have hsubV' : ComputableInPolyTime
      (fun q : _ × ℕ => bfsSubtree q.1.1.1.1 q.1.1.1.2 q.1.2.1.1)
      (encPair encB2In encNat) encL := by
    simpa only [Function.comp_def] using hsubV.comp (fst encB2In encNat)
  have htopV := filterWithInput
    (test := fun p u => !decide (u ∈ bfsSubtree p.1.1.1 p.1.1.2 p.2.1.1))
    hV (bool_not.comp (decide_mem hsubV' (snd encB2In encNat)))
  have htopE : ComputableInPolyTime
      (fun p : _ × _ => inducedEdges
        (p.1.1.2.filter fun u => !decide (u ∈ bfsSubtree p.1.1.1 p.1.1.2 p.2.1.1)) p.1.2)
      encB2In encE := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (htopV.prod hE)
  have htopVE := htopV.prod htopE
  have hpv : ComputableInPolyTime (fun p : _ × _ => bfsParent p.1.1.1 p.2.1.1) encB2In encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsParent.comp (hT.prod hv)
  have hsubUl : ComputableInPolyTime
      (fun p : _ × _ => bfsSubtree p.1.1.1 p.1.1.2
        (p.2.2.2.getD (prefixSplitIdx p.1.1.1 p.1.1.2 p.2.2.2 (p.2.1.2 - p.2.2.1.1.length)) 0))
      encB2In encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsSubtree.comp (hTL.prod hul)
  have hs2ul : ComputableInPolyTime
      (fun p : _ × _ => (p.2.2.1.1.length +
        ((p.2.2.2.take (prefixSplitIdx p.1.1.1 p.1.1.2 p.2.2.2
          (p.2.1.2 - p.2.2.1.1.length))).flatMap (bfsSubtree p.1.1.1 p.1.1.2)).length) +
        (bfsSubtree p.1.1.1 p.1.1.2
          (p.2.2.2.getD (prefixSplitIdx p.1.1.1 p.1.1.2 p.2.2.2
            (p.2.1.2 - p.2.2.1.1.length)) 0)).length)
      encB2In encUnary := by
    simpa only [Function.comp_def] using unary_add.comp (hs2.prod ((length encNat).comp hsubUl))
  have hcond := decide_eq' (unary_to_binary.comp hs2ul) (unary_to_binary.comp hn)
  have hmidUl := (listAppend encNat).comp (hmid.prod (cons' hul (const [])))
  have hG_then := computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((hv.prod hT'').prod hmidUl))
  have hB_then :=
    computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((hpv.prod htopVE).prod htail))
  have hnG2 := unary_add.comp ((unary_sub.comp (hn.prod hs2)).prod (const 1))
  have hsp := computableInPolyTime_pbstThreeSplitChild.comp (hTLE.prod ((hv.prod hul).prod hnG2))
  have hsp1 := (fst encVertsEdges encVertsEdges).comp hsp
  have hsp2 := (snd encVertsEdges encVertsEdges).comp hsp
  have hsp11 := (fst encL encE).comp hsp1
  have hsp12 := (snd encL encE).comp hsp1
  have hsp21 := (fst encL encE).comp hsp2
  have hsp22 := (snd encL encE).comp hsp2
  have hsp11_filt := filterWith
    (bool_not.comp (decide_eq' (snd encB2In encNat) (hv.comp (fst encB2In encNat)))) id' hsp11
  have hG0 := ((listAppend encNat).comp (hT''1.prod hsp11_filt)).prod
    ((listAppend encEdge).comp (hT''2.prod hsp12))
  have hB0 := ((listAppend encNat).comp (htopV.prod hsp21)).prod
    (cons' (hpv.prod hul) ((listAppend encEdge).comp (htopE.prod hsp22)))
  have hG_else := computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((hv.prod hG0).prod hmid))
  have hB_else :=
    computableInPolyTime_glueSubtreeList.comp (hTLE.prod ((hpv.prod hB0).prod htail))
  simpa only [pbstThreeCaseB2, Function.comp_def, id_eq] using
    ite' hcond (hG_then.prod hB_then) (hG_else.prod hB_else)

/-- Specification of `pbstThreeCaseB2`: produces `(G, B)` partitioning `V \ R` into two
vertex-disjoint spanning trees of size `n` with bottleneck weight at most `2 * W`. -/
theorem pbstThreeCaseB2_spec {D : List (List ℕ)} {S : List ℕ} {E : List (ℕ × ℕ)}
    {r v n W : ℕ} {R T''j : List ℕ × List (ℕ × ℕ)} {sufKids : List ℕ}
    (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ x ∈ S, x < D.length)
    (hT : (edgeListGraph D S E).IsTree) (hrS : r ∈ S)
    (hW : ∀ e ∈ E, matGet D e.1 e.2 ≤ W)
    (hSlen : S.length = 3 * n)
    (hvV : v ∈ bfsVerts (bfsTable S E r)) (hvr : v ≠ r)
    (hT''_nd : T''j.1.Nodup) (hT''_v : v ∈ T''j.1)
    (hT''_sub : ∀ x ∈ T''j.1, x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) v)
    (hT''_lt : T''j.1.length < n)
    (hT''_tree : (edgeListGraph D T''j.1 T''j.2).IsTree)
    (hT''_E : ∀ e ∈ T''j.2, e.1 ∈ T''j.1 ∧ e.2 ∈ T''j.1 ∧ matGet D e.1 e.2 ≤ 2 * W)
    (hsuf_nd : sufKids.Nodup)
    (hsuf_ch : ∀ c ∈ sufKids, c ∈ bfsChildren (bfsTable S E r) (bfsVerts (bfsTable S E r)) r v)
    (hT''_disj_suf : ∀ c ∈ sufKids, ∀ x ∈ T''j.1,
      x ∉ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) c)
    (hR_len : R.1.length = n) (hR_nd : R.1.Nodup)
    (hR_sub_v : ∀ x ∈ R.1, x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) v)
    (hR_disj_T'' : ∀ x ∈ R.1, x ∉ T''j.1)
    (hR_disj_suf : ∀ c ∈ sufKids, ∀ x ∈ R.1,
      x ∉ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) c)
    (hV_cov : ∀ x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) v,
      x ∈ R.1 ∨ x ∈ T''j.1 ∨
        ∃ c ∈ sufKids, x ∈ bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)) c)
    (hSv_gt : n < T''j.1.length +
      (sufKids.flatMap (bfsSubtree (bfsTable S E r) (bfsVerts (bfsTable S E r)))).length) :
    let tbl := bfsTable S E r
    let V := bfsVerts tbl
    let res := pbstThreeCaseB2 tbl V E v n T''j sufKids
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
  obtain ⟨_, hch_ok, hmem_v, hdisj_v, hv_not, _⟩ := bfsSubtree_children_decomp htbl hvV
  have hT''_b : ∀ x ∈ T''j.1, x < D.length := fun x hx =>
    hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT''_sub x hx)).1
  change n < T''j.1.length + (sufKids.flatMap (bfsSubtree tbl V)).length at hSv_gt
  -- Prefix split of `sufKids` at `target = n - T''j.1.length`:
  let lIdx := prefixSplitIdx tbl V sufKids (n - T''j.1.length)
  obtain ⟨hl_lt, hsuf_split, hmid_lt, hmid_ge⟩ :=
    prefixSplitIdx_spec tbl V sufKids (target := n - T''j.1.length) (by omega) (by omega)
  let midKids := sufKids.take lIdx
  let ul := sufKids.getD lIdx 0
  let tailKids := sufKids.drop (lIdx + 1)
  change (midKids.flatMap (bfsSubtree tbl V)).length < n - T''j.1.length at hmid_lt
  change n - T''j.1.length ≤ (midKids.flatMap (bfsSubtree tbl V)).length +
    (bfsSubtree tbl V ul).length at hmid_ge
  have hmid_nd : midKids.Nodup := by rw [hsuf_split, List.nodup_append] at hsuf_nd; exact hsuf_nd.1
  have htail_nd : tailKids.Nodup := by
    rw [hsuf_split, List.nodup_append] at hsuf_nd; exact (List.nodup_cons.mp hsuf_nd.2.1).2
  have hul_suf : ul ∈ sufKids := by
    rw [hsuf_split]; exact List.mem_append_right _ List.mem_cons_self
  have hmid_suf : ∀ c ∈ midKids, c ∈ sufKids := fun c hc => by
    rw [hsuf_split]; exact List.mem_append_left _ hc
  have htail_suf : ∀ c ∈ tailKids, c ∈ sufKids := fun c hc => by
    rw [hsuf_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
  have hul_nmid : ul ∉ midKids := by
    rw [hsuf_split, List.nodup_append] at hsuf_nd
    exact fun h => hsuf_nd.2.2 ul h ul List.mem_cons_self rfl
  have hul_ntail : ul ∉ tailKids := by
    rw [hsuf_split, List.nodup_append] at hsuf_nd; exact (List.nodup_cons.mp hsuf_nd.2.1).1
  have hmid_tail : ∀ c ∈ midKids, c ∉ tailKids := by
    rw [hsuf_split, List.nodup_append] at hsuf_nd
    exact fun c hc hct => hsuf_nd.2.2 c hc c (List.mem_cons_of_mem _ hct) rfl
  -- `topV = V \ bfsSubtree tbl V v` is a tree containing `pv = bfsParent tbl v`:
  let topV := V.filter fun u => !decide (u ∈ bfsSubtree tbl V v)
  let topVE := (topV, inducedEdges topV E)
  let pv := bfsParent tbl v
  have htop_nd : topV.Nodup := htbl.nodup.filter _
  have htop_b : ∀ x ∈ topV, x < D.length := fun x hx => hVb x (List.mem_filter.mp hx).1
  have hr_top : r ∈ topV := List.mem_filter.mpr ⟨htbl.root_mem, by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hrv; have h1 := bfsSubtree_depth_le htbl (fun _ h => h) hrv
    rw [htbl.depth_root] at h1
    have h2 := (bfsDepth_eq_zero_iff htbl hvV).not.mpr hvr; omega⟩
  have hpv_V : pv ∈ V := (htbl.step v hvV hvr).1
  have hpv_top : pv ∈ topV := List.mem_filter.mpr ⟨hpv_V, by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hpv_sub
    have hle := bfsSubtree_depth_le htbl (fun _ h => h) hpv_sub
    have hst := (htbl.step v hvV hvr).2
    change bfsDepth tbl pv + 1 = bfsDepth tbl v at hst; omega⟩
  have htop_cl : ∀ u ∈ topV, u ≠ r → bfsParent tbl u ∈ topV := by
    intro u hu hur
    have huV := (List.mem_filter.mp hu).1
    have hu_not : u ∉ bfsSubtree tbl V v := by
      have := (List.mem_filter.mp hu).2; simpa using this
    refine List.mem_filter.mpr ⟨(htbl.step u huV hur).1, ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hp_sub
    obtain ⟨_, m, hm⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hp_sub
    exact hu_not ((mem_bfsSubtree_iff htbl (fun _ h => h)).mpr
      ⟨huV, m + 1, by rw [Function.iterate_succ_apply, hm]⟩)
  obtain ⟨htop_tree, htop_E⟩ := isTree_induced_of_subtree_parent_closed hSnd hSb hT hrS
    (fun u hu => by rw [bfsSubtree_root_eq htbl (fun _ h => h)]; exact (List.mem_filter.mp hu).1)
    hr_top htop_cl
  have htop_E2 : ∀ e ∈ topVE.2, e.1 ∈ topVE.1 ∧ e.2 ∈ topVE.1 ∧ matGet D e.1 e.2 ≤ 2 * W :=
    fun e he => ⟨(htop_E e he).1, (htop_E e he).2.1, by have := hW e (htop_E e he).2.2; omega⟩
  have hdist_vc : ∀ c ∈ sufKids, matGet D v c ≤ 2 * W := fun c hc => by
    obtain ⟨hcV, hcr, hcp, _⟩ := hch_ok c (hsuf_ch c hc)
    rw [matGet_symm hK (hVb v hvV) (hVb c hcV)]
    have h1 : matGet D c v ≤ W := hcp ▸ hVW c hcV hcr; omega
  have hdist_pvc : ∀ c ∈ sufKids, matGet D pv c ≤ 2 * W := fun c hc => by
    obtain ⟨hcV, hcr, hcp, _⟩ := hch_ok c (hsuf_ch c hc)
    have h1 : matGet D pv v ≤ W := by
      rw [matGet_symm hK (hVb pv hpv_V) (hVb v hvV)]; exact hVW v hvV hvr
    have h2 : matGet D v c ≤ W := by
      rw [matGet_symm hK (hVb v hvV) (hVb c hcV)]; exact hcp ▸ hVW c hcV hcr
    have htri := matGet_tri hK (hVb pv hpv_V) (hVb v hvV) (hVb c hcV)
    omega
  have htop_disj_suf : ∀ c ∈ sufKids, ∀ x ∈ topV, x ∉ bfsSubtree tbl V c := fun c hc x hx hxc => by
    have hxnot : x ∉ bfsSubtree tbl V v := by have := (List.mem_filter.mp hx).2; simpa using this
    exact hxnot ((hmem_v x).mpr (Or.inr ⟨c, hsuf_ch c hc, hxc⟩))
  -- Common length helper: `|B| = n` once `R`, `G`, `B` are pairwise disjoint and cover `V`.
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
  let s2 := T''j.1.length + (midKids.flatMap (bfsSubtree tbl V)).length
  by_cases hbound : s2 + (bfsSubtree tbl V ul).length = n
  · have hres_eq : pbstThreeCaseB2 tbl V E v n T''j sufKids =
        (glueSubtreeList tbl V E v T''j (midKids ++ [ul]),
         glueSubtreeList tbl V E pv topVE tailKids) := by
      simp only [pbstThreeCaseB2, lIdx, midKids, ul, tailKids, s2, topV, topVE, pv,
        decide_eq_true hbound, ↓reduceIte]
    dsimp only
    rw [hres_eq]
    have hGl_nd : (midKids ++ [ul]).Nodup := List.nodup_append.mpr
      ⟨hmid_nd, List.nodup_singleton ul, fun a ha b hb hEq =>
        hul_nmid ((List.mem_singleton.mp hb ▸ hEq) ▸ ha)⟩
    have hGl_suf : ∀ c ∈ midKids ++ [ul], c ∈ sufKids := fun c hc => by
      rcases List.mem_append.mp hc with h | h
      · exact hmid_suf c h
      · exact (List.mem_singleton.mp h) ▸ hul_suf
    obtain ⟨hGnd, hGiff, hGlen, hGtree, hGE⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      hT''_nd hT''_b hT''_E hT''_tree hT''_v hGl_nd
      (fun c hc => (hch_ok c (hsuf_ch c (hGl_suf c hc))).1)
      (fun c hc => hT''_disj_suf c (hGl_suf c hc))
      (fun c₁ h₁ c₂ h₂ hne => hdisj_v c₁ (hsuf_ch c₁ (hGl_suf c₁ h₁)) c₂
        (hsuf_ch c₂ (hGl_suf c₂ h₂)) hne)
      (fun c hc => hdist_vc c (hGl_suf c hc))
    obtain ⟨hBnd, hBiff, _, hBtree, hBE⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      htop_nd htop_b htop_E2 htop_tree hpv_top htail_nd
      (fun c hc => (hch_ok c (hsuf_ch c (htail_suf c hc))).1)
      (fun c hc => htop_disj_suf c (htail_suf c hc))
      (fun c₁ h₁ c₂ h₂ hne => hdisj_v c₁ (hsuf_ch c₁ (htail_suf c₁ h₁)) c₂
        (hsuf_ch c₂ (htail_suf c₂ h₂)) hne)
      (fun c hc => hdist_pvc c (htail_suf c hc))
    have hGlen_eq : (glueSubtreeList tbl V E v T''j (midKids ++ [ul])).1.length = n := by
      change (glueSubtreeList tbl V E v T''j (midKids ++ [ul])).1.length =
        T''j.1.length + ((midKids ++ [ul]).map fun c => (bfsSubtree tbl V c).length).sum at hGlen
      rw [hGlen, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ← List.length_flatMap]; omega
    have hGV : ∀ x ∈ (glueSubtreeList tbl V E v T''j (midKids ++ [ul])).1, x ∈ V := fun x hx => by
      rcases (hGiff x).mp hx with h | ⟨c, _, hxc⟩
      · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT''_sub x h)).1
      · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxc).1
    have hBV : ∀ x ∈ (glueSubtreeList tbl V E pv topVE tailKids).1, x ∈ V := fun x hx => by
      rcases (hBiff x).mp hx with h | ⟨c, _, hxc⟩
      · exact (List.mem_filter.mp h).1
      · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxc).1
    have hRG : ∀ x ∈ R.1, x ∉ (glueSubtreeList tbl V E v T''j (midKids ++ [ul])).1 :=
      fun x hxR hxG => by
        rcases (hGiff x).mp hxG with h | ⟨c, hc, hxc⟩
        · exact hR_disj_T'' x hxR h
        · exact hR_disj_suf c (hGl_suf c hc) x hxR hxc
    have hRB : ∀ x ∈ R.1, x ∉ (glueSubtreeList tbl V E pv topVE tailKids).1 :=
      fun x hxR hxB => by
        rcases (hBiff x).mp hxB with h | ⟨c, hc, hxc⟩
        · have hnot : x ∉ bfsSubtree tbl V v := by
            have := (List.mem_filter.mp h).2; simpa using this
          exact hnot (hR_sub_v x hxR)
        · exact hR_disj_suf c (htail_suf c hc) x hxR hxc
    have hGB : ∀ x ∈ (glueSubtreeList tbl V E v T''j (midKids ++ [ul])).1,
        x ∉ (glueSubtreeList tbl V E pv topVE tailKids).1 := fun x hxG hxB => by
      rcases (hBiff x).mp hxB with htop | ⟨c, hc, hxc⟩
      · have hnot : x ∉ bfsSubtree tbl V v := by
          have := (List.mem_filter.mp htop).2; simpa using this
        rcases (hGiff x).mp hxG with h1 | ⟨c', hc', hxc'⟩
        · exact hnot (hT''_sub x h1)
        · exact hnot ((hmem_v x).mpr (Or.inr ⟨c', hsuf_ch c' (hGl_suf c' hc'), hxc'⟩))
      · rcases (hGiff x).mp hxG with h1 | ⟨c', hc', hxc'⟩
        · exact hT''_disj_suf c (htail_suf c hc) x h1 hxc
        · have hne : c' ≠ c := by
            rcases List.mem_append.mp hc' with h1 | h2
            · exact fun h => hmid_tail c' h1 (h ▸ hc)
            · exact fun h => hul_ntail ((List.mem_singleton.mp h2 ▸ h) ▸ hc)
          exact hdisj_v c' (hsuf_ch c' (hGl_suf c' hc'))
            c (hsuf_ch c (htail_suf c hc)) hne x hxc' hxc
    have hcov : ∀ x ∈ V, x ∈ R.1 ∨ x ∈ (glueSubtreeList tbl V E v T''j (midKids ++ [ul])).1 ∨
        x ∈ (glueSubtreeList tbl V E pv topVE tailKids).1 := fun x hxV => by
      by_cases hxv : x ∈ bfsSubtree tbl V v
      · rcases hV_cov x hxv with hR | hT'' | ⟨c, hc, hxc⟩
        · exact Or.inl hR
        · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inl hT'')))
        · rw [hsuf_split, List.mem_append, List.mem_cons] at hc
          rcases hc with h1 | rfl | h2
          · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inr ⟨c, List.mem_append_left _ h1, hxc⟩)))
          · exact Or.inr (Or.inl ((hGiff x).mpr
              (Or.inr ⟨ul, List.mem_append_right _ List.mem_cons_self, hxc⟩)))
          · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inr ⟨c, h2, hxc⟩)))
      · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inl (List.mem_filter.mpr ⟨hxV, by simp [hxv]⟩))))
    exact ⟨hGnd, hBnd, hGlen_eq, hB_len_of_cover _ _ hGnd hBnd hGlen_eq hGV hBV hRG hRB hGB hcov,
      fun x hx => (hViff x).mp (hGV x hx), fun x hx => (hViff x).mp (hBV x hx),
      hRG, hRB, hGB, hGtree, hBtree, hGE, hBE⟩
  · -- Strict case `s2 + |sub(ul)| > n`:
    have hs2_lt_n : s2 < n := by omega
    have hs2_gt : n < s2 + (bfsSubtree tbl V ul).length := by omega
    let nG2 := n - s2 + 1
    let sp := pbstThreeSplitChild tbl V E v ul nG2
    let G0 := (T''j.1 ++ sp.1.1.filter fun x => !decide (x = v), T''j.2 ++ sp.1.2)
    let B0 := (topV ++ sp.2.1, (pv, ul) :: (topVE.2 ++ sp.2.2))
    have hres_eq : pbstThreeCaseB2 tbl V E v n T''j sufKids =
        (glueSubtreeList tbl V E v G0 midKids, glueSubtreeList tbl V E pv B0 tailKids) := by
      simp only [pbstThreeCaseB2, lIdx, midKids, ul, tailKids, s2, topV, topVE, pv,
        decide_eq_false hbound, Bool.false_eq_true, ↓reduceIte, nG2, sp, G0, B0]
    dsimp only
    rw [hres_eq]
    obtain ⟨hT'l_nd, hT''l_nd, hT'l_len, hT''l_len, hT'l_sub, hT''l_sub, hTl_cov, hTl_disj,
      hv_T'l, hul_T''l, hT'l_tree, hT''l_tree, hT'l_E, hT''l_E⟩ :=
      pbstThreeSplitChild_spec hK hSnd hSb hT hrS hW hvV (hsuf_ch ul hul_suf)
        (by omega : 1 ≤ nG2) (by change nG2 < (bfsSubtree tbl V ul).length + 1; omega)
    have hT'l_b : ∀ x ∈ sp.1.1, x < D.length := fun x hx => by
      rcases List.mem_cons.mp (hT'l_sub x hx) with hEq | hxu
      · rw [hEq]; exact hVb v hvV
      · exact hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxu).1
    have hT''l_b : ∀ x ∈ sp.2.1, x < D.length := fun x hx =>
      hVb x ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT''l_sub x hx)).1
    have hinter_jl : ∀ x, x ∈ T''j.1 → x ∈ sp.1.1 → x = v := by
      intro x hxj hxl
      rcases List.mem_cons.mp (hT'l_sub x hxl) with rfl | hxu
      · rfl
      · exact absurd hxu (hT''_disj_suf ul hul_suf x hxj)
    obtain ⟨hG0_nd, hG0_iff, hG0_len, hG0_tree, _⟩ := isTree_glue_shared_root hK hT''_nd hT'l_nd
      hT''_b hT'l_b hinter_jl (fun e he => ⟨(hT''_E e he).1, (hT''_E e he).2.1⟩)
      (fun e he => ⟨(hT'l_E e he).1, (hT'l_E e he).2.1⟩) hT''_tree hT'l_tree hT''_v hv_T'l
    have hG0_b : ∀ x ∈ G0.1, x < D.length := fun x hx =>
      ((hG0_iff x).mp hx).elim (hT''_b x) (hT'l_b x)
    have hG0_E : ∀ e ∈ G0.2, e.1 ∈ G0.1 ∧ e.2 ∈ G0.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact ⟨(hG0_iff _).mpr (Or.inl (hT''_E e h1).1), (hG0_iff _).mpr (Or.inl (hT''_E e h1).2.1),
          (hT''_E e h1).2.2⟩
      · exact ⟨(hG0_iff _).mpr (Or.inr (hT'l_E e h2).1), (hG0_iff _).mpr (Or.inr (hT'l_E e h2).2.1),
          (hT'l_E e h2).2.2⟩
    have hG0_disj_mid : ∀ c ∈ midKids, ∀ x ∈ G0.1, x ∉ bfsSubtree tbl V c := fun c hc x hx hxc => by
      rcases (hG0_iff x).mp hx with h1 | h2
      · exact hT''_disj_suf c (hmid_suf c hc) x h1 hxc
      · rcases List.mem_cons.mp (hT'l_sub x h2) with rfl | hxu
        · exact hv_not c (hsuf_ch c (hmid_suf c hc)) hxc
        · exact hdisj_v ul (hsuf_ch ul hul_suf) c (hsuf_ch c (hmid_suf c hc))
            (fun h => hul_nmid (h ▸ hc)) x hxu hxc
    obtain ⟨hGnd, hGiff, hGlen, hGtree, hGE⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      hG0_nd hG0_b hG0_E hG0_tree ((hG0_iff v).mpr (Or.inl hT''_v)) hmid_nd
      (fun c hc => (hch_ok c (hsuf_ch c (hmid_suf c hc))).1) hG0_disj_mid
      (fun c₁ h₁ c₂ h₂ hne => hdisj_v c₁ (hsuf_ch c₁ (hmid_suf c₁ h₁)) c₂
        (hsuf_ch c₂ (hmid_suf c₂ h₂)) hne)
      (fun c hc => hdist_vc c (hmid_suf c hc))
    have htop_disj_T''l : ∀ x ∈ topV, x ∉ sp.2.1 := fun x hx1 hx2 =>
      htop_disj_suf ul hul_suf x hx1 (hT''l_sub x hx2)
    have hB0_nd : B0.1.Nodup := List.nodup_append.mpr
      ⟨htop_nd, hT''l_nd, fun x hx y hy hxy => htop_disj_T''l x hx (hxy ▸ hy)⟩
    have hB0_b : ∀ x ∈ B0.1, x < D.length := fun x hx =>
      (List.mem_append.mp hx).elim (htop_b x) (hT''l_b x)
    have hB0_E : ∀ e ∈ B0.2, e.1 ∈ B0.1 ∧ e.2 ∈ B0.1 ∧ matGet D e.1 e.2 ≤ 2 * W := by
      intro e he
      simp only [B0, List.mem_cons, List.mem_append] at he
      rcases he with rfl | h1 | h2
      · exact ⟨List.mem_append_left _ hpv_top, List.mem_append_right _ hul_T''l,
          hdist_pvc ul hul_suf⟩
      · exact ⟨List.mem_append_left _ (htop_E2 e h1).1, List.mem_append_left _ (htop_E2 e h1).2.1,
          (htop_E2 e h1).2.2⟩
      · exact ⟨List.mem_append_right _ (hT''l_E e h2).1, List.mem_append_right _ (hT''l_E e h2).2.1,
          (hT''l_E e h2).2.2⟩
    have hB0_tree : (edgeListGraph D B0.1 B0.2).IsTree :=
      (isTree_glue_two hK htop_nd hT''l_nd htop_b hT''l_b htop_disj_T''l
        (fun e he => ⟨(htop_E2 e he).1, (htop_E2 e he).2.1⟩)
        (fun e he => ⟨(hT''l_E e he).1, (hT''l_E e he).2.1⟩)
        htop_tree hT''l_tree hpv_top hul_T''l).1
    have hB0_disj_tail : ∀ c ∈ tailKids, ∀ x ∈ B0.1, x ∉ bfsSubtree tbl V c :=
      fun c hc x hx hxc => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact htop_disj_suf c (htail_suf c hc) x h1 hxc
        · exact hdisj_v ul (hsuf_ch ul hul_suf) c (hsuf_ch c (htail_suf c hc))
            (fun h => hul_ntail (h ▸ hc)) x (hT''l_sub x h2) hxc
    obtain ⟨hBnd, hBiff, _, hBtree, hBE⟩ := glueSubtreeList_spec hK hSnd hSb hT hrS hW
      hB0_nd hB0_b hB0_E hB0_tree (List.mem_append_left _ hpv_top) htail_nd
      (fun c hc => (hch_ok c (hsuf_ch c (htail_suf c hc))).1) hB0_disj_tail
      (fun c₁ h₁ c₂ h₂ hne => hdisj_v c₁ (hsuf_ch c₁ (htail_suf c₁ h₁)) c₂
        (hsuf_ch c₂ (htail_suf c₂ h₂)) hne)
      (fun c hc => hdist_pvc c (htail_suf c hc))
    have hGlen_eq : (glueSubtreeList tbl V E v G0 midKids).1.length = n := by
      change (glueSubtreeList tbl V E v G0 midKids).1.length =
        G0.1.length + (midKids.map fun c => (bfsSubtree tbl V c).length).sum at hGlen
      change sp.1.1.length = nG2 at hT'l_len
      change G0.1.length = T''j.1.length + sp.1.1.length - 1 at hG0_len
      rw [hGlen, ← List.length_flatMap]; omega
    have hGV : ∀ x ∈ (glueSubtreeList tbl V E v G0 midKids).1, x ∈ V := fun x hx => by
      rcases (hGiff x).mp hx with h | ⟨c, _, hxc⟩
      · rcases (hG0_iff x).mp h with h1 | h2
        · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT''_sub x h1)).1
        · rcases List.mem_cons.mp (hT'l_sub x h2) with rfl | hxu
          · exact hvV
          · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxu).1
      · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxc).1
    have hBV : ∀ x ∈ (glueSubtreeList tbl V E pv B0 tailKids).1, x ∈ V := fun x hx => by
      rcases (hBiff x).mp hx with h | ⟨c, _, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · exact (List.mem_filter.mp h1).1
        · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp (hT''l_sub x h2)).1
      · exact ((mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxc).1
    have hRG : ∀ x ∈ R.1, x ∉ (glueSubtreeList tbl V E v G0 midKids).1 := fun x hxR hxG => by
      rcases (hGiff x).mp hxG with h | ⟨c, hc, hxc⟩
      · rcases (hG0_iff x).mp h with h1 | h2
        · exact hR_disj_T'' x hxR h1
        · rcases List.mem_cons.mp (hT'l_sub x h2) with hEq | hxu
          · exact hR_disj_T'' v (hEq ▸ hxR) hT''_v
          · exact hR_disj_suf ul hul_suf x hxR hxu
      · exact hR_disj_suf c (hmid_suf c hc) x hxR hxc
    have hRB : ∀ x ∈ R.1, x ∉ (glueSubtreeList tbl V E pv B0 tailKids).1 := fun x hxR hxB => by
      rcases (hBiff x).mp hxB with h | ⟨c, hc, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · have hnot : x ∉ bfsSubtree tbl V v := by
            have := (List.mem_filter.mp h1).2; simpa using this
          exact hnot (hR_sub_v x hxR)
        · exact hR_disj_suf ul hul_suf x hxR (hT''l_sub x h2)
      · exact hR_disj_suf c (htail_suf c hc) x hxR hxc
    have hGB : ∀ x ∈ (glueSubtreeList tbl V E v G0 midKids).1,
        x ∉ (glueSubtreeList tbl V E pv B0 tailKids).1 := fun x hxG hxB => by
      have hx_in_v : x ∈ bfsSubtree tbl V v := by
        rcases (hGiff x).mp hxG with h | ⟨c, hc, hxc⟩
        · rcases (hG0_iff x).mp h with h1 | h2
          · exact hT''_sub x h1
          · rcases List.mem_cons.mp (hT'l_sub x h2) with hEq | hxu
            · rw [hEq]; exact (hmem_v v).mpr (Or.inl rfl)
            · exact (hmem_v x).mpr (Or.inr ⟨ul, hsuf_ch ul hul_suf, hxu⟩)
        · exact (hmem_v x).mpr (Or.inr ⟨c, hsuf_ch c (hmid_suf c hc), hxc⟩)
      rcases (hBiff x).mp hxB with h | ⟨c, hc, hxc⟩
      · rcases List.mem_append.mp h with h1 | h2
        · have hnot : x ∉ bfsSubtree tbl V v := by
            have := (List.mem_filter.mp h1).2; simpa using this
          exact hnot hx_in_v
        · rcases (hGiff x).mp hxG with hG0' | ⟨c, hc, hxc⟩
          · rcases (hG0_iff x).mp hG0' with h1' | h2'
            · exact hT''_disj_suf ul hul_suf x h1' (hT''l_sub x h2)
            · exact hTl_disj x ⟨h2', h2⟩
          · exact hdisj_v ul (hsuf_ch ul hul_suf) c (hsuf_ch c (hmid_suf c hc))
              (fun h => hul_nmid (h ▸ hc)) x (hT''l_sub x h2) hxc
      · rcases (hGiff x).mp hxG with hG0' | ⟨c', hc', hxc'⟩
        · rcases (hG0_iff x).mp hG0' with h1' | h2'
          · exact hT''_disj_suf c (htail_suf c hc) x h1' hxc
          · rcases List.mem_cons.mp (hT'l_sub x h2') with rfl | hxu
            · exact hv_not c (hsuf_ch c (htail_suf c hc)) hxc
            · exact hdisj_v ul (hsuf_ch ul hul_suf) c (hsuf_ch c (htail_suf c hc))
                (fun h => hul_ntail (h ▸ hc)) x hxu hxc
        · exact hdisj_v c' (hsuf_ch c' (hmid_suf c' hc')) c (hsuf_ch c (htail_suf c hc))
            (fun h => hmid_tail c' hc' (h ▸ hc)) x hxc' hxc
    have hcov : ∀ x ∈ V, x ∈ R.1 ∨ x ∈ (glueSubtreeList tbl V E v G0 midKids).1 ∨
        x ∈ (glueSubtreeList tbl V E pv B0 tailKids).1 := fun x hxV => by
      by_cases hxv : x ∈ bfsSubtree tbl V v
      · rcases hV_cov x hxv with hR | hT'' | ⟨c, hc, hxc⟩
        · exact Or.inl hR
        · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inl ((hG0_iff x).mpr (Or.inl hT'')))))
        · rw [hsuf_split, List.mem_append, List.mem_cons] at hc
          rcases hc with h1 | rfl | h2
          · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inr ⟨c, h1, hxc⟩)))
          · rcases hTl_cov x (List.mem_cons_of_mem _ hxc) with hT'l | hT''l
            · exact Or.inr (Or.inl ((hGiff x).mpr (Or.inl ((hG0_iff x).mpr (Or.inr hT'l)))))
            · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inl (List.mem_append_right _ hT''l))))
          · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inr ⟨c, h2, hxc⟩)))
      · exact Or.inr (Or.inr ((hBiff x).mpr (Or.inl
          (List.mem_append_left _ (List.mem_filter.mpr ⟨hxV, by simp [hxv]⟩)))))
    exact ⟨hGnd, hBnd, hGlen_eq, hB_len_of_cover _ _ hGnd hBnd hGlen_eq hGV hBV hRG hRB hGB hcov,
      fun x hx => (hViff x).mp (hGV x hx), fun x hx => (hViff x).mp (hBV x hx),
      hRG, hRB, hGB, hGtree, hBtree, hGE, hBE⟩

end Papers.arxiv_2111_05780

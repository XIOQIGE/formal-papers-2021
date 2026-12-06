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

public import Papers.arxiv_2111_05780.PolyTimePBSTTwoSplit

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Tree-Cube Hamiltonian Slicing for Metric $k$-PBST (Theorem 8 & Theorem 9)

This module implements the polynomial-time (`ComputableInPolyTime`) Sekanina tree-cube Hamiltonian
slicing engine used for `kS ≥ 4` (and `n = 1`) in the metric $k$-PBST approximation algorithm
(**Theorem 8**, `main.tex:457-466`):

* `sekaninaStep`, `pbstSekaninaSplit`: iterative parity-flipping DFS producing a tree-cube
  Hamiltonian ordering of `S` and slicing it into `kS` vertex-disjoint spanning path trees of size
  `n` with bottleneck weight at most `3 * W`.
* `computableInPolyTime_pbstSekaninaSplit`: machine-checked uniform `ComputableInPolyTime` proof.
* `pbstSekaninaSplit_spec`: certifies disjointness, size `n`, tree property, and `≤ 3 * W` edge
  weight bound for all `kS` slices.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Iterative parity-flipping Sekanina DFS (`sekaninaStep`, `pbstSekaninaSplit`) -/

/-- Encoding for the iterative Sekanina DFS stack state `(stack, acc)`. -/
abbrev encSekState : (List (ℕ × Bool) × List ℕ) ↪ List Bool :=
  encPair (encList (encPair encNat encBool)) (encList encNat)

/-- Encoding for the Sekanina DFS parameters `((tbl, V), r)`. -/
abbrev encSekPar : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair (encList encBfsEntry) (encList encNat)) encNat

/-- One step of the iterative parity-flipping DFS producing a Sekanina tree-cube Hamiltonian
ordering of `V`. Stack entries `(v, false)` expand `v`, while `(v, true)` emit `v`. -/
@[expose] def sekaninaStep (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (r : ℕ)
    (st : List (ℕ × Bool) × List ℕ) : List (ℕ × Bool) × List ℕ :=
  if st.1.isEmpty then st
  else
    let h := st.1.headD (0, false)
    let rest := st.1.tail
    if h.2 then (rest, h.1 :: st.2)
    else
      let kids := (bfsChildren tbl V r h.1).map fun c => (c, false)
      if decide (bfsDepth tbl h.1 % 2 = 0) then
        ((h.1, true) :: (kids ++ rest), st.2)
      else
        (kids ++ ((h.1, true) :: rest), st.2)

/-- Polynomial-time tree-cube Hamiltonian slicing (`main.tex:457-466`): computes the iterative
Sekanina ordering of `(S, E)` and slices it into `kS` vertex-disjoint spanning path trees of size
`n` with every edge of weight at most `3 * W`. -/
@[expose] def pbstSekaninaSplit (S : List ℕ) (E : List (ℕ × ℕ)) (kS n : ℕ) :
    List (List ℕ × List (ℕ × ℕ)) :=
  let r := S.headD 0
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  let ord := ((sekaninaStep tbl V r)^[2 * V.length] ([(r, false)], [])).2
  (List.range kS).map fun i =>
    let blk := (ord.drop (i * n)).take n
    (blk, pathTreeEdges blk)

private theorem computableInPolyTime_sekaninaStep :
    ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × (List (ℕ × Bool) × List ℕ) =>
        sekaninaStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encSekPar encSekState) encSekState := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encNB := encPair encNat encBool
  let encSt1 := encList encNB
  let encQ := encPair encSekPar encSekState
  have hTL : ComputableInPolyTime (fun q : _ × _ => q.1.1) encQ encTL :=
    (fst encTL encNat).comp (fst encSekPar encSekState)
  have hT : ComputableInPolyTime (fun q : _ × _ => q.1.1.1) encQ encT := (fst encT encL).comp hTL
  have hr : ComputableInPolyTime (fun q : _ × _ => q.1.2) encQ encNat :=
    (snd encTL encNat).comp (fst encSekPar encSekState)
  have hst : ComputableInPolyTime (fun q : _ × _ => q.2) encQ encSekState :=
    snd encSekPar encSekState
  have hst1 : ComputableInPolyTime (fun q : _ × _ => q.2.1) encQ encSt1 :=
    (fst encSt1 encL).comp hst
  have hst2 : ComputableInPolyTime (fun q : _ × _ => q.2.2) encQ encL :=
    (snd encSt1 encL).comp hst
  have hemp : ComputableInPolyTime (fun q : _ × _ => q.2.1.isEmpty) encQ encBool := by
    simpa only [Function.comp_def] using (listIsEmpty' encNB).comp hst1
  have hhd : ComputableInPolyTime (fun q : _ × _ => q.2.1.headD (0, false)) encQ encNB :=
    (headD (0, false)).comp hst1
  have hh1 : ComputableInPolyTime (fun q : _ × _ => (q.2.1.headD (0, false)).1) encQ encNat :=
    (fst encNat encBool).comp hhd
  have hh2 : ComputableInPolyTime (fun q : _ × _ => (q.2.1.headD (0, false)).2) encQ encBool :=
    (snd encNat encBool).comp hhd
  have hrest : ComputableInPolyTime (fun q : _ × _ => q.2.1.tail) encQ encSt1 :=
    (listTail encNB).comp hst1
  have hEmit : ComputableInPolyTime
      (fun q : _ × _ => (q.2.1.tail, (q.2.1.headD (0, false)).1 :: q.2.2)) encQ encSekState :=
    hrest.prod (cons' hh1 hst2)
  have hch : ComputableInPolyTime
      (fun q : _ × _ => bfsChildren q.1.1.1 q.1.1.2 q.1.2 (q.2.1.headD (0, false)).1)
      encQ encL := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsChildren.comp (hTL.prod (hr.prod hh1))
  have hkids : ComputableInPolyTime
      (fun q : _ × _ => (bfsChildren q.1.1.1 q.1.1.2 q.1.2 (q.2.1.headD (0, false)).1).map
        fun c => (c, false)) encQ encSt1 :=
    mapWithInput (f := fun _ c => (c, false)) hch ((snd encQ encNat).prod (const false))
  have hdep : ComputableInPolyTime
      (fun q : _ × _ => bfsDepth q.1.1.1 (q.2.1.headD (0, false)).1) encQ encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsDepth.comp (hT.prod hh1)
  have hmod : ComputableInPolyTime
      (fun q : _ × _ => bfsDepth q.1.1.1 (q.2.1.headD (0, false)).1 % 2) encQ encNat := by
    simpa only [Function.comp_def] using binary_mod.comp (hdep.prod (const 2))
  have hpar_ev := decide_eq' hmod (const 0)
  have hhtrue : ComputableInPolyTime (fun q : _ × _ => ((q.2.1.headD (0, false)).1, true))
      encQ encNB := hh1.prod (const true)
  have hEvApp : ComputableInPolyTime
      (fun q : _ × _ => ((bfsChildren q.1.1.1 q.1.1.2 q.1.2 (q.2.1.headD (0, false)).1).map
        fun c => (c, false)) ++ q.2.1.tail) encQ encSt1 := by
    simpa only [Function.comp_def] using (listAppend encNB).comp (hkids.prod hrest)
  have hOdApp : ComputableInPolyTime
      (fun q : _ × _ => ((bfsChildren q.1.1.1 q.1.1.2 q.1.2 (q.2.1.headD (0, false)).1).map
        fun c => (c, false)) ++ (((q.2.1.headD (0, false)).1, true) :: q.2.1.tail))
      encQ encSt1 := by
    simpa only [Function.comp_def] using (listAppend encNB).comp (hkids.prod (cons' hhtrue hrest))
  have hEvBranch := (cons' hhtrue hEvApp).prod hst2
  have hOdBranch := hOdApp.prod hst2
  simpa only [sekaninaStep] using ite' hemp hst (ite' hh2 hEmit (ite' hpar_ev hEvBranch hOdBranch))

private theorem length_encList_map_false (L : List ℕ) :
    (encList (encPair encNat encBool) (L.map fun c => (c, false))).length ≤
      6 * (encList encNat L).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, length_encPair,
      encBool_apply, List.length_singleton]
    omega

private theorem sekaninaStep_enc_growth (p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ))
    (st : List (ℕ × Bool) × List ℕ) :
    let r := p.1.1.headD 0
    let tbl := bfsTable p.1.1 p.1.2 r
    let V := bfsVerts tbl
    (encSekState (sekaninaStep tbl V r st)).length ≤
      (encSekState st).length + 12 * (encList encNat V).length := by
  intro r tbl V
  dsimp only [sekaninaStep]
  cases hs1 : st.1 with
  | nil => simp [hs1]
  | cons h rest =>
    rcases h with ⟨hv, hb⟩
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    have hsub : (bfsChildren tbl V r hv).Sublist V := List.filter_sublist
    have hkids_le : (encList (encPair encNat encBool)
        ((bfsChildren tbl V r hv).map fun c => (c, false))).length ≤
        6 * (encList encNat V).length :=
      (length_encList_map_false _).trans
        (Nat.mul_le_mul_left 6 (length_encList_sublist encNat hsub))
    cases hb with
    | true =>
      simp only [↓reduceIte, encSekState, length_encPair, hs1, encList_cons, List.length_append,
        length_frame, encBool_apply, List.length_singleton]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [encSekState, length_encPair, hs1, encList_cons, encList_append,
          List.length_append, length_frame, encBool_apply, List.length_singleton]
        omega
      · simp only [encSekState, length_encPair, hs1, encList_cons, encList_append,
          List.length_append, length_frame, encBool_apply, List.length_singleton]
        omega

/-- `pbstSekaninaSplit` is computable in polynomial time (with `kS, n` in unary). -/
theorem computableInPolyTime_pbstSekaninaSplit :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => pbstSekaninaSplit p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encVertsEdges (encPair encUnary encUnary))
      (encList (encPair (encList encNat) (encList (encPair encNat encNat)))) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encT := encList encBfsEntry
  let encUU := encPair encUnary encUnary
  let encP := encPair encVertsEdges encUU
  let encQ := encPair encP encUnary
  have hVE : ComputableInPolyTime (fun p : _ × _ => p.1) encP encVertsEdges :=
    fst encVertsEdges encUU
  have hS : ComputableInPolyTime (fun p : _ × _ => p.1.1) encP encL :=
    (fst encL (encList encEdge)).comp hVE
  have hr : ComputableInPolyTime (fun p : _ × _ => p.1.1.headD 0) encP encNat :=
    (headD 0).comp hS
  have hkS : ComputableInPolyTime (fun p : _ × _ => p.2.1) encP encUnary :=
    (fst encUnary encUnary).comp (snd encVertsEdges encUU)
  have htbl : ComputableInPolyTime
      (fun p : _ × _ => bfsTable p.1.1 p.1.2 (p.1.1.headD 0)) encP encT := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsTable.comp (hVE.prod hr)
  have hV : ComputableInPolyTime
      (fun p : _ × _ => bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsVerts.comp htbl
  have hpar : ComputableInPolyTime
      (fun p : _ × _ => ((bfsTable p.1.1 p.1.2 (p.1.1.headD 0),
        bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))), p.1.1.headD 0)) encP encSekPar :=
    (htbl.prod hV).prod hr
  have hcnt : ComputableInPolyTime
      (fun p : _ × _ => 2 * (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))).length)
      encP encUnary := by
    simpa only [Function.comp_def] using unary_mul.comp ((const 2).prod ((length encNat).comp hV))
  have hinit : ComputableInPolyTime
      (fun p : _ × _ => ([(p.1.1.headD 0, false)], ([] : List ℕ))) encP encSekState :=
    (cons' (hr.prod (const false)) (const [])).prod (const [])
  have hpoly : PolyBounded (fun p : _ × _ => (encP p).length)
      (fun p => 12 * (encList encNat (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0)))).length) :=
    (PolyBounded.const 12).mul hV.polyBounded_length
  have hiter : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        (sekaninaStep (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))
          (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))) (p.1.1.headD 0))^[
            2 * (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))).length]
          ([(p.1.1.headD 0, false)], [])) encP encSekState :=
    iterateWith_of_bounded_growth
      (encIn := encP) (encPar := encSekPar) (encState := encSekState)
      (par := fun p => ((bfsTable p.1.1 p.1.2 (p.1.1.headD 0),
        bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))), p.1.1.headD 0))
      (count := fun p => 2 * (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))).length)
      (init := fun p => ([(p.1.1.headD 0, false)], []))
      (step := fun par st => sekaninaStep par.1.1 par.1.2 par.2 st)
      (growth := fun p =>
        12 * (encList encNat (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0)))).length)
      hpar hcnt hinit computableInPolyTime_sekaninaStep hpoly sekaninaStep_enc_growth
  have hord : ComputableInPolyTime
      (fun p : _ × _ => ((sekaninaStep (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))
        (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))) (p.1.1.headD 0))^[
          2 * (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))).length]
        ([(p.1.1.headD 0, false)], [])).2) encP encL :=
    (snd (encList (encPair encNat encBool)) encL).comp hiter
  have hRng : ComputableInPolyTime (fun p : _ × _ => List.range p.2.1) encP (encList encUnary) :=
    range.comp hkS
  have qOrd : ComputableInPolyTime
      (fun q : _ × ℕ => ((sekaninaStep (bfsTable q.1.1.1 q.1.1.2 (q.1.1.1.headD 0))
        (bfsVerts (bfsTable q.1.1.1 q.1.1.2 (q.1.1.1.headD 0))) (q.1.1.1.headD 0))^[
          2 * (bfsVerts (bfsTable q.1.1.1 q.1.1.2 (q.1.1.1.headD 0))).length]
        ([(q.1.1.1.headD 0, false)], [])).2) encQ encL := hord.comp (fst encP encUnary)
  have qn : ComputableInPolyTime (fun q : _ × ℕ => q.1.2.2) encQ encUnary :=
    (snd encUnary encUnary).comp ((snd encVertsEdges encUU).comp (fst encP encUnary))
  have qi : ComputableInPolyTime (fun q : _ × ℕ => q.2) encQ encUnary := snd encP encUnary
  have qmul : ComputableInPolyTime (fun q : _ × ℕ => q.2 * q.1.2.2) encQ encUnary := by
    simpa only [Function.comp_def] using unary_mul.comp (qi.prod qn)
  have qblk := listTakeWithInput (listDropWithInput qOrd qmul) qn
  have qedges : ComputableInPolyTime _ encQ (encList encEdge) :=
    computableInPolyTime_pathTreeEdges.comp qblk
  simpa only [pbstSekaninaSplit] using mapWithInput (encA := encUnary)
    (f := fun p i =>
      let blk := ((((sekaninaStep (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))
        (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))) (p.1.1.headD 0))^[
          2 * (bfsVerts (bfsTable p.1.1 p.1.2 (p.1.1.headD 0))).length]
        ([(p.1.1.headD 0, false)], [])).2).drop (i * p.2.2)).take p.2.2
      (blk, pathTreeEdges blk))
    hRng (qblk.prod qedges)

/-! ### Children decomposition and Sekanina correctness -/

/-- Rooted subtree decomposition of `bfsSubtree tbl V v` into `{v}` and the pairwise-disjoint
subtrees of `bfsChildren tbl V r v`. -/
theorem bfsSubtree_children_decomp {V : List ℕ} {r : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable V r tbl) {v : ℕ} (hv : v ∈ V) :
    let ch := bfsChildren tbl V r v
    ch.Nodup ∧
    (∀ c ∈ ch, c ∈ V ∧ c ≠ r ∧ bfsParent tbl c = v ∧ bfsDepth tbl c = bfsDepth tbl v + 1) ∧
    (∀ x, x ∈ bfsSubtree tbl V v ↔ x = v ∨ ∃ c ∈ ch, x ∈ bfsSubtree tbl V c) ∧
    (∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ → ∀ x, x ∈ bfsSubtree tbl V c₁ → x ∉ bfsSubtree tbl V c₂) ∧
    (∀ c ∈ ch, v ∉ bfsSubtree tbl V c) ∧
    (bfsSubtree tbl V v).length = 1 + (ch.map fun c => (bfsSubtree tbl V c).length).sum := by
  intro ch
  have hch_nd : ch.Nodup := htbl.nodup.filter _
  have hch_ok : ∀ c ∈ ch, c ∈ V ∧ c ≠ r ∧ bfsParent tbl c = v ∧
      bfsDepth tbl c = bfsDepth tbl v + 1 := by
    intro c hc
    obtain ⟨hcV, hcr, hcp⟩ := mem_bfsChildren.mp hc
    have hst := htbl.step c hcV hcr
    rw [hcp] at hst
    exact ⟨hcV, hcr, hcp, by omega⟩
  have hmem : ∀ x, x ∈ bfsSubtree tbl V v ↔ x = v ∨ ∃ c ∈ ch, x ∈ bfsSubtree tbl V c := by
    intro x
    rw [mem_bfsSubtree_iff htbl (fun _ h => h)]
    constructor
    · rintro ⟨hxV, m, hm⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        have hdv_lt : bfsDepth tbl v < bfsDepth tbl x := by
          have hdm := iter_bfsParent_depth htbl hxV m; rw [hm] at hdm
          by_contra hge
          have hm0 : m = 0 := by
            by_cases hvr : v = r
            · subst hvr
              have hdx0 : bfsDepth tbl x = 0 := by rw [htbl.depth_root] at hge; omega
              exact absurd ((bfsDepth_eq_zero_iff htbl hxV).mp hdx0) hxv
            · have hvpos : 0 < bfsDepth tbl v := by
                have := (bfsDepth_eq_zero_iff htbl hv).not.mpr hvr; omega
              omega
          subst hm0; exact hxv hm
        set step := bfsDepth tbl x - bfsDepth tbl v - 1
        set c := (bfsParent tbl)^[step] x
        have hcV : c ∈ V := iter_bfsParent_mem htbl hxV step
        have hcd : bfsDepth tbl c = bfsDepth tbl v + 1 := by
          have := iter_bfsParent_depth htbl hxV step
          dsimp only [c, step] at this ⊢; omega
        have hcr : c ≠ r := fun h => by rw [h, htbl.depth_root] at hcd; omega
        have hcp : bfsParent tbl c = v := by
          have hstep1 : step + 1 = bfsDepth tbl x - bfsDepth tbl v := by omega
          have h1 : bfsParent tbl c = (bfsParent tbl)^[bfsDepth tbl x - bfsDepth tbl v] x := by
            dsimp only [c]
            rw [← Function.iterate_succ_apply' (bfsParent tbl) step x, Nat.succ_eq_add_one, hstep1]
          rw [h1]
          have hdm := iter_bfsParent_depth htbl hxV m; rw [hm] at hdm
          by_cases hvr : v = r
          · subst hvr; rw [htbl.depth_root, Nat.sub_zero]
            exact iter_bfsParent_depth_eq_root htbl hxV
          · have hvpos : 0 < bfsDepth tbl v := by
              have := (bfsDepth_eq_zero_iff htbl hv).not.mpr hvr; omega
            have : bfsDepth tbl x - bfsDepth tbl v = m := by omega
            rw [this]; exact hm
        refine ⟨c, List.mem_filter.mpr ⟨hcV, by simp [hcr, hcp]⟩,
          (mem_bfsSubtree_iff htbl (fun _ h => h)).mpr ⟨hxV, step, rfl⟩⟩
    · rintro (rfl | ⟨c, hc, hxc⟩)
      · exact ⟨hv, 0, rfl⟩
      · obtain ⟨hxV, j, hj⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hxc
        refine ⟨hxV, j + 1, ?_⟩
        rw [Function.iterate_succ_apply', hj, (hch_ok c hc).2.2.1]
  have hdisj : ∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ →
      ∀ x, x ∈ bfsSubtree tbl V c₁ → x ∉ bfsSubtree tbl V c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne x hx1 hx2
    obtain ⟨hxV, m₁, hm₁⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hx1
    obtain ⟨_, m₂, hm₂⟩ := (mem_bfsSubtree_iff htbl (fun _ h => h)).mp hx2
    have hd1 := iter_bfsParent_depth htbl hxV m₁; rw [hm₁, (hch_ok c₁ hc₁).2.2.2] at hd1
    have hd2 := iter_bfsParent_depth htbl hxV m₂; rw [hm₂, (hch_ok c₂ hc₂).2.2.2] at hd2
    have hm_eq : m₁ = m₂ := by omega
    subst hm_eq
    exact hne (hm₁.symm.trans hm₂)
  have hv_not : ∀ c ∈ ch, v ∉ bfsSubtree tbl V c := fun c hc hvc => by
    have := bfsSubtree_depth_le htbl (fun _ h => h) hvc
    have := (hch_ok c hc).2.2.2; omega
  have hlen : (bfsSubtree tbl V v).length =
      1 + (ch.map fun c => (bfsSubtree tbl V c).length).sum := by
    have hflat_nd : (ch.flatMap fun c => bfsSubtree tbl V c).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c _ => htbl.nodup.filter _, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hxi hxj
      have hne : ch[i] ≠ ch[j] := fun h => by
        have := (List.nodup_iff_injective_getElem.mp hch_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
        have := congrArg Fin.val this; dsimp at this; omega
      exact hdisj ch[i] (List.getElem_mem hi) ch[j] (List.getElem_mem hj) hne x hxi hxj
    have hcons_nd : (v :: ch.flatMap fun c => bfsSubtree tbl V c).Nodup :=
      List.nodup_cons.mpr ⟨fun hv_f => by
        obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv_f; exact hv_not c hc hvc, hflat_nd⟩
    have hsub_nd : (bfsSubtree tbl V v).Nodup := htbl.nodup.filter _
    have hcard : (bfsSubtree tbl V v).length =
        (v :: ch.flatMap fun c => bfsSubtree tbl V c).length := by
      rw [← List.toFinset_card_of_nodup hsub_nd, ← List.toFinset_card_of_nodup hcons_nd]
      congr 1; ext x
      simp only [List.mem_toFinset, List.mem_cons, List.mem_flatMap, hmem]
    rw [hcard, List.length_cons, List.length_flatMap]; omega
  exact ⟨hch_nd, hch_ok, hmem, hdisj, hv_not, hlen⟩

private theorem sekaninaOrder_subtree {D : List (List ℕ)} {V : List ℕ} {r W : ℕ}
    {tbl : List ((ℕ × ℕ) × ℕ)} (hK : KCenter.IsInstance D) (htbl : IsValidBfsTable V r tbl)
    (hVb : ∀ x ∈ V, x < D.length) (hW : ∀ x ∈ V, x ≠ r → matGet D x (bfsParent tbl x) ≤ W) :
    ∀ n : ℕ, ∀ v ∈ V, (bfsSubtree tbl V v).length = n →
      ∃ L : List ℕ,
        L.Nodup ∧
        (∀ x, x ∈ L ↔ x ∈ bfsSubtree tbl V v) ∧
        L.length = (bfsSubtree tbl V v).length ∧
        L ≠ [] ∧
        (bfsDepth tbl v % 2 = 0 →
          L.headD v = v ∧
          (L.getLastD v = v ∨
            (L.getLastD v ∈ V ∧ L.getLastD v ≠ r ∧ bfsParent tbl (L.getLastD v) = v))) ∧
        (bfsDepth tbl v % 2 = 1 →
          L.getLastD v = v ∧
          (L.headD v = v ∨
            (L.headD v ∈ V ∧ L.headD v ≠ r ∧ bfsParent tbl (L.headD v) = v))) ∧
        (∀ i (hi : i + 1 < L.length), matGet D (L[i]'(by omega)) (L[i + 1]'hi) ≤ 3 * W) ∧
        (∀ rest acc,
          (sekaninaStep tbl V r)^[2 * (bfsSubtree tbl V v).length] ((v, false) :: rest, acc) =
            (rest, L.reverse ++ acc)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hlen_v
    let ch := bfsChildren tbl V r v
    obtain ⟨hch_nd, hch_ok, hmem_v, hdisj_v, hv_not, hsum_v⟩ := bfsSubtree_children_decomp htbl hv
    change ch.Nodup at hch_nd
    change ∀ c ∈ ch, c ∈ V ∧ c ≠ r ∧ bfsParent tbl c = v ∧ bfsDepth tbl c = bfsDepth tbl v + 1
      at hch_ok
    change ∀ x, x ∈ bfsSubtree tbl V v ↔ x = v ∨ ∃ c ∈ ch, x ∈ bfsSubtree tbl V c at hmem_v
    change ∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ →
      ∀ x, x ∈ bfsSubtree tbl V c₁ → x ∉ bfsSubtree tbl V c₂ at hdisj_v
    change ∀ c ∈ ch, v ∉ bfsSubtree tbl V c at hv_not
    change (bfsSubtree tbl V v).length = 1 + (ch.map fun c => (bfsSubtree tbl V c).length).sum
      at hsum_v
    have hch_ih : ∀ c ∈ ch,
        ∃ L : List ℕ,
          L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ bfsSubtree tbl V c) ∧
          L.length = (bfsSubtree tbl V c).length ∧ L ≠ [] ∧
          (bfsDepth tbl c % 2 = 0 → L.headD c = c ∧
            (L.getLastD c = c ∨
              (L.getLastD c ∈ V ∧ L.getLastD c ≠ r ∧ bfsParent tbl (L.getLastD c) = c))) ∧
          (bfsDepth tbl c % 2 = 1 → L.getLastD c = c ∧
            (L.headD c = c ∨
              (L.headD c ∈ V ∧ L.headD c ≠ r ∧ bfsParent tbl (L.headD c) = c))) ∧
          (∀ i (hi : i + 1 < L.length), matGet D (L[i]'(by omega)) (L[i + 1]'hi) ≤ 3 * W) ∧
          (∀ rest acc,
            (sekaninaStep tbl V r)^[2 * (bfsSubtree tbl V c).length] ((c, false) :: rest, acc) =
              (rest, L.reverse ++ acc)) := by
      intro c hc
      have hle_sum : (bfsSubtree tbl V c).length ≤
          (ch.map fun u => (bfsSubtree tbl V u).length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact ih (bfsSubtree tbl V c).length (by omega) c (hch_ok c hc).1 rfl
    have hdist_near_c : ∀ c ∈ ch, ∀ x,
        (x = c ∨ (x ∈ V ∧ x ≠ r ∧ bfsParent tbl x = c)) →
        x ∈ V ∧ matGet D x c ≤ W ∧ matGet D x v ≤ 2 * W := by
      intro c hc x hx
      obtain ⟨hcV, hcr, hcp, _⟩ := hch_ok c hc
      have hcv : matGet D c v ≤ W := hcp ▸ hW c hcV hcr
      rcases hx with rfl | ⟨hxV, hxr, hxp⟩
      · exact ⟨hcV, by rw [matGet_self hK (hVb x hcV)]; exact Nat.zero_le W, by omega⟩
      · have hxc : matGet D x c ≤ W := hxp ▸ hW x hxV hxr
        have htri := matGet_tri hK (hVb x hxV) (hVb c hcV) (hVb v hv)
        exact ⟨hxV, hxc, by omega⟩
    have hfold : ∀ (cs : List ℕ), cs.Nodup → (∀ c ∈ cs, c ∈ ch) →
        ∃ M : List ℕ,
          M.Nodup ∧
          (∀ x, x ∈ M ↔ ∃ c ∈ cs, x ∈ bfsSubtree tbl V c) ∧
          M.length = (cs.map fun c => (bfsSubtree tbl V c).length).sum ∧
          (cs = [] → M = []) ∧
          (∀ c0 tl, cs = c0 :: tl →
            M ≠ [] ∧
            (bfsDepth tbl v % 2 = 0 →
              (M.headD v = c0 ∨
                (M.headD v ∈ V ∧ M.headD v ≠ r ∧ bfsParent tbl (M.headD v) = c0)) ∧
              M.getLastD v ∈ ch) ∧
            (bfsDepth tbl v % 2 = 1 →
              M.headD v = c0 ∧
              ∃ cl ∈ cs, M.getLastD v = cl ∨
                (M.getLastD v ∈ V ∧ M.getLastD v ≠ r ∧ bfsParent tbl (M.getLastD v) = cl))) ∧
          (∀ i (hi : i + 1 < M.length), matGet D (M[i]'(by omega)) (M[i + 1]'hi) ≤ 3 * W) ∧
          (∀ rest acc,
            (sekaninaStep tbl V r)^[2 * (cs.map fun c => (bfsSubtree tbl V c).length).sum]
              ((cs.map fun c => (c, false)) ++ rest, acc) = (rest, M.reverse ++ acc)) := by
      intro cs
      induction cs with
      | nil =>
        intro _ _
        refine ⟨[], List.nodup_nil, by simp, by simp, fun _ => rfl,
          fun _ _ h => by simp at h, fun _ hi => by simp at hi, fun rest acc => by simp⟩
      | cons c0 tl ih_cs =>
        intro hnd_cs hsub_cs
        rw [List.nodup_cons] at hnd_cs
        have hc0 : c0 ∈ ch := hsub_cs c0 List.mem_cons_self
        obtain ⟨L0, hL0_nd, hL0_mem, hL0_len, hL0_ne, hL0_ev, hL0_od, hL0_dist, hL0_run⟩ :=
          hch_ih c0 hc0
        obtain ⟨M1, hM1_nd, hM1_mem, hM1_len, hM1_nil, hM1_cons, hM1_dist, hM1_run⟩ :=
          ih_cs hnd_cs.2 (fun c hc => hsub_cs c (List.mem_cons_of_mem c0 hc))
        refine ⟨L0 ++ M1, ?_, ?_, ?_, fun h => by simp at h, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hL0_nd, hM1_nd, fun x hx0 y hy1 hxy => ?_⟩
          subst hxy
          obtain ⟨c1, hc1, hxc1⟩ := (hM1_mem x).mp hy1
          exact hdisj_v c0 hc0 c1 (hsub_cs c1 (List.mem_cons_of_mem c0 hc1))
            (fun h => hnd_cs.1 (h ▸ hc1)) x ((hL0_mem x).mp hx0) hxc1
        · intro x
          rw [List.mem_append, hL0_mem, hM1_mem]
          simp only [List.mem_cons, exists_eq_or_imp]
        · rw [List.length_append, hL0_len, hM1_len, List.map_cons, List.sum_cons]
        · intro c0' tl' hEq
          obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
          have hne_app : L0 ++ M1 ≠ [] := fun h => hL0_ne (List.append_eq_nil_iff.mp h).1
          have hhd_app : (L0 ++ M1).headD v = L0.headD c0 := by
            obtain ⟨a, l, hL0_eq⟩ := List.exists_cons_of_ne_nil hL0_ne
            simp [hL0_eq]
          refine ⟨hne_app, fun hev => ?_, fun hod => ?_⟩
          · have hc0_od : bfsDepth tbl c0 % 2 = 1 := by have := (hch_ok c0 hc0).2.2.2; omega
            obtain ⟨hlast0, hhead0⟩ := hL0_od hc0_od
            refine ⟨hhd_app ▸ hhead0, ?_⟩
            cases htl : tl with
            | nil =>
              rw [hM1_nil htl, List.append_nil]
              have hgl : L0.getLastD v = L0.getLastD c0 := by
                cases hL0_r : L0.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp hL0_r) hL0_ne
                | cons a _ =>
                  simp [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse, hL0_r]
              rw [hgl, hlast0]; exact hc0
            | cons c1 tl1 =>
              obtain ⟨hM1_ne, hM1_e, _⟩ := hM1_cons c1 tl1 htl
              have hgl : (L0 ++ M1).getLastD v = M1.getLastD v := by
                cases hM1_r : M1.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp hM1_r) hM1_ne
                | cons a _ =>
                  simp [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
                    List.reverse_append, hM1_r]
              rw [hgl]; exact (hM1_e hev).2
          · have hc0_ev : bfsDepth tbl c0 % 2 = 0 := by have := (hch_ok c0 hc0).2.2.2; omega
            obtain ⟨hhead0, hlast0⟩ := hL0_ev hc0_ev
            refine ⟨hhd_app.trans hhead0, ?_⟩
            cases htl : tl with
            | nil =>
              rw [hM1_nil htl, List.append_nil]
              have hgl : L0.getLastD v = L0.getLastD c0 := by
                cases hL0_r : L0.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp hL0_r) hL0_ne
                | cons a _ =>
                  simp [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse, hL0_r]
              exact ⟨c0, List.mem_cons_self, hgl ▸ hlast0⟩
            | cons c1 tl1 =>
              obtain ⟨hM1_ne, _, hM1_o⟩ := hM1_cons c1 tl1 htl
              have hgl : (L0 ++ M1).getLastD v = M1.getLastD v := by
                cases hM1_r : M1.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp hM1_r) hM1_ne
                | cons a _ =>
                  simp [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
                    List.reverse_append, hM1_r]
              obtain ⟨cl, hcl_tl, hcl_ok⟩ := (hM1_o hod).2
              exact ⟨cl, List.mem_cons_of_mem c0 (htl ▸ hcl_tl), hgl ▸ hcl_ok⟩
        · intro i hi
          by_cases hi1 : i + 1 < L0.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
            exact hL0_dist i hi1
          · by_cases hi0 : i < L0.length
            · have hi_eq : i = L0.length - 1 := by omega
              have hM1_pos : 0 < M1.length := by simp at hi; omega
              rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
              have hidx0 : i + 1 - L0.length = 0 := by omega
              simp only [hidx0]
              have hL0_last : L0[i]'hi0 = L0.getLastD c0 := by
                rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
                simp [hi_eq, List.getElem?_eq_getElem (by omega : L0.length - 1 < L0.length)]
              have hM1_head : M1[0]'hM1_pos = M1.headD v := by
                obtain ⟨a, l, hM⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hM1_pos)
                simp [hM]
              rw [hL0_last, hM1_head]
              cases htl : tl with
              | nil => rw [hM1_nil htl] at hM1_pos; simp at hM1_pos
              | cons c1 tl1 =>
                have hc1 : c1 ∈ ch :=
                  hsub_cs c1 (List.mem_cons_of_mem c0 (htl ▸ List.mem_cons_self))
                obtain ⟨_, hM1_ev, hM1_od⟩ := hM1_cons c1 tl1 htl
                by_cases hdv_ev : bfsDepth tbl v % 2 = 0
                · have hc0_od : bfsDepth tbl c0 % 2 = 1 := by
                    have := (hch_ok c0 hc0).2.2.2; omega
                  have hlast0 := (hL0_od hc0_od).1
                  have hhead1 := (hM1_ev hdv_ev).1
                  rw [hlast0]
                  obtain ⟨hc0V, hc0r, hc0p, _⟩ := hch_ok c0 hc0
                  obtain ⟨hyV, _, hyv⟩ := hdist_near_c c1 hc1 (M1.headD v) hhead1
                  have hc0v : matGet D c0 v ≤ W := hc0p ▸ hW c0 hc0V hc0r
                  have hvy : matGet D v (M1.headD v) ≤ 2 * W := by
                    rw [matGet_symm hK (hVb v hv) (hVb _ hyV)]; exact hyv
                  have htri := matGet_tri hK (hVb c0 hc0V) (hVb v hv) (hVb _ hyV)
                  omega
                · have hdv_od : bfsDepth tbl v % 2 = 1 := by omega
                  have hc0_ev : bfsDepth tbl c0 % 2 = 0 := by
                    have := (hch_ok c0 hc0).2.2.2; omega
                  have hlast0 := (hL0_ev hc0_ev).2
                  have hhead1 := (hM1_od hdv_od).1
                  rw [hhead1]
                  obtain ⟨hxV, _, hxv⟩ := hdist_near_c c0 hc0 (L0.getLastD c0) hlast0
                  obtain ⟨hc1V, hc1r, hc1p, _⟩ := hch_ok c1 hc1
                  have hvc1 : matGet D v c1 ≤ W := by
                    rw [matGet_symm hK (hVb v hv) (hVb c1 hc1V)]
                    exact hc1p ▸ hW c1 hc1V hc1r
                  have htri := matGet_tri hK (hVb _ hxV) (hVb v hv) (hVb c1 hc1V)
                  omega
            · have hge : L0.length ≤ i := by omega
              rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
              have hidx : i + 1 - L0.length = (i - L0.length) + 1 := by omega
              simp only [hidx]
              exact hM1_dist (i - L0.length) (by simp at hi; omega)
        · intro rest acc
          simp only [List.map_cons, List.sum_cons, List.cons_append]
          rw [Nat.mul_add, Nat.add_comm (2 * (bfsSubtree tbl V c0).length),
            Function.iterate_add_apply, hL0_run, hM1_run, List.reverse_append, List.append_assoc]
    obtain ⟨M, hM_nd, hM_mem, hM_len, hM_nil, hM_cons, hM_dist, hM_run⟩ :=
      hfold ch hch_nd (fun _ h => h)
    have hv_not_M : v ∉ M := fun hvM => by
      obtain ⟨c, hc, hvc⟩ := (hM_mem v).mp hvM; exact hv_not c hc hvc
    by_cases hdv_ev : bfsDepth tbl v % 2 = 0
    · refine ⟨v :: M, List.nodup_cons.mpr ⟨hv_not_M, hM_nd⟩,
        fun x => by rw [List.mem_cons, hM_mem, hmem_v],
        by rw [List.length_cons, hM_len, hsum_v]; omega,
        List.cons_ne_nil v M, fun _ => ?_, fun h => by omega, ?_, ?_⟩
      · refine ⟨rfl, ?_⟩
        cases hch_eq : ch with
        | nil => rw [hM_nil hch_eq]; exact Or.inl rfl
        | cons c0 tl =>
          obtain ⟨hMne, hMe, _⟩ := hM_cons c0 tl hch_eq
          have hgl : (v :: M).getLastD v = M.getLastD v := by
            cases hMr : M.reverse with
            | nil => exact absurd (List.reverse_eq_nil_iff.mp hMr) hMne
            | cons a _ =>
              simp [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse, List.reverse_cons,
                hMr]
          rw [hgl]
          obtain ⟨hcV, hcr, hcp, _⟩ := hch_ok _ (hMe hdv_ev).2
          exact Or.inr ⟨hcV, hcr, hcp⟩
      · intro i hi
        cases i with
        | zero =>
          have hM_pos : 0 < M.length := by simp at hi; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          cases hch_eq : ch with
          | nil => rw [hM_nil hch_eq] at hM_pos; simp at hM_pos
          | cons c0 tl =>
            have hc0 : c0 ∈ ch := hch_eq ▸ List.mem_cons_self
            obtain ⟨_, hMe, _⟩ := hM_cons c0 tl hch_eq
            have hM0 : M[0]'hM_pos = M.headD v := by
              obtain ⟨a, l, hM⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hM_pos)
              simp [hM]
            rw [hM0]
            obtain ⟨hyV, _, hyv⟩ := hdist_near_c c0 hc0 (M.headD v) (hMe hdv_ev).1
            rw [matGet_symm hK (hVb v hv) (hVb _ hyV)]
            omega
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hM_dist i' (by simp at hi; omega)
      · intro rest acc
        have h2v : 2 * (bfsSubtree tbl V v).length =
            2 * (ch.map fun c => (bfsSubtree tbl V c).length).sum + 2 := by omega
        rw [h2v, Function.iterate_add_apply]
        have hstep1 : sekaninaStep tbl V r ((v, false) :: rest, acc) =
            ((v, true) :: ((ch.map fun c => (c, false)) ++ rest), acc) := by
          simp [sekaninaStep, hdv_ev, ch]
        have hstep2 : (sekaninaStep tbl V r)^[2] ((v, false) :: rest, acc) =
            ((ch.map fun c => (c, false)) ++ rest, v :: acc) := by
          rw [Function.iterate_succ_apply, Function.iterate_one, hstep1]
          simp [sekaninaStep]
        rw [hstep2, hM_run, List.reverse_cons, List.append_assoc, List.singleton_append]
    · have hdv_od : bfsDepth tbl v % 2 = 1 := by omega
      refine ⟨M ++ [v], List.nodup_append.mpr ⟨hM_nd, List.nodup_singleton v, fun x hx y hy hxy =>
          hv_not_M (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩,
        fun x => by rw [List.mem_append, List.mem_singleton, hM_mem, hmem_v]; exact Or.comm,
        by rw [List.length_append, List.length_singleton, hM_len, hsum_v]; omega,
        fun h => by have := List.append_eq_nil_iff.mp h; simp at this,
        fun h => by omega, fun _ => ?_, ?_, ?_⟩
      · refine ⟨by simp [List.getLastD_eq_getLast?], ?_⟩
        cases hch_eq : ch with
        | nil => rw [hM_nil hch_eq]; exact Or.inl rfl
        | cons c0 tl =>
          obtain ⟨hMne, _, hMo⟩ := hM_cons c0 tl hch_eq
          have hhd : (M ++ [v]).headD v = M.headD v := by
            obtain ⟨a, l, hMeq⟩ := List.exists_cons_of_ne_nil hMne; simp [hMeq]
          rw [hhd, (hMo hdv_od).1]
          have hc0 : c0 ∈ ch := by rw [hch_eq]; exact List.mem_cons_self
          obtain ⟨hcV, hcr, hcp, _⟩ := hch_ok c0 hc0
          exact Or.inr ⟨hcV, hcr, hcp⟩
      · intro i hi
        by_cases hi1 : i + 1 < M.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
          exact hM_dist i hi1
        · have hi_eq : i = M.length - 1 := by simp at hi; omega
          have hM_pos : 0 < M.length := by simp at hi; omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hidx0 : i + 1 - M.length = 0 := by omega
          simp only [hidx0, List.getElem_cons_zero]
          have hMlast : M[i]'(by omega) = M.getLastD v := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
            simp [hi_eq, List.getElem?_eq_getElem (by omega : M.length - 1 < M.length)]
          rw [hMlast]
          cases hch_eq : ch with
          | nil => rw [hM_nil hch_eq] at hM_pos; simp at hM_pos
          | cons c0 tl =>
            obtain ⟨_, _, hMo⟩ := hM_cons c0 tl hch_eq
            obtain ⟨cl, hcl_ch, hcl_ok⟩ := (hMo hdv_od).2
            obtain ⟨_, _, hxv⟩ := hdist_near_c cl hcl_ch (M.getLastD v) hcl_ok
            omega
      · intro rest acc
        have h2v : 2 * (bfsSubtree tbl V v).length =
            1 + (2 * (ch.map fun c => (bfsSubtree tbl V c).length).sum + 1) := by omega
        rw [h2v, Function.iterate_add_apply, Function.iterate_add_apply]
        have hstep1 : (sekaninaStep tbl V r)^[1] ((v, false) :: rest, acc) =
            ((ch.map fun c => (c, false)) ++ ((v, true) :: rest), acc) := by
          rw [Function.iterate_one]; simp [sekaninaStep, hdv_ev, ch]
        rw [hstep1, hM_run, Function.iterate_one]
        simp [sekaninaStep]

/-- Specification of `pbstSekaninaSplit`: on any tree `(S, E)` with `|S| = kS * n` (`1 ≤ kS`,
`1 ≤ n`) and edge weights `≤ W`, produces `kS` vertex-disjoint spanning trees partitioning `S`,
each of size `n` with bottleneck weight at most `3 * W`. -/
theorem pbstSekaninaSplit_spec {D : List (List ℕ)} {S : List ℕ} {E : List (ℕ × ℕ)}
    {kS n W : ℕ} (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hT : (edgeListGraph D S E).IsTree) (hkS : 1 ≤ kS) (hn : 1 ≤ n)
    (hSlen : S.length = kS * n) (hW : ∀ e ∈ E, matGet D e.1 e.2 ≤ W) :
    let parts := pbstSekaninaSplit S E kS n
    parts.length = kS ∧
    (∀ i : Fin parts.length,
      parts[i].1.Nodup ∧ parts[i].1.length = n ∧ (∀ v ∈ parts[i].1, v ∈ S) ∧
      (edgeListGraph D parts[i].1 parts[i].2).IsTree ∧
      graphBottleneckNat D (edgeListGraph D parts[i].1 parts[i].2) ≤ 3 * W) ∧
    (Pairwise fun i j : Fin parts.length =>
      Disjoint (selectedVerts D parts[i].1) (selectedVerts D parts[j].1)) := by
  intro parts
  have hSpos : 0 < S.length := by nlinarith
  let r := S.headD 0
  have hrS : r ∈ S := by
    cases h : S with
    | nil => rw [h] at hSpos; simp at hSpos
    | cons a _ => simp [r, h]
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
  have hsub_r : bfsSubtree tbl V r = V := bfsSubtree_root_eq htbl (fun _ h => h)
  obtain ⟨L, hL_nd, hL_mem, hL_len, _, _, _, hL_dist, hL_run⟩ :=
    sekaninaOrder_subtree hK htbl hVb hVW V.length r htbl.root_mem (by rw [hsub_r])
  set ord := ((sekaninaStep tbl V r)^[2 * V.length] ([(r, false)], [])).2
  have hord_eq : ord = L.reverse := by
    have hr' := hL_run [] []
    rw [hsub_r, List.append_nil] at hr'
    exact congrArg Prod.snd hr'
  have hord_nd : ord.Nodup := hord_eq ▸ List.nodup_reverse.mpr hL_nd
  have hord_len : ord.length = kS * n := by
    rw [hord_eq, List.length_reverse, hL_len, hsub_r, hVlen, hSlen]
  have hord_sub : ∀ v ∈ ord, v ∈ S := fun v hv => by
    rw [hord_eq, List.mem_reverse, hL_mem, hsub_r] at hv
    exact (hViff v).mp hv
  have hord_dist : ∀ j (hj : j + 1 < ord.length),
      matGet D (ord[j]'(by omega)) (ord[j + 1]'hj) ≤ 3 * W := by
    intro j hj
    have hjL : j + 1 < L.length := by rw [hord_eq, List.length_reverse] at hj; exact hj
    have h1 : ord[j]'(by omega) = L[L.length - 1 - j]'(by omega) := by
      simp only [hord_eq, List.getElem_reverse]
    have h2 : ord[j + 1]'hj = L[L.length - 1 - (j + 1)]'(by omega) := by
      simp only [hord_eq, List.getElem_reverse]
    rw [h1, h2]
    set idx := L.length - 1 - (j + 1)
    have hidx1 : idx + 1 = L.length - 1 - j := by omega
    have hL1 : L[L.length - 1 - j]'(by omega) = L[idx + 1]'(by omega) := by
      congr 1; exact hidx1.symm
    have hLb : ∀ m (hm : m < L.length), L[m]'hm < D.length := fun m hm =>
      hSb _ (hord_sub _ (by rw [hord_eq, List.mem_reverse]; exact List.getElem_mem hm))
    rw [hL1, matGet_symm hK (hLb (idx + 1) (by omega)) (hLb idx (by omega))]
    exact hL_dist idx (by omega)
  have hparts_eq : parts = (List.range kS).map fun j =>
      ((ord.drop (j * n)).take n, pathTreeEdges ((ord.drop (j * n)).take n)) := rfl
  have hparts_len : parts.length = kS := by rw [hparts_eq]; simp
  have hpart_at : ∀ i : Fin parts.length,
      parts[i] = ((ord.drop (i.1 * n)).take n, pathTreeEdges ((ord.drop (i.1 * n)).take n)) := by
    intro i
    have h1 := List.getElem_of_eq hparts_eq i.2
    simpa only [Fin.getElem_fin, List.getElem_map, List.getElem_range] using h1
  refine ⟨hparts_len, fun i => ?_, fun i j hij => ?_⟩
  · rw [hpart_at i]
    set blk := (ord.drop (i.1 * n)).take n
    have hi_kS : i.1 < kS := by have := i.2; omega
    have hmul_le : (i.1 + 1) * n ≤ ord.length := by
      rw [hord_len]; exact Nat.mul_le_mul_right n (by omega)
    have hmul_add : i.1 * n + n = (i.1 + 1) * n := by ring
    have hblk_len : blk.length = n := by
      simp only [blk, List.length_take, List.length_drop]; omega
    have hblk_nd : blk.Nodup := (hord_nd.sublist (List.drop_sublist _ _)).take
    have hblk_ne : blk ≠ [] := fun h => by rw [h] at hblk_len; simp at hblk_len; omega
    have hblk_sub : ∀ v ∈ blk, v ∈ S := fun v hv =>
      hord_sub v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    have hblk_b : ∀ v ∈ blk, v < D.length := fun v hv => hSb v (hblk_sub v hv)
    obtain ⟨hT_blk, hadj_blk⟩ := isTree_pathTreeEdges hblk_nd hblk_ne hblk_b
    refine ⟨hblk_nd, hblk_len, hblk_sub, hT_blk, ?_⟩
    rw [graphBottleneckNat_le_iff]
    intro x y hxy
    rw [← matGet_eq_finDist]
    obtain ⟨t, ht, hcase⟩ := hadj_blk x y hxy
    have hgt : ∀ m (hm : m < blk.length), blk[m]'hm = ord[i.1 * n + m]'(by omega) := fun m hm => by
      simp only [blk, List.getElem_take, List.getElem_drop]
    rcases hcase with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [hx, hy, hgt t (by omega), hgt (t + 1) ht]
      have hidx : i.1 * n + (t + 1) = (i.1 * n + t) + 1 := by omega
      simp only [hidx]
      exact hord_dist (i.1 * n + t) (by omega)
    · rw [matGet_symm hK x.1.2 y.1.2, hy, hx, hgt t (by omega), hgt (t + 1) ht]
      have hidx : i.1 * n + (t + 1) = (i.1 * n + t) + 1 := by omega
      simp only [hidx]
      exact hord_dist (i.1 * n + t) (by omega)
  · dsimp only; rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [hpart_at i, mem_selectedVerts] at hxi
    rw [hpart_at j, mem_selectedVerts] at hxj
    obtain ⟨ti, hti, hxi_eq⟩ := List.getElem_of_mem hxi
    obtain ⟨tj, htj, hxj_eq⟩ := List.getElem_of_mem hxj
    have hti_n : ti < n := by simp at hti; omega
    have htj_n : tj < n := by simp at htj; omega
    have hi_kS : i.1 < kS := by have := i.2; omega
    have hj_kS : j.1 < kS := by have := j.2; omega
    have hi_ord : i.1 * n + ti < ord.length := by
      have : (i.1 + 1) * n ≤ kS * n := Nat.mul_le_mul_right n (by omega)
      have : i.1 * n + n = (i.1 + 1) * n := by ring
      omega
    have hj_ord : j.1 * n + tj < ord.length := by
      have : (j.1 + 1) * n ≤ kS * n := Nat.mul_le_mul_right n (by omega)
      have : j.1 * n + n = (j.1 + 1) * n := by ring
      omega
    have h1 : ord[i.1 * n + ti]'hi_ord = x.1 := by
      simpa [List.getElem_take, List.getElem_drop] using hxi_eq
    have h2 : ord[j.1 * n + tj]'hj_ord = x.1 := by
      simpa [List.getElem_take, List.getElem_drop] using hxj_eq
    have hidx_eq := (List.nodup_iff_injective_getElem.mp hord_nd)
      (a₁ := ⟨i.1 * n + ti, hi_ord⟩) (a₂ := ⟨j.1 * n + tj, hj_ord⟩) (h1.trans h2.symm)
    have hval : i.1 * n + ti = j.1 * n + tj := congrArg Fin.val hidx_eq
    have hij_ne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt <;> nlinarith

end Papers.arxiv_2111_05780

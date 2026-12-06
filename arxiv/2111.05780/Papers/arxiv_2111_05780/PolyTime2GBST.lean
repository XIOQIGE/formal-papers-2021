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

public import Papers.arxiv_2111_05780.PolyTime2GBSTPhase1

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time 3-Approximation Algorithm for Metric $2$-GBST (Theorem 5)

This module gives a machine-checked uniform multi-tape Turing-machine polynomial-time
(`ComputableInPolyTime`) $3$-approximation algorithm for the metric $2$-generalized bottleneck
spanning tree problem (**Theorem 5**, `main.tex:307-395`) on the exact same
encoded metric instance and output model (`IsEncodedMetricTwoGBSTInstance`,
`IsFeasibleEncodedGBST`, `graphBottleneckNat`, `encGBSTInstance`, `encGBSTOutput`) used in the
NP-hardness theorem (**Theorem 4**, `Hardness2GBST.lean`):

* `polyTwoGBSTApprox`: combines Phase 1 (`PolyTime2GBSTPhase1.lean`) with Phase 2 (Theorem 6 node
  selection + distance-`≤ 3` parent linking to build `T₂`).
* `computableInPolyTime_polyTwoGBSTApprox`: machine-checked `ComputableInPolyTime` certificate.
* `exists_polytime_twoGBST_approx`: packaged **Theorem 5** statement matching `main.tex:307-310`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Phase 2: Node selection and distance-`≤ 3` edge construction (`T₂`) -/

/-- Twin of `v` inside a size-2 restricted cluster (or `v` itself if singleton/absent). -/
@[expose] def gbstTwinOf (clusters : List (List ℕ)) (v : ℕ) : ℕ :=
  (((clusters.find? fun C => decide (v ∈ C)).getD []).filter fun u => !decide (u = v)).headD v

/-- Unvisited vertices of `S₁` (neither in `sel` nor in `burn`). -/
@[expose] def gbstOpenFilter (S₁ sel burn : List ℕ) : List ℕ :=
  S₁.filter fun v => !decide (v ∈ sel) && !decide (v ∈ burn)

/-- Initial state `(selected, burned, cur)` of the Theorem 6 node-selection walk. -/
@[expose] def gbstSelectInit (S₁ : List ℕ) (clusters₁ : List (List ℕ)) (root : ℕ) :
    (List ℕ × List ℕ) × ℕ :=
  let s0 := (clusters₁.filter fun C => decide (C.length = 1)).flatten
  let cur0 := if decide (root ∈ s0) then (gbstOpenFilter S₁ s0 []).headD root else root
  ((s0, []), cur0)

/-- Unvisited children of `t` in BFS tree `tbl` among `openV`. -/
@[expose] def gbstOpenKids (tbl : List ((ℕ × ℕ) × ℕ)) (openV : List ℕ) (root t : ℕ) : List ℕ :=
  openV.filter fun v => !decide (v = root) && decide (bfsParent tbl v = t)

/-- One step of the Theorem 6 node-selection walk on `T₁`. -/
@[expose] def gbstSelectStep (tbl : List ((ℕ × ℕ) × ℕ)) (clusters₁ : List (List ℕ))
    (S₁ : List ℕ) (root : ℕ) (st : (List ℕ × List ℕ) × ℕ) : (List ℕ × List ℕ) × ℕ :=
  let sel := st.1.1
  let burn := st.1.2
  let cur := st.2
  if !decide (cur ∈ S₁) || decide (cur ∈ sel) || decide (cur ∈ burn) then st
  else
    let sel' := cur :: sel
    let t := gbstTwinOf clusters₁ cur
    let burn' := t :: burn
    let p := bfsParent tbl t
    let openV := gbstOpenFilter S₁ sel' burn'
    let openKids := gbstOpenKids tbl openV root t
    let cur' :=
      if !decide (p ∈ sel') && !decide (p ∈ burn') then p
      else if openKids.isEmpty then openV.headD cur else openKids.headD cur
    ((sel', burn'), cur')

/-- Selected vertex set produced by running `gbstSelectStep` for `S₁.length` rounds. -/
@[expose] def gbstSelectVerts (tbl : List ((ℕ × ℕ) × ℕ)) (clusters₁ : List (List ℕ))
    (S₁ : List ℕ) (root : ℕ) : List ℕ :=
  ((gbstSelectStep tbl clusters₁ S₁ root)^[S₁.length] (gbstSelectInit S₁ clusters₁ root)).1.1

/-- Parent of a non-root selected vertex `a` in `T₂` (at `T₁`-distance `≤ 3` and strictly smaller
depth in `T₁`). -/
@[expose] def gbstParent2 (tbl : List ((ℕ × ℕ) × ℕ)) (sel : List ℕ) (root a : ℕ) : ℕ :=
  let a1 := bfsParent tbl a
  let a2 := bfsParent tbl a1
  let a3 := bfsParent tbl a2
  let sib := (gbstOpenKids tbl sel root a2).headD a3
  if decide (a1 ∈ sel) then a1
  else if decide (a2 ∈ sel) then a2
  else if decide (a3 ∈ sel) then a3
  else sib

/-- Edge list of `T₂` connecting every non-root selected vertex `a` to `gbstParent2`. -/
@[expose] def gbstPhase2Edges (tbl : List ((ℕ × ℕ) × ℕ)) (sel : List ℕ) (root : ℕ) :
    List (ℕ × ℕ) :=
  (sel.filter fun a => !decide (a = root)).map fun a => (a, gbstParent2 tbl sel root a)

/-- Full polynomial-time 3-approximation algorithm for metric $2$-GBST (Theorem 5). -/
@[expose] def polyTwoGBSTApprox (inst : List (List ℕ) × List (List ℕ)) :
    List ℕ × List (ℕ × ℕ) :=
  let D := inst.1
  let clusters := inst.2
  let root := gbstBestRoot D clusters
  let tbl := gbstPhase1Table D clusters
  let S₁ := bfsVerts tbl
  let clusters₁ := gbstRestrictClusters clusters S₁
  let sel := gbstSelectVerts tbl clusters₁ S₁ root
  (sel, gbstPhase2Edges tbl sel root)

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

private abbrev encSelectState : ((List ℕ × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encNat)) encNat

private abbrev encSelectPar :
    (((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair (encPair (encList encBfsEntry) (encList (encList encNat))) (encList encNat))
    encNat

private theorem computableInPolyTime_gbstTwinOf :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => gbstTwinOf p.1 p.2)
      (encPair (encList (encList encNat)) encNat) encNat := by
  let encC := encList (encList encNat)
  let encP := encPair encC encNat
  have hfind := findWithInput (test := fun p C => decide (p.2 ∈ C))
    (fst encC encNat) (decide_mem (snd encP (encList encNat)) ((snd encC encNat).comp
      (fst encP (encList encNat))))
  have hcl := optionGetDWithInput hfind (const [])
  have hfilt := filterWithInput (test := fun p u => !decide (u = p.2)) hcl
    (bool_not.comp (decide_eq' (snd encP encNat) ((snd encC encNat).comp (fst encP encNat))))
  exact listHeadDWithInput hfilt (snd encC encNat)

private theorem computableInPolyTime_gbstOpenFilter :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List ℕ => gbstOpenFilter p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) (encList encNat) := by
  let encL := encList encNat
  let encP := encPair (encPair encL encL) encL
  have hS : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List ℕ => p.1.1) encP encL :=
    (fst encL encL).comp (fst (encPair encL encL) encL)
  have h1 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => !decide (q.2 ∈ q.1.1.2))
      (encPair encP encNat) encBool :=
    bool_not.comp (decide_mem ((snd encL encL).comp ((fst (encPair encL encL) encL).comp
      (fst encP encNat))) (snd encP encNat))
  have h2 : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => !decide (q.2 ∈ q.1.2))
      (encPair encP encNat) encBool :=
    bool_not.comp (decide_mem ((snd (encPair encL encL) encL).comp (fst encP encNat))
      (snd encP encNat))
  exact filterWithInput (test := fun p v => !decide (v ∈ p.1.2) && !decide (v ∈ p.2))
    hS (bool_and' h1 h2)

private theorem computableInPolyTime_gbstOpenKids :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ) =>
        gbstOpenKids p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) (encPair encNat encNat))
      (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encNN := encPair encNat encNat
  let encP := encPair encTL encNN
  have hV : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ) => p.1.2)
      encP encL := (snd encT encL).comp (fst encTL encNN)
  have h1 : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => !decide (q.2 = q.1.2.1))
      (encPair encP encNat) encBool :=
    bool_not.comp (decide_eq' (snd encP encNat)
      ((fst encNat encNat).comp ((snd encTL encNN).comp (fst encP encNat))))
  have h2 : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        decide (bfsParent q.1.1.1 q.2 = q.1.2.2))
      (encPair encP encNat) encBool :=
    decide_eq'
      (computableInPolyTime_bfsParent.comp
        (((fst encT encL).comp ((fst encTL encNN).comp (fst encP encNat))).prod (snd encP encNat)))
      ((snd encNat encNat).comp ((snd encTL encNN).comp (fst encP encNat)))
  exact filterWithInput
    (test := fun p v => !decide (v = p.2.1) && decide (bfsParent p.1.1 v = p.2.2))
    hV (bool_and' h1 h2)

private abbrev encSelectTC : (List ((ℕ × ℕ) × ℕ) × List (List ℕ)) ↪ List Bool :=
  encPair (encList encBfsEntry) (encList (encList encNat))

private abbrev encSelectTCS :
    ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) ↪ List Bool :=
  encPair encSelectTC (encList encNat)

private theorem computableInPolyTime_gbstSelectStep :
    ComputableInPolyTime
      (fun q : (((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ) × ((List ℕ × List ℕ) × ℕ) =>
        gbstSelectStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair encSelectPar encSelectState) encSelectState := by
  let encL := encList encNat
  let encQ := encPair encSelectPar encSelectState
  have htbl : ComputableInPolyTime (fun q : _ × _ => q.1.1.1.1) encQ (encList encBfsEntry) :=
    (fst (encList encBfsEntry) (encList (encList encNat))).comp
      ((fst encSelectTC encL).comp ((fst encSelectTCS encNat).comp
        (fst encSelectPar encSelectState)))
  have hC : ComputableInPolyTime (fun q : _ × _ => q.1.1.1.2) encQ (encList (encList encNat)) :=
    (snd (encList encBfsEntry) (encList (encList encNat))).comp
      ((fst encSelectTC encL).comp ((fst encSelectTCS encNat).comp
        (fst encSelectPar encSelectState)))
  have hS : ComputableInPolyTime (fun q : _ × _ => q.1.1.2) encQ encL :=
    (snd encSelectTC encL).comp ((fst encSelectTCS encNat).comp (fst encSelectPar encSelectState))
  have hroot : ComputableInPolyTime (fun q : _ × _ => q.1.2) encQ encNat :=
    (snd encSelectTCS encNat).comp (fst encSelectPar encSelectState)
  have hst : ComputableInPolyTime (fun q : _ × _ => q.2) encQ encSelectState :=
    snd encSelectPar encSelectState
  have hsel : ComputableInPolyTime (fun q : _ × _ => q.2.1.1) encQ encL :=
    (fst encL encL).comp ((fst (encPair encL encL) encNat).comp hst)
  have hburn : ComputableInPolyTime (fun q : _ × _ => q.2.1.2) encQ encL :=
    (snd encL encL).comp ((fst (encPair encL encL) encNat).comp hst)
  have hcur : ComputableInPolyTime (fun q : _ × _ => q.2.2) encQ encNat :=
    (snd (encPair encL encL) encNat).comp hst
  have hguard := bool_or' (bool_or' (bool_not.comp (decide_mem hS hcur)) (decide_mem hsel hcur))
    (decide_mem hburn hcur)
  have hsel' := cons' hcur hsel
  have ht := computableInPolyTime_gbstTwinOf.comp (hC.prod hcur)
  have hburn' := cons' ht hburn
  have hp := computableInPolyTime_bfsParent.comp (htbl.prod ht)
  have hopenV := computableInPolyTime_gbstOpenFilter.comp ((hS.prod hsel').prod hburn')
  have hopenKids := computableInPolyTime_gbstOpenKids.comp ((htbl.prod hopenV).prod (hroot.prod ht))
  have hpOpen := bool_and' (bool_not.comp (decide_mem hsel' hp))
    (bool_not.comp (decide_mem hburn' hp))
  have hcur' := ite' hpOpen hp (ite' ((listIsEmpty' encNat).comp hopenKids)
    (listHeadDWithInput hopenV hcur) (listHeadDWithInput hopenKids hcur))
  exact ite' hguard hst ((hsel'.prod hburn').prod hcur')

private theorem computableInPolyTime_gbstSelectInit :
    ComputableInPolyTime
      (fun p : (List ℕ × List (List ℕ)) × ℕ => gbstSelectInit p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encList encNat))) encNat) encSelectState := by
  let encL := encList encNat
  let encC := encList (encList encNat)
  let encLC := encPair encL encC
  let encP := encPair encLC encNat
  have hS : ComputableInPolyTime (fun p : (List ℕ × List (List ℕ)) × ℕ => p.1.1) encP encL :=
    (fst encL encC).comp (fst encLC encNat)
  have hC : ComputableInPolyTime (fun p : (List ℕ × List (List ℕ)) × ℕ => p.1.2) encP encC :=
    (snd encL encC).comp (fst encLC encNat)
  have hroot : ComputableInPolyTime (fun p : (List ℕ × List (List ℕ)) × ℕ => p.2) encP encNat :=
    snd encLC encNat
  have hs0 : ComputableInPolyTime
      (fun p : (List ℕ × List (List ℕ)) × ℕ =>
        (p.1.2.filter fun C => decide (C.length = 1)).flatten) encP encL :=
    (flatten encNat).comp (filterWithInput (test := fun _ C => decide (C.length = 1)) hC
      (decide_eq' ((length encNat).comp (snd encP encL)) (const 1)))
  have hopen0 := listHeadDWithInput
    (computableInPolyTime_gbstOpenFilter.comp ((hS.prod hs0).prod (const []))) hroot
  exact (hs0.prod (const [])).prod (ite' (decide_mem hs0 hroot) hopen0 hroot)

private theorem gbstSelectStep_enc_growth
    (p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ)
    (st : (List ℕ × List ℕ) × ℕ) :
    (encSelectState (gbstSelectStep p.1.1.1 p.1.1.2 p.1.2 p.2 st)).length ≤
      (encSelectState st).length + (16 * (encSelectPar p).length + 36) := by
  dsimp only [gbstSelectStep]
  by_cases hguard : (!decide (st.2 ∈ p.1.2) || decide (st.2 ∈ st.1.1) ||
      decide (st.2 ∈ st.1.2)) = true
  · simp only [hguard, ↓reduceIte]; omega
  · simp only [hguard]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_or, not_not] at hguard
    have hcur_S : st.2 ∈ p.1.2 := hguard.1.1
    set L := (encSelectPar p).length
    have hL_parts : (encList encBfsEntry p.1.1.1).length ≤ L ∧
        (encList (encList encNat) p.1.1.2).length ≤ L ∧
        (encList encNat p.1.2).length ≤ L := by
      have hEq : L = 2 * (2 * (2 * (encList encBfsEntry p.1.1.1).length + 1 +
          (encList (encList encNat) p.1.1.2).length) + 1 +
          (encList encNat p.1.2).length) + 1 + (encNat p.2).length := by
        simp only [L, length_encPair]
      omega
    have hcur_le : (encNat st.2).length ≤ L := by
      have := length_encNat_le_of_mem_encList p.1.2 hcur_S; omega
    have ht_le : (encNat (gbstTwinOf p.1.1.2 st.2)).length ≤ L := by
      dsimp only [gbstTwinOf]
      cases hf : p.1.1.2.find? fun C => decide (st.2 ∈ C) with
      | none => simpa [Option.getD_none] using hcur_le
      | some C =>
        simp only [Option.getD_some]
        cases hfl : C.filter fun u => !decide (u = st.2) with
        | nil => simpa using hcur_le
        | cons u _ =>
          simp only [List.headD_cons]
          have huC : u ∈ C := (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).1
          have hC_mem : C ∈ p.1.1.2 := List.mem_of_find?_eq_some hf
          have h1 := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
            C u huC
          have h2 := SizedListEncoding.length_elem_le (encA := encList encNat)
            (encL := encList (encList encNat)) p.1.1.2 C hC_mem
          omega
    have hp_le : (encNat (bfsParent p.1.1.1 (gbstTwinOf p.1.1.2 st.2))).length ≤ L := by
      have h := length_encNat_bfsParent_le p.1.1.1 (gbstTwinOf p.1.1.2 st.2)
      omega
    have hhd_le : ∀ (xs : List ℕ), (∀ u ∈ xs, u ∈ p.1.2) →
        (encNat (xs.headD st.2)).length ≤ L := by
      intro xs hxs
      cases xs with
      | nil => exact hcur_le
      | cons u _ =>
        simp only [List.headD_cons]
        have := length_encNat_le_of_mem_encList p.1.2 (hxs u List.mem_cons_self); omega
    set nextV := if (!decide (bfsParent p.1.1.1 (gbstTwinOf p.1.1.2 st.2) ∈
          st.2 :: st.1.1) && !decide (bfsParent p.1.1.1 (gbstTwinOf p.1.1.2 st.2) ∈
          gbstTwinOf p.1.1.2 st.2 :: st.1.2)) = true
      then bfsParent p.1.1.1 (gbstTwinOf p.1.1.2 st.2)
      else if (gbstOpenKids p.1.1.1 (gbstOpenFilter p.1.2 (st.2 :: st.1.1)
          (gbstTwinOf p.1.1.2 st.2 :: st.1.2)) p.2 (gbstTwinOf p.1.1.2 st.2)).isEmpty = true
      then (gbstOpenFilter p.1.2 (st.2 :: st.1.1)
          (gbstTwinOf p.1.1.2 st.2 :: st.1.2)).headD st.2
      else (gbstOpenKids p.1.1.1 (gbstOpenFilter p.1.2 (st.2 :: st.1.1)
          (gbstTwinOf p.1.1.2 st.2 :: st.1.2)) p.2
          (gbstTwinOf p.1.1.2 st.2)).headD st.2
    have hnext_le : (encNat nextV).length ≤ L := by
      dsimp only [nextV]
      split_ifs
      · exact hp_le
      · exact hhd_le _ fun u hu => (List.mem_filter.mp hu).1
      · exact hhd_le _ fun u hu => (List.mem_filter.mp (List.mem_filter.mp hu).1).1
    change (encSelectState ((st.2 :: st.1.1, gbstTwinOf p.1.1.2 st.2 :: st.1.2), nextV)).length ≤
      (encSelectState st).length + (16 * L + 36)
    simp only [encSelectState, length_encPair, encList_cons, List.length_append, length_frame]
    omega

private theorem computableInPolyTime_gbstSelectCount :
    ComputableInPolyTime
      (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ => p.1.2.length)
      encSelectPar encUnary := by
  have hS : ComputableInPolyTime
      (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ => p.1.2)
      encSelectPar (encList encNat) :=
    (snd encSelectTC (encList encNat)).comp (fst encSelectTCS encNat)
  simpa only [Function.comp_def] using (length encNat).comp hS

private theorem computableInPolyTime_gbstSelectInitPar :
    ComputableInPolyTime
      (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        gbstSelectInit p.1.2 p.1.1.2 p.2)
      encSelectPar encSelectState := by
  have hC : ComputableInPolyTime
      (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ => p.1.1.2)
      encSelectPar (encList (encList encNat)) :=
    (snd (encList encBfsEntry) (encList (encList encNat))).comp
      ((fst encSelectTC (encList encNat)).comp (fst encSelectTCS encNat))
  have hS : ComputableInPolyTime
      (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ => p.1.2)
      encSelectPar (encList encNat) :=
    (snd encSelectTC (encList encNat)).comp (fst encSelectTCS encNat)
  have hroot : ComputableInPolyTime
      (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ => p.2)
      encSelectPar encNat := snd encSelectTCS encNat
  simpa only [Function.comp_def] using
    computableInPolyTime_gbstSelectInit.comp ((hS.prod hC).prod hroot)

private theorem gbstSelectStep_poly :
    PolyBounded (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
      (encSelectPar p).length)
      (fun p => 16 * (encSelectPar p).length + 36) :=
  PolyBounded.of_forall_le 36 1 (fun p => by simp only [pow_one]; omega)

private theorem computableInPolyTime_gbstSelectIter :
    ComputableInPolyTime
      (fun p : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        (gbstSelectStep p.1.1.1 p.1.1.2 p.1.2 p.2)^[p.1.2.length]
          (gbstSelectInit p.1.2 p.1.1.2 p.2))
      encSelectPar encSelectState := by
  refine iterateWithInput_of_bounded_growth
    (encIn := encSelectPar) (encState := encSelectState)
    (count := fun p => p.1.2.length)
    (init := fun p => gbstSelectInit p.1.2 p.1.1.2 p.2)
    (step := fun p st => gbstSelectStep p.1.1.1 p.1.1.2 p.1.2 p.2 st)
    (growth := fun p => 16 * (encSelectPar p).length + 36)
    ?_ ?_ ?_ ⟨?_, ?_⟩
  · exact computableInPolyTime_gbstSelectCount
  · exact computableInPolyTime_gbstSelectInitPar
  · exact computableInPolyTime_gbstSelectStep
  · exact gbstSelectStep_poly
  · exact gbstSelectStep_enc_growth

private theorem computableInPolyTime_gbstSelectVerts :
    ComputableInPolyTime
      (fun par : ((List ((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        gbstSelectVerts par.1.1.1 par.1.1.2 par.1.2 par.2)
      encSelectPar (encList encNat) := by
  let encL := encList encNat
  simpa only [gbstSelectVerts, Function.comp_def] using
    (fst encL encL).comp ((fst (encPair encL encL) encNat).comp computableInPolyTime_gbstSelectIter)

private theorem computableInPolyTime_gbstPhase2Edges :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => gbstPhase2Edges p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encNat)
      (encList (encPair encNat encNat)) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encP := encPair encTL encNat
  let encQ := encPair encP encNat
  have hT : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => p.1.1) encP encT :=
    (fst encT encL).comp (fst encTL encNat)
  have hsel : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => p.1.2) encP encL :=
    (snd encT encL).comp (fst encTL encNat)
  have hroot : ComputableInPolyTime (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => p.2)
      encP encNat := snd encTL encNat
  have hfilt := filterWithInput (test := fun p a => !decide (a = p.2)) hsel
    (bool_not.comp (decide_eq' (snd encP encNat) (hroot.comp (fst encP encNat))))
  have hpar2 : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => gbstParent2 q.1.1.1 q.1.1.2 q.1.2 q.2)
      encQ encNat := by
    have qT := hT.comp (fst encP encNat)
    have qsel := hsel.comp (fst encP encNat)
    have qroot := hroot.comp (fst encP encNat)
    have qa := snd encP encNat
    have ha1 := computableInPolyTime_bfsParent.comp (qT.prod qa)
    have ha2 := computableInPolyTime_bfsParent.comp (qT.prod ha1)
    have ha3 := computableInPolyTime_bfsParent.comp (qT.prod ha2)
    have hsib := listHeadDWithInput
      (computableInPolyTime_gbstOpenKids.comp ((qT.prod qsel).prod (qroot.prod ha2))) ha3
    exact ite' (decide_mem qsel ha1) ha1
      (ite' (decide_mem qsel ha2) ha2 (ite' (decide_mem qsel ha3) ha3 hsib))
  exact mapWithInput hfilt ((snd encP encNat).prod hpar2)

/-- `polyTwoGBSTApprox` is computable in polynomial time on `encGBSTInstance`. -/
theorem computableInPolyTime_polyTwoGBSTApprox :
    ComputableInPolyTime polyTwoGBSTApprox encGBSTInstance encGBSTOutput := by
  let encD := KCenter.encDistMatrix
  let encC := encList (encList encNat)
  let encL := encList encNat
  have hroot := computableInPolyTime_gbstBestRoot
  have htbl := computableInPolyTime_gbstPhase1Table
  have hS : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      bfsVerts (gbstPhase1Table inst.1 inst.2)) encGBSTInstance encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsVerts.comp htbl
  have hC : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) => inst.2)
      encGBSTInstance encC := snd encD encC
  have hC₁ : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      gbstRestrictClusters inst.2 (bfsVerts (gbstPhase1Table inst.1 inst.2)))
      encGBSTInstance encC := by
    simpa only [Function.comp_def] using
      computableInPolyTime_gbstRestrictClusters.comp (hC.prod hS)
  have hsel : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      gbstSelectVerts (gbstPhase1Table inst.1 inst.2)
        (gbstRestrictClusters inst.2 (bfsVerts (gbstPhase1Table inst.1 inst.2)))
        (bfsVerts (gbstPhase1Table inst.1 inst.2)) (gbstBestRoot inst.1 inst.2))
      encGBSTInstance encL := by
    simpa only [Function.comp_def] using
      computableInPolyTime_gbstSelectVerts.comp (((htbl.prod hC₁).prod hS).prod hroot)
  have hedges : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      gbstPhase2Edges (gbstPhase1Table inst.1 inst.2)
        (gbstSelectVerts (gbstPhase1Table inst.1 inst.2)
          (gbstRestrictClusters inst.2 (bfsVerts (gbstPhase1Table inst.1 inst.2)))
          (bfsVerts (gbstPhase1Table inst.1 inst.2)) (gbstBestRoot inst.1 inst.2))
        (gbstBestRoot inst.1 inst.2))
      encGBSTInstance (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_gbstPhase2Edges.comp ((htbl.prod hsel).prod hroot)
  exact hsel.prod hedges

/-! ### Phase 2 Correctness and 3-Approximation Proof -/

private theorem gbstPhase2_spec {D : List (List ℕ)} {clusters : List (List ℕ)}
    (hinst : IsEncodedMetricTwoGBSTInstance D clusters) (hpos : 0 < D.length) :
    let wstar := gbstBestThresh D clusters
    let root := gbstBestRoot D clusters
    let tbl := gbstPhase1Table D clusters
    let S₁ := bfsVerts tbl
    let clusters₁ := gbstRestrictClusters clusters S₁
    let sel := gbstSelectVerts tbl clusters₁ S₁ root
    let edges := gbstPhase2Edges tbl sel root
    IsFeasibleEncodedGBST D clusters sel edges ∧
      graphBottleneckNat D (edgeListGraph D sel edges) ≤ 3 * wstar := by
  dsimp only
  set wstar := gbstBestThresh D clusters
  set root := gbstBestRoot D clusters
  set tbl := gbstPhase1Table D clusters
  set S₁ := bfsVerts tbl
  set clusters₁ := gbstRestrictClusters clusters S₁
  obtain ⟨hK, h2inst⟩ := isEncodedMetricTwoGBSTInstance_iff.mp hinst
  obtain ⟨hroot_lt, hSnd, hroot_S1, hS1_lt, hS1_hits, hd0, hp0, hS1_step, _⟩ :=
    gbstPhase1_spec hinst hpos
  have hC1_props :
      (∀ C ∈ clusters₁, 1 ≤ C.length ∧ C.length ≤ 2 ∧ C.Nodup ∧ ∀ v ∈ C, v ∈ S₁) ∧
      (∀ v ∈ S₁, ∃! i : Fin clusters₁.length, v ∈ clusters₁[i]) := by
    refine ⟨?_, ?_⟩
    · intro C₁ hC₁
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC₁
      obtain ⟨_, hC2, hCnd⟩ := h2inst.clusters_size C hC
      obtain ⟨v, hvC, hvS1⟩ := hS1_hits C hC
      have hv_filt : v ∈ C.filter fun u => decide (u ∈ S₁) :=
        List.mem_filter.mpr ⟨hvC, decide_eq_true hvS1⟩
      exact ⟨List.length_pos_of_mem hv_filt, (List.length_filter_le _ _).trans hC2, hCnd.filter _,
        fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2⟩
    · intro v hvS1
      obtain ⟨i, hi, huniq⟩ := h2inst.clusters_partition v (hS1_lt v hvS1)
      have hlen : clusters₁.length = clusters.length := List.length_map _
      have hlen' : (clusters.map fun C => C.filter fun u => decide (u ∈ S₁)).length =
          clusters.length := List.length_map _
      refine ⟨⟨i.1, by omega⟩, ?_, ?_⟩
      · change v ∈ (clusters.map fun C => C.filter fun u => decide (u ∈ S₁))[i.1]'(by omega)
        rw [List.getElem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨hi, hvS1⟩
      · intro j hj
        change v ∈ (clusters.map fun C => C.filter fun u => decide (u ∈ S₁))[j.1]'(by omega) at hj
        rw [List.getElem_map, List.mem_filter, decide_eq_true_eq] at hj
        have hEqj : (⟨j.1, by omega⟩ : Fin clusters.length) = i := huniq ⟨j.1, by omega⟩ hj.1
        have hval : j.1 = i.1 := congrArg Fin.val hEqj
        exact Fin.ext hval
  -- Twin properties for `gbstTwinOf clusters₁`:
  have htwin : ∀ v ∈ S₁, ∀ C ∈ clusters₁, v ∈ C →
      (C.length = 1 → gbstTwinOf clusters₁ v = v) ∧
      (C.length = 2 → gbstTwinOf clusters₁ v ∈ C ∧ gbstTwinOf clusters₁ v ≠ v ∧
        ∀ u ∈ C, u = v ∨ u = gbstTwinOf clusters₁ v) := by
    intro v hvS1 C hC hvC
    have hfind : clusters₁.find? (fun C' => decide (v ∈ C')) = some C := by
      cases hf : clusters₁.find? (fun C' => decide (v ∈ C')) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf C hC
        simp [hvC] at hnone
      | some C' =>
        have hC'_mem := List.mem_of_find?_eq_some hf
        have hvC' : v ∈ C' := of_decide_eq_true
          (List.find?_some (p := fun X : List ℕ => decide (v ∈ X)) hf)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC'_mem
        obtain ⟨_, _, huniq⟩ := hC1_props.2 v hvS1
        have hEq : (⟨j, hj⟩ : Fin clusters₁.length) = ⟨i, hi⟩ :=
          (huniq ⟨j, hj⟩ hvC').trans (huniq ⟨i, hi⟩ hvC).symm
        exact congrArg (fun x : Fin clusters₁.length => some clusters₁[x]) hEq
    have hndC : C.Nodup := (hC1_props.1 C hC).2.2.1
    dsimp only [gbstTwinOf]
    rw [hfind, Option.getD_some]
    constructor
    · intro hlen1
      cases hCeq : C with
      | nil => rw [hCeq] at hlen1; simp at hlen1
      | cons a tl =>
        cases tl with
        | nil =>
          have hva : v = a := by simpa [hCeq] using hvC
          subst hva; simp
        | cons _ _ => rw [hCeq] at hlen1; simp at hlen1
    · intro hlen2
      cases hCeq : C with
      | nil => rw [hCeq] at hlen2; simp at hlen2
      | cons a tl =>
        cases tl with
        | nil => rw [hCeq] at hlen2; simp at hlen2
        | cons b tl' =>
          cases tl' with
          | nil =>
            rw [hCeq] at hvC hndC
            have hab : a ≠ b := by simpa using hndC
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvC
            rcases hvC with rfl | rfl
            · simp [hab.symm]
            · simp [hab]
          | cons _ _ => rw [hCeq] at hlen2; simp at hlen2
  -- Loop invariant for `gbstSelectStep`:
  let s0 := (clusters₁.filter fun C => decide (C.length = 1)).flatten
  have hs0_spec : s0.Nodup ∧ (∀ v ∈ s0, v ∈ S₁) ∧
      (∀ v, v ∈ s0 ↔ ∃ C ∈ clusters₁, C.length = 1 ∧ v ∈ C) := by
    have hmem : ∀ v, v ∈ s0 ↔ ∃ C ∈ clusters₁, C.length = 1 ∧ v ∈ C := by
      intro v
      simp only [s0, List.mem_flatten, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨C, ⟨hC, h1⟩, hvC⟩; exact ⟨C, hC, h1, hvC⟩
      · rintro ⟨C, hC, h1, hvC⟩; exact ⟨C, ⟨hC, h1⟩, hvC⟩
    have hnd : s0.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun C hC => (hC1_props.1 C (List.mem_filter.mp hC).1).2.2.1, ?_⟩
      -- Pairwise disjointness of distinct clusters in `clusters₁`:
      have hpw : ∀ (i j : Fin clusters₁.length), i ≠ j →
          List.Disjoint clusters₁[i] clusters₁[j] := by
        intro i j hij v hvi hvj
        obtain ⟨_, _, huniq⟩ := hC1_props.2 v ((hC1_props.1 _ (List.getElem_mem i.2)).2.2.2 v hvi)
        exact hij ((huniq i hvi).trans (huniq j hvj).symm)
      have hpw_all : clusters₁.Pairwise List.Disjoint :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hlt =>
          hpw ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
      exact hpw_all.filter _
    exact ⟨hnd, fun v hv => by
      obtain ⟨C, hC, _, hvC⟩ := (hmem v).mp hv
      exact (hC1_props.1 C hC).2.2.2 v hvC, hmem⟩
  -- Define the full inductive invariant on `(sel, burn, cur)` at iteration `k`:
  let Inv (k : ℕ) (st : (List ℕ × List ℕ) × ℕ) : Prop :=
    let sel := st.1.1
    let burn := st.1.2
    let cur := st.2
    sel.Nodup ∧ burn.Nodup ∧
    (∀ v ∈ sel, v ∈ S₁) ∧ (∀ v ∈ burn, v ∈ S₁) ∧
    (∀ v, ¬ (v ∈ sel ∧ v ∈ burn)) ∧
    (∀ C ∈ clusters₁,
      (C.length = 1 → ∀ v ∈ C, v ∈ sel) ∧
      (∀ a b, a ∈ C → b ∈ C → a ≠ b → (a ∈ sel ↔ b ∈ burn))) ∧
    (root ∈ sel ∨ cur = root) ∧
    cur ∈ S₁ ∧
    ((cur ∈ sel ∨ cur ∈ burn) → ∀ v ∈ S₁, v ∈ sel ∨ v ∈ burn) ∧
    ((∀ v ∈ S₁, v ∈ sel ∨ v ∈ burn) ∨ s0.length + 2 * k ≤ sel.length + burn.length) ∧
    (∀ x ∈ burn, x ≠ root ∧
      let p := bfsParent tbl x
      (p ∈ sel) ∨
      (p = cur ∧ cur ∉ sel ∧ cur ∉ burn) ∨
      (p ∈ burn ∧ burn.idxOf x < burn.idxOf p ∧
        ((∃ c ∈ sel, c ≠ root ∧ bfsParent tbl c = x) ∨
         (cur ≠ root ∧ bfsParent tbl cur = x ∧ cur ∉ sel ∧ cur ∉ burn) ∨
         (∀ c ∈ S₁, c ≠ root → bfsParent tbl c = x →
           c ∈ sel ∨ (c ∈ burn ∧ burn.idxOf x < burn.idxOf c)))))
  have hInv : ∀ k, Inv k ((gbstSelectStep tbl clusters₁ S₁ root)^[k]
      (gbstSelectInit S₁ clusters₁ root)) := by
    intro k
    induction k with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, Inv, gbstSelectInit]
      refine ⟨hs0_spec.1, List.nodup_nil, hs0_spec.2.1, fun _ h => by simp at h,
        fun _ ⟨_, h2⟩ => by simp at h2, ?_, ?_, ?_, ?_, Or.inr (by simp [s0]),
        fun _ h => by simp at h⟩
      · intro C hC
        refine ⟨fun h1 v hv => (hs0_spec.2.2 v).mpr ⟨C, hC, h1, hv⟩, fun a b ha hb hab => ?_⟩
        simp only [List.not_mem_nil, iff_false]
        intro ha_s0
        obtain ⟨C', hC', h1', haC'⟩ := (hs0_spec.2.2 a).mp ha_s0
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC'
        obtain ⟨_, _, huniq⟩ := hC1_props.2 a ((hC1_props.1 _ (List.getElem_mem hi)).2.2.2 a ha)
        have hEq : clusters₁[i] = clusters₁[j] :=
          congrArg (fun idx : Fin clusters₁.length => clusters₁[idx])
            ((huniq ⟨i, hi⟩ ha).trans (huniq ⟨j, hj⟩ haC').symm)
        rw [hEq] at ha hb
        cases hCeq : clusters₁[j] with
        | nil => rw [hCeq] at h1'; simp at h1'
        | cons u tl =>
          cases tl with
          | nil => rw [hCeq] at ha hb; simp at ha hb; exact hab (ha.trans hb.symm)
          | cons _ _ => rw [hCeq] at h1'; simp at h1'
      · by_cases hr : root ∈ s0
        · exact Or.inl hr
        · right
          change (if decide (root ∈ s0) then (gbstOpenFilter S₁ s0 []).headD root else root) = root
          simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      · split_ifs
        · cases hfl : gbstOpenFilter S₁ s0 [] with
          | nil => simpa using hroot_S1
          | cons u _ => exact (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).1
        · exact hroot_S1
      · intro hdone v hvS1
        by_cases hvs : v ∈ s0
        · exact Or.inl hvs
        · exfalso
          rcases hdone with h1 | h2
          · change (if decide (root ∈ s0) then (gbstOpenFilter S₁ s0 []).headD root else root) ∈ s0
              at h1
            by_cases hr : root ∈ s0
            · simp only [hr, decide_true, ↓reduceIte] at h1
              cases hfl : gbstOpenFilter S₁ s0 [] with
              | nil =>
                have hv_in : v ∈ gbstOpenFilter S₁ s0 [] :=
                  List.mem_filter.mpr ⟨hvS1, by simp [hvs]⟩
                rw [hfl] at hv_in; simp at hv_in
              | cons u _ =>
                rw [hfl, List.headD_cons] at h1
                have hu := (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).2
                simp [h1] at hu
            · simp [hr] at h1
          · simp at h2
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (gbstSelectStep tbl clusters₁ S₁ root)^[k] (gbstSelectInit S₁ clusters₁ root)
      obtain ⟨hsel_nd, hburn_nd, hsel_S1, hburn_S1, hdisj, hcl, hroot_ok, hcur_S1, hdone,
        hprog, hchrono⟩ := ih
      dsimp only [Inv, gbstSelectStep]
      set sel := st.1.1; set burn := st.1.2; set cur := st.2
      by_cases hopen : cur ∈ sel ∨ cur ∈ burn
      · have hguard : (!decide (cur ∈ S₁) || decide (cur ∈ sel) || decide (cur ∈ burn)) = true := by
          rcases hopen with h | h <;> simp [h]
        simp only [hguard, ↓reduceIte]
        exact ⟨hsel_nd, hburn_nd, hsel_S1, hburn_S1, hdisj, hcl, hroot_ok, hcur_S1, hdone,
          Or.inl (hdone hopen), hchrono⟩
      · push Not at hopen
        have hguard :
            (!decide (cur ∈ S₁) || decide (cur ∈ sel) || decide (cur ∈ burn)) = false := by
          simp [hcur_S1, hopen.1, hopen.2]
        simp only [hguard, Bool.false_eq_true, ↓reduceIte]
        set sel' := cur :: sel
        set t := gbstTwinOf clusters₁ cur
        set burn' := t :: burn
        set p := bfsParent tbl t
        -- `cur` belongs to a unique size-2 cluster `{cur, t}`!
        obtain ⟨ci, hcur_ci, hci_uniq⟩ := hC1_props.2 cur hcur_S1
        have hci_mem : clusters₁[ci] ∈ clusters₁ := List.getElem_mem ci.2
        obtain ⟨hci1, hci2, _, hci_sub⟩ := hC1_props.1 _ hci_mem
        have hci_len2 : clusters₁[ci].length = 2 := by
          by_contra hne2
          have hlen1 : clusters₁[ci].length = 1 := by omega
          exact hopen.1 ((hcl _ hci_mem).1 hlen1 cur hcur_ci)
        obtain ⟨ht_ci, ht_ne_cur, hci_cases⟩ := (htwin cur hcur_S1 _ hci_mem hcur_ci).2 hci_len2
        have ht_S1 : t ∈ S₁ := hci_sub t ht_ci
        have ht_nsel : t ∉ sel := fun hts =>
          hopen.2 (((hcl _ hci_mem).2 t cur ht_ci hcur_ci ht_ne_cur).mp hts)
        have ht_nburn : t ∉ burn := fun htb =>
          hopen.1 (((hcl _ hci_mem).2 cur t hcur_ci ht_ci ht_ne_cur.symm).mpr htb)
        have ht_ne_root : t ≠ root := by
          rcases hroot_ok with hr | hr
          · exact fun h => ht_nsel (h ▸ hr)
          · exact fun h => ht_ne_cur (h.trans hr.symm)
        have hp_S1 : p ∈ S₁ := (hS1_step t ht_S1 ht_ne_root).1
        have hp_ne_t : p ≠ t := by
          intro hEq
          have hd := (hS1_step t ht_S1 ht_ne_root).2.1
          change bfsDepth tbl p + 1 = bfsDepth tbl t at hd
          rw [hEq] at hd; omega
        set openV := gbstOpenFilter S₁ sel' burn'
        set openKids := gbstOpenKids tbl openV root t
        set cur' :=
          if !decide (p ∈ sel') && !decide (p ∈ burn') then p
          else if openKids.isEmpty then openV.headD cur else openKids.headD cur
        have hopenV_mem : ∀ u, u ∈ openV ↔ u ∈ S₁ ∧ u ∉ sel' ∧ u ∉ burn' := fun u => by
          simp [openV, gbstOpenFilter]
        have hopenKids_mem : ∀ u, u ∈ openKids ↔
            u ∈ S₁ ∧ u ∉ sel' ∧ u ∉ burn' ∧ u ≠ root ∧ bfsParent tbl u = t := fun u => by
          simp [openKids, gbstOpenKids, hopenV_mem, and_assoc]
        have hsel'_nd : sel'.Nodup := List.nodup_cons.mpr ⟨hopen.1, hsel_nd⟩
        have hburn'_nd : burn'.Nodup := List.nodup_cons.mpr ⟨ht_nburn, hburn_nd⟩
        have hsel'_S1 : ∀ v ∈ sel', v ∈ S₁ := fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv; exacts [hcur_S1, hsel_S1 v hv]
        have hburn'_S1 : ∀ v ∈ burn', v ∈ S₁ := fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv; exacts [ht_S1, hburn_S1 v hv]
        have hdisj' : ∀ v, ¬ (v ∈ sel' ∧ v ∈ burn') := by
          rintro v ⟨h1, h2⟩
          rcases List.mem_cons.mp h1 with rfl | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
          · exact ht_ne_cur h2.symm
          · exact hopen.2 h2
          · exact ht_nsel (h2 ▸ h1)
          · exact hdisj v ⟨h1, h2⟩
        have hcl' : ∀ C ∈ clusters₁,
            (C.length = 1 → ∀ v ∈ C, v ∈ sel') ∧
            (∀ a b, a ∈ C → b ∈ C → a ≠ b → (a ∈ sel' ↔ b ∈ burn')) := by
          intro C hC
          refine ⟨fun h1 v hv => List.mem_cons_of_mem _ ((hcl C hC).1 h1 v hv),
            fun a b ha hb hab => ?_⟩
          have h1 := (hcl C hC).2 a b ha hb hab
          by_cases hCeq : C = clusters₁[ci]
          · subst hCeq
            rcases hci_cases a ha with rfl | rfl <;> rcases hci_cases b hb with rfl | rfl
            · exact absurd rfl hab
            · exact ⟨fun _ => List.mem_cons_self, fun _ => List.mem_cons_self⟩
            · simp only [sel', burn', List.mem_cons]
              exact ⟨fun h => absurd (h.resolve_left ht_ne_cur) ht_nsel,
                fun h => absurd (h.resolve_left ht_ne_cur.symm) hopen.2⟩
            · exact absurd rfl hab
          · have ha_ncur : a ≠ cur := fun h => by
              subst h; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
              exact hCeq (congrArg (fun idx : Fin clusters₁.length => clusters₁[idx])
                (hci_uniq ⟨j, hj⟩ ha))
            have hb_nt : b ≠ t := fun h => by
              subst h; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
              obtain ⟨_, _, hu⟩ := hC1_props.2 t ht_S1
              exact hCeq (congrArg (fun idx : Fin clusters₁.length => clusters₁[idx])
                ((hu ⟨j, hj⟩ hb).trans (hu ci ht_ci).symm))
            simp only [sel', burn', List.mem_cons, ha_ncur, hb_nt, false_or]
            exact h1
        have hroot_ok' : root ∈ sel' ∨ cur' = root := Or.inl <| by
          rcases hroot_ok with hr | hr
          · exact List.mem_cons_of_mem _ hr
          · exact hr ▸ List.mem_cons_self
        have hcur'_S1 : cur' ∈ S₁ := by
          dsimp only [cur']
          split_ifs
          · exact hp_S1
          · cases hfl : openV with
            | nil => simpa using hcur_S1
            | cons u _ => exact (hopenV_mem u).mp (hfl ▸ List.mem_cons_self) |>.1
          · cases hfl : openKids with
            | nil => simpa using hcur_S1
            | cons u _ => exact (hopenKids_mem u).mp (hfl ▸ List.mem_cons_self) |>.1
        have hdone' : (cur' ∈ sel' ∨ cur' ∈ burn') → ∀ v ∈ S₁, v ∈ sel' ∨ v ∈ burn' := by
          intro hcd v hvS1
          by_contra hnot; push Not at hnot
          dsimp only [cur'] at hcd
          split_ifs at hcd with hp_op hkids_emp
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp_op
            exact hcd.elim hp_op.1 hp_op.2
          · cases hfl : openV with
            | nil =>
              have := (hopenV_mem v).mpr ⟨hvS1, hnot.1, hnot.2⟩; rw [hfl] at this; simp at this
            | cons u _ =>
              rw [hfl, List.headD_cons] at hcd
              have hu := (hopenV_mem u).mp (hfl ▸ List.mem_cons_self)
              exact hcd.elim hu.2.1 hu.2.2
          · cases hfl : openKids with
            | nil => rw [hfl] at hkids_emp; simp at hkids_emp
            | cons u _ =>
              rw [hfl, List.headD_cons] at hcd
              have hu := (hopenKids_mem u).mp (hfl ▸ List.mem_cons_self)
              exact hcd.elim hu.2.1 hu.2.2.1
        have hprog' : (∀ v ∈ S₁, v ∈ sel' ∨ v ∈ burn') ∨
            s0.length + 2 * (k + 1) ≤ sel'.length + burn'.length := by
          rcases hprog with hall | hlen
          · exact Or.inl fun v hv =>
              (hall v hv).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
          · right; simp only [sel', burn', List.length_cons]; omega
        have hidx_shift : ∀ y ∈ burn, burn'.idxOf y = burn.idxOf y + 1 := by
          intro y hy
          have hne : t ≠ y := fun h => ht_nburn (h ▸ hy)
          simp [burn', List.idxOf_cons_ne _ hne]
        have hchrono' : ∀ x ∈ burn', x ≠ root ∧
            let px := bfsParent tbl x
            (px ∈ sel') ∨
            (px = cur' ∧ cur' ∉ sel' ∧ cur' ∉ burn') ∨
            (px ∈ burn' ∧ burn'.idxOf x < burn'.idxOf px ∧
              ((∃ c ∈ sel', c ≠ root ∧ bfsParent tbl c = x) ∨
               (cur' ≠ root ∧ bfsParent tbl cur' = x ∧ cur' ∉ sel' ∧ cur' ∉ burn') ∨
               (∀ c ∈ S₁, c ≠ root → bfsParent tbl c = x →
                 c ∈ sel' ∨ (c ∈ burn' ∧ burn'.idxOf x < burn'.idxOf c)))) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_old
          · -- Newly burned `t`!
            refine ⟨ht_ne_root, ?_⟩
            by_cases hps : p ∈ sel'
            · exact Or.inl hps
            · by_cases hpb : p ∈ burn'
              · have hp_old : p ∈ burn := by
                  rcases List.mem_cons.mp hpb with h | h
                  · exact absurd h hp_ne_t
                  · exact h
                have hidx_lt : burn'.idxOf t < burn'.idxOf p := by
                  rw [List.idxOf_cons_self, hidx_shift p hp_old]; omega
                right; right
                refine ⟨hpb, hidx_lt, ?_⟩
                have hp_not_op : (!decide (p ∈ sel') && !decide (p ∈ burn')) = false := by
                  simp [hpb]
                by_cases hemp : openKids.isEmpty = true
                · right; right
                  intro c hcS1 hcne hcp
                  by_contra hnot
                  push Not at hnot
                  have hc_nsel' : c ∉ sel' := hnot.1
                  have hc_nburn' : c ∉ burn' := by
                    intro hcb
                    have hc_ne_t : c ≠ t := by
                      intro hEq
                      have hdep := (hS1_step c hcS1 hcne).2.1
                      rw [hcp, hEq] at hdep; omega
                    have hc_old : c ∈ burn := (List.mem_cons.mp hcb).resolve_left hc_ne_t
                    have hle := hnot.2 hcb
                    rw [List.idxOf_cons_self, hidx_shift c hc_old] at hle; omega
                  have hc_in : c ∈ openKids :=
                    (hopenKids_mem c).mpr ⟨hcS1, hc_nsel', hc_nburn', hcne, hcp⟩
                  rw [List.isEmpty_iff.mp hemp] at hc_in; simp at hc_in
                · right; left
                  have hcur'_eq : cur' = openKids.headD cur := by simp [cur', hp_not_op, hemp]
                  cases hfl : openKids with
                  | nil => rw [hfl] at hemp; simp at hemp
                  | cons u _ =>
                    rw [hfl, List.headD_cons] at hcur'_eq
                    have hu := (hopenKids_mem u).mp (hfl ▸ List.mem_cons_self)
                    rw [hcur'_eq]
                    exact ⟨hu.2.2.2.1, hu.2.2.2.2, hu.2.1, hu.2.2.1⟩
              · right; left
                have hp_op : (!decide (p ∈ sel') && !decide (p ∈ burn')) = true := by
                  simp [hps, hpb]
                have hcur'_eq : cur' = p := by simp [cur', hp_op]
                rw [hcur'_eq]; exact ⟨rfl, hps, hpb⟩
          · -- Previously burned `x ∈ burn`!
            obtain ⟨hx_ne, hpx⟩ := hchrono x hx_old
            refine ⟨hx_ne, ?_⟩
            rcases hpx with hps | ⟨hpc, _, _⟩ | ⟨hpb, hidx_lt, hkids⟩
            · exact Or.inl (List.mem_cons_of_mem _ hps)
            · exact Or.inl (hpc ▸ List.mem_cons_self)
            · right; right
              refine ⟨List.mem_cons_of_mem _ hpb,
                by rw [hidx_shift x hx_old, hidx_shift _ hpb]; omega, ?_⟩
              rcases hkids with ⟨c, hc, h1, h2⟩ | ⟨h1, h2, _, _⟩ | hall
              · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩
              · exact Or.inl ⟨cur, List.mem_cons_self, h1, h2⟩
              · right; right
                intro c hcS1 hcne hcp
                rcases hall c hcS1 hcne hcp with h | ⟨hb, hi⟩
                · exact Or.inl (List.mem_cons_of_mem _ h)
                · exact Or.inr ⟨List.mem_cons_of_mem _ hb,
                    by rw [hidx_shift x hx_old, hidx_shift c hb]; omega⟩
        exact ⟨hsel'_nd, hburn'_nd, hsel'_S1, hburn'_S1, hdisj', hcl', hroot_ok', hcur'_S1,
          hdone', hprog', hchrono'⟩
  -- Instantiate `hInv` at `k = S₁.length`!
  dsimp only [gbstSelectVerts]
  set st := (gbstSelectStep tbl clusters₁ S₁ root)^[S₁.length] (gbstSelectInit S₁ clusters₁ root)
  set sel := st.1.1
  set burn := st.1.2
  set cur := st.2
  obtain ⟨hsel_nd, hburn_nd, hsel_S1, hburn_S1, hdisj, hcl, hroot_ok, hcur_S1, _, hprog, hchrono⟩ :=
    hInv S₁.length
  have hall_vis : ∀ v ∈ S₁, v ∈ sel ∨ v ∈ burn := by
    rcases hprog with h | hlen
    · exact h
    · exfalso
      have hsub : (sel ++ burn).toFinset ⊆ S₁.toFinset := by
        intro v hv
        rw [List.mem_toFinset, List.mem_append] at hv
        rw [List.mem_toFinset]
        exact hv.elim (hsel_S1 v) (hburn_S1 v)
      have hnd_ab : (sel ++ burn).Nodup :=
        List.nodup_append.mpr ⟨hsel_nd, hburn_nd, fun a ha b hb hEq => hdisj a ⟨ha, hEq ▸ hb⟩⟩
      have hcard_le : sel.length + burn.length ≤ S₁.length := by
        rw [← List.length_append, ← List.toFinset_card_of_nodup hnd_ab]
        exact (Finset.card_le_card hsub).trans (List.toFinset_card_le S₁)
      have hS1_pos : 0 < S₁.length := List.length_pos_of_mem hroot_S1
      have hlen' : s0.length + 2 * S₁.length ≤ sel.length + burn.length := hlen
      omega
  have hroot_sel : root ∈ sel := by
    rcases hroot_ok with h | h
    · exact h
    · rcases hall_vis root hroot_S1 with hr | hr
      · exact hr
      · exact absurd rfl (hchrono root hr).1
  have hstep' : ∀ v ∈ S₁, v ≠ root →
      bfsParent tbl v ∈ S₁ ∧
      bfsDepth tbl (bfsParent tbl v) + 1 = bfsDepth tbl v ∧
      matGet D v (bfsParent tbl v) ≤ wstar := hS1_step
  have hpar2_spec : ∀ a ∈ sel, a ≠ root →
      let b := gbstParent2 tbl sel root a
      b ∈ sel ∧ bfsDepth tbl b < bfsDepth tbl a ∧ matGet D a b ≤ 3 * wstar := by
    intro a ha_sel ha_ne
    dsimp only [gbstParent2]
    have ha_S1 : a ∈ S₁ := hsel_S1 a ha_sel
    obtain ⟨ha1_S1, ha1_d, ha1_w⟩ := hstep' a ha_S1 ha_ne
    have htri : ∀ x y z : ℕ, x < D.length → y < D.length → z < D.length →
        matGet D x z ≤ matGet D x y + matGet D y z := fun x y z hx hy hz =>
      hK.isMetric.triangle x hx y hy z hz
    split_ifs with ha1_dec ha2_dec ha3_dec
    · exact ⟨of_decide_eq_true ha1_dec, by omega, by omega⟩
    · have ha2_sel : bfsParent tbl (bfsParent tbl a) ∈ sel := of_decide_eq_true ha2_dec
      have ha1_burn : bfsParent tbl a ∈ burn :=
        (hall_vis _ ha1_S1).resolve_left (of_decide_eq_false (Bool.eq_false_iff.mpr ha1_dec))
      obtain ⟨ha1_ne, _⟩ := hchrono _ ha1_burn
      obtain ⟨ha2_S1, ha2_d, ha2_w⟩ := hstep' _ ha1_S1 ha1_ne
      have h12 := htri a (bfsParent tbl a) (bfsParent tbl (bfsParent tbl a))
        (hS1_lt _ ha_S1) (hS1_lt _ ha1_S1) (hS1_lt _ ha2_S1)
      exact ⟨ha2_sel, by omega, by omega⟩
    · have ha3_sel : bfsParent tbl (bfsParent tbl (bfsParent tbl a)) ∈ sel :=
        of_decide_eq_true ha3_dec
      have ha1_burn : bfsParent tbl a ∈ burn :=
        (hall_vis _ ha1_S1).resolve_left (of_decide_eq_false (Bool.eq_false_iff.mpr ha1_dec))
      obtain ⟨ha1_ne, _⟩ := hchrono _ ha1_burn
      obtain ⟨ha2_S1, ha2_d, ha2_w⟩ := hstep' _ ha1_S1 ha1_ne
      have ha2_burn : bfsParent tbl (bfsParent tbl a) ∈ burn :=
        (hall_vis _ ha2_S1).resolve_left (of_decide_eq_false (Bool.eq_false_iff.mpr ha2_dec))
      obtain ⟨ha2_ne, _⟩ := hchrono _ ha2_burn
      obtain ⟨ha3_S1, ha3_d, ha3_w⟩ := hstep' _ ha2_S1 ha2_ne
      have h12 := htri a (bfsParent tbl a) (bfsParent tbl (bfsParent tbl a))
        (hS1_lt _ ha_S1) (hS1_lt _ ha1_S1) (hS1_lt _ ha2_S1)
      have h13 := htri a (bfsParent tbl (bfsParent tbl a))
        (bfsParent tbl (bfsParent tbl (bfsParent tbl a)))
        (hS1_lt _ ha_S1) (hS1_lt _ ha2_S1) (hS1_lt _ ha3_S1)
      exact ⟨ha3_sel, by omega, by omega⟩
    · have ha1_nsel : bfsParent tbl a ∉ sel := of_decide_eq_false (Bool.eq_false_iff.mpr ha1_dec)
      have ha2_nsel : bfsParent tbl (bfsParent tbl a) ∉ sel :=
        of_decide_eq_false (Bool.eq_false_iff.mpr ha2_dec)
      have ha3_nsel : bfsParent tbl (bfsParent tbl (bfsParent tbl a)) ∉ sel :=
        of_decide_eq_false (Bool.eq_false_iff.mpr ha3_dec)
      have ha1_burn : bfsParent tbl a ∈ burn := (hall_vis _ ha1_S1).resolve_left ha1_nsel
      obtain ⟨ha1_ne, ha1_ch⟩ := hchrono _ ha1_burn
      obtain ⟨ha2_S1, ha2_d, ha2_w⟩ := hstep' _ ha1_S1 ha1_ne
      have ha2_burn : bfsParent tbl (bfsParent tbl a) ∈ burn :=
        (hall_vis _ ha2_S1).resolve_left ha2_nsel
      obtain ⟨ha2_ne, ha2_ch⟩ := hchrono _ ha2_burn
      have hcur_vis : cur ∈ sel ∨ cur ∈ burn := hall_vis cur hcur_S1
      have hidx_12 : burn.idxOf (bfsParent tbl a) <
          burn.idxOf (bfsParent tbl (bfsParent tbl a)) := by
        rcases ha1_ch with h | ⟨_, h1, h2⟩ | ⟨_, hlt, _⟩
        · exact absurd h ha2_nsel
        · exact absurd hcur_vis (not_or.mpr ⟨h1, h2⟩)
        · exact hlt
      have hex_sib : ∃ c ∈ sel, c ≠ root ∧ bfsParent tbl c = bfsParent tbl (bfsParent tbl a) := by
        rcases ha2_ch with h | ⟨_, h1, h2⟩ | ⟨_, _, hkids⟩
        · exact absurd h ha3_nsel
        · exact absurd hcur_vis (not_or.mpr ⟨h1, h2⟩)
        · rcases hkids with h | ⟨_, _, h1, h2⟩ | hall
          · exact h
          · exact absurd hcur_vis (not_or.mpr ⟨h1, h2⟩)
          · rcases hall _ ha1_S1 ha1_ne rfl with h | ⟨_, hlt21⟩
            · exact absurd h ha1_nsel
            · have hlt21' : burn.idxOf (bfsParent tbl (bfsParent tbl a)) <
                  burn.idxOf (bfsParent tbl a) := hlt21
              omega
      set sibs := gbstOpenKids tbl sel root (bfsParent tbl (bfsParent tbl a))
      cases hfl : sibs with
      | nil =>
        exfalso
        obtain ⟨c, hc_sel, hc_ne, hc_p⟩ := hex_sib
        have hc_in : c ∈ sibs := List.mem_filter.mpr ⟨hc_sel, by simp [hc_ne, hc_p]⟩
        rw [hfl] at hc_in; simp at hc_in
      | cons b _ =>
        rw [List.headD_cons]
        have hb_mem := List.mem_filter.mp (hfl ▸ List.mem_cons_self)
        have hb_sel : b ∈ sel := hb_mem.1
        have hb_cond := hb_mem.2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hb_cond
        obtain ⟨hb_ne, hb_p⟩ := hb_cond
        have hb_S1 : b ∈ S₁ := hsel_S1 b hb_sel
        obtain ⟨_, hb_d, hb_w⟩ := hstep' b hb_S1 hb_ne
        rw [hb_p] at hb_d hb_w
        have hsym_a2b : matGet D (bfsParent tbl (bfsParent tbl a)) b =
            matGet D b (bfsParent tbl (bfsParent tbl a)) :=
          h2inst.dist_ok.symm (bfsParent tbl (bfsParent tbl a))
            (hS1_lt _ ha2_S1) b (hS1_lt b hb_S1)
        have h12 := htri a (bfsParent tbl a) (bfsParent tbl (bfsParent tbl a))
          (hS1_lt _ ha_S1) (hS1_lt _ ha1_S1) (hS1_lt _ ha2_S1)
        have h1b := htri a (bfsParent tbl (bfsParent tbl a)) b
          (hS1_lt _ ha_S1) (hS1_lt _ ha2_S1) (hS1_lt b hb_S1)
        exact ⟨hb_sel, by omega, by omega⟩
  have hroot_V : (⟨root, hroot_lt⟩ : Fin D.length) ∈ selectedVerts D sel :=
    mem_selectedVerts.mpr hroot_sel
  let r0 : selectedVerts D sel := ⟨⟨root, hroot_lt⟩, hroot_V⟩
  let par2 : selectedVerts D sel → selectedVerts D sel := fun x =>
    if h : x.1.1 = root then r0
    else
      have hp_sel : gbstParent2 tbl sel root x.1.1 ∈ sel :=
        (hpar2_spec x.1.1 (mem_selectedVerts.mp x.2) h).1
      ⟨⟨gbstParent2 tbl sel root x.1.1, hS1_lt _ (hsel_S1 _ hp_sel)⟩, mem_selectedVerts.mpr hp_sel⟩
  have hpar2_tree : (SimpleGraph.parentGraph par2).IsTree := by
    refine isTree_parentGraph_of_rank_lt r0 par2 (fun x => bfsDepth tbl x.1.1)
      (by simp [par2, r0]) (fun x hx => ?_)
    have hne : x.1.1 ≠ root := fun h => hx (Subtype.ext (Fin.ext h))
    simp only [par2, dite_eq_right hne]
    exact (hpar2_spec x.1.1 (mem_selectedVerts.mp x.2) hne).2.1
  have hgraph_eq : edgeListGraph D sel (gbstPhase2Edges tbl sel root) =
      SimpleGraph.parentGraph par2 := by
    have hmem_e : ∀ u v : selectedVerts D sel,
        (u.1.1, v.1.1) ∈ gbstPhase2Edges tbl sel root ↔ u ≠ r0 ∧ par2 u = v := by
      intro u v
      simp only [gbstPhase2Edges, List.mem_map, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨a, ⟨_, ha_ne⟩, hpair⟩
        injection hpair with h1 h2
        have hu_ne : u ≠ r0 := fun h => ha_ne (h1.trans (congrArg (fun z => z.1.1) h))
        refine ⟨hu_ne, Subtype.ext (Fin.ext ?_)⟩
        simp [par2, ← h1, h2, ha_ne]
      · rintro ⟨hu_ne, hpar_eq⟩
        have hu_ne_n : u.1.1 ≠ root := fun h => hu_ne (Subtype.ext (Fin.ext h))
        have hv_eq : gbstParent2 tbl sel root u.1.1 = v.1.1 := by
          have := congrArg (fun z : selectedVerts D sel => z.1.1) hpar_eq
          simp only [par2, dite_eq_right hu_ne_n] at this; exact this
        exact ⟨u.1.1, ⟨mem_selectedVerts.mp u.2, hu_ne_n⟩, Prod.ext rfl hv_eq⟩
    ext x y
    simp only [edgeListGraph_adj, SimpleGraph.parentGraph_adj, hmem_e]
    constructor
    · rintro ⟨hne, ⟨_, h1⟩ | ⟨_, h2⟩⟩
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne, Or.inr h2⟩
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨hne, Or.inl ⟨fun hx => hne ?_, h1⟩⟩
        rw [hx, ← h1, hx]; simp [par2, r0]
      · refine ⟨hne, Or.inr ⟨fun hy => hne ?_, h2⟩⟩
        rw [hy, ← h2, hy]; simp [par2, r0]
  refine ⟨isFeasibleEncodedGBST_iff.mpr ⟨hgraph_eq ▸ hpar2_tree, fun i => ?_⟩, ?_⟩
  · have hlen : clusters₁.length = clusters.length := List.length_map _
    have hi1 : i.1 < clusters₁.length := by omega
    have hCi_mem : clusters₁[i.1]'hi1 ∈ clusters₁ := List.getElem_mem hi1
    have hCi_eq : clusters₁[i.1]'hi1 =
        clusters[i].filter fun v => decide (v ∈ S₁) :=
      gbstRestrictClusters_getElem clusters S₁ hi1
    obtain ⟨h1, h2, hnd, hsub⟩ := hC1_props.1 _ hCi_mem
    have hex_u : ∃ v ∈ clusters₁[i.1]'hi1, v ∈ sel := by
      obtain ⟨a, tl, hEq⟩ := List.exists_cons_of_ne_nil (l := clusters₁[i.1]'hi1)
        (by intro h; rw [h] at h1; simp at h1)
      have ha : a ∈ clusters₁[i.1]'hi1 := hEq ▸ List.mem_cons_self
      by_cases has : a ∈ sel
      · exact ⟨a, ha, has⟩
      · have hab : a ∈ burn := (hall_vis a (hsub a ha)).resolve_left has
        have hlen2 : (clusters₁[i.1]'hi1).length = 2 := by
          by_contra hne2; exact has ((hcl _ hCi_mem).1 (by omega) a ha)
        obtain ⟨hb, hba, _⟩ := (htwin a (hsub a ha) _ hCi_mem ha).2 hlen2
        exact ⟨_, hb, ((hcl _ hCi_mem).2 _ a hb ha hba).mpr hab⟩
    obtain ⟨v, hvCi, hv_sel⟩ := hex_u
    have hv_cl : v ∈ clusters[i] := (List.mem_filter.mp (hCi_eq ▸ hvCi)).1
    refine ⟨⟨v, hS1_lt v (hsel_S1 v hv_sel)⟩, ⟨mem_selectedVerts.mpr hv_sel, hv_cl⟩, ?_⟩
    rintro y ⟨hy_sel, hy_cl⟩
    have hy_sel' : y.1 ∈ sel := mem_selectedVerts.mp hy_sel
    have hy_Ci : y.1 ∈ clusters₁[i.1]'hi1 := by
      rw [hCi_eq]; exact List.mem_filter.mpr ⟨hy_cl, decide_eq_true (hsel_S1 _ hy_sel')⟩
    by_contra hne
    exact hdisj v
      ⟨hv_sel, ((hcl _ hCi_mem).2 y.1 v hy_Ci hvCi (fun h => hne (Fin.ext h))).mp hy_sel'⟩
  · rw [graphBottleneckNat_le_iff]
    intro x y hxy
    rw [hgraph_eq, SimpleGraph.parentGraph_adj] at hxy
    rcases hxy.2 with hpx | hpy
    · have hx_ne : x.1.1 ≠ root := fun h => hxy.1 (by
        rw [← hpx]; simp only [par2, r0, h, ↓reduceDIte]; exact Subtype.ext (Fin.ext h))
      have hy_eq : y.1.1 = gbstParent2 tbl sel root x.1.1 := by
        have := congrArg (fun z : selectedVerts D sel => z.1.1) hpx.symm
        simpa [par2, dite_eq_right hx_ne] using this
      rw [← matGet_eq_finDist, hy_eq]
      exact (hpar2_spec x.1.1 (mem_selectedVerts.mp x.2) hx_ne).2.2
    · have hy_ne : y.1.1 ≠ root := fun h => hxy.1 (by
        rw [← hpy]; simp only [par2, r0, h, ↓reduceDIte]; exact (Subtype.ext (Fin.ext h)).symm)
      have hx_eq : x.1.1 = gbstParent2 tbl sel root y.1.1 := by
        have := congrArg (fun z : selectedVerts D sel => z.1.1) hpy.symm
        simpa [par2, dite_eq_right hy_ne] using this
      have hsym : matGet D x.1.1 y.1.1 = matGet D y.1.1 x.1.1 :=
        h2inst.dist_ok.symm x.1.1 x.1.2 y.1.1 y.1.2
      rw [← matGet_eq_finDist, hsym, hx_eq]
      exact (hpar2_spec y.1.1 (mem_selectedVerts.mp y.2) hy_ne).2.2

/-- **Theorem 5 (`\label{2GBST-thr}`, `main.tex:307-310`)**: There exists a uniform multi-tape
Turing-machine polynomial-time (`ComputableInPolyTime`) $3$-approximation algorithm for the metric
$2$-generalized bottleneck spanning tree problem on encoded metric instances. -/
theorem exists_polytime_twoGBST_approx :
    ∃ A : List (List ℕ) × List (List ℕ) → List ℕ × List (ℕ × ℕ),
      ComputableInPolyTime A encGBSTInstance encGBSTOutput ∧
      ∀ D clusters, 0 < D.length → IsEncodedMetricTwoGBSTInstance D clusters →
        IsFeasibleEncodedGBST D clusters (A (D, clusters)).1 (A (D, clusters)).2 ∧
        ∀ verts edges, IsFeasibleEncodedGBST D clusters verts edges →
          graphBottleneckNat D (edgeListGraph D (A (D, clusters)).1 (A (D, clusters)).2) ≤
            3 * graphBottleneckNat D (edgeListGraph D verts edges) := by
  refine ⟨polyTwoGBSTApprox, computableInPolyTime_polyTwoGBSTApprox,
    fun D clusters hpos hinst => ?_⟩
  obtain ⟨hfeas, hle⟩ := gbstPhase2_spec hinst hpos
  have hwstar := (gbstPhase1_spec hinst hpos).2.2.2.2.2.2.2.2
  exact ⟨hfeas, fun verts edges hopt => hle.trans (Nat.mul_le_mul_left 3 (hwstar verts edges hopt))⟩

end Papers.arxiv_2111_05780

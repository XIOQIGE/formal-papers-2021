module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.SequenceHashTree
public import Papers.arxiv_2106_01595.AVLMap

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Right-to-Left Online Construction of String CPH (Theorem 1)

This module formalizes Algorithm 1 and **Theorem 1 (`lem:construction_cph_string`,
`main.tex:669-794`)**:

* `StringCPHState`, `nodePath`, `climbRslink`, `stringCPHStep`, `buildStringCPH`: executable
  right-to-left online construction of `CPH(S[i..])` for decreasing `i = n - 1, ..., 0`, pairing
  `onlinePDStep` (`OnlinePD`) with reversed suffix links stored in `AVLNatMap` (`AVLMap`).
* `buildStringCPH_spec` (**Theorem 1**): proves exact node-by-node agreement with `cph S`,
  exact reversed-suffix-link invariant, sharp climb sum `totalClimb ≤ 2 * S.length` (repairing
  the sign slip in `main.tex:784`), step bound `O(n log σ_S)`, and space bound `O(n)`.
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.DataStructure

section StringCPHConstruction

variable {α : Type*} [LinearOrder α]

/-- State of Algorithm 1 after processing suffixes `S[pos..], ..., S[n-1..]`.
Node `0` is the root `[]`; nodes `1, ..., n - pos` are stored in insertion order.
No path strings are stored; only `parent`, `depth`, `edgeLabel`, and per-node reversed suffix
link AVL maps (`rsl`) are maintained in `O(n)` total space. -/
structure StringCPHState where
  /-- Current suffix start index `pos ≤ S.length`. -/
  pos : ℕ
  /-- Parent node ID (`parent[0] = 0`). -/
  parent : List ℕ
  /-- Node depth (`depth[0] = 0`). -/
  depth : List ℕ
  /-- Incoming edge label (`edgeLabel[0] = 0`). -/
  edgeLabel : List ℕ
  /-- Per-node reversed suffix link AVL dictionary (`a ↦ targetNodeId`). -/
  rsl : List AVLNatMap
  /-- ID of the most recently inserted node `u(pos)` (`0` when `pos = S.length`). -/
  lastNode : ℕ
  /-- Online PD state (`OnlinePD.lean`) for suffix `S[pos..]`. -/
  pdState : OnlinePDState
  /-- Total elementary steps charged across all iterations. -/
  steps : ℕ
  /-- Cumulative climb distance `∑ d_i` across all iterations. -/
  totalClimb : ℕ

/-- Total space used by `StringCPHState` (arrays + total AVL nodes + online PD space). -/
def StringCPHState.space (st : StringCPHState) : ℕ :=
  st.parent.length + st.depth.length + st.edgeLabel.length + st.rsl.length +
    (st.rsl.map AVLTree.numNodes).sum + st.pdState.pdArr.length + st.pdState.maxWorkSpace

/-- Pure mathematical projection: path string of node `u` reconstructed by climbing `parent`
using `fuel` steps (`fuel = depth[u]`). Never stored by the algorithm. -/
def nodePathAux (parent edgeLabel : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, u =>
    if u = 0 then []
    else nodePathAux parent edgeLabel fuel (parent.getD u 0) ++ [edgeLabel.getD u 0]

/-- Path string of node `u` in a tree represented by `(parent, depth, edgeLabel)`. -/
def nodePath (parent depth edgeLabel : List ℕ) (u : ℕ) : List ℕ :=
  nodePathAux parent edgeLabel (depth.getD u 0) u

/-- Helper: `nodePathAux` is independent of appending new nodes at the end of `parent`/`edgeLabel`
as long as all ancestor IDs stay `< parent.length`. -/
theorem nodePathAux_append {parent edgeLabel pAdd eAdd : List ℕ}
    (hclosed : ∀ u < parent.length, parent.getD u 0 < parent.length)
    (heqLen : parent.length = edgeLabel.length) :
    ∀ fuel u, u < parent.length →
      nodePathAux (parent ++ pAdd) (edgeLabel ++ eAdd) fuel u =
        nodePathAux parent edgeLabel fuel u
  | 0, _, _ => rfl
  | fuel + 1, u, hu => by
    unfold nodePathAux
    split_ifs with hu0
    · rfl
    · have hp_eq : (parent ++ pAdd).getD u 0 = parent.getD u 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]
      have he_eq : (edgeLabel ++ eAdd).getD u 0 = edgeLabel.getD u 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (heqLen ▸ hu)]
      rw [hp_eq, he_eq, nodePathAux_append hclosed heqLen fuel _ (hclosed u hu)]

/-- Helper: `nodePath` satisfies the parent-append recurrence when `depth` matches. -/
theorem nodePath_eq_parent_append {parent depth edgeLabel : List ℕ} {u : ℕ}
    (hu0 : u ≠ 0) (hd : depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1) :
    nodePath parent depth edgeLabel u =
      nodePath parent depth edgeLabel (parent.getD u 0) ++ [edgeLabel.getD u 0] := by
  unfold nodePath
  rw [hd, nodePathAux]
  simp only [hu0, ↓reduceIte]

/-- Root node `0` always has empty `nodePath`. -/
theorem nodePath_zero (parent depth edgeLabel : List ℕ) :
    nodePath parent depth edgeLabel 0 = [] := by
  unfold nodePath
  cases depth.getD 0 0 with
  | zero => rfl
  | succ _ => simp [nodePathAux]

/-- `nodePath` is preserved on existing nodes when appending to `(parent, depth, edgeLabel)`. -/
theorem nodePath_append_of_closed {parent depth edgeLabel pAdd dAdd eAdd : List ℕ}
    (hclosed : ∀ u < parent.length, parent.getD u 0 < parent.length)
    (heqD : depth.length = parent.length) (heqE : parent.length = edgeLabel.length)
    {u : ℕ} (hu : u < parent.length) :
    nodePath (parent ++ pAdd) (depth ++ dAdd) (edgeLabel ++ eAdd) u =
      nodePath parent depth edgeLabel u := by
  unfold nodePath
  have hd : (depth ++ dAdd).getD u 0 = depth.getD u 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (heqD.symm ▸ hu)]
  rw [hd]
  exact nodePathAux_append hclosed heqE _ u hu

/-- Climbing loop of Algorithm 1 (`main.tex:687-695`): climbs from `cur` toward root `0`,
tracking `vHat` (child of `cur` on path to `u(i+1)`), trimming `popRev`, and querying
`avlMapLookup rsl[cur] a`. Returns `(vHat, vNode, pNode, a, climbSteps, workSteps)`. -/
def climbRslink (parent depth : List ℕ) (rsl : List AVLNatMap) (i : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, vHat, cur, _, cnt => (vHat, cur, 0, cnt, 1, 1)
  | fuel + 1, vHat, cur, popRev, cnt =>
    let dCur := depth.getD cur 0
    let (popRev', a, trimSt) := trimPopRev (i + dCur) popRev cnt
    let tCur := rsl.getD cur .nil
    let lookSt := avlMapLookupSteps tCur a
    match avlMapLookup tCur a with
    | some pNode => (vHat, cur, pNode, a, 1, trimSt + lookSt)
    | none =>
      if cur = 0 then (vHat, 0, 0, a, 1, trimSt + lookSt)
      else
        let (vH, vN, pN, aOut, cDist, wSt) :=
          climbRslink parent depth rsl i fuel cur (parent.getD cur 0) popRev' a
        (vH, vN, pN, aOut, cDist + 1, trimSt + lookSt + wSt)

/-- Initial state of Algorithm 1 at `pos = S.length` with only the root node `0`. -/
def stringCPHInit (S : List α) : StringCPHState :=
  { pos := S.length
    parent := [0]
    depth := [0]
    edgeLabel := [0]
    rsl := [.nil]
    lastNode := 0
    pdState := onlinePDInit S
    steps := 1
    totalClimb := 0 }

/-- Single right-to-left iteration of Algorithm 1 processing suffix `S[i..]` (`i < S.length`). -/
def stringCPHStep (S : List α) (st : StringCPHState) (i : ℕ) : StringCPHState :=
  if hi : i < S.length then
    let pdSt' := onlinePDStep S st.pdState i
    let newId := st.parent.length
    if st.lastNode = 0 then
      let rsl0 := st.rsl.getD 0 .nil
      let insSt := avlMapInsertSteps rsl0 0 newId
      let rsl' := (st.rsl.set 0 (avlMapInsert rsl0 0 newId)) ++ [.nil]
      { pos := i
        parent := st.parent ++ [0]
        depth := st.depth ++ [1]
        edgeLabel := st.edgeLabel ++ [0]
        rsl := rsl'
        lastNode := newId
        pdState := pdSt'
        steps := st.steps + insSt + 2
        totalClimb := st.totalClimb }
    else
      let popped := (popZerosLE S S[i] st.pdState.zeros).1
      let popRev := popped.reverse
      let revSt := popped.length + 1
      let startCur := st.parent.getD st.lastNode 0
      let fuel := st.depth.getD st.lastNode 0
      let (vHat, _, pNode, a, climbDist, climbWork) :=
        climbRslink st.parent st.depth st.rsl i fuel st.lastNode startCur popRev popped.length
      let pDepth := st.depth.getD pNode 0
      let edgeLab := pdSt'.pdArr.getD (i + pDepth) 0
      let b := if 1 ≤ pDepth ∧ edgeLab = pDepth then a + 1 else a
      let rslVH := st.rsl.getD vHat .nil
      let insSt := avlMapInsertSteps rslVH b newId
      let rsl' := (st.rsl.set vHat (avlMapInsert rslVH b newId)) ++ [.nil]
      { pos := i
        parent := st.parent ++ [pNode]
        depth := st.depth ++ [pDepth + 1]
        edgeLabel := st.edgeLabel ++ [edgeLab]
        rsl := rsl'
        lastNode := newId
        pdState := pdSt'
        steps := st.steps + revSt + climbWork + insSt + 2
        totalClimb := st.totalClimb + climbDist }
  else st

/-- Run `stringCPHStep` for `k - 1, k - 2, ..., 0`. -/
def stringCPHRunFrom (S : List α) : ℕ → StringCPHState → StringCPHState
  | 0, st => st
  | k + 1, st => stringCPHRunFrom S k (stringCPHStep S st k)

/-- Full right-to-left online construction of `CPH(S)` (Algorithm 1, `main.tex:669-704`). -/
def buildStringCPH (S : List α) : StringCPHState :=
  stringCPHRunFrom S S.length (stringCPHInit S)

/-- Per-step logarithmic lookup bound `L(S) = 2 * Nat.log 2 (alphabetSize S + 2) + 1`. -/
def rslLogBound (S : List α) : ℕ :=
  2 * Nat.log 2 (alphabetSize S + 2) + 1

/-- Explicit formula for `rslLogBound`. -/
theorem rslLogBound_eq (S : List α) :
    rslLogBound S = 2 * Nat.log 2 (alphabetSize S + 2) + 1 := by rfl

/-- Complete invariant maintained by Algorithm 1 at suffix position `st.pos ≤ S.length`. -/
@[expose] def StringCPHInv (S : List α) (st : StringCPHState) : Prop :=
  st.pos ≤ S.length ∧
  st.parent.length = S.length - st.pos + 1 ∧
  st.depth.length = S.length - st.pos + 1 ∧
  st.edgeLabel.length = S.length - st.pos + 1 ∧
  st.rsl.length = S.length - st.pos + 1 ∧
  st.lastNode = S.length - st.pos ∧
  st.parent.getD 0 0 = 0 ∧
  st.depth.getD 0 0 = 0 ∧
  (∀ u ≤ S.length - st.pos, st.parent.getD u 0 ≤ S.length - st.pos ∧
    (u ≠ 0 → st.parent.getD u 0 < u)) ∧
  (∀ u ≤ S.length - st.pos, u ≠ 0 →
    st.depth.getD u 0 = st.depth.getD (st.parent.getD u 0) 0 + 1) ∧
  (∀ u ≤ S.length - st.pos, nodePath st.parent st.depth st.edgeLabel u =
    (cph (S.drop st.pos)).getD u []) ∧
  (∀ u ≤ S.length - st.pos,
    st.depth.getD u 0 = (nodePath st.parent st.depth st.edgeLabel u).length) ∧
  (∀ v ≤ S.length - st.pos,
    (st.rsl.getD v .nil).Valid ∧ AVLNatMap.Functional (st.rsl.getD v .nil)) ∧
  (∀ v ≤ S.length - st.pos, ∀ a u, avlMapLookup (st.rsl.getD v .nil) a = some u ↔
    1 ≤ u ∧ u ≤ S.length - st.pos ∧
      IsRslink (nodePath st.parent st.depth st.edgeLabel v) a
        (nodePath st.parent st.depth st.edgeLabel u)) ∧
  (st.rsl.map AVLTree.numNodes).sum = S.length - st.pos ∧
  OnlinePDInv S st.pdState ∧
  st.pdState.pos = st.pos ∧
  st.totalClimb + st.depth.getD st.lastNode 0 ≤ 2 * (S.length - st.pos) ∧
  st.steps + 2 * st.pdState.zeros.length ≤
    st.totalClimb * (rslLogBound S + 1) + (S.length - st.pos) * (rslLogBound S + 6) + 1

/-- Helper: sum of `numNodes` after `set idx (avlMapInsert ...)` and `++ [.nil]`. -/
private theorem sum_map_numNodes_set_append (rsl : List AVLNatMap) {idx : ℕ}
    (hidx : idx < rsl.length) (t' : AVLNatMap)
    (hnn : t'.numNodes = (rsl.getD idx .nil).numNodes + 1) :
    ((rsl.set idx t' ++ [(AVLTree.nil : AVLNatMap)]).map AVLTree.numNodes).sum =
      (rsl.map AVLTree.numNodes).sum + 1 := by
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    AVLTree.numNodes_nil, Nat.add_zero]
  have hget : rsl.getD idx .nil = rsl[idx] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  rw [hget] at hnn
  have hmap_set : (rsl.set idx t').map AVLTree.numNodes =
      (rsl.map AVLTree.numNodes).set idx t'.numNodes := List.map_set
  rw [hmap_set]
  have hsum_set : ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length) (v : ℕ),
      (l.set k (l[k] + v)).sum = l.sum + v := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons x xs ih =>
      intro k hk v
      cases k with
      | zero => simp; omega
      | succ k' =>
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
        rw [ih k' (by simpa using hk) v]
        omega
  have hidx' : idx < (rsl.map AVLTree.numNodes).length := by simpa using hidx
  have hval : (rsl.map AVLTree.numNodes)[idx]'hidx' = (rsl[idx]).numNodes := by simp
  rw [hnn, ← hval]
  exact hsum_set (rsl.map AVLTree.numNodes) idx hidx' 1

/-- Helper: every `rsl[v]` in `StringCPHInv` has `elements.card ≤ alphabetSize S + 1`. -/
theorem rsl_card_le_alphabetSize_add_one {S : List α} {st : StringCPHState}
    (hinv : StringCPHInv S st) {v : ℕ} (hv : v ≤ S.length - st.pos) :
    (st.rsl.getD v .nil).elements.card ≤ alphabetSize S + 1 := by
  obtain ⟨hpos, _, _, _, _, _, _, _, _, _, hpath, _, hvalid, hlookup, _, _, _, _, _⟩ := hinv
  obtain ⟨hval, hfun⟩ := hvalid v hv
  refine card_elements_le_of_key_le hfun fun p hp => ?_
  have hpos2 := hfun.1 p hp
  set a := (ofLex p).1
  set u := (ofLex p).2 - 1
  have hp_eq : p = toLex (a, u + 1) := by
    apply Equiv.injective ofLex
    apply Prod.ext (by simp [a]) (by simp [u]; omega)
  have hmem : toLex (a, u + 1) ∈ (st.rsl.getD v .nil).elements := hp_eq ▸ hp
  have hlk := (avlMapLookup_eq_some_iff hval hfun a u).mpr hmem
  obtain ⟨_, hu_le, hrs⟩ := (hlookup v hv a u).mp hlk
  have hu_mem : nodePath st.parent st.depth st.edgeLabel u ∈ cph (S.drop st.pos) := by
    rw [hpath u hu_le, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_cph, List.length_drop]; omega), Option.getD_some]
    exact List.getElem_mem _
  exact (rslink_label_le_alphabetSize (S.drop st.pos) hu_mem hrs).trans (alphabetSize_drop_le S _)

/-- Helper: `cphNode (S.drop i) 0 ∉ cph (S.drop (i + 1))` and its `dropLast` lies in
`cph (S.drop (i + 1))`. -/
private theorem cphNode_drop_fresh {S : List α} {i : ℕ} (hi : i < S.length) :
    cphNode (S.drop i) 0 ∉ cph (S.drop (i + 1)) ∧
    (cphNode (S.drop i) 0).dropLast ∈ cph (S.drop (i + 1)) := by
  have hdrop_i : S.drop i = S[i] :: S.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h0 : cphNode (S.drop i) 0 =
      shortestFreshPrefix (cph (S.drop (i + 1))) (pd (S.drop i)) := by
    simp only [hdrop_i, cphNode_cons_zero]
  have hne : pd (S.drop i) ≠ [] := by
    intro h; have := congrArg List.length h
    rw [length_pd, List.length_drop, List.length_nil] at this; omega
  have hnot : pd (S.drop i) ∉ cph (S.drop (i + 1)) := by
    intro hm
    obtain ⟨j, _, hpd_eq⟩ := mem_cph_exists_substring (S.drop (i + 1)) hm
    have hlen := congrArg List.length hpd_eq
    simp only [length_pd, List.length_take, List.length_drop] at hlen
    omega
  rw [h0]
  exact ⟨(shortestFreshPrefix_spec hne hnot).2.2.1,
    shortestFreshPrefix_dropLast_mem (nil_mem_cph _) hne hnot⟩

/-- Helper specification for `climbRslink`: starting at any ancestor `cur` of `u(i+1)`
with child `vHat` (`parent[vHat] = cur`) where `cur` is at least as deep as `slink (p(i))`,
`climbRslink` stops at `slink (p(i))` and returns `vHat = slink (u(i))`, `pNode = p(i)`, exact
`a = |F_{p(i)}|`, exact `climbDist`, and bounded work steps. -/
private theorem climbRslink_spec {S : List α} {st : StringCPHState}
    (hinv : StringCPHInv S st) {i : ℕ} (hi : i < S.length) (hpos : st.pos = i + 1)
    (hm_pos : 1 ≤ S.length - st.pos) :
    let m := S.length - st.pos
    let popped := (popZerosLE S S[i] st.pdState.zeros).1
    ∀ (fuel vHat cur : ℕ) (popRev : List ℕ) (cnt : ℕ),
      vHat ≤ m → cur ≤ m →
      vHat ≠ 0 → st.parent.getD vHat 0 = cur →
      st.depth.getD cur 0 < fuel →
      nodePath st.parent st.depth st.edgeLabel vHat <+: cphNode (S.drop (i + 1)) 0 →
      (cphNode (S.drop i) 0).length ≤ st.depth.getD cur 0 + 2 →
      (∃ B, st.depth.getD cur 0 ≤ B ∧
        popRev = popped.reverse.filter (fun z => decide (z ≤ i + B))) →
      cnt = popRev.length →
      let res := climbRslink st.parent st.depth st.rsl i fuel vHat cur popRev cnt
      let vH := res.1; let vN := res.2.1; let pN := res.2.2.1
      let a := res.2.2.2.1; let cDist := res.2.2.2.2.1; let wSt := res.2.2.2.2.2
      vH ≤ m ∧ vN ≤ m ∧ pN ≤ m ∧
      nodePath st.parent st.depth st.edgeLabel vH = slink (cphNode (S.drop i) 0) ∧
      nodePath st.parent st.depth st.edgeLabel pN = (cphNode (S.drop i) 0).dropLast ∧
      a = (frontPointers (cphNode (S.drop i) 0).dropLast).length ∧
      cDist + (cphNode (S.drop i) 0).length = st.depth.getD cur 0 + 3 ∧
      wSt + (popped.filter fun z => decide (z ≤ i + st.depth.getD vN 0)).length ≤
        cDist * (rslLogBound S + 1) + popRev.length := by
  intro m popped fuel
  have hinv_copy := hinv
  obtain ⟨_, hplen, hdlen, helen, hrlen, hlast, hp0, hd0, hpar_b, hdep_succ, hpath, hdep_len,
    hvalid_rsl, hlookup, _, hpdInv, hpdPos, _, _⟩ := hinv
  have hdrop_i : S.drop i = S[i] :: S.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hzeros_i1 : st.pdState.zeros = (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)) := by
    have := hpdInv.2.1; rwa [hpdPos, hpos] at this
  have hpop_pw : popped.Pairwise (· < ·) :=
    (popZerosLE_of_zeroPositions S hi st.pdState.zeros hzeros_i1).1
  have hpopRev_pw : popped.reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (hpop_pw.imp fun h => h)
  have hdrop1_ne : S.drop (i + 1) ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega
  obtain ⟨dChar, T', hdrop1_eq⟩ := List.exists_cons_of_ne_nil hdrop1_ne
  set uNew := cphNode (S.drop i) 0
  set uPrev := cphNode (S.drop (i + 1)) 0
  have huNew_spec := cphNode_spec (S.drop i) (i := 0) (by rw [List.length_drop]; omega)
  have huNew_pref : uNew <+: pd (S.drop i) := by simpa using huNew_spec.2.2
  have huNew_take : uNew = (pd (S.drop i)).take uNew.length := by
    obtain ⟨r, hr⟩ := huNew_pref; rw [← hr, List.take_left]
  obtain ⟨huNew_not_old, huNew_par_mem⟩ := cphNode_drop_fresh hi
  change uNew ∉ cph (S.drop (i + 1)) at huNew_not_old
  change uNew.dropLast ∈ cph (S.drop (i + 1)) at huNew_par_mem
  have huNew_len_ge2 : 2 ≤ uNew.length := by
    have h0_mem : [0] ∈ cph (S.drop (i + 1)) := zero_mem_cph_of_ne_nil hdrop1_ne
    by_contra hlt2
    have hpos1 : 0 < uNew.length := List.length_pos_iff.mpr huNew_spec.2.1
    have hlen1 : uNew.length = 1 := by omega
    have hu0 : uNew = [0] := by
      apply List.ext_getElem (by simp [hlen1])
      intro k hk₁ _
      have hk0 : k = 0 := by omega
      subst hk0
      have hget : uNew[0]'hk₁ = ((pd (S.drop i)).take uNew.length)[0]'(by
          rw [List.length_take, length_pd, List.length_drop]; omega) := by
        simp only [← huNew_take]
      rw [hget, List.getElem_take, getElem_pd, pdAt_zero]; rfl
    exact huNew_not_old (by rwa [hu0])
  have hsl_pref : slink uNew <+: uPrev := by
    have h1 := slink_cphNode_cons_prefix S[i] dChar T'
    simpa [uNew, uPrev, hdrop_i, hdrop1_eq] using h1
  have huPrev_pref : uPrev <+: pd (S.drop (i + 1)) := by
    simpa using (cphNode_spec (S.drop (i + 1)) (i := 0) (by rw [List.length_drop]; omega)).2.2
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ hfuel _ _ _ _
    omega
  | succ fuel ih =>
    intro vHat cur popRev cnt hvH hcur hvH_ne hpvH hfuel hvH_pref hlen_le hpopRev_ex hcnt
    obtain ⟨B, hB_ge, hpopRev⟩ := hpopRev_ex
    have hd_vH : st.depth.getD vHat 0 = st.depth.getD cur 0 + 1 := by
      rw [hdep_succ vHat hvH hvH_ne, hpvH]
    have hcur_len : (nodePath st.parent st.depth st.edgeLabel cur).length =
        st.depth.getD cur 0 := (hdep_len cur hcur).symm
    have hcur_pref_vH : nodePath st.parent st.depth st.edgeLabel cur <+:
        nodePath st.parent st.depth st.edgeLabel vHat := by
      rw [nodePath_eq_parent_append hvH_ne (by rw [hpvH]; exact hd_vH), hpvH]
      exact List.prefix_append _ _
    have hcur_pref_prev : nodePath st.parent st.depth st.edgeLabel cur <+: uPrev :=
      hcur_pref_vH.trans hvH_pref
    have hcur_pref_pd1 : nodePath st.parent st.depth st.edgeLabel cur <+: pd (S.drop (i + 1)) :=
      hcur_pref_prev.trans huPrev_pref
    have hd_lt_len : i + st.depth.getD cur 0 < S.length := by
      have hl := hcur_pref_pd1.length_le
      rw [hcur_len, length_pd, List.length_drop] at hl; omega
    have hpw_cur : popRev.Pairwise (· > ·) := by
      rw [hpopRev]; exact hpopRev_pw.filter _
    rcases htr : trimPopRev (i + st.depth.getD cur 0) popRev cnt with ⟨popRev', aCur, trimSt⟩
    have htrim_spec := trimPopRev_spec (i + st.depth.getD cur 0) popRev cnt hpw_cur hcnt
    rw [htr] at htrim_spec
    dsimp only at htrim_spec
    obtain ⟨htrim_f, htrim_len, htrim_st⟩ := htrim_spec
    have htrim_eq_pop : popRev' =
        popped.reverse.filter (fun z => decide (z ≤ i + st.depth.getD cur 0)) := by
      rw [htrim_f, hpopRev, List.filter_filter]
      apply List.filter_congr
      intro z _
      by_cases h1 : z ≤ i + st.depth.getD cur 0
      · have h2 : z ≤ i + B := by omega
        simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_true]
      · simp only [decide_eq_false h1, Bool.false_and]
    have hfilt_len_eq : popRev'.length =
        (popped.filter fun z => decide (z ≤ i + st.depth.getD cur 0)).length := by
      rw [htrim_eq_pop, List.filter_reverse, List.length_reverse]
    have ha_eq : aCur =
        (frontPointers ((pd (S.drop i)).take (st.depth.getD cur 0 + 1))).length := by
      rw [htrim_len, hfilt_len_eq]
      exact (frontPointers_take_eq_popped_filter S hi st.pdState.zeros hzeros_i1
        (st.depth.getD cur 0) hd_lt_len).symm
    have hcur_path_eq : nodePath st.parent st.depth st.edgeLabel cur =
        (pd (S.drop (i + 1))).take (st.depth.getD cur 0) := by
      obtain ⟨r, hr⟩ := hcur_pref_pd1
      rw [← hcur_len, ← hr, List.take_left]
    have hsl_take : slink ((pd (S.drop i)).take (st.depth.getD cur 0 + 1)) =
        nodePath st.parent st.depth st.edgeLabel cur := by
      rw [slink_take, hdrop_i, slink_pd_cons, hcur_path_eq]
    have hlook_bound : avlMapLookupSteps (st.rsl.getD cur .nil) aCur ≤ rslLogBound S := by
      have hcard := rsl_card_le_alphabetSize_add_one hinv_copy hcur
      have hlog := avlMapLookupSteps_le (hvalid_rsl cur hcur).1 aCur
      have hmono : Nat.log 2 ((st.rsl.getD cur .nil).elements.card + 1) ≤
          Nat.log 2 (alphabetSize S + 2) := Nat.log_mono_right (by omega)
      unfold rslLogBound; omega
    dsimp only
    rw [climbRslink]
    dsimp only
    rw [htr]
    rcases Nat.eq_or_lt_of_le hlen_le with hmatch | hgt
    · -- Exact hit: `depth[cur] = uNew.length - 2`
      have hpar_eq : (pd (S.drop i)).take (st.depth.getD cur 0 + 1) = uNew.dropLast := by
        rw [List.dropLast_eq_take]
        conv_rhs => arg 2; rw [huNew_take]
        rw [List.take_take, Nat.min_eq_left (by omega)]
        congr 1; omega
      have hex_p : ∃ pNode, pNode ≤ m ∧
          nodePath st.parent st.depth st.edgeLabel pNode = uNew.dropLast := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem huNew_par_mem
        rw [length_cph, List.length_drop] at hk
        refine ⟨k, by omega, ?_⟩
        rw [hpath k (by omega), hpos, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_cph, List.length_drop]; omega),
          Option.getD_some, hget]
      obtain ⟨pNode, hpNode_le, hpNode_eq⟩ := hex_p
      have hpNode_ge1 : 1 ≤ pNode := by
        by_contra h0
        have hp0' : pNode = 0 := by omega
        subst hp0'
        have hlen0 : (nodePath st.parent st.depth st.edgeLabel 0).length = 0 := by
          rw [← hdep_len 0 (Nat.zero_le _), hd0]
        rw [hpNode_eq, List.length_dropLast] at hlen0; omega
      have hrs_p : IsRslink (nodePath st.parent st.depth st.edgeLabel cur) aCur
          (nodePath st.parent st.depth st.edgeLabel pNode) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hpNode_eq]; exact List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
        · rw [hpNode_eq, ← hpar_eq, hsl_take]
        · rw [hpNode_eq, ← hpar_eq, ha_eq]
      have hlk_some : avlMapLookup (st.rsl.getD cur .nil) aCur = some pNode :=
        (hlookup cur hcur aCur pNode).mpr ⟨hpNode_ge1, hpNode_le, hrs_p⟩
      have hvH_eq : nodePath st.parent st.depth st.edgeLabel vHat = slink uNew := by
        have hlen_vH : (nodePath st.parent st.depth st.edgeLabel vHat).length =
            (slink uNew).length := by
          rw [← hdep_len vHat hvH, hd_vH, length_slink]; omega
        obtain ⟨r1, hr1⟩ := hvH_pref
        obtain ⟨r2, hr2⟩ := hsl_pref
        have h1 : nodePath st.parent st.depth st.edgeLabel vHat =
            uPrev.take (slink uNew).length := by rw [← hlen_vH, ← hr1, List.take_left]
        have h2 : slink uNew = uPrev.take (slink uNew).length := by rw [← hr2, List.take_left]
        exact h1.trans h2.symm
      simp only [hlk_some]
      refine ⟨hvH, hcur, hpNode_le, hvH_eq, hpNode_eq, by rw [ha_eq, hpar_eq], by omega, ?_⟩
      rw [Nat.one_mul, ← hfilt_len_eq]
      omega
    · -- Strictly too deep: `avlMapLookup` MUST return `none`!
      have hlk_none : avlMapLookup (st.rsl.getD cur .nil) aCur = none := by
        cases hres : avlMapLookup (st.rsl.getD cur .nil) aCur with
        | none => rfl
        | some qNode =>
          exfalso
          obtain ⟨hq1, hq_le, hq_rs⟩ := (hlookup cur hcur aCur qNode).mp hres
          have hq_mem : nodePath st.parent st.depth st.edgeLabel qNode ∈ cph (S.drop (i + 1)) := by
            rw [hpath qNode hq_le, hpos, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [length_cph, List.length_drop]; omega),
              Option.getD_some]
            exact List.getElem_mem _
          set cand := (pd (S.drop i)).take (st.depth.getD cur 0 + 1)
          have hcand_pd : cand = pd ((S.drop i).take (st.depth.getD cur 0 + 1)) :=
            (pd_take _ _).symm
          have hcand_ne : (S.drop i).take (st.depth.getD cur 0 + 1) ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, List.length_drop, List.length_nil] at this; omega
          obtain ⟨j₀, _, hq_pd⟩ := mem_cph_exists_substring (S.drop (i + 1)) hq_mem
          have hq_ne : ((S.drop (i + 1)).drop j₀).take
              (nodePath st.parent st.depth st.edgeLabel qNode).length ≠ [] := by
            intro h; rw [h, pd_nil] at hq_pd; exact hq_rs.1 hq_pd
          have heq1 := pd_eq_prependPD_slink _ hcand_ne
          have heq2 := pd_eq_prependPD_slink _ hq_ne
          rw [← hcand_pd, hsl_take, ← ha_eq] at heq1
          rw [← hq_pd, hq_rs.2.1, hq_rs.2.2] at heq2
          have hcand_eq_q : cand = nodePath st.parent st.depth st.edgeLabel qNode :=
            heq1.trans heq2.symm
          have huNew_pref_cand : uNew <+: cand := by
            have htk : (pd (S.drop i)).take uNew.length =
                ((pd (S.drop i)).take (st.depth.getD cur 0 + 1)).take uNew.length := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [huNew_take, htk]
            exact List.take_prefix _ _
          exact huNew_not_old
            (cph_prefix_closed (S.drop (i + 1)) hq_mem (hcand_eq_q ▸ huNew_pref_cand))
      have hcur_ne0 : cur ≠ 0 := by
        intro h0; subst h0; rw [hd0] at hgt; omega
      have hpcur_le : st.parent.getD cur 0 ≤ m := (hpar_b cur hcur).1
      have hd_cur : st.depth.getD cur 0 = st.depth.getD (st.parent.getD cur 0) 0 + 1 :=
        hdep_succ cur hcur hcur_ne0
      have hih := ih cur (st.parent.getD cur 0) popRev' aCur hcur hpcur_le hcur_ne0 rfl
        (by omega) hcur_pref_prev (by omega) ⟨st.depth.getD cur 0, by omega, htrim_eq_pop⟩ htrim_len
      simp only [hlk_none, hcur_ne0, ↓reduceIte]
      rcases hrec : climbRslink st.parent st.depth st.rsl i fuel cur (st.parent.getD cur 0)
          popRev' aCur with ⟨vH, vN, pN, aOut, cDist, wSt⟩
      rw [hrec] at hih
      dsimp only at hih
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hih
      refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
      · change cDist + 1 + uNew.length = st.depth.getD cur 0 + 3
        change cDist + uNew.length = st.depth.getD (st.parent.getD cur 0) 0 + 3 at h7
        omega
      have hmul : (cDist + 1) * (rslLogBound S + 1) =
          cDist * (rslLogBound S + 1) + (rslLogBound S + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      change trimSt + avlMapLookupSteps (st.rsl.getD cur .nil) aCur + wSt +
          (popped.filter fun z => decide (z ≤ i + st.depth.getD vN 0)).length ≤
        (cDist + 1) * (rslLogBound S + 1) + popRev.length
      omega

/-- Initial state satisfies `StringCPHInv S`. -/
theorem stringCPHInv_init (S : List α) : StringCPHInv S (stringCPHInit S) := by
  unfold StringCPHInv
  have hm : S.length - (stringCPHInit S).pos = 0 := by simp [stringCPHInit]
  rw [hm]
  refine ⟨le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    onlinePDInv_init S, by simp [stringCPHInit], ?_, ?_⟩
  · intro u hu
    have hu0 : u = 0 := Nat.le_zero.mp hu
    subst hu0
    exact ⟨le_refl 0, fun h => absurd rfl h⟩
  · intro u hu hne; omega
  · intro u hu
    have hu0 : u = 0 := Nat.le_zero.mp hu
    subst hu0
    simp [stringCPHInit, nodePath, nodePathAux]
  · intro u hu
    have hu0 : u = 0 := Nat.le_zero.mp hu
    subst hu0
    simp [stringCPHInit, nodePath, nodePathAux]
  · intro v hv
    have hv0 : v = 0 := Nat.le_zero.mp hv
    subst hv0
    exact ⟨avlMap_valid_nil, avlMap_functional_nil⟩
  · intro v hv a u
    have hv0 : v = 0 := Nat.le_zero.mp hv
    subst hv0
    simp only [stringCPHInit, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    rw [avlMapLookup_eq_some_iff avlMap_valid_nil avlMap_functional_nil]
    simp only [AVLTree.elements_nil, Finset.notMem_empty, false_iff]
    rintro ⟨h1, h2, _⟩; omega
  · simp [stringCPHInit]
  · simp [stringCPHInit]
  · simp [stringCPHInit]

/-- Each step of Algorithm 1 preserves `StringCPHInv S`. -/
theorem stringCPHInv_step (S : List α) (st : StringCPHState) (i : ℕ)
    (hpos : st.pos = i + 1) (hi : i < S.length) (hinv : StringCPHInv S st) :
    StringCPHInv S (stringCPHStep S st i) := by
  have hinv_copy := hinv
  obtain ⟨_, hplen, hdlen, helen, hrlen, hlast, hp0, hd0, hpar_b, hdep_succ, hpath, hdep_len,
    hvalid_rsl, hlookup, hsum_rsl, hpdInv, hpdPos, hclimb_pot, hsteps_pot⟩ := hinv
  set m := S.length - st.pos
  have hpdInv' : OnlinePDInv S (onlinePDStep S st.pdState i) :=
    onlinePDInv_step S st.pdState i (hpdPos.trans hpos) hi hpdInv
  have hpdPos' : (onlinePDStep S st.pdState i).pos = i := onlinePDStep_pos S st.pdState hi
  have hdrop_i : S.drop i = S[i] :: S.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hclosed_old : ∀ u < st.parent.length, st.parent.getD u 0 < st.parent.length := by
    intro u hu; have := (hpar_b u (by omega)).1; omega
  have hpe_len : st.parent.length = st.edgeLabel.length := by omega
  have hm' : S.length - i = m + 1 := by omega
  unfold stringCPHStep
  simp only [hi, ↓reduceDIte]
  by_cases hlast0 : st.lastNode = 0 <;> simp only [hlast0, ↓reduceIte]
  · -- Base case `i = n - 1` (`m = 0`, `st.lastNode = 0`).
    have hm0 : m = 0 := by omega
    have hdrop1_nil : S.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have hdrop_sing : S.drop i = [S[i]] := by rw [hdrop_i, hdrop1_nil]
    have hpd_sing : pd [S[i]] = [0] := by
      apply List.ext_getElem (by simp)
      intro k hk₁ _
      have hk0 : k = 0 := by simpa using hk₁
      subst hk0; simp [pdAt_zero]
    have hcph_sing : cph (S.drop i) = [[], [0]] := by
      rw [hdrop_sing]; exact cph_singleton S[i]
    have hfresh0 : ∀ v', toLex (0, v' + 1) ∉ (st.rsl.getD 0 .nil).elements := by
      intro v' hmem
      have hlk := (avlMapLookup_eq_some_iff (hvalid_rsl 0 (by omega)).1
        (hvalid_rsl 0 (by omega)).2 0 v').mpr hmem
      have h1 := ((hlookup 0 (by omega) 0 v').mp hlk).1
      have h2 := ((hlookup 0 (by omega) 0 v').mp hlk).2.1
      omega
    obtain ⟨hv_rsl0', hf_rsl0', hel_rsl0', hnn_rsl0'⟩ :=
      avlMapInsert_spec (hvalid_rsl 0 (by omega)).1 (hvalid_rsl 0 (by omega)).2 (v := m + 1) hfresh0
    have hins_le : avlMapInsertSteps (st.rsl.getD 0 .nil) 0 (m + 1) ≤ rslLogBound S := by
      have hcard := rsl_card_le_alphabetSize_add_one hinv_copy (Nat.zero_le _)
      have hlog := avlMapInsertSteps_le (hvalid_rsl 0 (by omega)).1 0 (m + 1)
      have hmono : Nat.log 2 ((st.rsl.getD 0 .nil).elements.card + 1) ≤
          Nat.log 2 (alphabetSize S + 2) := Nat.log_mono_right (by omega)
      unfold rslLogBound; omega
    have hdl1 : (st.depth ++ [1]).getD 1 0 = 1 := by
      simp [List.getD_eq_getElem?_getD, hdlen, hm0]
    have hpl1 : (st.parent ++ [0]).getD 1 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hplen, hm0]
    have hel1 : (st.edgeLabel ++ [0]).getD 1 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, helen, hm0]
    have hd0' : (st.depth ++ [1]).getD 0 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using hd0
    have hp0' : (st.parent ++ [0]).getD 0 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using hp0
    have hpath_new : ∀ u ≤ 1,
        nodePath (st.parent ++ [0]) (st.depth ++ [1]) (st.edgeLabel ++ [0]) u =
          (cph (S.drop i)).getD u [] := by
      intro u hu
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · unfold nodePath
        rw [hdl1, nodePathAux]
        simp only [Nat.one_ne_zero, ↓reduceIte, nodePathAux, hel1, List.nil_append, hcph_sing]
        rfl
      · have hu0 : u = 0 := by omega
        subst hu0
        unfold nodePath
        rw [hd0', nodePathAux]
        simp [hcph_sing]
    have hr1 : (st.rsl.set 0 (avlMapInsert (st.rsl.getD 0 .nil) 0 st.parent.length) ++
        [(AVLTree.nil : AVLNatMap)]).getD 1 .nil = .nil := by
      simp [List.getD_eq_getElem?_getD, hrlen, hm0]
    have hr0 : (st.rsl.set 0 (avlMapInsert (st.rsl.getD 0 .nil) 0 st.parent.length) ++
        [(AVLTree.nil : AVLNatMap)]).getD 0 .nil =
        avlMapInsert (st.rsl.getD 0 .nil) 0 (m + 1) := by
      rw [hplen, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrlen]),
        List.getElem?_set_self (by omega)]
      rfl
    unfold StringCPHInv
    simp only [hm', hm0, Nat.zero_add]
    refine ⟨by omega, by simp [hplen, hm0], by simp [hdlen, hm0], by simp [helen, hm0],
      by simp [hrlen, hm0], by simp [hplen, hm0], hp0', hd0', ?_, ?_, hpath_new, ?_, ?_, ?_, ?_,
      hpdInv', hpdPos', ?_, ?_⟩
    · intro u hu
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · rw [hpl1]; exact ⟨by omega, fun _ => by omega⟩
      · have hu0 : u = 0 := by omega
        subst hu0
        rw [hp0']; exact ⟨by omega, fun h => absurd rfl h⟩
    · intro u hu hne
      have hu1 : u = 1 := by omega
      subst hu1
      rw [hdl1, hpl1, hd0']
    · intro u hu
      rw [hpath_new u hu]
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · rw [hdl1]; simp [hcph_sing]
      · have hu0 : u = 0 := by omega
        subst hu0
        rw [hd0']; simp [hcph_sing]
    · intro v hv
      rcases Nat.eq_or_lt_of_le hv with rfl | hlt
      · rw [hr1]; exact ⟨avlMap_valid_nil, avlMap_functional_nil⟩
      · have hv0 : v = 0 := by omega
        subst hv0
        rw [hr0]; exact ⟨hv_rsl0', hf_rsl0'⟩
    · intro v hv a u
      rcases Nat.eq_or_lt_of_le hv with rfl | hlt
      · rw [hr1, avlMapLookup_eq_some_iff avlMap_valid_nil avlMap_functional_nil]
        simp only [AVLTree.elements_nil, Finset.notMem_empty, false_iff]
        rintro ⟨hu1, hu_le, hrs⟩
        have hu_eq : u = 1 := by omega
        subst hu_eq
        have hlen_s := congrArg List.length hrs.2.1
        rw [hpath_new 1 (le_refl 1), length_slink] at hlen_s
        simp [hcph_sing] at hlen_s
      · have hv0 : v = 0 := by omega
        subst hv0
        rw [hr0, avlMapLookup_eq_some_iff hv_rsl0' hf_rsl0', hel_rsl0', Finset.mem_insert]
        have hnil_el : (st.rsl.getD 0 .nil).elements = ∅ := by
          rw [← Finset.card_eq_zero, AVLTree.card_elements (hvalid_rsl 0 (by omega)).1.ordered]
          have hget : st.rsl = [st.rsl.getD 0 .nil] := by
            cases hr : st.rsl with
            | nil => rw [hr] at hrlen; simp at hrlen
            | cons t rest =>
              have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by
                rw [hr] at hrlen; simp at hrlen; omega)
              subst hrest; simp
          rw [hget] at hsum_rsl; simpa [hm0] using hsum_rsl
        simp only [hnil_el, Finset.notMem_empty, or_false]
        have hfn : frontPointers [0] = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
          obtain ⟨hlt, hge1, _⟩ := (mem_frontPointers_iff [0] k).mp hk
          simp at hlt; omega
        constructor
        · intro heq
          have h1 := congrArg (fun p : Lex (ℕ × ℕ) => (ofLex p).1) heq
          have h2 := congrArg (fun p : Lex (ℕ × ℕ) => (ofLex p).2) heq
          simp only [ofLex_toLex] at h1 h2
          have hu1 : u = 1 := by omega
          subst h1 hu1
          refine ⟨le_refl 1, le_refl 1, ?_⟩
          rw [hpath_new 0 (by omega), hpath_new 1 (le_refl 1)]
          simp only [hcph_sing]
          refine ⟨by simp, List.eq_nil_of_length_eq_zero (by simp), by simp [hfn]⟩
        · rintro ⟨hu1, hu_le, hrs⟩
          have hu_eq : u = 1 := by omega
          subst hu_eq
          rw [hpath_new 1 (le_refl 1)] at hrs
          simp only [hcph_sing] at hrs
          have hfp0 : (frontPointers ([[], [0]].getD 1 [])).length = 0 := by
            change (frontPointers [0]).length = 0
            rw [hfn]; rfl
          have ha0 : a = 0 := hrs.2.2.symm.trans hfp0
          subst ha0; simp [hm0]
    · rw [hplen]
      have hnn := sum_map_numNodes_set_append st.rsl (idx := 0) (by omega)
        (avlMapInsert (st.rsl.getD 0 .nil) 0 (m + 1)) hnn_rsl0'
      rw [hnn, hsum_rsl, hm0]
    · rw [hplen, hm0, Nat.zero_add, hdl1]; omega
    · have hz1 : (onlinePDStep S st.pdState i).zeros.length = 1 := by
        rw [hpdInv'.2.1, hpdPos', hdrop_sing, hpd_sing, List.length_map]
        have hzp : zeroPositions [0] = [0] := by
          have h0 : 0 ∈ zeroPositions [0] := (mem_zeroPositions_iff [0] 0).mpr ⟨by simp, by simp⟩
          cases h : zeroPositions [0] with
          | nil => rw [h] at h0; simp at h0
          | cons a rest =>
            have ha0 : a = 0 := by
              have := ((mem_zeroPositions_iff [0] a).mp (h ▸ List.mem_cons_self)).1
              simp at this; omega
            have hpw := pairwise_lt_zeroPositions [0]
            rw [h, List.pairwise_cons] at hpw
            have hrest : rest = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
              have hx1 := hpw.1 x hx
              have hx2 := ((mem_zeroPositions_iff [0] x).mp
                (h ▸ List.mem_cons_of_mem a hx)).1
              simp at hx2; omega
            subst ha0 hrest; rfl
        simp [hzp]
      rw [hz1, hplen] at *
      have hmul1 : 1 * (rslLogBound S + 6) = rslLogBound S + 6 := Nat.one_mul _
      have htc0 : st.totalClimb = 0 := by omega
      have hst0 : st.steps ≤ 1 := by
        have h1 : st.steps + 2 * st.pdState.zeros.length ≤
            st.totalClimb * (rslLogBound S + 1) + 0 * (rslLogBound S + 6) + 1 := by
          simpa [hm0] using hsteps_pot
        rw [htc0, Nat.zero_mul, Nat.zero_mul] at h1
        omega
      omega
  · -- General case `i < n - 1` (`m ≥ 1`, `st.lastNode = m ≠ 0`).
    have hm_pos : 1 ≤ m := by omega
    set popped := (popZerosLE S S[i] st.pdState.zeros).1
    set popRev := popped.reverse
    set startCur := st.parent.getD st.lastNode 0
    set fuel := st.depth.getD st.lastNode 0
    have hzeros_i1 :
        st.pdState.zeros = (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)) := by
      have := hpdInv.2.1; rwa [hpdPos, hpos] at this
    obtain ⟨_, hpop_valid, hlen_app⟩ :=
      popZerosLE_of_zeroPositions S hi st.pdState.zeros hzeros_i1
    have hdrop1_ne : S.drop (i + 1) ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega
    obtain ⟨dChar, T', hdrop1_eq⟩ := List.exists_cons_of_ne_nil hdrop1_ne
    have hlast_path : nodePath st.parent st.depth st.edgeLabel st.lastNode =
        cphNode (S.drop (i + 1)) 0 := by
      rw [hpath st.lastNode (by omega), hpos, hlast, hdrop1_eq, cph_cons, cphNode_cons_zero]
      have hlenT' : (cph T').length = m := by
        rw [length_cph]; have := congrArg List.length hdrop1_eq
        rw [List.length_drop, List.length_cons] at this; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenT', Nat.sub_self]
      rfl
    have hsl_pref : slink (cphNode (S.drop i) 0) <+: cphNode (S.drop (i + 1)) 0 := by
      simpa [hdrop_i, hdrop1_eq] using slink_cphNode_cons_prefix S[i] dChar T'
    have hd_last_succ : fuel = st.depth.getD startCur 0 + 1 :=
      hdep_succ st.lastNode (by omega) hlast0
    have hlen_uNew : (cphNode (S.drop i) 0).length ≤ st.depth.getD startCur 0 + 2 := by
      have h1 := hsl_pref.length_le
      rw [length_slink, ← hlast_path, ← hdep_len st.lastNode (by omega)] at h1
      change (cphNode (S.drop i) 0).length - 1 ≤ fuel at h1
      omega
    have hpopRev_filt : popRev = popped.reverse.filter (fun z => decide (z ≤ i + S.length)) := by
      symm; apply List.filter_eq_self.mpr
      intro z hz
      rw [List.mem_reverse] at hz
      have := hpop_valid z hz
      exact decide_eq_true (by omega)
    have hstartCur_le : startCur ≤ m := (hpar_b st.lastNode (by omega)).1
    have hfuel_gt : st.depth.getD startCur 0 < fuel := by omega
    have hstartCur_le_S : st.depth.getD startCur 0 ≤ S.length := by
      have h1 : nodePath st.parent st.depth st.edgeLabel startCur <+: pd (S.drop (i + 1)) := by
        have hp_l : nodePath st.parent st.depth st.edgeLabel startCur <+:
            nodePath st.parent st.depth st.edgeLabel st.lastNode := by
          rw [nodePath_eq_parent_append hlast0 (hdep_succ st.lastNode (by omega) hlast0)]
          exact List.prefix_append _ _
        have hu_l : cphNode (S.drop (i + 1)) 0 <+: pd (S.drop (i + 1)) := by
          simpa using (cphNode_spec (S.drop (i + 1)) (i := 0) (by rw [List.length_drop]; omega)).2.2
        exact (hp_l.trans (hlast_path ▸ List.prefix_refl _)).trans hu_l
      have hl := h1.length_le
      rw [← hdep_len startCur hstartCur_le, length_pd, List.length_drop] at hl; omega
    have hclimb_all := climbRslink_spec hinv_copy hi hpos hm_pos fuel st.lastNode startCur popRev
      popped.length (by omega) hstartCur_le hlast0 rfl hfuel_gt
      (hlast_path ▸ List.prefix_refl _) hlen_uNew ⟨S.length, hstartCur_le_S, hpopRev_filt⟩
      (by simp [popRev])
    rcases hres : climbRslink st.parent st.depth st.rsl i fuel st.lastNode startCur popRev
        popped.length with ⟨vHat, vNode, pNode, a, climbDist, climbWork⟩
    rw [hres] at hclimb_all
    dsimp only at hclimb_all
    obtain ⟨hvH_le, hvN_le, hpN_le, hvH_path, hpN_path, ha_eq, hclimb_eq, hclimb_work⟩ :=
      hclimb_all
    set uNew := cphNode (S.drop i) 0
    set pDepth := st.depth.getD pNode 0
    set pdSt' := onlinePDStep S st.pdState i
    set edgeLab := pdSt'.pdArr.getD (i + pDepth) 0
    set b := if 1 ≤ pDepth ∧ edgeLab = pDepth then a + 1 else a
    have hpDepth_eq : pDepth = uNew.length - 1 := by
      rw [show pDepth = st.depth.getD pNode 0 from rfl, hdep_len pNode hpN_le, hpN_path,
        List.length_dropLast]
    have huNew_spec := cphNode_spec (S.drop i) (i := 0) (by rw [List.length_drop]; omega)
    have huNew_pref : uNew <+: pd (S.drop i) := by simpa using huNew_spec.2.2
    have huNew_pos : 1 ≤ uNew.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr huNew_spec.2.1)
    have hpDepth_lt_pd : pDepth < (S.drop i).length := by
      have hl := huNew_pref.length_le; rw [length_pd] at hl; omega
    have hi_pDepth_lt : i + pDepth < S.length := by rw [List.length_drop] at hpDepth_lt_pd; omega
    have hedgeLab_eq : edgeLab = pdAt (S.drop i) pDepth := by
      have hlen_pd' : pdSt'.pdArr.length = S.length := hpdInv'.2.2.1
      have hget : pdSt'.pdArr.getD (i + pDepth) 0 = pdSt'.pdArr[i + pDepth]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [show edgeLab = pdSt'.pdArr.getD (i + pDepth) 0 from rfl, hget,
        hpdInv'.2.2.2.2.1 (i + pDepth) (by omega) (by rw [hpdPos']; omega), hpdPos',
        Nat.add_sub_cancel_left]
    have huNew_eq_append : uNew = uNew.dropLast ++ [edgeLab] := by
      have hlast_u : uNew = uNew.dropLast ++ [uNew.getLast huNew_spec.2.1] :=
        (List.dropLast_append_getLast huNew_spec.2.1).symm
      rw [hlast_u]
      congr 2
      obtain ⟨r, hr⟩ := huNew_pref
      have hgl : uNew.getLast huNew_spec.2.1 = uNew[pDepth]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1; exact hpDepth_eq.symm
      have hget_pd : (pd (S.drop i))[pDepth]'(by rw [length_pd]; exact hpDepth_lt_pd) =
          uNew[pDepth]'(by omega) := by
        simp only [← hr, List.getElem_append_left (show pDepth < uNew.length by omega)]
      rw [hgl, ← hget_pd, getElem_pd, hedgeLab_eq]
    have hb_eq : b = (frontPointers uNew).length := by
      have hfp := length_frontPointers_append_singleton uNew.dropLast edgeLab
      rw [← huNew_eq_append, ← ha_eq, List.length_dropLast, ← hpDepth_eq] at hfp
      dsimp only [b]
      split_ifs at hfp ⊢ <;> omega
    have hpath_old : ∀ u ≤ m,
        nodePath (st.parent ++ [pNode]) (st.depth ++ [pDepth + 1]) (st.edgeLabel ++ [edgeLab]) u =
          nodePath st.parent st.depth st.edgeLabel u := by
      intro u hu
      have hd_eq : (st.depth ++ [pDepth + 1]).getD u 0 = st.depth.getD u 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : u < st.depth.length)]
      unfold nodePath
      rw [hd_eq]
      exact nodePathAux_append hclosed_old hpe_len (st.depth.getD u 0) u (by omega)
    have hpath_m1 :
        nodePath (st.parent ++ [pNode]) (st.depth ++ [pDepth + 1])
          (st.edgeLabel ++ [edgeLab]) (m + 1) = uNew := by
      have hd1 : (st.depth ++ [pDepth + 1]).getD (m + 1) 0 = pDepth + 1 := by
        simp [List.getD_eq_getElem?_getD, hdlen]
      have hp1 : (st.parent ++ [pNode]).getD (m + 1) 0 = pNode := by
        simp [List.getD_eq_getElem?_getD, hplen]
      have he1 : (st.edgeLabel ++ [edgeLab]).getD (m + 1) 0 = edgeLab := by
        simp [List.getD_eq_getElem?_getD, helen]
      have hd_p : (st.depth ++ [pDepth + 1]).getD pNode 0 = pDepth := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : pNode < st.depth.length), pDepth]
      rw [nodePath_eq_parent_append (by omega) (by rw [hd1, hp1, hd_p]), hp1, he1,
        hpath_old pNode hpN_le, hpN_path, ← huNew_eq_append]
    have hpath_all : ∀ u ≤ m + 1,
        nodePath (st.parent ++ [pNode]) (st.depth ++ [pDepth + 1]) (st.edgeLabel ++ [edgeLab]) u =
          (cph (S.drop i)).getD u [] := by
      intro u hu
      have hcph_cons : cph (S.drop i) = cph (S.drop (i + 1)) ++ [uNew] := by
        simp only [uNew, hdrop_i, cph_cons, cphNode_cons_zero]
      have hlen_c : (cph (S.drop (i + 1))).length = m + 1 := by
        rw [length_cph, List.length_drop]; omega
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · rw [hpath_m1, hcph_cons, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen_c, Nat.sub_self]
        rfl
      · rw [hpath_old u (by omega), hpath u (by omega), hpos, hcph_cons,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
    have huNew_not_old : uNew ∉ cph (S.drop (i + 1)) := (cphNode_drop_fresh hi).1
    have hfresh_b : ∀ v', toLex (b, v' + 1) ∉ (st.rsl.getD vHat .nil).elements := by
      intro v' hmem
      have hlk := (avlMapLookup_eq_some_iff (hvalid_rsl vHat hvH_le).1
        (hvalid_rsl vHat hvH_le).2 b v').mpr hmem
      obtain ⟨_, hv_le, hrs_v⟩ := (hlookup vHat hvH_le b v').mp hlk
      have hv_old_mem : nodePath st.parent st.depth st.edgeLabel v' ∈ cph (S.drop (i + 1)) := by
        rw [hpath v' hv_le, hpos, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_cph, List.length_drop]; omega), Option.getD_some]
        exact List.getElem_mem _
      have hv_mem : nodePath st.parent st.depth st.edgeLabel v' ∈ cph (S.drop i) := by
        rw [hdrop_i, cph_cons]; exact List.mem_append_left _ hv_old_mem
      have hrs_u : IsRslink (nodePath st.parent st.depth st.edgeLabel vHat) b uNew :=
        ⟨huNew_spec.2.1, hvH_path.symm, hb_eq.symm⟩
      have heq_u : uNew = nodePath st.parent st.depth st.edgeLabel v' :=
        isRslink_unique_of_mem_cph (S.drop i) huNew_spec.1 hv_mem hrs_u hrs_v
      exact huNew_not_old (by rwa [heq_u])
    obtain ⟨hv_vh', hf_vh', hel_vh', hnn_vh'⟩ :=
      avlMapInsert_spec (hvalid_rsl vHat hvH_le).1 (hvalid_rsl vHat hvH_le).2 (v := m + 1) hfresh_b
    have hins_le : avlMapInsertSteps (st.rsl.getD vHat .nil) b (m + 1) ≤ rslLogBound S := by
      have hcard := rsl_card_le_alphabetSize_add_one hinv_copy hvH_le
      have hlog := avlMapInsertSteps_le (hvalid_rsl vHat hvH_le).1 b (m + 1)
      have hmono : Nat.log 2 ((st.rsl.getD vHat .nil).elements.card + 1) ≤
          Nat.log 2 (alphabetSize S + 2) := Nat.log_mono_right (by omega)
      unfold rslLogBound; omega
    have hzeros_step : pdSt'.zeros.length + popped.length = st.pdState.zeros.length + 1 := by
      have hz_eq := onlinePDStep_zeros S st.pdState hi
      have hlen_app' : popped.length + (popZerosLE S S[i] st.pdState.zeros).2.1.length =
          st.pdState.zeros.length := hlen_app
      change (onlinePDStep S st.pdState i).zeros.length + popped.length =
        st.pdState.zeros.length + 1
      rw [hz_eq, List.length_cons]
      omega
    have hr1 : (st.rsl.set vHat (avlMapInsert (st.rsl.getD vHat .nil) b st.parent.length) ++
        [(AVLTree.nil : AVLNatMap)]).getD (m + 1) .nil = .nil := by
      simp [List.getD_eq_getElem?_getD, hrlen]
    have hr_vh : (st.rsl.set vHat (avlMapInsert (st.rsl.getD vHat .nil) b st.parent.length) ++
        [(AVLTree.nil : AVLNatMap)]).getD vHat .nil =
        avlMapInsert (st.rsl.getD vHat .nil) b (m + 1) := by
      rw [hplen, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hrlen]; omega),
        List.getElem?_set_self (by omega)]
      rfl
    unfold StringCPHInv
    simp only [hm']
    refine ⟨by omega, by simp [hplen], by simp [hdlen], by simp [helen], by simp [hrlen],
      by simp [hplen], ?_, ?_, ?_, ?_, hpath_all, ?_, ?_, ?_, ?_, hpdInv', hpdPos', ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using hp0
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using hd0
    · intro u hu
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · have hp1 : (st.parent ++ [pNode]).getD (m + 1) 0 = pNode := by
          simp [List.getD_eq_getElem?_getD, hplen]
        rw [hp1]; exact ⟨by omega, fun _ => by omega⟩
      · have hp_o : (st.parent ++ [pNode]).getD u 0 = st.parent.getD u 0 := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : u < st.parent.length)]
        rw [hp_o]; exact ⟨(hpar_b u (by omega)).1.trans (Nat.le_succ _), (hpar_b u (by omega)).2⟩
    · intro u hu hne
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · have hd1 : (st.depth ++ [pDepth + 1]).getD (m + 1) 0 = pDepth + 1 := by
          simp [List.getD_eq_getElem?_getD, hdlen]
        have hp1 : (st.parent ++ [pNode]).getD (m + 1) 0 = pNode := by
          simp [List.getD_eq_getElem?_getD, hplen]
        have hdp : (st.depth ++ [pDepth + 1]).getD pNode 0 = pDepth := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : pNode < st.depth.length), pDepth]
        rw [hd1, hp1, hdp]
      · have hdu : (st.depth ++ [pDepth + 1]).getD u 0 = st.depth.getD u 0 := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : u < st.depth.length)]
        have hpu : (st.parent ++ [pNode]).getD u 0 = st.parent.getD u 0 := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : u < st.parent.length)]
        have hdp : (st.depth ++ [pDepth + 1]).getD (st.parent.getD u 0) 0 =
            st.depth.getD (st.parent.getD u 0) 0 := by
          set p := st.parent.getD u 0
          have hpa : p < st.depth.length := by
            have := (hpar_b u (by omega)).1; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hpa]
        rw [hdu, hpu, hdp]
        exact hdep_succ u (by omega) hne
    · intro u hu
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · rw [hpath_m1]
        have hd1 : (st.depth ++ [pDepth + 1]).getD (m + 1) 0 = pDepth + 1 := by
          simp [List.getD_eq_getElem?_getD, hdlen]
        rw [hd1]; omega
      · rw [hpath_old u (by omega)]
        have hdu : (st.depth ++ [pDepth + 1]).getD u 0 = st.depth.getD u 0 := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : u < st.depth.length)]
        rw [hdu]; exact hdep_len u (by omega)
    · intro v hv
      rcases Nat.eq_or_lt_of_le hv with rfl | hlt
      · rw [hr1]; exact ⟨avlMap_valid_nil, avlMap_functional_nil⟩
      · by_cases hvv : v = vHat
        · subst hvv; rw [hr_vh]; exact ⟨hv_vh', hf_vh'⟩
        · have hr_o : (st.rsl.set vHat (avlMapInsert (st.rsl.getD vHat .nil) b st.parent.length) ++
              [(AVLTree.nil : AVLNatMap)]).getD v .nil = st.rsl.getD v .nil := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrlen]; omega),
              List.getElem?_set_ne (Ne.symm hvv), ← List.getD_eq_getElem?_getD]
          rw [hr_o]; exact hvalid_rsl v (by omega)
    · intro v hv a' u
      rcases Nat.eq_or_lt_of_le hv with rfl | hlt
      · rw [hr1, avlMapLookup_eq_some_iff avlMap_valid_nil avlMap_functional_nil]
        simp only [AVLTree.elements_nil, Finset.notMem_empty, false_iff]
        rintro ⟨hu1, hu_le, hrs⟩
        rcases Nat.eq_or_lt_of_le hu_le with rfl | hult
        · have hl := congrArg List.length hrs.2.1
          rw [length_slink, hpath_m1] at hl; omega
        · have hu_old : nodePath st.parent st.depth st.edgeLabel u ∈ cph (S.drop (i + 1)) := by
            rw [hpath u (by omega), hpos, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [length_cph, List.length_drop]; omega),
              Option.getD_some]
            exact List.getElem_mem _
          have hsl_old := slink_mem_cph (S.drop (i + 1)) _ hu_old
          rw [hpath_old u (by omega), hpath_m1] at hrs
          rw [hrs.2.1] at hsl_old
          exact huNew_not_old hsl_old
      · by_cases hvv : v = vHat
        · subst hvv
          rw [hr_vh, avlMapLookup_eq_some_iff hv_vh' hf_vh', hel_vh', Finset.mem_insert]
          constructor
          · rintro (heq | hmem_old)
            · have h1 := congrArg (fun p : Lex (ℕ × ℕ) => (ofLex p).1) heq
              have h2 := congrArg (fun p : Lex (ℕ × ℕ) => (ofLex p).2) heq
              simp only [ofLex_toLex] at h1 h2
              have hu_eq : u = m + 1 := by omega
              subst h1 hu_eq
              rw [hpath_old v hvH_le, hpath_m1]
              exact ⟨by omega, le_refl _, huNew_spec.2.1, hvH_path.symm, hb_eq.symm⟩
            · have hlk := (avlMapLookup_eq_some_iff (hvalid_rsl v hvH_le).1
                (hvalid_rsl v hvH_le).2 a' u).mpr hmem_old
              obtain ⟨hu1, hu_le, hrs⟩ := (hlookup v hvH_le a' u).mp hlk
              rw [hpath_old v hvH_le, hpath_old u hu_le]
              exact ⟨hu1, by omega, hrs⟩
          · rintro ⟨hu1, hu_le, hrs⟩
            rcases Nat.eq_or_lt_of_le hu_le with rfl | hult
            · left
              rw [hpath_m1] at hrs
              have ha'_eq : a' = b := by rw [← hrs.2.2, hb_eq]
              subst ha'_eq; rfl
            · right
              rw [hpath_old v hvH_le, hpath_old u (by omega)] at hrs
              have hlk := (hlookup v hvH_le a' u).mpr ⟨hu1, by omega, hrs⟩
              exact (avlMapLookup_eq_some_iff (hvalid_rsl v hvH_le).1
                (hvalid_rsl v hvH_le).2 a' u).mp hlk
        · have hr_o : (st.rsl.set vHat (avlMapInsert (st.rsl.getD vHat .nil) b st.parent.length) ++
              [(AVLTree.nil : AVLNatMap)]).getD v .nil = st.rsl.getD v .nil := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrlen]; omega),
              List.getElem?_set_ne (Ne.symm hvv), ← List.getD_eq_getElem?_getD]
          rw [hr_o, hlookup v (by omega) a' u]
          constructor
          · rintro ⟨hu1, hu_le, hrs⟩
            rw [hpath_old v (by omega), hpath_old u hu_le]
            exact ⟨hu1, by omega, hrs⟩
          · rintro ⟨hu1, hu_le, hrs⟩
            rcases Nat.eq_or_lt_of_le hu_le with rfl | hult
            · exfalso
              rw [hpath_old v (by omega), hpath_m1] at hrs
              have hveq : nodePath st.parent st.depth st.edgeLabel v =
                  nodePath st.parent st.depth st.edgeLabel vHat := hrs.2.1.symm.trans hvH_path.symm
              rw [hpath v (by omega), hpath vHat hvH_le, List.getD_eq_getElem?_getD,
                List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [length_cph, List.length_drop]; omega),
                List.getElem?_eq_getElem (by rw [length_cph, List.length_drop]; omega),
                Option.getD_some, Option.getD_some] at hveq
              have hfin : (⟨v, by rw [length_cph, List.length_drop]; omega⟩ :
                  Fin (cph (S.drop st.pos)).length) =
                  ⟨vHat, by rw [length_cph, List.length_drop]; omega⟩ :=
                (List.nodup_iff_injective_getElem.mp (nodup_cph (S.drop st.pos))) hveq
              simp only [Fin.mk.injEq] at hfin
              exact hvv hfin
            · rw [hpath_old v (by omega), hpath_old u (by omega)] at hrs
              exact ⟨hu1, by omega, hrs⟩
    · rw [hplen]
      have hnn := sum_map_numNodes_set_append st.rsl (idx := vHat) (by omega)
        (avlMapInsert (st.rsl.getD vHat .nil) b (m + 1)) hnn_vh'
      rw [hnn, hsum_rsl]
    · have hd_new : (st.depth ++ [pDepth + 1]).getD st.parent.length 0 = pDepth + 1 := by
        simp [List.getD_eq_getElem?_getD, hplen, hdlen]
      rw [hd_new]
      have hd_last : st.depth.getD st.lastNode 0 = st.depth.getD startCur 0 + 1 :=
        hdep_succ st.lastNode (by omega) hlast0
      omega
    · have hmul1 : (st.totalClimb + climbDist) * (rslLogBound S + 1) =
          st.totalClimb * (rslLogBound S + 1) + climbDist * (rslLogBound S + 1) := Nat.add_mul _ _ _
      have hmul2 : (m + 1) * (rslLogBound S + 6) =
          m * (rslLogBound S + 6) + (rslLogBound S + 6) := Nat.succ_mul m (rslLogBound S + 6)
      have hpop_len : popRev.length = popped.length := List.length_reverse
      rw [hplen]
      omega

/-- Running `stringCPHRunFrom S k st` preserves `StringCPHInv S` and ends at `pos = 0`. -/
theorem stringCPHRunFrom_spec (S : List α) :
    ∀ (k : ℕ) (st : StringCPHState),
      st.pos = k → k ≤ S.length → StringCPHInv S st →
      (stringCPHRunFrom S k st).pos = 0 ∧ StringCPHInv S (stringCPHRunFrom S k st)
  | 0, st, hpos, _, hinv => ⟨hpos, hinv⟩
  | k + 1, st, hpos, hk, hinv => by
    simp only [stringCPHRunFrom]
    have hstep := stringCPHInv_step S st k hpos (by omega) hinv
    have hpos' : (stringCPHStep S st k).pos = k := by
      unfold stringCPHStep
      simp only [show k < S.length by omega, ↓reduceDIte]
      split_ifs <;> rfl
    exact stringCPHRunFrom_spec S k (stringCPHStep S st k) hpos' (by omega) hstep

/-- **Theorem 1 (`lem:construction_cph_string`, `main.tex:760-794`)**:
Algorithm 1 constructs `CPH(S)` right-to-left online in `O(n log σ_S)` total steps and `O(n)`
space, satisfying:
1. Exact node-by-node agreement with `cph S` (and full `StringCPHInv S` at `pos = 0`, including
   the reversed suffix links in `AVLNatMap`),
2. Tight cumulative climb bound `totalClimb ≤ 2 * S.length`,
3. Total elementary steps (Algorithm 1 + online PD) `≤ S.length * (3 * rslLogBound S + 12) + 1`,
4. Total space `≤ 7 * S.length + 4`. -/
theorem buildStringCPH_spec (S : List α) :
    let st := buildStringCPH S
    st.pos = 0 ∧
    StringCPHInv S st ∧
    (List.range (S.length + 1)).map (nodePath st.parent st.depth st.edgeLabel) = cph S ∧
    st.totalClimb ≤ 2 * S.length ∧
    st.steps + st.pdState.steps ≤ S.length * (3 * rslLogBound S + 12) + 1 ∧
    st.space ≤ 7 * S.length + 4 := by
  unfold buildStringCPH
  obtain ⟨hpos0, hinv⟩ :=
    stringCPHRunFrom_spec S S.length (stringCPHInit S) rfl (le_refl _) (stringCPHInv_init S)
  set st := stringCPHRunFrom S S.length (stringCPHInit S)
  have hinv_copy := hinv
  obtain ⟨_, hplen, hdlen, helen, hrlen, _, _, _, _, _, hpath, _, _, _, hsum_rsl, hpdInv, _,
    hclimb, hsteps⟩ := hinv
  have hm : S.length - st.pos = S.length := by omega
  rw [hm] at hplen hdlen helen hrlen hpath hsum_rsl hclimb hsteps
  have hnodes : (List.range (S.length + 1)).map (nodePath st.parent st.depth st.edgeLabel) =
      cph S := by
    apply List.ext_getElem
    · simp
    · intro u hu₁ hu₂
      rw [List.length_map, List.length_range] at hu₁
      simp only [List.getElem_map, List.getElem_range]
      have hp := hpath u (by omega)
      rw [hpos0, List.drop_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hu₂, Option.getD_some] at hp
      exact hp
  have hclimb_le : st.totalClimb ≤ 2 * S.length := by omega
  have hpd_steps : st.pdState.steps ≤ 4 * S.length := by
    have := hpdInv.2.2.2.2.2.1; omega
  have hsteps_le : st.steps + st.pdState.steps ≤ S.length * (3 * rslLogBound S + 12) + 1 := by
    have hmul : st.totalClimb * (rslLogBound S + 1) ≤
        (2 * S.length) * (rslLogBound S + 1) := Nat.mul_le_mul_right _ hclimb_le
    have hexp : (2 * S.length) * (rslLogBound S + 1) + S.length * (rslLogBound S + 6) =
        S.length * (3 * rslLogBound S + 8) := by
      calc (2 * S.length) * (rslLogBound S + 1) + S.length * (rslLogBound S + 6)
          = S.length * (2 * (rslLogBound S + 1)) + S.length * (rslLogBound S + 6) := by
            rw [Nat.mul_comm 2 S.length, Nat.mul_assoc]
        _ = S.length * (2 * (rslLogBound S + 1) + (rslLogBound S + 6)) := (Nat.mul_add _ _ _).symm
        _ = S.length * (3 * rslLogBound S + 8) := by congr 1; omega
    have h4 : S.length * (3 * rslLogBound S + 8) + 4 * S.length =
        S.length * (3 * rslLogBound S + 12) := by
      rw [Nat.mul_comm 4 S.length, ← Nat.mul_add]
    omega
  have hspace_le : st.space ≤ 7 * S.length + 4 := by
    unfold StringCPHState.space
    have hpd_len : st.pdState.pdArr.length = S.length := hpdInv.2.2.1
    have hws_le : st.pdState.maxWorkSpace ≤ S.length :=
      hpdInv.2.2.2.2.2.2.trans (alphabetSize_le_length S)
    omega
  exact ⟨hpos0, hinv_copy, hnodes, hclimb_le, hsteps_le, hspace_le⟩

end StringCPHConstruction

end

end Papers.arxiv_2106_01595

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

public import Papers.arxiv_2106_01595.TrieConstruction

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Trie Pattern Matching Core: Equivalence Expansion, Suffix Checks, and Bottom-Up DP

Shared implementation and verification machinery for Theorem 5 (`TrieMatching.lean`,
`main.tex:1204-1212`):

* `TrieMatchResult` and `expandEqClasses` (`O(occ)` disjoint equivalence-class expansion).
* `advanceOnlinePD`, `RevBlocksPartition`, and `precomputeChecksRev` (right-to-left `OnlinePD`
  boundary zero-check precomputation in `O(m(σ_P + 1))` steps).
* `checkPDQueries`, `checkNextMatch`, `filterLevelCandsAux`, and `runTrieDP` (bottom-up suffix
  DP over `CPH(T)` non-final factor blocks using `laQuery`, `AVLNatMap`, and
  `pdRandomAccessQuery`).
* Structural bridge lemmas connecting `TrieCPHIndexSpec` to `trieOccurrences`, Euler-tour
  descendant tests, and non-final block maximality.
-/

namespace Papers.arxiv_2106_01595

public section

section TrieMatchingCore

variable {α : Type*} [LinearOrder α]

/-- Output of `matchTrie`. -/
structure TrieMatchResult where
  /-- All `0`-based trie node IDs `u < T.numNodes` matching `P` (duplicate-free). -/
  occurrences : List ℕ
  /-- Total elementary steps charged during matching. -/
  steps : ℕ

/-! ### Section 1: Equivalence-Class Expansion (`expandEqClasses`) -/

/-- Expand a list of distinct FP-node IDs into the concatenated list of original trie node IDs
belonging to their equivalence classes `C_v`. Returns `(nodes, steps)`. -/
def expandEqClasses (fpT : FPTrieData) : List ℕ → List ℕ × ℕ
  | [] => ([], 1)
  | v :: rest =>
    let s := fpT.eqClassStart.getD v 0
    let e := fpT.eqClassStart.getD (v + 1) 0
    let slice := (fpT.eqClassNodes.drop s).take (e - s)
    let (restNodes, restSt) := expandEqClasses fpT rest
    (slice ++ restNodes, (e - s) + 1 + restSt)

theorem expandEqClasses_spec {T : RevTrie α} {fpT : FPTrieData} (hfp : FPTrieSpec T fpT) :
    ∀ vs : List ℕ, vs.Nodup → (∀ v ∈ vs, v < fpT.numFPNodes) →
      let res := expandEqClasses fpT vs
      res.1.Nodup ∧
      (∀ u, u ∈ res.1 ↔ u < T.numNodes ∧ fpT.fpNodeOf.getD u 0 ∈ vs) ∧
      res.2 ≤ 2 * res.1.length + 1
  | [], _, _ => by simp [expandEqClasses]
  | v :: rest, hnd, hlt => by
    obtain ⟨hv_not, hnd_r⟩ := List.nodup_cons.mp hnd
    have hv_lt : v < fpT.numFPNodes := hlt v List.mem_cons_self
    have ih := expandEqClasses_spec hfp rest hnd_r (fun w hw => hlt w (List.mem_cons_of_mem v hw))
    rcases hr : expandEqClasses fpT rest with ⟨restNodes, restSt⟩
    rw [hr] at ih; dsimp only at ih
    obtain ⟨hr_nd, hr_mem, hr_st⟩ := ih
    have heq_len : fpT.eqClassNodes.length = T.numNodes := hfp.2.2.2.2.2.2.2.2.1
    have heq_nd : fpT.eqClassNodes.Nodup :=
      hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hs_lt, he_le, hslice_mem⟩ :=
      hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv_lt
    set s := fpT.eqClassStart.getD v 0
    set e := fpT.eqClassStart.getD (v + 1) 0
    set slice := (fpT.eqClassNodes.drop s).take (e - s)
    have hslice_len : slice.length = e - s := by
      simp only [slice, List.length_take, List.length_drop, heq_len]; omega
    have hslice_nd : slice.Nodup := heq_nd.drop.take
    dsimp only [expandEqClasses]
    rw [hr]; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hslice_nd, hr_nd, fun u hu1 w hw2 heq => ?_⟩
      subst heq
      have h1 := (hslice_mem u).mp hu1
      have h2 := (hr_mem u).mp hw2
      rw [h1.2] at h2
      exact hv_not h2.2
    · intro u
      rw [List.mem_append, hslice_mem u, hr_mem u, List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    · rw [List.length_append, hslice_len]; omega

/-! ### Section 2: Right-to-Left Online PD Suffix Boundary Precomputation -/

/-- Advance `OnlinePDState` by `n` characters to the left. -/
def advanceOnlinePD (P : List α) : ℕ → OnlinePDState → OnlinePDState
  | 0, st => st
  | n + 1, st => advanceOnlinePD P n (onlinePDStep P st (st.pos - 1))

theorem advanceOnlinePD_spec (P : List α) :
    ∀ n st, OnlinePDInv P st → n ≤ st.pos →
      (advanceOnlinePD P n st).pos = st.pos - n ∧
      OnlinePDInv P (advanceOnlinePD P n st)
  | 0, st, hinv, _ => ⟨by simp [advanceOnlinePD], hinv⟩
  | n + 1, st, hinv, hn => by
    have hpos_lt : st.pos - 1 < P.length := by have := hinv.1; omega
    have hstep := onlinePDInv_step P st (st.pos - 1) (by omega) hpos_lt hinv
    have hpos' : (onlinePDStep P st (st.pos - 1)).pos = st.pos - 1 :=
      onlinePDStep_pos P st hpos_lt
    have ih := advanceOnlinePD_spec P n (onlinePDStep P st (st.pos - 1)) hstep (by omega)
    dsimp only [advanceOnlinePD]
    rw [hpos'] at ih
    exact ⟨by omega, ih.2⟩

/-- Reverse-order contiguous block partition (`blocks` listed right-to-left from `endOff` down to
`startOff`). -/
@[expose] def RevBlocksPartition : List FactorBlock → ℕ → ℕ → Prop
  | [], startOff, endOff => startOff = endOff
  | b :: rest, startOff, endOff =>
    1 ≤ b.len ∧ b.offset + b.len = endOff ∧ RevBlocksPartition rest startOff b.offset

theorem blocksPartition_append_singleton :
    ∀ (init : List FactorBlock) (bLast : FactorBlock) (s e : ℕ),
      BlocksPartition (init ++ [bLast]) s e →
      BlocksPartition init s bLast.offset ∧ 1 ≤ bLast.len ∧ bLast.offset + bLast.len = e
  | [], bLast, s, e, hp => by
    rw [List.nil_append, blocksPartition_singleton_iff] at hp
    exact ⟨hp.1.symm, hp.2.1, hp.1 ▸ hp.2.2⟩
  | bh :: bt, bLast, s, e, hp => by
    rw [List.cons_append, blocksPartition_cons_iff] at hp
    obtain ⟨hbp_t, hlen1, hend⟩ := blocksPartition_append_singleton bt bLast (s + bh.len) e hp.2.2
    exact ⟨⟨hp.1, hp.2.1, hbp_t⟩, hlen1, hend⟩

theorem revBlocksPartition_reverse :
    ∀ (bs : List FactorBlock) (s e : ℕ),
      BlocksPartition bs s e → RevBlocksPartition bs.reverse s e := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil => intro s e h; rw [blocksPartition_nil_iff] at h; simpa [RevBlocksPartition] using h
  | append_singleton init bLast ih =>
    intro s e h
    obtain ⟨hinit, hlen, hend⟩ := blocksPartition_append_singleton init bLast s e h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact ⟨hlen, hend, ih s bLast.offset hinit⟩

/-- Precompute boundary zero-check lists `(pos, target)` for every non-final block in right-to-left
order using `OnlinePD`, returning `(revChecks, finalState, extraSteps)`. -/
def precomputeChecksRev (P : List α) (st : OnlinePDState) :
    List FactorBlock → List (FactorBlock × List (ℕ × ℕ)) × OnlinePDState × ℕ
  | [] => ([], st, 1)
  | b :: rest =>
    let zsRight := st.zeros
    let st' := advanceOnlinePD P b.len st
    let checks := zsRight.map fun g => (g - b.offset, st'.pdArr.getD g 0)
    let (tailRes, stFinal, stTail) := precomputeChecksRev P st' rest
    ((b, checks) :: tailRes, stFinal, zsRight.length + 1 + stTail)

theorem precomputeChecksRev_spec (P : List α) :
    ∀ (revBs : List FactorBlock) (st : OnlinePDState) (startOff : ℕ),
      OnlinePDInv P st →
      RevBlocksPartition revBs startOff st.pos →
      let (res, stFinal, extraSt) := precomputeChecksRev P st revBs
      res.map Prod.fst = revBs ∧
      OnlinePDInv P stFinal ∧
      stFinal.pos = startOff ∧
      (∀ p ∈ res,
        p.2.length ≤ alphabetSize P ∧
        (∀ q ∈ p.2, p.1.len ≤ q.1 ∧ p.1.offset + q.1 < P.length ∧
          q.2 = pdAt (P.drop p.1.offset) q.1) ∧
        (∀ z ∈ zeroPositions (pd (P.drop (p.1.offset + p.1.len))),
          (p.1.len + z, pdAt (P.drop p.1.offset) (p.1.len + z)) ∈ p.2)) ∧
      extraSt ≤ revBs.length * (alphabetSize P + 1) + 1
  | [], st, startOff, hinv, hpart => by
    simp only [RevBlocksPartition] at hpart
    simp [precomputeChecksRev, hinv, hpart]
  | b :: rest, st, startOff, hinv, hpart => by
    obtain ⟨hb_len1, hb_end, hpart_rest⟩ := hpart
    have hpos_le : b.len ≤ st.pos := by omega
    obtain ⟨hst'_pos, hst'_inv⟩ := advanceOnlinePD_spec P b.len st hinv hpos_le
    set st' := advanceOnlinePD P b.len st
    have hst'_pos_eq : st'.pos = b.offset := by omega
    have hpart_rest' : RevBlocksPartition rest startOff st'.pos := by
      rwa [hst'_pos_eq]
    have ih := precomputeChecksRev_spec P rest st' startOff hst'_inv hpart_rest'
    rcases hr : precomputeChecksRev P st' rest with ⟨tailRes, stFinal, stTail⟩
    rw [hr] at ih; dsimp only at ih
    obtain ⟨htail_fst, hfin_inv, hfin_pos, htail_all, htail_st⟩ := ih
    set checks := st.zeros.map fun g => (g - b.offset, st'.pdArr.getD g 0)
    have hzs_len : st.zeros.length ≤ alphabetSize P := by
      rw [hinv.2.1, List.length_map]
      exact (length_zeroPositions_pd_le (P.drop st.pos)).trans (alphabetSize_drop_le P st.pos)
    have hchecks_len : checks.length ≤ alphabetSize P := by
      simp only [checks, List.length_map]; exact hzs_len
    have hchecks_sound : ∀ q ∈ checks, b.len ≤ q.1 ∧ b.offset + q.1 < P.length ∧
        q.2 = pdAt (P.drop b.offset) q.1 := by
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨g, hg, rfl⟩ := hq
      rw [hinv.2.1, List.mem_map] at hg
      obtain ⟨z, hz, rfl⟩ := hg
      have hz_lt : z < (P.drop st.pos).length := by
        have := ((mem_zeroPositions_iff _ z).mp hz).1
        rwa [length_pd] at this
      rw [List.length_drop] at hz_lt
      have hg_lt : z + st.pos < st'.pdArr.length := by rw [hst'_inv.2.2.1]; omega
      have hget : st'.pdArr.getD (z + st.pos) 0 =
          pdAt (P.drop b.offset) (z + st.pos - b.offset) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_lt, Option.getD_some]
        simpa [hst'_pos_eq] using hst'_inv.2.2.2.2.1 (z + st.pos) hg_lt (by omega)
      refine ⟨by omega, by omega, hget⟩
    have hchecks_comp : ∀ z ∈ zeroPositions (pd (P.drop (b.offset + b.len))),
        (b.len + z, pdAt (P.drop b.offset) (b.len + z)) ∈ checks := by
      intro z hz
      have hz_lt : z < (P.drop (b.offset + b.len)).length := by
        have := ((mem_zeroPositions_iff _ z).mp hz).1
        rwa [length_pd] at this
      rw [List.length_drop] at hz_lt
      have hg_mem : z + st.pos ∈ st.zeros := by
        rw [hinv.2.1, List.mem_map]
        exact ⟨z, by rwa [← hb_end], rfl⟩
      have hg_lt : z + st.pos < st'.pdArr.length := by rw [hst'_inv.2.2.1]; omega
      have hget : st'.pdArr.getD (z + st.pos) 0 = pdAt (P.drop b.offset) (b.len + z) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_lt, Option.getD_some]
        have h1 := hst'_inv.2.2.2.2.1 (z + st.pos) hg_lt (by omega)
        rw [hst'_pos_eq] at h1
        rw [h1]; congr 1; omega
      refine List.mem_map.mpr ⟨z + st.pos, hg_mem, ?_⟩
      ext
      · dsimp only; omega
      · exact hget
    dsimp only [precomputeChecksRev]
    rw [hr]; dsimp only
    refine ⟨by simp [htail_fst], hfin_inv, hfin_pos, ?_, ?_⟩
    · intro p hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hpr
      · exact ⟨hchecks_len, hchecks_sound, hchecks_comp⟩
      · exact htail_all p hpr
    · rw [List.length_cons, Nat.succ_mul]; omega

/-! ### Section 3: Random-Access PD Check Loop and Bottom-Up Suffix DP -/

/-- Verify all `(pos, target)` boundary zero checks for representative trie node `repV` via
`pdRandomAccessQuery`. Returns `(ok, steps)`. -/
def checkPDQueries (T : RevTrie α) (pdRA : PDRandomAccessDS α) (repV : ℕ) :
    List (ℕ × ℕ) → Bool × ℕ
  | [] => (true, 1)
  | (pos, target) :: rest =>
    let (ans, stQ) := pdRandomAccessQuery T pdRA repV (pos + 1)
    if ans = target then
      let (okR, stR) := checkPDQueries T pdRA repV rest
      (okR, stQ + 1 + stR)
    else (false, stQ + 1)

theorem checkPDQueries_spec (T : RevTrie α) {pdRA : PDRandomAccessDS α}
    (hpd : PDRandomAccessSpec T pdRA) {repV : ℕ} (hrep : repV < T.numNodes) :
    ∀ checks : List (ℕ × ℕ),
      (∀ q ∈ checks, q.1 < T.depth.getD repV 0) →
      let res := checkPDQueries T pdRA repV checks
      (res.1 = true ↔ ∀ q ∈ checks, pdAt (triePathStr T repV) q.1 = q.2) ∧
      res.2 ≤ checks.length * (15 * trieAlphabetSize T + 15) + 1
  | [], _ => ⟨by simp [checkPDQueries], by simp [checkPDQueries]⟩
  | (pos, target) :: rest, hlt => by
    have hpos_lt : pos < T.depth.getD repV 0 := hlt (pos, target) List.mem_cons_self
    have hq := hpd.2.2.2 repV (pos + 1) hrep (by omega) (by omega)
    rcases hq_eq : pdRandomAccessQuery T pdRA repV (pos + 1) with ⟨ans, stQ⟩
    rw [hq_eq] at hq; dsimp only at hq
    obtain ⟨hans_eq, hstQ_le⟩ := hq
    have hans_pd : ans = pdAt (triePathStr T repV) pos := by
      rw [hans_eq, Nat.add_sub_cancel, pdAt_take (triePathStr T repV) (by omega)]
    have ih := checkPDQueries_spec T hpd hrep rest (fun q hq' => hlt q (List.mem_cons_of_mem _ hq'))
    dsimp only [checkPDQueries]
    rw [hq_eq]; dsimp only
    by_cases heq : ans = target
    · simp only [heq, ↓reduceIte]
      rcases hr : checkPDQueries T pdRA repV rest with ⟨okR, stR⟩
      rw [hr] at ih; dsimp only at ih ⊢
      refine ⟨?_, by rw [List.length_cons, Nat.succ_mul]; omega⟩
      rw [ih.1]
      constructor
      · intro h q hqm
        rw [List.mem_cons] at hqm
        rcases hqm with rfl | hqr
        · exact hans_pd.symm.trans heq
        · exact h q hqr
      · intro h q hqr; exact h q (List.mem_cons_of_mem _ hqr)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩,
        by rw [List.length_cons, Nat.succ_mul]; omega⟩
      have h1 := h (pos, target) List.mem_cons_self
      exact heq (hans_pd.trans h1)

/-- Check membership of FP-node `w` in `Match_{l+1}`: for `nextMap = none` (level `k - 1`), tests
the `O(1)` Euler-tour descendant condition `sLast ≤ tin[mrp[w]] < eLast`; for `nextMap = some m`,
queries `avlMapLookup m w`. Returns `(ok, steps)`. -/
def checkNextMatch (idx : TrieCPHIndex α) (sLast eLast : ℕ) (nextMap : Option AVLNatMap) (w : ℕ) :
    Bool × ℕ :=
  match nextMap with
  | none =>
    let mw := idx.mrpNode.getD w 0
    (decide (sLast ≤ idx.tin.getD mw 0 ∧ idx.tin.getD mw 0 < eLast), 1)
  | some m =>
    let ok := match avlMapLookup m w with | some _ => true | none => false
    (ok, avlMapLookupSteps m w)

omit [LinearOrder α] in
theorem checkNextMatch_none (idx : TrieCPHIndex α) (sLast eLast w : ℕ) :
    checkNextMatch idx sLast eLast none w =
      (decide (sLast ≤ idx.tin.getD (idx.mrpNode.getD w 0) 0 ∧
        idx.tin.getD (idx.mrpNode.getD w 0) 0 < eLast), 1) := by rfl

/-- Filter candidate FP-nodes `ancs` for a single non-final block `b` against `nextMap` and
`checks`, accumulating surviving nodes into both an `AVLNatMap` and a `List ℕ`.
Returns `(curMap, curList, steps)`. -/
def filterLevelCandsAux (T : RevTrie α) (idx : TrieCPHIndex α) (sLast eLast : ℕ)
    (nextMap : Option AVLNatMap) (b : FactorBlock) (checks : List (ℕ × ℕ))
    (accMap : AVLNatMap) (accList : List ℕ) : List ℕ → AVLNatMap × List ℕ × ℕ
  | [] => (accMap, accList, 1)
  | v :: rest =>
    if idx.mrpNode.getD v 0 = b.nodeId ∧ b.len < idx.fpTrie.fpDepth.getD v 0 then
      let (w, stLA) := laQuery idx.laFP v b.len
      let (okNext, stNext) := checkNextMatch idx sLast eLast nextMap w
      if okNext then
        let repV := idx.fpTrie.repNode.getD v 0
        let (okPD, stPD) := checkPDQueries T idx.pdRA repV checks
        if okPD then
          let stIns := avlMapInsertSteps accMap v 0
          let accMap' := avlMapInsert accMap v 0
          let (fMap, fList, stR) :=
            filterLevelCandsAux T idx sLast eLast nextMap b checks accMap' (v :: accList) rest
          (fMap, fList, stLA + stNext + stPD + stIns + 3 + stR)
        else
          let (fMap, fList, stR) :=
            filterLevelCandsAux T idx sLast eLast nextMap b checks accMap accList rest
          (fMap, fList, stLA + stNext + stPD + 3 + stR)
      else
        let (fMap, fList, stR) :=
          filterLevelCandsAux T idx sLast eLast nextMap b checks accMap accList rest
        (fMap, fList, stLA + stNext + 3 + stR)
    else
      let (fMap, fList, stR) :=
        filterLevelCandsAux T idx sLast eLast nextMap b checks accMap accList rest
      (fMap, fList, 2 + stR)

/-- Execute the bottom-up suffix DP over
`revChecks = [(b_{k-1}, checks_{k-1}), ..., (b_1, checks_1)]`. Returns `(match1List, steps)`. -/
def runTrieDP (T : RevTrie α) (idx : TrieCPHIndex α) (sLast eLast : ℕ)
    (nextMap : Option AVLNatMap) :
    List (FactorBlock × List (ℕ × ℕ)) → List ℕ × ℕ
  | [] => ([], 1)
  | [(b, checks)] =>
    let ancs := collectNonRootAncs idx.cphParent b.len b.nodeId
    let (_, curList, stL) :=
      filterLevelCandsAux T idx sLast eLast nextMap b checks .nil [] ancs
    (curList, b.len + stL + 1)
  | (b, checks) :: rest =>
    let ancs := collectNonRootAncs idx.cphParent b.len b.nodeId
    let (curMap, _, stL) :=
      filterLevelCandsAux T idx sLast eLast nextMap b checks .nil [] ancs
    let (finalList, stR) := runTrieDP T idx sLast eLast (some curMap) rest
    (finalList, b.len + stL + stR + 1)

/-! ### Section 4: Structural Bridge Lemmas for `TrieCPHIndex` -/

/-- When `1 < T.numNodes`, `[0] ∈ cphTrie T`. -/
theorem zero_mem_cphTrie_of_one_lt {T : RevTrie α} (hN : 1 < T.numNodes) :
    [0] ∈ cphTrie T := by
  have hfp := buildFpTrie_spec T
  have hfp1_ne : (buildFpTrie T).fpNodeOf.getD 1 0 ≠ 0 := by
    intro h0
    have h0' : (buildFpTrie T).fpNodeOf.getD 1 0 = (buildFpTrie T).fpNodeOf.getD 0 0 := by
      rw [h0, hfp.2.2.2.2.2.2.2.2.2.2.2.1]
    have hfp_eq := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 hN 0 (by omega)).mp h0'
    have hlen := congrArg List.length hfp_eq
    rw [length_fp, length_fp, length_triePathStr, length_triePathStr, T.validTree.2.1] at hlen
    have hd1 := (T.validTree.2.2.1 1 hN (by omega)).2
    omega
  have hfp1_lt := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 hN).1
  have hW_pos : 0 < (trieSHTSeq T).length := by rw [length_trieSHTSeq]; omega
  have h0_eq : shtNodeOf (trieSHTSeq T) 0 = [0] := by
    rw [shtNodeOf_eq_shortestFreshPrefix (trieSHTSeq T) hW_pos, List.take_zero, shtBuild_nil]
    have hlen0 : 0 < ((trieSHTSeq T)[0]'hW_pos).length := by
      have hne := ((validSHTSeq_iff _).mp (validSHTSeq_trieSHTSeq T)).1 _ (List.getElem_mem hW_pos)
      exact List.length_pos_iff.mpr hne
    have hfirst : ((trieSHTSeq T)[0]'hW_pos)[0]'hlen0 = 0 := by
      have hopt : ((trieSHTSeq T)[0]'hW_pos)[0]? = some 0 := by
        have hlen_pd : 0 < (pd (triePathStr T ((buildFpTrie T).repNode.getD 1 0))).length := by
          rw [← getElem_trieSHTSeq T hW_pos]; exact hlen0
        rw [getElem_trieSHTSeq T hW_pos, List.getElem?_eq_getElem hlen_pd, getElem_pd, pdAt_zero]
      rwa [List.getElem?_eq_getElem hlen0, Option.some.injEq] at hopt
    have hsfp := shortestFreshPrefix_eq_take_of_parent_mem (V := [[]])
      (fun u hu p hp => by
        simp only [List.mem_singleton] at hu; subst hu
        simp [List.prefix_nil.mp hp])
      (k := 0) hlen0 (by simp) (by
        intro hmem
        simp only [List.mem_singleton] at hmem
        have := congrArg List.length hmem
        rw [List.length_take, List.length_nil] at this; omega)
    rw [hsfp, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen0,
      Option.toList_some, hfirst]
  rw [cphTrie_eq_shtBuild, ← h0_eq, shtNodeOf_eq_getElem (trieSHTSeq T) hW_pos]
  exact List.getElem_mem _

/-- Equivalence between `V.getD u [] <+: pd (triePathStr T (repNode[v]))` and the `O(1)` Euler-tour
descendant test on `mrpNode[v]` (Lemma 10 + `TrieCPHIndexSpec`). -/
theorem prefix_pd_repNode_iff_mrp_euler {T : RevTrie α} {idx : TrieCPHIndex α}
    (hspec : TrieCPHIndexSpec T idx) {u v : ℕ} (hu : u < idx.numFPNodes)
    (hv1 : 1 ≤ v) (hv : v < idx.numFPNodes) :
    (cphTrie T).getD u [] <+: pd (triePathStr T (idx.fpTrie.repNode.getD v 0)) ↔
      idx.tin.getD u 0 ≤ idx.tin.getD (idx.mrpNode.getD v 0) 0 ∧
      idx.tin.getD (idx.mrpNode.getD v 0) 0 < idx.tout.getD u 0 := by
  have hN'_eq : idx.numFPNodes = (buildFpTrie T).numFPNodes := hspec.1
  have hfp_eq : idx.fpTrie = buildFpTrie T := hspec.2.1
  have hW_len : (trieSHTSeq T).length = idx.numFPNodes - 1 := by
    rw [length_trieSHTSeq, hN'_eq]
  have hV_len : (cphTrie T).length = idx.numFPNodes := by
    rw [cphTrie_eq_shtBuild, length_shtBuild, hW_len]; omega
  have hu_mem : (cphTrie T).getD u [] ∈ cphTrie T := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hv_W : v - 1 < (trieSHTSeq T).length := by omega
  have hW_v : (trieSHTSeq T)[v - 1]'hv_W = pd (triePathStr T (idx.fpTrie.repNode.getD v 0)) := by
    rw [getElem_trieSHTSeq T hv_W, hfp_eq, Nat.sub_add_cancel hv1]
  obtain ⟨hmrp_lt, hmrp_eq⟩ :=
    hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv1 hv
  have heuler := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu (idx.mrpNode.getD v 0) hmrp_lt
  rw [← heuler, hmrp_eq, ← hW_v, cphTrie_descendant_condition T hu_mem hv_W]
  have hsub := (shtMrp_spec (trieSHTSeq T) hv_W).2.2.1
  constructor
  · rintro (h1 | h2)
    · exact h1.trans hsub
    · exact h2
  · exact Or.inr

/-- Exact correspondence: for `u < T.numNodes`, `u` is an occurrence of `P` in `T` iff its
FP-node `v = fpNodeOf[u]` has `P.length ≤ fpDepth[v]` and matches `P` on `repNode[v]`. -/
theorem mem_trieOccurrences_iff_fpNode {T : RevTrie α} {fpT : FPTrieData}
    (hfp : FPTrieSpec T fpT) (P : List α) {u : ℕ} (hu : u < T.numNodes) :
    u ∈ trieOccurrences T P ↔
      P.length ≤ fpT.fpDepth.getD (fpT.fpNodeOf.getD u 0) 0 ∧
      pd ((triePathStr T (fpT.repNode.getD (fpT.fpNodeOf.getD u 0) 0)).take P.length) = pd P := by
  rw [mem_trieOccurrences_iff, ctMatch_iff_pd_eq]
  obtain ⟨hv_lt, hfp_eq, _⟩ := hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
  have hpd_eq : pd (triePathStr T u) =
      pd (triePathStr T (fpT.repNode.getD (fpT.fpNodeOf.getD u 0) 0)) :=
    (ctMatch_iff_pd_eq _ _).mp ((ctMatch_iff_fp_eq _ _).mpr hfp_eq)
  have hlen_eq : T.depth.getD u 0 = fpT.fpDepth.getD (fpT.fpNodeOf.getD u 0) 0 := by
    have h1 := congrArg List.length hpd_eq
    rw [length_pd, length_pd, length_triePathStr, length_triePathStr] at h1
    rw [h1, (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hv_lt).2.2]
  have htake_eq : pd ((triePathStr T u).take P.length) =
      pd ((triePathStr T (fpT.repNode.getD (fpT.fpNodeOf.getD u 0) 0)).take P.length) := by
    rw [pd_take, pd_take, hpd_eq]
  simp only [hu, true_and, hlen_eq, htake_eq]

/-- Prefix of `pd S` matches `pd Q` iff `Q.length ≤ S.length` and `pd (S.take Q.length) = pd Q`. -/
theorem prefix_pd_iff_take_eq (S Q : List α) :
    pd Q <+: pd S ↔ Q.length ≤ S.length ∧ pd (S.take Q.length) = pd Q := by
  constructor
  · intro hp
    have hle := hp.length_le
    rw [length_pd, length_pd] at hle
    refine ⟨hle, ?_⟩
    rw [pd_take]
    obtain ⟨r, hr⟩ := hp
    have hlen : (pd Q).length = Q.length := length_pd Q
    rw [← hr, ← hlen, List.take_left]
  · rintro ⟨hle, heq⟩
    rw [pd_take] at heq
    rw [← heq]
    exact List.take_prefix Q.length (pd S)

/-- From `ValidCPHTree`, prefix order on `V` implies `IsTreeAnc parent`. -/
theorem isTreeAnc_of_prefix_validCPHTree {V : List (List ℕ)}
    {parent depth edgeLabel : List ℕ} {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree V parent depth edgeLabel edges edgeStart)
    {u v : ℕ} (hu : u < V.length) (hv : v < V.length)
    (hpref : V.getD u [] <+: V.getD v []) :
    IsTreeAnc parent u v := by
  obtain ⟨_, hnd, hV0, _, _, hnp, hdep, hpar, _, _, _, _⟩ := ht
  have hget_inj : ∀ a < V.length, ∀ b < V.length, V.getD a [] = V.getD b [] → a = b := by
    intro a ha b hb heq
    have ha' : V.getD a [] = V[a]'ha := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    have hb' : V.getD b [] = V[b]'hb := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    rw [ha', hb'] at heq
    have hfin : (⟨a, ha⟩ : Fin V.length) = ⟨b, hb⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) heq
    exact congrArg Fin.val hfin
  have haux : ∀ d v, v < V.length → depth.getD v 0 = d → V.getD u [] <+: V.getD v [] →
      IsTreeAnc parent u v := by
    intro d
    induction d with
    | zero =>
      intro v hv hd hpr
      have hlen_v : (V.getD v []).length = 0 := by rw [← hdep v hv, hd]
      have hlen_u : (V.getD u []).length = 0 := by have := hpr.length_le; omega
      have heq := hpr.eq_of_length (by omega)
      rw [hget_inj u hu v hv heq]; exact IsTreeAnc.refl _
    | succ d ih =>
      intro v hv hd hpr
      rcases Nat.eq_or_lt_of_le hpr.length_le with hlen | hlt
      · rw [hget_inj u hu v hv (hpr.eq_of_length hlen)]; exact IsTreeAnc.refl _
      · have hv0 : v ≠ 0 := by
          intro h0; subst h0; rw [hV0] at hlt; simp at hlt
        obtain ⟨hp_lt, hpd⟩ := hpar v hv hv0
        have hveq : V.getD v [] = V.getD (parent.getD v 0) [] ++ [edgeLabel.getD v 0] := by
          rw [← hnp v hv, ← hnp (parent.getD v 0) hp_lt]
          exact nodePath_eq_parent_append hv0 hpd
        have hp_len : (V.getD (parent.getD v 0) []).length = (V.getD v []).length - 1 := by
          rw [hveq, List.length_append, List.length_singleton]; omega
        have htake_u : V.getD u [] = (V.getD v []).take (V.getD u []).length := by
          obtain ⟨r, hr⟩ := hpr; rw [← hr, List.take_left]
        have htake_p : V.getD (parent.getD v 0) [] =
            (V.getD v []).take ((V.getD v []).length - 1) := by
          rw [hveq, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
        have hp_pref : V.getD u [] <+: V.getD (parent.getD v 0) [] := by
          rw [htake_u, htake_p,
            ← Nat.min_eq_left (show (V.getD u []).length ≤ (V.getD v []).length - 1 by omega),
            ← List.take_take]
          exact List.take_prefix _ _
        exact IsTreeAnc.step hv0 (ih (parent.getD v 0) hp_lt (by omega) hp_pref)
  exact haux (depth.getD v 0) v hv rfl hpref

/-- Non-final block maximality: any FP-node `v` whose path string matches `P.drop b.offset`
satisfies `mrpNode[v] = b.nodeId` and `IsTreeAnc idx.cphParent v b.nodeId`. -/
theorem mrp_eq_and_anc_of_nonfinal_match {T : RevTrie α} {idx : TrieCPHIndex α}
    (hspec : TrieCPHIndexSpec T idx) {P : List α} {b : FactorBlock}
    (hb_node : b.nodeId < (cphTrie T).length)
    (hb_path : (cphTrie T).getD b.nodeId [] = pd ((P.drop b.offset).take b.len))
    (hb_max : pd ((P.drop b.offset).take (b.len + 1)) ∉ cphTrie T)
    (hb_lt : b.offset + b.len < P.length)
    {v : ℕ} (hv1 : 1 ≤ v) (hv : v < idx.numFPNodes)
    (hdep : P.length - b.offset ≤ idx.fpTrie.fpDepth.getD v 0)
    (hmatch : pd ((triePathStr T (idx.fpTrie.repNode.getD v 0)).take (P.length - b.offset)) =
      pd (P.drop b.offset)) :
    idx.mrpNode.getD v 0 = b.nodeId ∧ IsTreeAnc idx.cphParent v b.nodeId := by
  have hN'_eq : idx.numFPNodes = (buildFpTrie T).numFPNodes := hspec.1
  have hfp_eq : idx.fpTrie = buildFpTrie T := hspec.2.1
  have hfp := hspec.2.2.1
  have hvt := hspec.2.2.2.2.2.1
  have hW_len : (trieSHTSeq T).length = idx.numFPNodes - 1 := by
    rw [length_trieSHTSeq, hN'_eq]
  have hV_len : (cphTrie T).length = idx.numFPNodes := by
    rw [cphTrie_eq_shtBuild, length_shtBuild, hW_len]; omega
  have hv_fp : v < idx.fpTrie.numFPNodes := by rw [hfp_eq, ← hN'_eq]; exact hv
  set x := idx.fpTrie.repNode.getD v 0
  have hx_dep : T.depth.getD x 0 = idx.fpTrie.fpDepth.getD v 0 :=
    (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv_fp).2.2.symm
  have hv_W : v - 1 < (trieSHTSeq T).length := by omega
  have hW_v : (trieSHTSeq T)[v - 1]'hv_W = pd (triePathStr T x) := by
    rw [getElem_trieSHTSeq T hv_W, ← hfp_eq, Nat.sub_add_cancel hv1]
  have hmrp_sp := shtMrp_spec (trieSHTSeq T) hv_W
  obtain ⟨hmrp_lt, hmrp_eq⟩ :=
    hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv1 hv
  have hb_pref_w : (cphTrie T).getD b.nodeId [] <+: (trieSHTSeq T)[v - 1]'hv_W := by
    rw [hW_v, hb_path, prefix_pd_iff_take_eq]
    have hlen_bl : ((P.drop b.offset).take b.len).length = b.len := by
      rw [List.length_take, List.length_drop]; omega
    rw [hlen_bl, length_triePathStr, hx_dep]
    refine ⟨by omega, ?_⟩
    rw [pd_take, pd_take]
    have h1 : (pd (triePathStr T x)).take b.len =
        ((pd (triePathStr T x)).take (P.length - b.offset)).take b.len := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, ← pd_take, hmatch]
  have hb_mem_sht : (cphTrie T).getD b.nodeId [] ∈ shtBuild (trieSHTSeq T) := by
    rw [← cphTrie_eq_shtBuild, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hb_node, Option.getD_some]
    exact List.getElem_mem hb_node
  have hb_pref_mrp : (cphTrie T).getD b.nodeId [] <+: shtMrp (trieSHTSeq T) (v - 1) :=
    hmrp_sp.2.2.2 _ hb_mem_sht hb_pref_w
  have hmrp_len_le : (shtMrp (trieSHTSeq T) (v - 1)).length ≤ b.len := by
    by_contra hgt
    have htake_pref : ((trieSHTSeq T)[v - 1]'hv_W).take (b.len + 1) <+:
        shtMrp (trieSHTSeq T) (v - 1) := by
      obtain ⟨r, hr⟩ := hmrp_sp.2.1
      have hmt : shtMrp (trieSHTSeq T) (v - 1) =
          ((trieSHTSeq T)[v - 1]'hv_W).take (shtMrp (trieSHTSeq T) (v - 1)).length := by
        rw [← hr, List.take_left]
      have hbl_le : b.len + 1 ≤ (shtMrp (trieSHTSeq T) (v - 1)).length := by omega
      rw [hmt, ← Nat.min_eq_left hbl_le, ← List.take_take]
      exact List.take_prefix _ _
    have hmem_take : ((trieSHTSeq T)[v - 1]'hv_W).take (b.len + 1) ∈ cphTrie T :=
      cphTrie_prefix_closed T _ (by rw [cphTrie_eq_shtBuild]; exact hmrp_sp.1) _ htake_pref
    have htake_eq : ((trieSHTSeq T)[v - 1]'hv_W).take (b.len + 1) =
        pd ((P.drop b.offset).take (b.len + 1)) := by
      rw [hW_v, pd_take]
      have h1 : (pd (triePathStr T x)).take (b.len + 1) =
          ((pd (triePathStr T x)).take (P.length - b.offset)).take (b.len + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [h1, ← pd_take, hmatch]
    rw [htake_eq] at hmem_take
    exact hb_max hmem_take
  have hb_len : ((cphTrie T).getD b.nodeId []).length = b.len := by
    rw [hb_path, length_pd, List.length_take, List.length_drop]; omega
  have hmrp_path_eq :
      (cphTrie T).getD (idx.mrpNode.getD v 0) [] = (cphTrie T).getD b.nodeId [] := by
    rw [hmrp_eq]
    exact (hb_pref_mrp.eq_of_length (le_antisymm hb_pref_mrp.length_le (by omega))).symm
  have hmrp_id_eq : idx.mrpNode.getD v 0 = b.nodeId := by
    have ha' : (cphTrie T).getD (idx.mrpNode.getD v 0) [] =
        (cphTrie T)[idx.mrpNode.getD v 0]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hb' : (cphTrie T).getD b.nodeId [] = (cphTrie T)[b.nodeId]'hb_node := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_node, Option.getD_some]
    rw [ha', hb'] at hmrp_path_eq
    have hfin : (⟨idx.mrpNode.getD v 0, by omega⟩ : Fin (cphTrie T).length) =
        ⟨b.nodeId, hb_node⟩ :=
      (List.nodup_iff_injective_getElem.mp (nodup_cphTrie T)) hmrp_path_eq
    exact congrArg Fin.val hfin
  have hv_pref_b : (cphTrie T).getD v [] <+: (cphTrie T).getD b.nodeId [] := by
    have h1 : (cphTrie T).getD v [] = shtNodeOf (trieSHTSeq T) (v - 1) := by
      rw [cphTrie_eq_shtBuild, shtNodeOf_eq_getElem (trieSHTSeq T) hv_W,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_shtBuild]; omega), Option.getD_some]
      congr 1; omega
    rw [h1, ← hmrp_path_eq, hmrp_eq]
    exact hmrp_sp.2.2.1
  exact ⟨hmrp_id_eq, isTreeAnc_of_prefix_validCPHTree hvt (by omega) hb_node hv_pref_b⟩

/-! ### Section 5: Verification of `filterLevelCandsAux` and `runTrieDP` -/

/-- Exact FP-node matching predicate for suffix `P.drop off`. -/
@[expose] def FPMatchSuffix (T : RevTrie α) (fpT : FPTrieData) (P : List α) (off v : ℕ) : Prop :=
  1 ≤ v ∧ v < fpT.numFPNodes ∧
  P.length - off ≤ fpT.fpDepth.getD v 0 ∧
  pd ((triePathStr T (fpT.repNode.getD v 0)).take (P.length - off)) = pd (P.drop off)

/-- Characterization of `FPMatchSuffix`. -/
theorem fpMatchSuffix_iff (T : RevTrie α) (fpT : FPTrieData) (P : List α) (off v : ℕ) :
    FPMatchSuffix T fpT P off v ↔
      1 ≤ v ∧ v < fpT.numFPNodes ∧
      P.length - off ≤ fpT.fpDepth.getD v 0 ∧
      pd ((triePathStr T (fpT.repNode.getD v 0)).take (P.length - off)) = pd (P.drop off) :=
  Iff.rfl

/-- Step-wise inductive invariant for `filterLevelCandsAux`. -/
private theorem filterLevelCandsAux_spec {T : RevTrie α} {idx : TrieCPHIndex α}
    (hspec : TrieCPHIndexSpec T idx) {P : List α} {sLast eLast : ℕ}
    {nextMap : Option AVLNatMap} {b : FactorBlock} {checks : List (ℕ × ℕ)} {B : ℕ}
    (hb_lt : b.offset + b.len < P.length)
    (hb_node : b.nodeId < (cphTrie T).length)
    (hb_path : (cphTrie T).getD b.nodeId [] = pd ((P.drop b.offset).take b.len))
    (hnext_spec : ∀ w, 1 ≤ w → w < idx.numFPNodes →
      let (okN, stN) := checkNextMatch idx sLast eLast nextMap w
      (okN = true ↔ FPMatchSuffix T idx.fpTrie P (b.offset + b.len) w) ∧
      stN ≤ 2 * Nat.log 2 (B + 1) + 1)
    (hchecks_len : checks.length ≤ alphabetSize P)
    (hchecks_sound : ∀ q ∈ checks, b.len ≤ q.1 ∧ b.offset + q.1 < P.length ∧
      q.2 = pdAt (P.drop b.offset) q.1)
    (hchecks_comp : ∀ z ∈ zeroPositions (pd (P.drop (b.offset + b.len))),
      (b.len + z, pdAt (P.drop b.offset) (b.len + z)) ∈ checks) :
    ∀ (ancs : List ℕ) (accMap : AVLNatMap) (accList : List ℕ),
      ancs.Nodup →
      accList.Nodup →
      (∀ v ∈ ancs, 1 ≤ v ∧ v < idx.numFPNodes) →
      (∀ v ∈ ancs, v ∉ accList) →
      accMap.Valid →
      AVLNatMap.Functional accMap →
      (∀ v, avlMapLookup accMap v = some 0 ↔ v ∈ accList) →
      (∀ v k, avlMapLookup accMap v = some k → k = 0) →
      accMap.elements.card = accList.length →
      accList.length + ancs.length ≤ B →
      let (fMap, fList, st) :=
        filterLevelCandsAux T idx sLast eLast nextMap b checks accMap accList ancs
      fMap.Valid ∧
      AVLNatMap.Functional fMap ∧
      fList.Nodup ∧
      (∀ v, avlMapLookup fMap v = some 0 ↔ v ∈ fList) ∧
      (∀ v k, avlMapLookup fMap v = some k → k = 0) ∧
      fMap.elements.card = fList.length ∧
      fList.length ≤ accList.length + ancs.length ∧
      (∀ v, v ∈ fList ↔ v ∈ accList ∨
        (v ∈ ancs ∧ idx.mrpNode.getD v 0 = b.nodeId ∧
          FPMatchSuffix T idx.fpTrie P b.offset v)) ∧
      st ≤ ancs.length *
        (alphabetSize P * (15 * trieAlphabetSize T + 15) + 4 * Nat.log 2 (B + 1) + 19) + 1 := by
  have hfp := hspec.2.2.1
  have hla := hspec.2.2.2.1
  have hpd := hspec.2.2.2.2.1
  have hV_len : (cphTrie T).length = idx.numFPNodes := by
    rw [cphTrie_eq_shtBuild, length_shtBuild, length_trieSHTSeq, hspec.1]
    have h1 := hfp.1; rw [hspec.2.1] at h1; omega
  have hN'_eq : idx.fpTrie.numFPNodes = idx.numFPNodes := by rw [hspec.1, hspec.2.1]
  have hfp_vt := hfp.2.2.1
  intro ancs
  induction ancs with
  | nil =>
    intro accMap accList _ hacc_nd _ _ hm_v hm_f hm_iff hm_0 hm_card _
    dsimp only [filterLevelCandsAux]
    refine ⟨hm_v, hm_f, hacc_nd, hm_iff, hm_0, hm_card, by simp, fun v => by simp, by simp⟩
  | cons v rest ih =>
    intro accMap accList hanc_nd hacc_nd hanc_rng hdisj hm_v hm_f hm_iff hm_0 hm_card hsum_B
    obtain ⟨hv_not_rest, hrest_nd⟩ := List.nodup_cons.mp hanc_nd
    obtain ⟨hv1, hvN'⟩ := hanc_rng v List.mem_cons_self
    have hv_not_acc : v ∉ accList := hdisj v List.mem_cons_self
    have hrest_rng : ∀ w ∈ rest, 1 ≤ w ∧ w < idx.numFPNodes :=
      fun w hw => hanc_rng w (List.mem_cons_of_mem v hw)
    have hrest_disj : ∀ w ∈ rest, w ∉ accList :=
      fun w hw => hdisj w (List.mem_cons_of_mem v hw)
    dsimp only [filterLevelCandsAux]
    by_cases hcond1 : idx.mrpNode.getD v 0 = b.nodeId ∧ b.len < idx.fpTrie.fpDepth.getD v 0
    · simp only [hcond1, and_self, ↓reduceIte]
      obtain ⟨hmrp_v, hdep_gt⟩ := hcond1
      have hla_q := hla.2.2.2 v hvN' b.len (by omega)
      rcases hla_eq : laQuery idx.laFP v b.len with ⟨w, stLA⟩
      rw [hla_eq] at hla_q; dsimp only at hla_q ⊢
      obtain ⟨hw_anc, hstLA_le⟩ := hla_q
      have hanc_info := parentAnc_lt_and_depth hfp_vt b.len v (by omega) (by omega)
      have hw_lt : w < idx.numFPNodes := by rw [hw_anc]; omega
      have hw_dep : idx.fpTrie.fpDepth.getD w 0 = idx.fpTrie.fpDepth.getD v 0 - b.len := by
        rw [hw_anc]; exact hanc_info.2.1
      have hw1 : 1 ≤ w := by
        by_contra h0; have hw0 : w = 0 := by omega
        rw [hw0, hfp_vt.2.1] at hw_dep; omega
      have hnx := hnext_spec w hw1 hw_lt
      rcases hnx_eq : checkNextMatch idx sLast eLast nextMap w with ⟨okNext, stNext⟩
      rw [hnx_eq] at hnx; dsimp only at hnx ⊢
      obtain ⟨hnx_iff, hstNext_le⟩ := hnx
      have hpd_w_drop : pd (triePathStr T (idx.fpTrie.repNode.getD w 0)) =
          pd ((triePathStr T (idx.fpTrie.repNode.getD v 0)).drop b.len) := by
        have hrep_v := hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by omega)
        rw [hw_anc]
        exact pd_repNode_parentAnc_eq hfp hrep_v.1 hrep_v.2.1 (by omega)
      cases okNext with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot_v : ¬ FPMatchSuffix T idx.fpTrie P b.offset v := by
          intro hmv
          have hmv_dep := hmv.2.2.1
          have hmv_w : FPMatchSuffix T idx.fpTrie P (b.offset + b.len) w := by
            refine ⟨hw1, by omega, by omega, ?_⟩
            rw [pd_take, hpd_w_drop, ← pd_take,
              show P.length - (b.offset + b.len) = P.length - b.offset - b.len by omega,
              ← List.drop_take]
            simpa only [List.drop_drop] using pd_drop_congr hmv.2.2.2 b.len
          exact Bool.false_ne_true (hnx_iff.mpr hmv_w)
        have hrec := ih accMap accList hrest_nd hacc_nd hrest_rng hrest_disj
          hm_v hm_f hm_iff hm_0 hm_card (by simp only [List.length_cons] at hsum_B; omega)
        rcases hr : filterLevelCandsAux T idx sLast eLast nextMap b checks accMap accList rest with
          ⟨fMap, fList, stR⟩
        rw [hr] at hrec; dsimp only at hrec ⊢
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hrec
        refine ⟨r1, r2, r3, r4, r5, r6, by simp only [List.length_cons]; omega, fun z => ?_, ?_⟩
        · rw [r8 z, List.mem_cons]
          constructor
          · rintro (ha | ⟨hz, hm, hf⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨Or.inr hz, hm, hf⟩
          · rintro (ha | ⟨rfl | hz, hm, hf⟩)
            · exact Or.inl ha
            · exact absurd hf hnot_v
            · exact Or.inr ⟨hz, hm, hf⟩
        · rw [List.length_cons, Nat.succ_mul]; omega
      | true =>
        simp only [↓reduceIte]
        have hmv_w : FPMatchSuffix T idx.fpTrie P (b.offset + b.len) w := hnx_iff.mp rfl
        have hrep_v := hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by omega)
        have hdep_v_ge : P.length - b.offset ≤ T.depth.getD (idx.fpTrie.repNode.getD v 0) 0 := by
          have := hmv_w.2.2.1; omega
        have hq_lt : ∀ q ∈ checks, q.1 < T.depth.getD (idx.fpTrie.repNode.getD v 0) 0 :=
          fun q hq => by have := (hchecks_sound q hq).2.1; omega
        have hcp := checkPDQueries_spec T hpd hrep_v.1 checks hq_lt
        rcases hcp_eq : checkPDQueries T idx.pdRA (idx.fpTrie.repNode.getD v 0) checks with
          ⟨okPD, stPD⟩
        rw [hcp_eq] at hcp; dsimp only at hcp ⊢
        obtain ⟨hcp_iff, hstPD_le⟩ := hcp
        have hmatch_iff : okPD = true ↔ FPMatchSuffix T idx.fpTrie P b.offset v := by
          rw [hcp_iff]
          constructor
          · intro hall_q
            refine ⟨hv1, by omega, by omega, ?_⟩
            set X := triePathStr T (idx.fpTrie.repNode.getD v 0)
            have hX_split : X.take (P.length - b.offset) =
                X.take b.len ++ (X.drop b.len).take (P.length - (b.offset + b.len)) := by
              rw [← List.take_add, show b.len + (P.length - (b.offset + b.len)) =
                P.length - b.offset by omega]
            have hP_split : P.drop b.offset =
                (P.drop b.offset).take b.len ++ P.drop (b.offset + b.len) := by
              rw [← List.drop_drop, List.take_append_drop]
            have hb_N' : b.nodeId < idx.numFPNodes := by omega
            have hA_eq : pd (X.take b.len) = pd ((P.drop b.offset).take b.len) := by
              have hpref : (cphTrie T).getD b.nodeId [] <+: pd X := by
                rw [prefix_pd_repNode_iff_mrp_euler hspec hb_N' hv1 hvN', hmrp_v]
                have hrng := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b.nodeId hb_N'
                exact ⟨le_refl _, hrng.1⟩
              rw [hb_path, prefix_pd_iff_take_eq] at hpref
              have hlen_bl : ((P.drop b.offset).take b.len).length = b.len := by
                rw [List.length_take, List.length_drop]; omega
              rw [hlen_bl] at hpref
              exact hpref.2
            have hB_eq : pd ((X.drop b.len).take (P.length - (b.offset + b.len))) =
                pd (P.drop (b.offset + b.len)) := by
              rw [pd_take, ← hpd_w_drop, ← pd_take]; exact hmv_w.2.2.2
            rw [hX_split, hP_split]
            refine pd_append_eq_of_zeroPositions hA_eq hB_eq fun z hz => ?_
            rw [hB_eq] at hz
            have hz_lt : z < P.length - (b.offset + b.len) := by
              have := ((mem_zeroPositions_iff _ z).mp hz).1
              rwa [length_pd, List.length_drop] at this
            have hlenA : (X.take b.len).length = b.len := by
              rw [List.length_take, length_triePathStr]; omega
            have hlenC : ((P.drop b.offset).take b.len).length = b.len := by
              rw [List.length_take, List.length_drop]; omega
            rw [hlenA, hlenC, ← hX_split, ← hP_split,
              pdAt_take X (by omega : b.len + z < P.length - b.offset)]
            exact hall_q (b.len + z, pdAt (P.drop b.offset) (b.len + z)) (hchecks_comp z hz)
          · intro hmv q hq
            obtain ⟨_, hq_ltP, hq_val⟩ := hchecks_sound q hq
            rw [hq_val, ← pdAt_take (triePathStr T (idx.fpTrie.repNode.getD v 0))
              (show q.1 < P.length - b.offset by omega)]
            have hopt := congrArg (·[q.1]?) hmv.2.2.2
            rw [List.getElem?_eq_getElem
                (by rw [length_pd, List.length_take, length_triePathStr]; omega),
              List.getElem?_eq_getElem (by rw [length_pd, List.length_drop]; omega),
              Option.some.injEq, getElem_pd, getElem_pd] at hopt
            exact hopt
        cases okPD with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot_v : ¬ FPMatchSuffix T idx.fpTrie P b.offset v :=
            fun h => Bool.false_ne_true (hmatch_iff.mpr h)
          have hrec := ih accMap accList hrest_nd hacc_nd hrest_rng hrest_disj
            hm_v hm_f hm_iff hm_0 hm_card (by simp only [List.length_cons] at hsum_B; omega)
          rcases hr : filterLevelCandsAux T idx sLast eLast nextMap b checks accMap accList rest
            with ⟨fMap, fList, stR⟩
          rw [hr] at hrec; dsimp only at hrec ⊢
          obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hrec
          have hstPD_b : stPD ≤ alphabetSize P * (15 * trieAlphabetSize T + 15) + 1 :=
            hstPD_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hchecks_len) 1)
          refine ⟨r1, r2, r3, r4, r5, r6, by simp only [List.length_cons]; omega, fun z => ?_, ?_⟩
          · rw [r8 z, List.mem_cons]
            constructor
            · rintro (ha | ⟨hz, hm, hf⟩)
              · exact Or.inl ha
              · exact Or.inr ⟨Or.inr hz, hm, hf⟩
            · rintro (ha | ⟨rfl | hz, hm, hf⟩)
              · exact Or.inl ha
              · exact absurd hf hnot_v
              · exact Or.inr ⟨hz, hm, hf⟩
          · rw [List.length_cons, Nat.succ_mul]; omega
        | true =>
          simp only [↓reduceIte]
          have hmv_v : FPMatchSuffix T idx.fpTrie P b.offset v := hmatch_iff.mp rfl
          have hv_none : avlMapLookup accMap v = none := by
            cases hl : avlMapLookup accMap v with
            | none => rfl
            | some k =>
              have hk0 : k = 0 := hm_0 v k hl
              subst hk0
              exact absurd ((hm_iff v).mp hl) hv_not_acc
          have hfresh := (avlMapLookup_eq_none_iff hm_v hm_f v).mp hv_none
          obtain ⟨hins_v, hins_f, hins_el, _⟩ := avlMapInsert_spec hm_v hm_f (v := 0) hfresh
          have hstIns_le : avlMapInsertSteps accMap v 0 ≤ 2 * Nat.log 2 (B + 1) + 1 := by
            have h1 := avlMapInsertSteps_le hm_v v 0
            have h2 : Nat.log 2 (accMap.elements.card + 1) ≤ Nat.log 2 (B + 1) :=
              Nat.log_mono_right (by simp only [List.length_cons] at hsum_B; omega)
            omega
          have hcard' : (avlMapInsert accMap v 0).elements.card = (v :: accList).length := by
            rw [hins_el, Finset.card_insert_of_notMem (hfresh 0), hm_card, List.length_cons]
          have hm'_iff : ∀ z, avlMapLookup (avlMapInsert accMap v 0) z = some 0 ↔
              z ∈ v :: accList := by
            intro z
            rw [avlMapLookup_eq_some_iff hins_v hins_f, hins_el, Finset.mem_insert,
              ← avlMapLookup_eq_some_iff hm_v hm_f, hm_iff, List.mem_cons]
            constructor
            · rintro (heq | hz)
              · left; have := congrArg (fun p => (ofLex p).1) heq; simpa using this
              · exact Or.inr hz
            · rintro (rfl | hz)
              · exact Or.inl rfl
              · exact Or.inr hz
          have hm'_0 : ∀ z k, avlMapLookup (avlMapInsert accMap v 0) z = some k → k = 0 := by
            intro z k hk
            rw [avlMapLookup_eq_some_iff hins_v hins_f, hins_el, Finset.mem_insert] at hk
            rcases hk with heq | hold
            · have := congrArg (fun p => (ofLex p).2) heq; simp only [ofLex_toLex] at this; omega
            · exact hm_0 z k ((avlMapLookup_eq_some_iff hm_v hm_f z k).mpr hold)
          have hrec := ih (avlMapInsert accMap v 0) (v :: accList) hrest_nd
            (List.nodup_cons.mpr ⟨hv_not_acc, hacc_nd⟩) hrest_rng
            (fun z hz hm => by
              rw [List.mem_cons] at hm
              rcases hm with rfl | hza
              · exact hv_not_rest hz
              · exact hrest_disj z hz hza)
            hins_v hins_f hm'_iff hm'_0 hcard'
            (by simp only [List.length_cons] at hsum_B ⊢; omega)
          rcases hr : filterLevelCandsAux T idx sLast eLast nextMap b checks
              (avlMapInsert accMap v 0) (v :: accList) rest with ⟨fMap, fList, stR⟩
          rw [hr] at hrec; dsimp only at hrec ⊢
          obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hrec
          have hstPD_b : stPD ≤ alphabetSize P * (15 * trieAlphabetSize T + 15) + 1 :=
            hstPD_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hchecks_len) 1)
          refine ⟨r1, r2, r3, r4, r5, r6, by simp only [List.length_cons] at r7 ⊢; omega,
            fun z => ?_, ?_⟩
          · rw [r8 z, List.mem_cons, List.mem_cons]
            constructor
            · rintro ((rfl | ha) | ⟨hz, hm, hf⟩)
              · exact Or.inr ⟨Or.inl rfl, hmrp_v, hmv_v⟩
              · exact Or.inl ha
              · exact Or.inr ⟨Or.inr hz, hm, hf⟩
            · rintro (ha | ⟨rfl | hz, hm, hf⟩)
              · exact Or.inl (Or.inr ha)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨hz, hm, hf⟩
          · rw [List.length_cons, Nat.succ_mul]; omega
    · simp only [hcond1, ↓reduceIte]
      have hnot_v :
          ¬ (idx.mrpNode.getD v 0 = b.nodeId ∧ FPMatchSuffix T idx.fpTrie P b.offset v) := by
        rintro ⟨hm, hf⟩
        exact hcond1 ⟨hm, by have := hf.2.2.1; omega⟩
      have hrec := ih accMap accList hrest_nd hacc_nd hrest_rng hrest_disj
        hm_v hm_f hm_iff hm_0 hm_card (by simp only [List.length_cons] at hsum_B; omega)
      rcases hr : filterLevelCandsAux T idx sLast eLast nextMap b checks accMap accList rest with
        ⟨fMap, fList, stR⟩
      rw [hr] at hrec; dsimp only at hrec ⊢
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hrec
      refine ⟨r1, r2, r3, r4, r5, r6, by simp only [List.length_cons]; omega, fun z => ?_, ?_⟩
      · rw [r8 z, List.mem_cons]
        constructor
        · rintro (ha | ⟨hz, hm, hf⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hz, hm, hf⟩
        · rintro (ha | ⟨rfl | hz, hm, hf⟩)
          · exact Or.inl ha
          · exact absurd ⟨hm, hf⟩ hnot_v
          · exact Or.inr ⟨hz, hm, hf⟩
      · rw [List.length_cons, Nat.succ_mul]; omega

/-- Specification of `runTrieDP` over a non-empty right-to-left check list `revChecks`. -/
theorem runTrieDP_spec {T : RevTrie α} {idx : TrieCPHIndex α}
    (hspec : TrieCPHIndexSpec T idx) {P : List α} {sLast eLast : ℕ} :
    ∀ (revChecks : List (FactorBlock × List (ℕ × ℕ))) (nextMap : Option AVLNatMap)
      (startOff endOff : ℕ),
      revChecks ≠ [] →
      endOff < P.length →
      RevBlocksPartition (revChecks.map Prod.fst) startOff endOff →
      (∀ p ∈ revChecks,
        p.1.nodeId < (cphTrie T).length ∧
        (cphTrie T).getD p.1.nodeId [] = pd ((P.drop p.1.offset).take p.1.len) ∧
        (p.1.offset + p.1.len < P.length →
          pd ((P.drop p.1.offset).take (p.1.len + 1)) ∉ cphTrie T) ∧
        p.2.length ≤ alphabetSize P ∧
        (∀ q ∈ p.2, p.1.len ≤ q.1 ∧ p.1.offset + q.1 < P.length ∧
          q.2 = pdAt (P.drop p.1.offset) q.1) ∧
        (∀ z ∈ zeroPositions (pd (P.drop (p.1.offset + p.1.len))),
          (p.1.len + z, pdAt (P.drop p.1.offset) (p.1.len + z)) ∈ p.2)) →
      (∀ w, 1 ≤ w → w < idx.numFPNodes →
        let (okN, stN) := checkNextMatch idx sLast eLast nextMap w
        (okN = true ↔ FPMatchSuffix T idx.fpTrie P endOff w) ∧
        stN ≤ 2 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 1) →
      let (res, st) := runTrieDP T idx sLast eLast nextMap revChecks
      res.Nodup ∧
      (∀ v, v ∈ res ↔ FPMatchSuffix T idx.fpTrie P startOff v) ∧
      st ≤ (endOff - startOff) *
        (alphabetSize P * (15 * trieAlphabetSize T + 15) +
          4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22) + 1 := by
  have hN'_eq : idx.numFPNodes = (buildFpTrie T).numFPNodes := hspec.1
  have hfp_eq : idx.fpTrie = buildFpTrie T := hspec.2.1
  have hvt := hspec.2.2.2.2.2.1
  have hV_len : (cphTrie T).length = idx.numFPNodes := by
    rw [cphTrie_eq_shtBuild, length_shtBuild, length_trieSHTSeq, hN'_eq]
    have h1 := hspec.2.2.1.1; rw [hfp_eq] at h1; omega
  have hd0 : idx.cphDepth.getD 0 0 = 0 := by
    rw [hvt.2.2.2.2.2.2.1 0 hvt.1, hvt.2.2.1]; rfl
  have hpar_cph : ∀ u < idx.numFPNodes, u ≠ 0 →
      idx.cphParent.getD u 0 < idx.numFPNodes ∧
      idx.cphDepth.getD u 0 = idx.cphDepth.getD (idx.cphParent.getD u 0) 0 + 1 :=
    fun u hu hu0 => by
      obtain ⟨h1, h2⟩ := hvt.2.2.2.2.2.2.2.1 u (by omega) hu0
      exact ⟨by omega, h2⟩
  intro revChecks
  induction revChecks with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons p rest ih =>
    rcases p with ⟨b, checks⟩
    intro nextMap startOff endOff _ hend_lt hpart hall hnext_spec
    simp only [List.map_cons, RevBlocksPartition] at hpart
    obtain ⟨hb_len1, hb_end, hpart_rest⟩ := hpart
    obtain ⟨hb_node, hb_path, hb_max, hch_len, hch_snd, hch_cmp⟩ :=
      hall (b, checks) List.mem_cons_self
    dsimp only at hb_node hb_path hb_max hch_len hch_snd hch_cmp
    have hb_lt : b.offset + b.len < P.length := by omega
    have hb_max' : pd ((P.drop b.offset).take (b.len + 1)) ∉ cphTrie T := hb_max hb_lt
    have hb_dep : idx.cphDepth.getD b.nodeId 0 = b.len := by
      rw [hvt.2.2.2.2.2.2.1 b.nodeId hb_node, hb_path, length_pd, List.length_take,
        List.length_drop]; omega
    have hb_le_h : b.len ≤ shtHeight (cphTrie T) := by
      have hmem : (cphTrie T).getD b.nodeId [] ∈ cphTrie T := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_node, Option.getD_some]
        exact List.getElem_mem hb_node
      have h1 := length_le_shtHeight hmem
      rw [hb_path, length_pd, List.length_take, List.length_drop] at h1; omega
    have hb_le_min : b.len ≤ min P.length (shtHeight (cphTrie T)) := le_min (by omega) hb_le_h
    have hancs_sp := collectNonRootAncs_spec hd0 hpar_cph b.len b.nodeId (by omega) (by omega)
    dsimp only at hancs_sp
    set ancs := collectNonRootAncs idx.cphParent b.len b.nodeId
    obtain ⟨hancs_len, hancs_nd, hancs_mem, hancs_comp⟩ := hancs_sp
    have hnext_b : ∀ w, 1 ≤ w → w < idx.numFPNodes →
        let (okN, stN) := checkNextMatch idx sLast eLast nextMap w
        (okN = true ↔ FPMatchSuffix T idx.fpTrie P (b.offset + b.len) w) ∧
        stN ≤ 2 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 1 := by
      rw [hb_end]; exact hnext_spec
    have hfl := filterLevelCandsAux_spec hspec (B := min P.length (shtHeight (cphTrie T)))
      hb_lt hb_node hb_path hnext_b hch_len hch_snd hch_cmp
      ancs .nil [] hancs_nd List.nodup_nil
      (fun v hv => ⟨(hancs_mem v hv).1, (hancs_mem v hv).2.1⟩)
      (fun _ _ => List.not_mem_nil) avlMap_valid_nil avlMap_functional_nil
      (fun v => by
        rw [avlMapLookup_eq_some_iff avlMap_valid_nil avlMap_functional_nil]
        simp)
      (fun v k hk => by
        rw [avlMapLookup_eq_some_iff avlMap_valid_nil avlMap_functional_nil] at hk
        simp at hk)
      (by simp) (by rw [List.length_nil, Nat.zero_add, hancs_len, hb_dep]; exact hb_le_min)
    rcases hfl_eq : filterLevelCandsAux T idx sLast eLast nextMap b checks .nil [] ancs with
      ⟨curMap, curList, stL⟩
    rw [hfl_eq] at hfl; dsimp only at hfl
    obtain ⟨hm_v, hm_f, hl_nd, hm_iff, hm_0, hm_card, hl_len, hl_mem, hstL⟩ := hfl
    have hl_exact : ∀ v, v ∈ curList ↔ FPMatchSuffix T idx.fpTrie P b.offset v := by
      intro v
      rw [hl_mem v]
      simp only [List.not_mem_nil, false_or]
      constructor
      · exact fun h => h.2.2
      · intro hmv
        have hvN' : v < idx.numFPNodes := by
          have := hmv.2.1; rw [hfp_eq, ← hN'_eq] at this; exact this
        obtain ⟨hmrp_eq, hanc_vb⟩ := mrp_eq_and_anc_of_nonfinal_match hspec hb_node hb_path hb_max'
          hb_lt hmv.1 hvN' hmv.2.2.1 hmv.2.2.2
        exact ⟨hancs_comp v hmv.1 hvN' hanc_vb, hmrp_eq, hmv⟩
    have hstL_b : stL ≤ b.len *
        (alphabetSize P * (15 * trieAlphabetSize T + 15) +
          4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 19) + 1 := by
      rwa [hancs_len, hb_dep] at hstL
    cases rest with
    | nil =>
      simp only [List.map_nil, RevBlocksPartition] at hpart_rest
      dsimp only [runTrieDP]
      rw [hfl_eq]; dsimp only
      refine ⟨hl_nd, by rw [hpart_rest]; exact hl_exact, ?_⟩
      have hdiff : endOff - startOff = b.len := by omega
      rw [hdiff]
      have hmul : b.len *
          (alphabetSize P * (15 * trieAlphabetSize T + 15) +
            4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22) =
          b.len * (alphabetSize P * (15 * trieAlphabetSize T + 15) +
            4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 19) + 3 * b.len := by
        rw [Nat.mul_comm 3 b.len, ← Nat.mul_add]
      omega
    | cons p2 rest2 =>
      have hnext' : ∀ w, 1 ≤ w → w < idx.numFPNodes →
          let (okN, stN) := checkNextMatch idx sLast eLast (some curMap) w
          (okN = true ↔ FPMatchSuffix T idx.fpTrie P b.offset w) ∧
          stN ≤ 2 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 1 := by
        intro w _ _
        dsimp only [checkNextMatch]
        refine ⟨?_, ?_⟩
        · cases hl : avlMapLookup curMap w with
          | none =>
            simp only [Bool.false_eq_true, false_iff]
            intro hmv
            have h1 := (hm_iff w).mpr ((hl_exact w).mpr hmv)
            rw [hl] at h1; cases h1
          | some k =>
            have hk0 : k = 0 := hm_0 w k hl
            subst hk0
            simp only [true_iff]
            exact (hl_exact w).mp ((hm_iff w).mp hl)
        · have h1 := avlMapLookupSteps_le hm_v w
          have h2 : curMap.elements.card ≤ min P.length (shtHeight (cphTrie T)) := by
            rw [hm_card]; simp only [List.length_nil, Nat.zero_add, hancs_len, hb_dep] at hl_len
            omega
          have h3 : Nat.log 2 (curMap.elements.card + 1) ≤
              Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) :=
            Nat.log_mono_right (by omega)
          omega
      have hrec := ih (some curMap) startOff b.offset (List.cons_ne_nil _ _) (by omega)
        hpart_rest (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hnext'
      rcases hdp_eq : runTrieDP T idx sLast eLast (some curMap) (p2 :: rest2) with ⟨finalList, stR⟩
      rw [hdp_eq] at hrec; dsimp only at hrec
      dsimp only [runTrieDP]
      rw [hfl_eq]; dsimp only
      rw [hdp_eq]; dsimp only
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have hstart_le : startOff ≤ b.offset := by
        have hsum_le : ∀ (l : List FactorBlock) (s e : ℕ), RevBlocksPartition l s e → s ≤ e := by
          intro l
          induction l with
          | nil => intro s e h; simp only [RevBlocksPartition] at h; omega
          | cons bh bt ih_l =>
            intro s e h; obtain ⟨_, h1, h2⟩ := h
            have := ih_l s bh.offset h2; omega
        exact hsum_le _ _ _ hpart_rest
      set K := alphabetSize P * (15 * trieAlphabetSize T + 15) +
        4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22
      have hsplit : (endOff - startOff) * K = b.len * K + (b.offset - startOff) * K := by
        rw [← Nat.add_mul]; congr 1; omega
      have hK_exp : b.len * K =
          b.len * (alphabetSize P * (15 * trieAlphabetSize T + 15) +
            4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 19) + 3 * b.len := by
        dsimp only [K]; rw [Nat.mul_comm 3 b.len, ← Nat.mul_add]
      have hstR := hrec.2.2
      change stR ≤ (b.offset - startOff) * K + 1 at hstR
      omega

end TrieMatchingCore

end

end Papers.arxiv_2106_01595

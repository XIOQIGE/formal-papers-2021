module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangsoo Park, Sung Gwan Park, Bastien
   Cazaux, Kunsoo Park, Eric Rivals, "A Linear Time Algorithm for Constructing Hierarchical
   Overlap Graphs", arXiv:2102.12824v1, https://arxiv.org/abs/2102.12824v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.BFSCorrect
public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.TrieModel
public import Papers.arxiv_2102_12824.Algorithm
public import Papers.arxiv_2102_12824.Defs
public import Papers.arxiv_2102_12824.WordRAM.Model

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# BFS Contraction Model and Lossless Word-RAM Encoding for `HOG(P)`

Defines the pure Phase 6 BFS contraction state machine (`ContractState`, `contractStep`,
`contractLoop`), the flat output encoding `encodeHOG`, and the lossless decoder `decodeHOG`,
proving `length_encodeHOG_le` (`≤ 4 * ‖P‖ + 5`) and `decodeHOG_encodeHOG`
(`decodeHOG inp.patterns (encodeHOG inp) = hog inp.patterns`).

## Main definitions

* `Papers.«arxiv-2102.12824».ContractState`, `contractStep`, `contractLoop`
* `Papers.«arxiv-2102.12824».hogMarkFn`, `encodeHOG`, `decodeHOG`

## Main results

* `Papers.«arxiv-2102.12824».length_encodeHOG_le`
* `Papers.«arxiv-2102.12824».decodeHOG_encodeHOG`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.WordRAM.AhoCorasick

/-! ## BFS contraction model, `encodeHOG`, and lossless `decodeHOG` -/

/-- Pure state of Phase 6 BFS trie contraction and flat output emission. -/
structure ContractState where
  /-- Nearest marked trie ancestor of each visited state. -/
  nearAnc : ℕ → ℕ
  /-- Nearest marked failure-path suffix of each visited state. -/
  nearFail : ℕ → ℕ
  /-- Dense HOG vertex ID `0 .. hogCnt - 1` assigned to each marked state. -/
  hogId : ℕ → ℕ
  /-- Number of HOG vertices emitted so far (`≥ 1`, root `0` is ID `0`). -/
  hogCnt : ℕ
  /-- Flat sequence of 4-tuples `[hp_0, hf_0, patIdx_0, depth_0, …]` emitted so far. -/
  entries : List ℕ

/-- Initial Phase 6 state after emitting root `0` as `(0, 0, 0, 0)`. -/
@[expose] def ContractState.init : ContractState where
  nearAnc _ := 0
  nearFail _ := 0
  hogId _ := 0
  hogCnt := 1
  entries := [0, 0, 0, 0]

/-- Single BFS contraction step processing nonzero trie state `u`. -/
@[expose] def contractStep (H : HTrie) (fail marked : ℕ → ℕ) (u : ℕ)
    (st : ContractState) : ContractState :=
  let hp := st.nearAnc (H.parent u)
  let hf := st.nearFail (fail u)
  if 0 < marked u then
    { nearAnc := Function.update st.nearAnc u u
      nearFail := Function.update st.nearFail u u
      hogId := Function.update st.hogId u st.hogCnt
      hogCnt := st.hogCnt + 1
      entries := st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u] }
  else
    { st with
      nearAnc := Function.update st.nearAnc u hp
      nearFail := Function.update st.nearFail u hf }

/-- Execute `k` consecutive BFS contraction steps starting at queue index `idx`. -/
@[expose] def contractLoop (H : HTrie) (B : PBFS) (marked : ℕ → ℕ) :
    ℕ → ℕ → ContractState → ContractState
  | 0, _, st => st
  | k + 1, idx, st =>
    contractLoop H B marked k (idx + 1) (contractStep H B.fail marked (B.queue idx) st)

/-- `ContractState.init.entries` has length `4`. -/
theorem ContractState.init_entries_length : ContractState.init.entries.length = 4 := rfl

/-- Zero iterations of `contractLoop` leave `st` unchanged. -/
theorem contractLoop_zero (H : HTrie) (B : PBFS) (marked : ℕ → ℕ) (idx : ℕ)
    (st : ContractState) : contractLoop H B marked 0 idx st = st := rfl

/-- Field projections of `contractStep` when `0 < marked u`. -/
theorem contractStep_of_pos (H : HTrie) (fail marked : ℕ → ℕ) (u : ℕ) (st : ContractState)
    (hmu : 0 < marked u) :
    let st₁ := contractStep H fail marked u st
    st₁.nearAnc = Function.update st.nearAnc u u ∧
    st₁.nearFail = Function.update st.nearFail u u ∧
    st₁.hogId = Function.update st.hogId u st.hogCnt ∧
    st₁.hogCnt = st.hogCnt + 1 ∧
    st₁.entries = st.entries ++
      [st.hogId (st.nearAnc (H.parent u)), st.hogId (st.nearFail (fail u)),
        H.patIdx u, H.base.depth u] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [contractStep, hmu, ↓reduceIte]

/-- Field projections of `contractStep` when `¬(0 < marked u)`. -/
theorem contractStep_of_not_pos (H : HTrie) (fail marked : ℕ → ℕ) (u : ℕ) (st : ContractState)
    (hmu : ¬(0 < marked u)) :
    let st₁ := contractStep H fail marked u st
    st₁.nearAnc = Function.update st.nearAnc u (st.nearAnc (H.parent u)) ∧
    st₁.nearFail = Function.update st.nearFail u (st.nearFail (fail u)) ∧
    st₁.hogId = st.hogId ∧
    st₁.hogCnt = st.hogCnt ∧
    st₁.entries = st.entries := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [contractStep, hmu, ↓reduceIte]

/-- Canonical `0`/`1` marker indicator for `hogVertices P` on trie states. -/
def hogMarkFn (P : List (List ℕ)) (T : PTrie) (u : ℕ) : ℕ :=
  if u < T.numStates ∧ T.strOf u ∈ hogVertices P then 1 else 0

/-- Unfolding characterization of `hogMarkFn`. -/
theorem hogMarkFn_eq (P : List (List ℕ)) (T : PTrie) (u : ℕ) :
    hogMarkFn P T u = if u < T.numStates ∧ T.strOf u ∈ hogVertices P then 1 else 0 := by
  rfl

/-- Flat Word-RAM output list encoding `HOG(P)`: `[|V|, hp₀, hf₀, pi₀, d₀, …]`. -/
def encodeHOG (inp : HOGInput) : List ℕ :=
  let H := HTrie.build inp.patterns
  let B := PBFS.build H.base inp.alphabetSize
  let st := contractLoop H B (hogMarkFn inp.patterns H.base) B.qTail 0 ContractState.init
  st.hogCnt :: st.entries

/-- Unfolding characterization of `encodeHOG`. -/
theorem encodeHOG_eq (inp : HOGInput) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    let st := contractLoop H B (hogMarkFn inp.patterns H.base) B.qTail 0 ContractState.init
    encodeHOG inp = st.hogCnt :: st.entries := by
  rfl

/-- Pure lossless decoder reconstructing the mathematical `HierarchicalOverlapGraph ℕ` directly
from the input strings `P` and the Word-RAM flat output list `[k, hp₀, hf₀, pi₀, d₀, …]`. -/
def decodeHOG (P : List (List ℕ)) (out : List ℕ) : HierarchicalOverlapGraph ℕ :=
  let k := out.headD 0
  let body := out.tail
  let nodeStr : ℕ → List ℕ := fun i =>
    (P.getD (body.getD (4 * i + 2) 0) []).take (body.getD (4 * i + 3) 0)
  let nodeParent : ℕ → ℕ := fun i => body.getD (4 * i) 0
  let nodeFail : ℕ → ℕ := fun i => body.getD (4 * i + 1) 0
  { vertices := (Finset.range k).image nodeStr
    treeGraph := ⟨fun x y => ∃ i, 1 ≤ i ∧ i < k ∧ x = nodeStr (nodeParent i) ∧ y = nodeStr i⟩
    failGraph := ⟨fun x y => ∃ i, 1 ≤ i ∧ i < k ∧ x = nodeStr i ∧ y = nodeStr (nodeFail i)⟩ }

/-- Phase 6 BFS contraction loop invariant at queue index `idx ≤ B.qTail`. -/
private structure ContractInv (P : List (List ℕ)) (H : HTrie) (B : PBFS) (marked : ℕ → ℕ)
    (idx : ℕ) (st : ContractState) : Prop where
  cnt_pos : 1 ≤ st.hogCnt
  cnt_le : st.hogCnt ≤ idx + 1
  entries_len : st.entries.length = 4 * st.hogCnt
  root_entry : st.entries.getD 0 0 = 0 ∧ st.entries.getD 1 0 = 0 ∧
    st.entries.getD 2 0 = 0 ∧ st.entries.getD 3 0 = 0
  nearAnc_zero : st.nearAnc 0 = 0
  nearFail_zero : st.nearFail 0 = 0
  hogId_zero : st.hogId 0 = 0
  -- For every processed state `u` (`u = 0` or `u = B.queue j` with `j < idx`):
  nearAnc_spec : ∀ u, (u = 0 ∨ ∃ j < idx, B.queue j = u) →
    st.nearAnc u < H.base.numStates ∧
    (st.nearAnc u = 0 ∨ ∃ j < idx, B.queue j = st.nearAnc u) ∧
    0 < marked (st.nearAnc u) ∧
    H.base.strOf (st.nearAnc u) = nearestMarkedPrefix (hogVertices P) (H.base.strOf u)
  nearFail_spec : ∀ u, (u = 0 ∨ ∃ j < idx, B.queue j = u) →
    st.nearFail u < H.base.numStates ∧
    (st.nearFail u = 0 ∨ ∃ j < idx, B.queue j = st.nearFail u) ∧
    0 < marked (st.nearFail u) ∧
    H.base.strOf (st.nearFail u) = nearestMarkedSuffix P (hogVertices P) (H.base.strOf u)
  hogId_spec : ∀ u, (u = 0 ∨ ∃ j < idx, B.queue j = u) → 0 < marked u →
    st.hogId u < st.hogCnt ∧
    (P.getD (st.entries.getD (4 * st.hogId u + 2) 0) []).take
      (st.entries.getD (4 * st.hogId u + 3) 0) = H.base.strOf u ∧
    (u = 0 → st.hogId u = 0) ∧
    (0 < u → 0 < st.hogId u)
  entry_spec : ∀ i < st.hogCnt,
    ∃ u < H.base.numStates, (u = 0 ∨ ∃ j < idx, B.queue j = u) ∧
      0 < marked u ∧ st.hogId u = i ∧
      (P.getD (st.entries.getD (4 * i + 2) 0) []).take (st.entries.getD (4 * i + 3) 0) =
        H.base.strOf u ∧
      (1 ≤ i →
        let hp := st.entries.getD (4 * i) 0
        let hf := st.entries.getD (4 * i + 1) 0
        hp < i ∧ hf < i ∧
        (P.getD (st.entries.getD (4 * hp + 2) 0) []).take (st.entries.getD (4 * hp + 3) 0) =
          nearestMarkedPrefix (hogVertices P) (H.base.strOf u).dropLast ∧
        (P.getD (st.entries.getD (4 * hf + 2) 0) []).take (st.entries.getD (4 * hf + 3) 0) =
          nearestMarkedSuffix P (hogVertices P) (failure P (H.base.strOf u)))

private theorem getD_append_left {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {xs ys : List ℕ} {i : ℕ} (hi : xs.length ≤ i)
    (_hlt : i - xs.length < ys.length) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem contractLoop_spec (inp : HOGInput) (hv : inp.Valid) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    let marked := hogMarkFn inp.patterns H.base
    ∀ k idx st, idx + k = B.qTail → ContractInv inp.patterns H B marked idx st →
      ContractInv inp.patterns H B marked B.qTail (contractLoop H B marked k idx st) := by
  dsimp only
  set P := inp.patterns
  set σ := inp.alphabetSize
  set H := HTrie.build P
  have hbase : H.base = PTrie.build P := HTrie.build_base_eq P
  obtain ⟨hT, _, _, _, _⟩ := hbase ▸ build_trie_spec P σ hv
  have hE := HTrie.build_spec P σ hv
  have hAuto := hbase ▸ build_bfs_spec P σ hv
  obtain ⟨hqTail, hq_bounds, hq_inj, hq_surj, hq_mono⟩ := hbase ▸ bfs_queue_spec P σ hv
  set B := PBFS.build H.base σ
  set marked := hogMarkFn P H.base
  have hmark_iff : ∀ u < H.base.numStates, 0 < marked u ↔ H.base.strOf u ∈ hogVertices P := by
    intro u hu
    dsimp only [marked, hogMarkFn]
    split_ifs with h <;> simp_all
  intro k
  induction k with
  | zero =>
    intro idx st hsum hinv
    obtain rfl : idx = B.qTail := by omega
    exact hinv
  | succ k' ih =>
    intro idx st hsum hinv
    have hidx : idx < B.qTail := by omega
    set u := B.queue idx
    obtain ⟨hu0, hu_lt⟩ := hq_bounds idx hidx
    have hu_ne_str : H.base.strOf u ≠ [] := hT.str_ne_nil u hu0 hu_lt
    -- Any state `w` with `depth w < depth u` was already processed at some index `< idx`
    -- (or is `0`).
    have hproc_lt_depth : ∀ w < H.base.numStates, H.base.depth w < H.base.depth u →
        w = 0 ∨ ∃ j < idx, B.queue j = w := by
      intro w hw hdw
      rcases Nat.eq_zero_or_pos w with rfl | hw0
      · exact Or.inl rfl
      · obtain ⟨j, hj, hqj⟩ := hq_surj w hw0 hw
        refine Or.inr ⟨j, ?_, hqj⟩
        by_contra hge
        have := hq_mono idx j (Nat.le_of_not_lt hge) hj
        rw [hqj] at this
        dsimp only [u] at hdw
        omega
    -- Both `pu = H.parent u` and `fu = B.fail u` have strictly smaller depth than `u`.
    set pu := H.parent u
    have hpu_lt : pu < H.base.numStates := lt_trans (hE.parent_spec u hu0 hu_lt).1 hu_lt
    have hpu_dep : H.base.depth pu < H.base.depth u := by
      rw [hT.depth_eq pu hpu_lt, hT.depth_eq u hu_lt, ← (hE.parent_spec u hu0 hu_lt).2,
        List.length_dropLast]
      have hpos : 0 < (H.base.strOf u).length := List.length_pos_iff.mpr hu_ne_str
      dsimp only [H] at hpos ⊢
      omega
    have hpu_proc := hproc_lt_depth pu hpu_lt hpu_dep
    obtain ⟨hfu_lt, hfu_str, hfu_dep⟩ := hAuto.fail_spec u hu_lt hu0
    have hfu_proc := hproc_lt_depth (B.fail u) hfu_lt hfu_dep
    have hu_fresh : ∀ j < idx, B.queue j ≠ u := fun j hj h =>
      hj.ne (hq_inj j (lt_trans hj hidx) idx hidx h)
    have hproc_ne_u : ∀ w, (w = 0 ∨ ∃ j < idx, B.queue j = w) → w ≠ u := by
      rintro w (rfl | ⟨j, hj, rfl⟩)
      · exact hu0.ne
      · exact hu_fresh j hj
    have hproc_ext : ∀ w, (w = 0 ∨ ∃ j < idx, B.queue j = w) →
        w = 0 ∨ ∃ j < idx + 1, B.queue j = w := fun w hw =>
      hw.imp_right fun ⟨j, hj, h⟩ => ⟨j, Nat.lt_succ_of_lt hj, h⟩
    obtain ⟨hanc_pu_lt, hanc_pu_proc, hanc_pu_mk, hanc_pu_str⟩ := hinv.nearAnc_spec pu hpu_proc
    obtain ⟨hfail_fu_lt, hfail_fu_proc, hfail_fu_mk, hfail_fu_str⟩ :=
      hinv.nearFail_spec (B.fail u) hfu_proc
    set hp := st.nearAnc pu
    set hf := st.nearFail (B.fail u)
    have hanc_u_eq : nearestMarkedPrefix (hogVertices P) (H.base.strOf u) =
        if 0 < marked u then H.base.strOf u else H.base.strOf hp := by
      have hstr_eq : H.base.strOf u =
          (H.base.strOf u).dropLast ++ [(H.base.strOf u).getLast hu_ne_str] :=
        (List.dropLast_append_getLast hu_ne_str).symm
      conv_lhs => rw [hstr_eq]
      rw [nearestMarkedPrefix_append_singleton, ← hstr_eq, (hE.parent_spec u hu0 hu_lt).2,
        ← hanc_pu_str]
      by_cases hm : 0 < marked u
      · have hmv := (hmark_iff u hu_lt).mp hm
        simp only [hm, hmv, ↓reduceIte]
      · have hmv := mt (hmark_iff u hu_lt).mpr hm
        simp only [hm, hmv, ↓reduceIte]
    have hfail_u_eq : nearestMarkedSuffix P (hogVertices P) (H.base.strOf u) =
        if 0 < marked u then H.base.strOf u else H.base.strOf hf := by
      rw [nearestMarkedSuffix_of_ne_nil P (hogVertices P) hu_ne_str, ← hfu_str, ← hfail_fu_str]
      by_cases hm : 0 < marked u
      · have hmv := (hmark_iff u hu_lt).mp hm
        simp only [hm, hmv, ↓reduceIte]
      · have hmv := mt (hmark_iff u hu_lt).mpr hm
        simp only [hm, hmv, ↓reduceIte]
    dsimp only [contractLoop]
    refine ih (idx + 1) (contractStep H B.fail marked u st) (by omega) ?_
    dsimp only [contractStep]
    by_cases hmu : 0 < marked u
    · simp only [hmu, ↓reduceIte]
      have hlen_st := hinv.entries_len
      obtain ⟨hid_hp_lt, hid_hp_str, _, _⟩ := hinv.hogId_spec hp hanc_pu_proc hanc_pu_mk
      obtain ⟨hid_hf_lt, hid_hf_str, _, _⟩ := hinv.hogId_spec hf hfail_fu_proc hfail_fu_mk
      have hget_old : ∀ r < 4 * st.hogCnt,
          (st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u]).getD r 0 =
            st.entries.getD r 0 := fun r hr => getD_append_left (by omega)
      have hget_new0 :
          (st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u]).getD
            (4 * st.hogCnt) 0 = st.hogId hp := by
        rw [getD_append_right (by omega) (by simp; omega)]; simp [hlen_st]
      have hget_new1 :
          (st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u]).getD
            (4 * st.hogCnt + 1) 0 = st.hogId hf := by
        rw [getD_append_right (by omega) (by simp; omega)]
        have : 4 * st.hogCnt + 1 - st.entries.length = 1 := by omega
        simp [this]
      have hget_new2 :
          (st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u]).getD
            (4 * st.hogCnt + 2) 0 = H.patIdx u := by
        rw [getD_append_right (by omega) (by simp; omega)]
        have : 4 * st.hogCnt + 2 - st.entries.length = 2 := by omega
        simp [this]
      have hget_new3 :
          (st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u]).getD
            (4 * st.hogCnt + 3) 0 = H.base.depth u := by
        rw [getD_append_right (by omega) (by simp; omega)]
        have : 4 * st.hogCnt + 3 - st.entries.length = 3 := by omega
        simp [this]
      have hu_str_take : (P.getD (H.patIdx u) []).take (H.base.depth u) = H.base.strOf u :=
        (hE.patIdx_spec u hu0 hu_lt).2.symm
      refine
        { cnt_pos := by dsimp only; have := hinv.cnt_pos; omega
          cnt_le := by dsimp only; have := hinv.cnt_le; omega
          entries_len := by dsimp only; simp [hlen_st]; omega
          root_entry := by
            dsimp only
            have hc := hinv.cnt_pos
            exact ⟨(hget_old 0 (by omega)).trans hinv.root_entry.1,
              (hget_old 1 (by omega)).trans hinv.root_entry.2.1,
              (hget_old 2 (by omega)).trans hinv.root_entry.2.2.1,
              (hget_old 3 (by omega)).trans hinv.root_entry.2.2.2⟩
          nearAnc_zero := by dsimp only; rw [Function.update_of_ne hu0.ne, hinv.nearAnc_zero]
          nearFail_zero := by dsimp only; rw [Function.update_of_ne hu0.ne, hinv.nearFail_zero]
          hogId_zero := by dsimp only; rw [Function.update_of_ne hu0.ne, hinv.hogId_zero]
          nearAnc_spec := fun w hw => by
            dsimp only
            by_cases hwu : w = u
            · subst hwu
              rw [Function.update_self]
              refine ⟨hu_lt, Or.inr ⟨idx, Nat.lt_succ_self idx, rfl⟩, hmu, ?_⟩
              rw [hanc_u_eq]; simp only [hmu, ↓reduceIte]
            · have hw_old : w = 0 ∨ ∃ j < idx, B.queue j = w := by
                rcases hw with rfl | ⟨j, hj, rfl⟩
                · exact Or.inl rfl
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact Or.inr ⟨j, hlt, rfl⟩
                  · exact absurd rfl hwu
              rw [Function.update_of_ne hwu]
              obtain ⟨h1, h2, h3, h4⟩ := hinv.nearAnc_spec w hw_old
              exact ⟨h1, hproc_ext _ h2, h3, h4⟩
          nearFail_spec := fun w hw => by
            dsimp only
            by_cases hwu : w = u
            · subst hwu
              rw [Function.update_self]
              refine ⟨hu_lt, Or.inr ⟨idx, Nat.lt_succ_self idx, rfl⟩, hmu, ?_⟩
              rw [hfail_u_eq]; simp only [hmu, ↓reduceIte]
            · have hw_old : w = 0 ∨ ∃ j < idx, B.queue j = w := by
                rcases hw with rfl | ⟨j, hj, rfl⟩
                · exact Or.inl rfl
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact Or.inr ⟨j, hlt, rfl⟩
                  · exact absurd rfl hwu
              rw [Function.update_of_ne hwu]
              obtain ⟨h1, h2, h3, h4⟩ := hinv.nearFail_spec w hw_old
              exact ⟨h1, hproc_ext _ h2, h3, h4⟩
          hogId_spec := fun w hw hmw => by
            dsimp only
            by_cases hwu : w = u
            · subst hwu
              rw [Function.update_self]
              exact ⟨Nat.lt_succ_self _, by rw [hget_new2, hget_new3, hu_str_take],
                fun h0 => absurd h0 hu0.ne', fun _ => hinv.cnt_pos⟩
            · have hw_old : w = 0 ∨ ∃ j < idx, B.queue j = w := by
                rcases hw with rfl | ⟨j, hj, rfl⟩
                · exact Or.inl rfl
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact Or.inr ⟨j, hlt, rfl⟩
                  · exact absurd rfl hwu
              rw [Function.update_of_ne hwu]
              obtain ⟨h1, h2, h3, h4⟩ := hinv.hogId_spec w hw_old hmw
              exact ⟨Nat.lt_succ_of_lt h1, by
                rw [hget_old (4 * st.hogId w + 2) (by omega),
                  hget_old (4 * st.hogId w + 3) (by omega), h2], h3, h4⟩
          entry_spec := fun i hi => by
            dsimp only at hi ⊢
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
            · obtain ⟨w, hw_lt, hw_proc, hmw, hwid, hw_str, hw_edges⟩ := hinv.entry_spec i hilt
              have hwu : w ≠ u := hproc_ne_u w hw_proc
              refine ⟨w, hw_lt, hproc_ext w hw_proc, hmw,
                by rw [Function.update_of_ne hwu, hwid],
                by rw [hget_old (4 * i + 2) (by omega), hget_old (4 * i + 3) (by omega), hw_str],
                fun hi1 => ?_⟩
              obtain ⟨hpl, hfl, hps, hfs⟩ := hw_edges hi1
              rw [hget_old (4 * i) (by omega), hget_old (4 * i + 1) (by omega)]
              refine ⟨hpl, hfl, ?_, ?_⟩
              · rw [hget_old (4 * st.entries.getD (4 * i) 0 + 2) (by omega),
                  hget_old (4 * st.entries.getD (4 * i) 0 + 3) (by omega)]
                exact hps
              · rw [hget_old (4 * st.entries.getD (4 * i + 1) 0 + 2) (by omega),
                  hget_old (4 * st.entries.getD (4 * i + 1) 0 + 3) (by omega)]
                exact hfs
            · refine ⟨u, hu_lt, Or.inr ⟨idx, Nat.lt_succ_self idx, rfl⟩, hmu,
                Function.update_self _ _ _,
                by rw [hget_new2, hget_new3, hu_str_take], fun _ => ?_⟩
              rw [hget_new0, hget_new1]
              refine ⟨hid_hp_lt, hid_hf_lt, ?_, ?_⟩
              · rw [hget_old (4 * st.hogId hp + 2) (by omega),
                  hget_old (4 * st.hogId hp + 3) (by omega), hid_hp_str, hanc_pu_str,
                  (hE.parent_spec u hu0 hu_lt).2]
              · rw [hget_old (4 * st.hogId hf + 2) (by omega),
                  hget_old (4 * st.hogId hf + 3) (by omega), hid_hf_str, hfail_fu_str, hfu_str] }
    · simp only [hmu, ↓reduceIte]
      refine
        { cnt_pos := hinv.cnt_pos
          cnt_le := by dsimp only; have := hinv.cnt_le; omega
          entries_len := hinv.entries_len
          root_entry := hinv.root_entry
          nearAnc_zero := by dsimp only; rw [Function.update_of_ne hu0.ne, hinv.nearAnc_zero]
          nearFail_zero := by dsimp only; rw [Function.update_of_ne hu0.ne, hinv.nearFail_zero]
          hogId_zero := hinv.hogId_zero
          nearAnc_spec := fun w hw => by
            dsimp only
            by_cases hwu : w = u
            · subst hwu
              rw [Function.update_self]
              refine ⟨hanc_pu_lt, hproc_ext _ hanc_pu_proc, hanc_pu_mk, ?_⟩
              rw [hanc_u_eq]; simp only [hmu, ↓reduceIte]; rfl
            · have hw_old : w = 0 ∨ ∃ j < idx, B.queue j = w := by
                rcases hw with rfl | ⟨j, hj, rfl⟩
                · exact Or.inl rfl
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact Or.inr ⟨j, hlt, rfl⟩
                  · exact absurd rfl hwu
              rw [Function.update_of_ne hwu]
              obtain ⟨h1, h2, h3, h4⟩ := hinv.nearAnc_spec w hw_old
              exact ⟨h1, hproc_ext _ h2, h3, h4⟩
          nearFail_spec := fun w hw => by
            dsimp only
            by_cases hwu : w = u
            · subst hwu
              rw [Function.update_self]
              refine ⟨hfail_fu_lt, hproc_ext _ hfail_fu_proc, hfail_fu_mk, ?_⟩
              rw [hfail_u_eq]; simp only [hmu, ↓reduceIte]; rfl
            · have hw_old : w = 0 ∨ ∃ j < idx, B.queue j = w := by
                rcases hw with rfl | ⟨j, hj, rfl⟩
                · exact Or.inl rfl
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact Or.inr ⟨j, hlt, rfl⟩
                  · exact absurd rfl hwu
              rw [Function.update_of_ne hwu]
              obtain ⟨h1, h2, h3, h4⟩ := hinv.nearFail_spec w hw_old
              exact ⟨h1, hproc_ext _ h2, h3, h4⟩
          hogId_spec := fun w hw hmw => by
            dsimp only
            have hwu : w ≠ u := fun h => hmu (h ▸ hmw)
            have hw_old : w = 0 ∨ ∃ j < idx, B.queue j = w := by
              rcases hw with rfl | ⟨j, hj, rfl⟩
              · exact Or.inl rfl
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                · exact Or.inr ⟨j, hlt, rfl⟩
                · exact absurd rfl hwu
            exact hinv.hogId_spec w hw_old hmw
          entry_spec := fun i hi => by
            dsimp only at hi ⊢
            obtain ⟨w, hw_lt, hw_proc, hmw, hwid, hw_str, hw_edges⟩ := hinv.entry_spec i hi
            exact ⟨w, hw_lt, hproc_ext w hw_proc, hmw, hwid, hw_str, hw_edges⟩ }

private theorem contractInv_init (inp : HOGInput) (hv : inp.Valid) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    ContractInv inp.patterns H B (hogMarkFn inp.patterns H.base) 0 ContractState.init := by
  set P := inp.patterns
  set H := HTrie.build P
  have hbase : H.base = PTrie.build P := HTrie.build_base_eq P
  obtain ⟨hT, _, _, _, _⟩ := hbase ▸ build_trie_spec P inp.alphabetSize hv
  have hm0 : 0 < hogMarkFn P H.base 0 := by
    have h0 : 0 < H.base.numStates := hT.one_le
    simp [hogMarkFn, h0, hT.str_zero]
  have hnp0 : nearestMarkedPrefix (hogVertices P) [] = [] :=
    List.prefix_nil.mp (nearestMarkedPrefix_spec (nil_mem_hogVertices P) []).2.1
  have hns0 : nearestMarkedSuffix P (hogVertices P) [] = [] :=
    List.suffix_nil.mp
      (nearestMarkedSuffix_spec (nil_mem_hogVertices P)
        (fun _ hz => isNode_of_mem_hogVertices hz) []).2.1
  refine
    { cnt_pos := le_rfl
      cnt_le := le_rfl
      entries_len := rfl
      root_entry := ⟨rfl, rfl, rfl, rfl⟩
      nearAnc_zero := rfl
      nearFail_zero := rfl
      hogId_zero := rfl
      nearAnc_spec := fun u hu => by
        obtain rfl : u = 0 := hu.resolve_right fun ⟨j, hj, _⟩ => by omega
        exact ⟨hT.one_le, Or.inl rfl, hm0, by rw [ContractState.init, hT.str_zero, hnp0]⟩
      nearFail_spec := fun u hu => by
        obtain rfl : u = 0 := hu.resolve_right fun ⟨j, hj, _⟩ => by omega
        exact ⟨hT.one_le, Or.inl rfl, hm0, by rw [ContractState.init, hT.str_zero, hns0]⟩
      hogId_spec := fun u hu _ => by
        obtain rfl : u = 0 := hu.resolve_right fun ⟨j, hj, _⟩ => by omega
        exact ⟨Nat.zero_lt_one, by simp [ContractState.init, hT.str_zero], fun _ => rfl,
          fun h => by omega⟩
      entry_spec := fun i hi => by
        obtain rfl : i = 0 := by dsimp [ContractState.init] at hi; omega
        exact ⟨0, hT.one_le, Or.inl rfl, hm0, rfl,
          by simp [ContractState.init, hT.str_zero], fun h => by omega⟩ }

/-- Length bound on `encodeHOG inp`: at most `1 + 4 * inp.maxS = 4 * ‖P‖ + 5 = O(‖P‖)` words. -/
theorem length_encodeHOG_le (inp : HOGInput) (hv : inp.Valid) :
    (encodeHOG inp).length ≤ 1 + 4 * inp.maxS := by
  set H := HTrie.build inp.patterns
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨hT, hnum_le, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  obtain ⟨hqTail, _, _, _, _⟩ := hbase ▸ bfs_queue_spec inp.patterns inp.alphabetSize hv
  have hinv := contractLoop_spec inp hv _ 0 ContractState.init (Nat.zero_add _)
    (contractInv_init inp hv)
  dsimp only [encodeHOG]
  rw [List.length_cons, hinv.entries_len]
  have hcnt := hinv.cnt_le
  have h1 := hT.one_le
  have hmax : inp.maxS = totalPatternLen inp.patterns + 1 := rfl
  dsimp only [H] at hqTail hnum_le h1
  omega

/-- **Lossless decoding theorem**: for every valid input `inp`, decoding `encodeHOG inp`
reconstructs the exact mathematical Hierarchical Overlap Graph `hog inp.patterns`
(vertex set `V`, tree edges `E₁`, and failure links `E₂`). -/
theorem decodeHOG_encodeHOG (inp : HOGInput) (hv : inp.Valid) :
    decodeHOG inp.patterns (encodeHOG inp) = hog inp.patterns := by
  set P := inp.patterns
  set H := HTrie.build P
  have hbase : H.base = PTrie.build P := HTrie.build_base_eq P
  obtain ⟨hT, _, _, hcomp, _⟩ := hbase ▸ build_trie_spec P inp.alphabetSize hv
  obtain ⟨hqTail, _, _, hq_surj, _⟩ := hbase ▸ bfs_queue_spec P inp.alphabetSize hv
  set B := PBFS.build H.base inp.alphabetSize
  set st := contractLoop H B (hogMarkFn P H.base) B.qTail 0 ContractState.init
  have hinv := contractLoop_spec inp hv B.qTail 0 ContractState.init (Nat.zero_add _)
    (contractInv_init inp hv)
  have hall_proc : ∀ u < H.base.numStates, u = 0 ∨ ∃ j < B.qTail, B.queue j = u := by
    intro u hu
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact Or.inl rfl
    · exact Or.inr (hq_surj u hu0 hu)
  have hmark_iff :
      ∀ u < H.base.numStates, 0 < hogMarkFn P H.base u ↔ H.base.strOf u ∈ hogVertices P := by
    intro u hu
    dsimp only [hogMarkFn]
    split_ifs with h <;> simp_all
  rw [hog_eq_mkHierarchicalOverlapGraph,
    ← contractedHOG_eq (nil_mem_hogVertices P) (fun _ hz => isNode_of_mem_hogVertices hz)]
  ext x y
  · -- Vertices match `hogVertices P`.
    simp only [decodeHOG, encodeHOG, List.headD_cons, List.tail_cons, Finset.mem_image,
      Finset.mem_range, contractedHOG_vertices]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, hu_lt, _, hmu, _, hstr, _⟩ := hinv.entry_spec i hi
      rw [hstr]
      exact (hmark_iff u hu_lt).mp hmu
    · intro hx
      obtain ⟨u, hu_lt, hu_str⟩ := hcomp x (isNode_of_mem_hogVertices hx)
      have hmu : 0 < hogMarkFn P H.base u := (hmark_iff u hu_lt).mpr (hu_str ▸ hx)
      obtain ⟨hid_lt, hid_str, _, _⟩ := hinv.hogId_spec u (hall_proc u hu_lt) hmu
      exact ⟨st.hogId u, hid_lt, hid_str.trans hu_str⟩
  · -- Tree edges `E₁` match `contractedHOG`.
    simp only [decodeHOG, encodeHOG, List.headD_cons, List.tail_cons, contractedHOG_treeGraph_adj]
    constructor
    · rintro ⟨i, hi1, hi, rfl, rfl⟩
      obtain ⟨u, hu_lt, _, hmu, hwid, hstr, hedges⟩ := hinv.entry_spec i hi
      obtain ⟨_, _, hps, _⟩ := hedges hi1
      have hu0 : 0 < u := Nat.pos_of_ne_zero fun hz => by
        subst hz
        have := (hinv.hogId_spec 0 (Or.inl rfl) hmu).2.2.1 rfl
        omega
      rw [hstr, hps]
      exact ⟨(hmark_iff u hu_lt).mp hmu, hT.str_ne_nil u hu0 hu_lt, rfl⟩
    · rintro ⟨hyV, hyne, rfl⟩
      obtain ⟨u, hu_lt, hu_str⟩ := hcomp y (isNode_of_mem_hogVertices hyV)
      have hu0 : 0 < u := Nat.pos_of_ne_zero fun hz => by
        subst hz; exact hyne (hu_str.symm.trans hT.str_zero)
      have hmu : 0 < hogMarkFn P H.base u := (hmark_iff u hu_lt).mpr (hu_str ▸ hyV)
      obtain ⟨hid_lt, hid_str, _, hid_pos⟩ := hinv.hogId_spec u (hall_proc u hu_lt) hmu
      obtain ⟨w, hw_lt, _, _, hwid, hw_str, hedges⟩ := hinv.entry_spec (st.hogId u) hid_lt
      have hwu : w = u := by
        have := hT.str_inj w hw_lt u hu_lt (hw_str.symm.trans hid_str)
        exact this
      subst hwu
      obtain ⟨_, _, hps, _⟩ := hedges (hid_pos hu0)
      exact ⟨st.hogId w, hid_pos hu0, hid_lt, by rw [hps, hu_str], (hid_str.trans hu_str).symm⟩
  · -- Failure links `E₂` match `contractedHOG`.
    simp only [decodeHOG, encodeHOG, List.headD_cons, List.tail_cons, contractedHOG_failGraph_adj]
    constructor
    · rintro ⟨i, hi1, hi, rfl, rfl⟩
      obtain ⟨u, hu_lt, _, hmu, hwid, hstr, hedges⟩ := hinv.entry_spec i hi
      obtain ⟨_, _, _, hfs⟩ := hedges hi1
      have hu0 : 0 < u := Nat.pos_of_ne_zero fun hz => by
        subst hz
        have := (hinv.hogId_spec 0 (Or.inl rfl) hmu).2.2.1 rfl
        omega
      rw [hstr, hfs]
      exact ⟨(hmark_iff u hu_lt).mp hmu, hT.str_ne_nil u hu0 hu_lt, rfl⟩
    · rintro ⟨hxV, hxne, rfl⟩
      obtain ⟨u, hu_lt, hu_str⟩ := hcomp x (isNode_of_mem_hogVertices hxV)
      have hu0 : 0 < u := Nat.pos_of_ne_zero fun hz => by
        subst hz; exact hxne (hu_str.symm.trans hT.str_zero)
      have hmu : 0 < hogMarkFn P H.base u := (hmark_iff u hu_lt).mpr (hu_str ▸ hxV)
      obtain ⟨hid_lt, hid_str, _, hid_pos⟩ := hinv.hogId_spec u (hall_proc u hu_lt) hmu
      obtain ⟨w, hw_lt, _, _, _, hw_str, hedges⟩ := hinv.entry_spec (st.hogId u) hid_lt
      have hwu : w = u := hT.str_inj w hw_lt u hu_lt (hw_str.symm.trans hid_str)
      subst hwu
      obtain ⟨_, _, _, hfs⟩ := hedges (hid_pos hu0)
      exact ⟨st.hogId w, hid_pos hu0, hid_lt, (hid_str.trans hu_str).symm, by rw [hfs, hu_str]⟩

end Papers.arxiv_2102_12824

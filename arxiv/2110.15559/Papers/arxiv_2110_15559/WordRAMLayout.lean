module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
public import Papers.arxiv_2110_15559.YokoiAndAlgorithm

import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Input Encoding and Linear Workspace Layout for Min-EP HRLQ (Section 3.1)

Defines the compressed sparse row (CSR) Word-RAM input encoding `encodeHRLQInput` for an
`HRLQInstance m n` with `E = I.edges.card` acceptable edges, the linear-size scratch workspace
offsets (`hrlqWorkspace m n E = 6 + 4 * m + 7 * n + 7 * E`), the `InputLoaded` memory invariant,
and certified range-fill helper `hrlqFillRange`.

## Main definitions

- `Papers.arxiv_2110_15559.csrOffsets`: prefix-sum CSR offset list for a list of lists.
- `Papers.arxiv_2110_15559.encodeHRLQInput`: linear-size (`5 + m + 3 * n + 2 * E` words) CSR
  Word-RAM encoding of an `HRLQInstance m n`.
- `Papers.arxiv_2110_15559.hrlqScratch`, `Papers.arxiv_2110_15559.hrlqWorkspace`: linear
  scratch allocation and total workspace frontier.
- `Papers.arxiv_2110_15559.InputLoaded`, `Papers.arxiv_2110_15559.MemReady`: memory invariants
  linking `Memory.State` to `I : HRLQInstance m n`.
- `Papers.arxiv_2110_15559.hrlqFillRange`: certified `Memory.Prog` range-fill primitive.

## Main results

- `Papers.arxiv_2110_15559.length_encodeHRLQInput`,
  `Papers.arxiv_2110_15559.inputFits_encodeHRLQInput`: length and word-fit certificates for
  `encodeHRLQInput`.
- `Papers.arxiv_2110_15559.inputLoaded_init`: initial memory satisfies `InputLoaded`.
- `Papers.arxiv_2110_15559.hrlqFillRange_realizes`,
  `Papers.arxiv_2110_15559.hrlqFillRange_spec`,
  `Papers.arxiv_2110_15559.memoryCost_hrlqFillRange_le`: realization, functional spec, and cost
  of `hrlqFillRange`.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] StateTransitionSpec.clientState
  runClient_read runClient_write runClient_allocDirty runClient_ite
  StateTransitionSpec.clientState_map

/-! ### 1. CSR Prefix-Sum Encoding of `HRLQInstance` -/

/-- Prefix-sum offsets of a list of lists: `[0, l_0.length, l_0.length + l_1.length, ...]`. -/
@[expose] def csrOffsetsAux {α : Type*} : ℕ → List (List α) → List ℕ
  | acc, [] => [acc]
  | acc, xs :: rest => acc :: csrOffsetsAux (acc + xs.length) rest

/-- Prefix-sum CSR offset table of length `ls.length + 1`. -/
@[expose] def csrOffsets {α : Type*} (ls : List (List α)) : List ℕ :=
  csrOffsetsAux 0 ls

theorem length_csrOffsetsAux {α : Type*} (acc : ℕ) (ls : List (List α)) :
    (csrOffsetsAux acc ls).length = ls.length + 1 := by
  induction ls generalizing acc with
  | nil => rfl
  | cons _ rest ih => simp [csrOffsetsAux, ih]

theorem length_csrOffsets {α : Type*} (ls : List (List α)) :
    (csrOffsets ls).length = ls.length + 1 :=
  length_csrOffsetsAux 0 ls

theorem getElem_csrOffsetsAux {α : Type*} (acc : ℕ) (ls : List (List α)) (i : ℕ)
    (hi : i ≤ ls.length) :
    (csrOffsetsAux acc ls)[i]'(by rw [length_csrOffsetsAux]; omega) =
      acc + (ls.take i).flatten.length := by
  induction ls generalizing acc i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [csrOffsetsAux]
  | cons xs rest ih =>
    cases i with
    | zero => simp [csrOffsetsAux]
    | succ i' =>
      simp only [csrOffsetsAux, List.getElem_cons_succ, List.take_succ_cons, List.flatten_cons,
        List.length_append]
      rw [ih (acc + xs.length) i' (by simpa using hi)]
      omega

theorem getElem_csrOffsets {α : Type*} (ls : List (List α)) (i : ℕ) (hi : i ≤ ls.length) :
    (csrOffsets ls)[i]'(by rw [length_csrOffsets]; omega) = (ls.take i).flatten.length := by
  simpa [csrOffsets] using getElem_csrOffsetsAux 0 ls i hi

theorem getElem_csrOffsets_last {α : Type*} (ls : List (List α)) :
    (csrOffsets ls)[ls.length]'(by rw [length_csrOffsets]; omega) = ls.flatten.length := by
  rw [getElem_csrOffsets ls ls.length le_rfl, List.take_length]

theorem getElem_csrOffsets_succ {α : Type*} (ls : List (List α)) (i : ℕ) (hi : i < ls.length) :
    (csrOffsets ls)[i + 1]'(by rw [length_csrOffsets]; omega) =
      (csrOffsets ls)[i]'(by rw [length_csrOffsets]; omega) + (ls[i]'hi).length := by
  rw [getElem_csrOffsets ls (i + 1) (Nat.succ_le_of_lt hi), getElem_csrOffsets ls i (le_of_lt hi),
    List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_append]

theorem getElem_flatten_of_csr {α : Type*} (ls : List (List α)) (i j : ℕ) (hi : i < ls.length)
    (hj : j < (ls[i]'hi).length) :
    let off := (csrOffsets ls)[i]'(by rw [length_csrOffsets]; omega)
    have hlt : off + j < ls.flatten.length := by
      have h1 := getElem_csrOffsets_succ ls i hi
      have h2 : (ls.take (i + 1)).flatten.length ≤ ls.flatten.length := by
        conv_rhs => rw [← List.take_append_drop (i + 1) ls, List.flatten_append, List.length_append]
        exact Nat.le_add_right _ _
      rw [← getElem_csrOffsets ls (i + 1) (Nat.succ_le_of_lt hi)] at h2
      omega
    ls.flatten[off + j]'hlt = (ls[i]'hi)[j]'hj := by
  intro off hlt
  have hsplit : ls = ls.take i ++ ls[i]'hi :: ls.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i ls, List.drop_eq_getElem_cons hi]
  have hoff : off = (ls.take i).flatten.length := getElem_csrOffsets ls i (le_of_lt hi)
  have hflat : ls.flatten = (ls.take i).flatten ++ ((ls[i]'hi) ++ (ls.drop (i + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.flatten_append, ← hsplit]
  have hget : ls.flatten[off + j]'hlt =
      ((ls.take i).flatten ++ ((ls[i]'hi) ++ (ls.drop (i + 1)).flatten))[off +
        j]'(hflat ▸ hlt) := by
    simp_rw [hflat]
  rw [hget, List.getElem_append_right (by omega)]
  have hsub : off + j - (ls.take i).flatten.length = j := by omega
  simp_rw [hsub]
  rw [List.getElem_append_left hj]

theorem length_flatten_ofFn_resPref {m n : ℕ} (I : HRLQInstance m n) :
    (List.ofFn fun r : Fin m ↦ (I.resPref r).map Fin.val).flatten.length = I.edges.card := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, I.card_edges_eq_sum_resPref]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

theorem length_flatten_ofFn_hospPref {m n : ℕ} (I : HRLQInstance m n) :
    (List.ofFn fun h : Fin n ↦ (I.hospPref h).map Fin.val).flatten.length = I.edges.card := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, I.card_edges_eq_sum_hospPref]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp

/-- Linear-size CSR Word-RAM input word list for `I : HRLQInstance m n`:
`[m, n, E] ++ lowers ++ uppers ++ resOff ++ resAdj ++ hospOff ++ hospAdj`. -/
@[expose] def encodeHRLQInput {m n : ℕ} (I : HRLQInstance m n) : List ℕ :=
  let resLists := List.ofFn fun r : Fin m ↦ (I.resPref r).map Fin.val
  let hospLists := List.ofFn fun h : Fin n ↦ (I.hospPref h).map Fin.val
  [m, n, I.edges.card] ++
    List.ofFn I.lower ++
    List.ofFn I.quota ++
    csrOffsets resLists ++
    resLists.flatten ++
    csrOffsets hospLists ++
    hospLists.flatten

/-- Exact word length of `encodeHRLQInput I`: `5 + m + 3 * n + 2 * E`. -/
theorem length_encodeHRLQInput {m n : ℕ} (I : HRLQInstance m n) :
    (encodeHRLQInput I).length = 5 + m + 3 * n + 2 * I.edges.card := by
  unfold encodeHRLQInput
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    length_csrOffsets, length_flatten_ofFn_resPref, length_flatten_ofFn_hospPref]
  omega

/-! ### 2. Linear-Space Workspace Address Layout -/

/-- Base address of `lowers[0 .. n-1]` in input memory (`4`). -/
abbrev lowersBase : ℕ := 4
/-- Base address of `uppers[0 .. n-1]` in input memory (`4 + n`). -/
abbrev uppersBase (n : ℕ) : ℕ := 4 + n
/-- Base address of `resOff[0 .. m]` in input memory (`4 + 2 * n`). -/
abbrev resOffBase (n : ℕ) : ℕ := 4 + 2 * n
/-- Base address of `resAdj[0 .. E-1]` in input memory (`5 + m + 2 * n`). -/
abbrev resAdjBase (m n : ℕ) : ℕ := 5 + m + 2 * n
/-- Base address of `hospOff[0 .. n]` in input memory (`5 + m + 2 * n + E`). -/
abbrev hospOffBase (m n E : ℕ) : ℕ := 5 + m + 2 * n + E
/-- Base address of `hospAdj[0 .. E-1]` in input memory (`6 + m + 3 * n + E`). -/
abbrev hospAdjBase (m n E : ℕ) : ℕ := 6 + m + 3 * n + E
/-- First scratch address immediately after the input (`6 + m + 3 * n + 2 * E`). -/
abbrev inputEnd (m n E : ℕ) : ℕ := 6 + m + 3 * n + 2 * E

/-- Scratch array: resident linked-list heads `head[0 .. m-1]`. -/
abbrev headBase (m n E : ℕ) : ℕ := inputEnd m n E
/-- Scratch array: linked-list next edge pointers `nextEdge[0 .. E-1]`. -/
abbrev nextEdgeBase (m n E : ℕ) : ℕ := headBase m n E + m
/-- Scratch array: hospital index `edgeHosp[0 .. E-1]` of each hospital-CSR edge. -/
abbrev edgeHospBase (m n E : ℕ) : ℕ := nextEdgeBase m n E + E
/-- Scratch array: temporary hospital rank buffer `rankBuf[0 .. n-1]`. -/
abbrev rankBufBase (m n E : ℕ) : ℕ := edgeHospBase m n E + E
/-- Scratch array: precomputed resident rank `edgeResRank[0 .. E-1]`. -/
abbrev edgeResRankBase (m n E : ℕ) : ℕ := rankBufBase m n E + n
/-- Scratch array: deletion count `deleted[0 .. E-1]`. -/
abbrev deletedBase (m n E : ℕ) : ℕ := edgeResRankBase m n E + E
/-- Scratch array: base-`E` odometer digits `choice[0 .. E-1]`. -/
abbrev choiceBase (m n E : ℕ) : ℕ := deletedBase m n E + E
/-- Output array: resident match `matchRes[0 .. m-1]` (`h < n` or `n` for unmatched). -/
abbrev matchResBase (m n E : ℕ) : ℕ := choiceBase m n E + E
/-- Scratch array: current resident rank `matchRank[0 .. m-1]` (`E + 1` if unmatched). -/
abbrev matchRankBase (m n E : ℕ) : ℕ := matchResBase m n E + m
/-- Scratch array: hospital proposal pointer `ptr[0 .. n-1]`. -/
abbrev ptrBase (m n E : ℕ) : ℕ := matchRankBase m n E + m
/-- Scratch array: hospital held-resident count `held[0 .. n-1]`. -/
abbrev heldBase (m n E : ℕ) : ℕ := ptrBase m n E + n
/-- Scratch array: deficient-hospital stack `stack[0 .. n-1]`. -/
abbrev stackBase (m n E : ℕ) : ℕ := heldBase m n E + n

/-- Total scratch words allocated past `inputEnd m n E`: `3 * m + 4 * n + 5 * E`. -/
abbrev hrlqScratch (m n E : ℕ) : ℕ := 3 * m + 4 * n + 5 * E

/-- Total workspace frontier `inputEnd m n E + hrlqScratch m n E = 6 + 4 * m + 7 * n + 7 * E`. -/
abbrev hrlqWorkspace (m n E : ℕ) : ℕ := 6 + 4 * m + 7 * n + 7 * E

/-- Upper bound on all word values (addresses, counts, quotas) needed for word-width fit. -/
@[expose] def hrlqWordBound {m n : ℕ} (I : HRLQInstance m n) : ℕ :=
  max (hrlqWorkspace m n I.edges.card)
    ((List.ofFn I.quota).foldr max 0)

theorem hrlqWorkspace_eq (m n E : ℕ) :
    inputEnd m n E + hrlqScratch m n E = hrlqWorkspace m n E := by
  dsimp only [inputEnd, hrlqScratch, hrlqWorkspace]
  omega

/-- Linear segment equations needed by the Pass-1 and Pass-2 annotation modules. -/
structure HRLQAnnotateLayout (m n E : ℕ) : Prop where
  /-- Base of `resOff[0 .. m]`. -/
  resOff_eq : resOffBase n = 4 + 2 * n
  /-- Base of `resAdj[0 .. E-1]`. -/
  resAdj_eq : resAdjBase m n = 5 + m + 2 * n
  /-- Base of `hospOff[0 .. n]`. -/
  hospOff_eq : hospOffBase m n E = 5 + m + 2 * n + E
  /-- Base of `hospAdj[0 .. E-1]`. -/
  hospAdj_eq : hospAdjBase m n E = 6 + m + 3 * n + E
  /-- End of input region. -/
  inputEnd_eq : inputEnd m n E = 6 + m + 3 * n + 2 * E
  /-- Base of `head[0 .. m-1]`. -/
  head_eq : headBase m n E = inputEnd m n E
  /-- Base of `nextEdge[0 .. E-1]`. -/
  nextEdge_eq : nextEdgeBase m n E = headBase m n E + m
  /-- Base of `edgeHosp[0 .. E-1]`. -/
  edgeHosp_eq : edgeHospBase m n E = nextEdgeBase m n E + E
  /-- Base of `rankBuf[0 .. n-1]`. -/
  rankBuf_eq : rankBufBase m n E = edgeHospBase m n E + E
  /-- Base of `edgeResRank[0 .. E-1]`. -/
  edgeResRank_eq : edgeResRankBase m n E = rankBufBase m n E + n
  /-- Base of `deleted[0 .. E-1]`. -/
  deleted_eq : deletedBase m n E = edgeResRankBase m n E + E
  /-- `deletedBase` lies within `hrlqWorkspace`. -/
  deleted_le_ws : deletedBase m n E ≤ hrlqWorkspace m n E
  /-- Exact workspace size. -/
  ws_eq : hrlqWorkspace m n E = 6 + 4 * m + 7 * n + 7 * E

/-- Annotation workspace layout equations. -/
theorem hrlqAnnotateLayout (m n E : ℕ) : HRLQAnnotateLayout m n E :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only [deletedBase, edgeResRankBase, rankBufBase, edgeHospBase, nextEdgeBase,
      headBase, inputEnd, hrlqWorkspace]; omega, rfl⟩

/-- Linear segment equations needed by the DA, odometer, and top-level algorithm modules. -/
structure HRLQDALayout (m n E : ℕ) : Prop where
  /-- Base of `lowers[0 .. n-1]`. -/
  lowers_eq : lowersBase = 4
  /-- Base of `hospOff[0 .. n]`. -/
  hospOff_eq : hospOffBase m n E = 5 + m + 2 * n + E
  /-- Base of `hospAdj[0 .. E-1]`. -/
  hospAdj_eq : hospAdjBase m n E = 6 + m + 3 * n + E
  /-- End of input region. -/
  inputEnd_eq : inputEnd m n E = 6 + m + 3 * n + 2 * E
  /-- `inputEnd ≤ edgeResRankBase`. -/
  inputEnd_le_err : inputEnd m n E ≤ edgeResRankBase m n E
  /-- Base of `deleted[0 .. E-1]`. -/
  deleted_eq : deletedBase m n E = edgeResRankBase m n E + E
  /-- Base of `choice[0 .. E-1]`. -/
  choice_eq : choiceBase m n E = deletedBase m n E + E
  /-- Base of `matchRes[0 .. m-1]`. -/
  matchRes_eq : matchResBase m n E = choiceBase m n E + E
  /-- Base of `matchRank[0 .. m-1]`. -/
  matchRank_eq : matchRankBase m n E = matchResBase m n E + m
  /-- Base of `ptr[0 .. n-1]`. -/
  ptr_eq : ptrBase m n E = matchRankBase m n E + m
  /-- Base of `held[0 .. n-1]`. -/
  held_eq : heldBase m n E = ptrBase m n E + n
  /-- Base of `stack[0 .. n-1]`. -/
  stack_eq : stackBase m n E = heldBase m n E + n
  /-- End of full workspace. -/
  ws_eq : hrlqWorkspace m n E = stackBase m n E + n
  /-- `hrlqScratch ≤ hrlqWorkspace`. -/
  scratch_le_ws : hrlqScratch m n E ≤ hrlqWorkspace m n E

/-- DA, odometer, and top-level algorithm workspace layout equations. -/
theorem hrlqDALayout (m n E : ℕ) : HRLQDALayout m n E :=
  ⟨rfl, rfl, rfl, rfl,
    by dsimp only [inputEnd, edgeResRankBase, rankBufBase, edgeHospBase, nextEdgeBase,
      headBase]; omega,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only [hrlqWorkspace, stackBase, heldBase, ptrBase, matchRankBase, matchResBase,
      choiceBase, deletedBase, edgeResRankBase, rankBufBase, edgeHospBase, nextEdgeBase,
      headBase, inputEnd]; omega,
    by dsimp only [hrlqScratch, hrlqWorkspace]; omega⟩

theorem le_foldr_max_list {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact (ih hmem).trans (Nat.le_max_right _ _)

/-- Word-width admissibility of `encodeHRLQInput I` whenever `Fits w (hrlqWordBound I)`. -/
theorem inputFits_encodeHRLQInput {m n w : ℕ} (I : HRLQInstance m n)
    (hw : Fits w (hrlqWordBound I)) :
    InputFits w (encodeHRLQInput I) := by
  have hw_ws : Fits w (hrlqWorkspace m n I.edges.card) :=
    hw.of_le (Nat.le_max_left _ _)
  have hw_q : Fits w ((List.ofFn I.quota).foldr max 0) :=
    hw.of_le (Nat.le_max_right _ _)
  have hws : hrlqWorkspace m n I.edges.card = 6 + 4 * m + 7 * n + 7 * I.edges.card := rfl
  refine ⟨hw_ws.of_le (by rw [length_encodeHRLQInput]; omega), fun x hx ↦ ?_⟩
  unfold encodeHRLQInput at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((((((hhead | hlo) | hhi) | hroff) | hradj) | hhoff) | hhadj)
  · rcases hhead with rfl | rfl | rfl <;> exact hw_ws.of_le (by omega)
  · rw [List.mem_ofFn] at hlo
    rcases hlo with ⟨h, rfl⟩
    exact hw_q.of_le ((I.lower_le_upper h).trans
      (le_foldr_max_list (List.mem_ofFn.2 ⟨h, rfl⟩)))
  · rw [List.mem_ofFn] at hhi
    rcases hhi with ⟨h, rfl⟩
    exact hw_q.of_le (le_foldr_max_list (List.mem_ofFn.2 ⟨h, rfl⟩))
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hroff
    set resLists := List.ofFn fun r : Fin m ↦ (I.resPref r).map Fin.val
    have hlenR : resLists.length = m := List.length_ofFn
    rw [length_csrOffsets, hlenR] at hi
    rw [getElem_csrOffsets resLists i (by omega)]
    have hle : (resLists.take i).flatten.length ≤ I.edges.card := by
      rw [← length_flatten_ofFn_resPref I]
      change (resLists.take i).flatten.length ≤ resLists.flatten.length
      conv_rhs => rw [← List.take_append_drop i resLists, List.flatten_append, List.length_append]
      exact Nat.le_add_right _ _
    exact hw_ws.of_le (by omega)
  · rw [List.mem_flatten] at hradj
    rcases hradj with ⟨l, hl, hx⟩
    rw [List.mem_ofFn] at hl
    rcases hl with ⟨r, rfl⟩
    rw [List.mem_map] at hx
    rcases hx with ⟨h, _, rfl⟩
    exact hw_ws.of_le (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hhoff
    set hospLists := List.ofFn fun h : Fin n ↦ (I.hospPref h).map Fin.val
    have hlenH : hospLists.length = n := List.length_ofFn
    rw [length_csrOffsets, hlenH] at hi
    rw [getElem_csrOffsets hospLists i (by omega)]
    have hle : (hospLists.take i).flatten.length ≤ I.edges.card := by
      rw [← length_flatten_ofFn_hospPref I]
      change (hospLists.take i).flatten.length ≤ hospLists.flatten.length
      conv_rhs => rw [← List.take_append_drop i hospLists, List.flatten_append, List.length_append]
      exact Nat.le_add_right _ _
    exact hw_ws.of_le (by omega)
  · rw [List.mem_flatten] at hhadj
    rcases hhadj with ⟨l, hl, hx⟩
    rw [List.mem_ofFn] at hl
    rcases hl with ⟨h, rfl⟩
    rw [List.mem_map] at hx
    rcases hx with ⟨r, _, rfl⟩
    exact hw_ws.of_le (by omega)

/-! ### 3. `InputLoaded` and `MemReady` Memory Invariants -/

/-- Exact CSR offset of resident `r` (`0 ≤ r ≤ m`). -/
@[expose] def resOffVal {m n : ℕ} (I : HRLQInstance m n) (r : ℕ) : ℕ :=
  (csrOffsets (List.ofFn fun i : Fin m ↦ (I.resPref i).map Fin.val)).getD r 0

/-- Exact CSR offset of hospital `h` (`0 ≤ h ≤ n`). -/
@[expose] def hospOffVal {m n : ℕ} (I : HRLQInstance m n) (h : ℕ) : ℕ :=
  (csrOffsets (List.ofFn fun i : Fin n ↦ (I.hospPref i).map Fin.val)).getD h 0

theorem resOffVal_eq {m n : ℕ} (I : HRLQInstance m n) {r : ℕ} (hr : r ≤ m) :
    resOffVal I r =
      (csrOffsets (List.ofFn fun i : Fin m ↦ (I.resPref i).map Fin.val))[r]'(by
        rw [length_csrOffsets, List.length_ofFn]; omega) := by
  unfold resOffVal
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_csrOffsets, List.length_ofFn]; omega)]
  rfl

theorem resOffVal_zero {m n : ℕ} (I : HRLQInstance m n) : resOffVal I 0 = 0 := by
  rw [resOffVal_eq I (Nat.zero_le m), getElem_csrOffsets _ 0 (Nat.zero_le _)]
  simp

theorem resOffVal_last {m n : ℕ} (I : HRLQInstance m n) : resOffVal I m = I.edges.card := by
  rw [resOffVal_eq I le_rfl]
  have h := getElem_csrOffsets_last (List.ofFn fun i : Fin m ↦ (I.resPref i).map Fin.val)
  simp only [List.length_ofFn, length_flatten_ofFn_resPref] at h
  exact h

theorem resOffVal_succ {m n : ℕ} (I : HRLQInstance m n) (r : Fin m) :
    resOffVal I (r.1 + 1) = resOffVal I r.1 + (I.resPref r).length := by
  rw [resOffVal_eq I (Nat.succ_le_of_lt r.2), resOffVal_eq I (le_of_lt r.2)]
  have h := getElem_csrOffsets_succ (List.ofFn fun i : Fin m ↦ (I.resPref i).map Fin.val) r.1
    (by simp [r.2])
  simpa using h

theorem hospOffVal_eq {m n : ℕ} (I : HRLQInstance m n) {h : ℕ} (hh : h ≤ n) :
    hospOffVal I h =
      (csrOffsets (List.ofFn fun i : Fin n ↦ (I.hospPref i).map Fin.val))[h]'(by
        rw [length_csrOffsets, List.length_ofFn]; omega) := by
  unfold hospOffVal
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_csrOffsets, List.length_ofFn]; omega)]
  rfl

theorem hospOffVal_zero {m n : ℕ} (I : HRLQInstance m n) : hospOffVal I 0 = 0 := by
  rw [hospOffVal_eq I (Nat.zero_le n), getElem_csrOffsets _ 0 (Nat.zero_le _)]
  simp

theorem hospOffVal_last {m n : ℕ} (I : HRLQInstance m n) : hospOffVal I n = I.edges.card := by
  rw [hospOffVal_eq I le_rfl]
  have h := getElem_csrOffsets_last (List.ofFn fun i : Fin n ↦ (I.hospPref i).map Fin.val)
  simp only [List.length_ofFn, length_flatten_ofFn_hospPref] at h
  exact h

theorem hospOffVal_succ {m n : ℕ} (I : HRLQInstance m n) (h : Fin n) :
    hospOffVal I (h.1 + 1) = hospOffVal I h.1 + (I.hospPref h).length := by
  rw [hospOffVal_eq I (Nat.succ_le_of_lt h.2), hospOffVal_eq I (le_of_lt h.2)]
  have h' := getElem_csrOffsets_succ (List.ofFn fun i : Fin n ↦ (I.hospPref i).map Fin.val) h.1
    (by simp [h.2])
  simpa using h'

theorem hospOffVal_mono {m n : ℕ} (I : HRLQInstance m n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    hospOffVal I a ≤ hospOffVal I b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hstep := hospOffVal_succ I ⟨b', by omega⟩
      dsimp only at hstep
      have hih := ih (by omega) (by omega)
      omega

theorem resOffVal_mono {m n : ℕ} (I : HRLQInstance m n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    resOffVal I a ≤ resOffVal I b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hstep := resOffVal_succ I ⟨b', by omega⟩
      dsimp only at hstep
      have hih := ih (by omega) (by omega)
      omega

/-- Every edge index `e < E` lies in the unique hospital CSR slice
`[hospOffVal h, hospOffVal (h + 1))`. -/
theorem exists_unique_hosp_of_edge {m n : ℕ} (I : HRLQInstance m n) {e : ℕ}
    (he : e < I.edges.card) :
    ∃! h : Fin n, hospOffVal I h.1 ≤ e ∧ e < hospOffVal I (h.1 + 1) := by
  -- Existence by finding the largest `h ≤ n` with `hospOffVal I h ≤ e`.
  have hex : ∀ k ≤ n, e < hospOffVal I k →
      ∃ h : Fin n, h.1 < k ∧ hospOffVal I h.1 ≤ e ∧ e < hospOffVal I (h.1 + 1) := by
    intro k
    induction k with
    | zero => intro _ hlt; rw [hospOffVal_zero] at hlt; omega
    | succ k' ih =>
      intro hk hlt
      by_cases hle : hospOffVal I k' ≤ e
      · exact ⟨⟨k', by omega⟩, Nat.lt_succ_self k', hle, hlt⟩
      · obtain ⟨h, hh_lt, h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨h, by omega, h1, h2⟩
  obtain ⟨h, _, h1, h2⟩ := hex n le_rfl (by rwa [hospOffVal_last])
  refine ⟨h, ⟨h1, h2⟩, fun h' ⟨h1', h2'⟩ ↦ ?_⟩
  by_contra hne
  have hne' : h'.1 ≠ h.1 := fun heq ↦ hne (Fin.ext heq)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have hmo := hospOffVal_mono I (Nat.add_one_le_iff.2 hlt) (le_of_lt h.2)
    omega
  · have hmo := hospOffVal_mono I (Nat.add_one_le_iff.2 hlt) (le_of_lt h'.2)
    omega

/-- Invariant asserting that the read-only input region `1 .. inputEnd - 1` holds
`encodeHRLQInput I`. -/
structure InputLoaded {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State) : Prop where
  /-- Cell `1` stores `m`. -/
  mem_m : s.mem 1 = m
  /-- Cell `2` stores `n`. -/
  mem_n : s.mem 2 = n
  /-- Cell `3` stores `E = I.edges.card`. -/
  mem_E : s.mem 3 = I.edges.card
  /-- Lower quotas at `lowersBase + h`. -/
  mem_lowers : ∀ h : Fin n, s.mem (lowersBase + h.1) = I.lower h
  /-- Upper quotas at `uppersBase n + h`. -/
  mem_uppers : ∀ h : Fin n, s.mem (uppersBase n + h.1) = I.quota h
  /-- Resident CSR offsets at `resOffBase n + r`. -/
  mem_resOff : ∀ r ≤ m, s.mem (resOffBase n + r) = resOffVal I r
  /-- Resident CSR adjacency list at `resAdjBase m n + resOffVal I r + j`. -/
  mem_resAdj : ∀ (r : Fin m) (j : ℕ) (hj : j < (I.resPref r).length),
    s.mem (resAdjBase m n + resOffVal I r.1 + j) = ((I.resPref r)[j]'hj).1
  /-- Hospital CSR offsets at `hospOffBase m n E + h`. -/
  mem_hospOff : ∀ h ≤ n, s.mem (hospOffBase m n I.edges.card + h) = hospOffVal I h
  /-- Hospital CSR adjacency list at `hospAdjBase m n E + hospOffVal I h + j`. -/
  mem_hospAdj : ∀ (h : Fin n) (j : ℕ) (hj : j < (I.hospPref h).length),
    s.mem (hospAdjBase m n I.edges.card + hospOffVal I h.1 + j) = ((I.hospPref h)[j]'hj).1

/-- Memory readiness invariant: well-formed state with allocated frontier `hrlqWorkspace m n E`. -/
@[expose] def MemReady (w m n E : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ hrlqWorkspace m n E ≤ s.frontier

/-- Preservation of `InputLoaded` whenever a memory state agrees with `s` below `inputEnd m n E`. -/
theorem InputLoaded.of_agree_lt {m n : ℕ} {I : HRLQInstance m n} {s s' : Memory.State}
    (hL : InputLoaded I s) (hagree : ∀ a < inputEnd m n I.edges.card, s'.mem a = s.mem a) :
    InputLoaded I s' := by
  set E := I.edges.card
  dsimp only [inputEnd] at hagree
  refine
    { mem_m := (hagree 1 (by omega)).trans hL.mem_m
      mem_n := (hagree 2 (by omega)).trans hL.mem_n
      mem_E := (hagree 3 (by omega)).trans hL.mem_E
      mem_lowers := fun h ↦ (hagree _ (by dsimp only [lowersBase]; omega)).trans (hL.mem_lowers h)
      mem_uppers := fun h ↦ (hagree _ (by dsimp only [uppersBase]; omega)).trans (hL.mem_uppers h)
      mem_resOff := fun r hr ↦
        (hagree _ (by dsimp only [resOffBase]; omega)).trans (hL.mem_resOff r hr)
      mem_resAdj := fun r j hj ↦ ?_
      mem_hospOff := fun h hh ↦
        (hagree _ (by dsimp only [hospOffBase]; omega)).trans (hL.mem_hospOff h hh)
      mem_hospAdj := fun h j hj ↦ ?_ }
  · have hle : resOffVal I r.1 + j < E := by
      have h1 := resOffVal_succ I r
      have h2 := resOffVal_mono I (Nat.add_one_le_iff.2 r.2) le_rfl
      rw [resOffVal_last] at h2
      omega
    exact (hagree _ (by dsimp only [resAdjBase]; omega)).trans (hL.mem_resAdj r j hj)
  · have hle : hospOffVal I h.1 + j < E := by
      have h1 := hospOffVal_succ I h
      have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
      rw [hospOffVal_last] at h2
      omega
    exact (hagree _ (by dsimp only [hospAdjBase]; omega)).trans (hL.mem_hospAdj h j hj)

/-- Initial memory from `encodeHRLQInput I` satisfies `InputLoaded I`. -/
theorem inputLoaded_init {m n : ℕ} (I : HRLQInstance m n) :
    InputLoaded I (Memory.State.init (encodeHRLQInput I)) := by
  set E := I.edges.card
  set resLists := List.ofFn fun r : Fin m ↦ (I.resPref r).map Fin.val
  set hospLists := List.ofFn fun h : Fin n ↦ (I.hospPref h).map Fin.val
  have hlenR : resLists.flatten.length = E := length_flatten_ofFn_resPref I
  have hlenH : hospLists.flatten.length = E := length_flatten_ofFn_hospPref I
  have hmem_at : ∀ i (hi : i < (encodeHRLQInput I).length),
      (Memory.State.init (encodeHRLQInput I)).mem (i + 1) = (encodeHRLQInput I)[i]'hi := by
    intro i hi
    change (if i + 1 = 0 then (encodeHRLQInput I).length
      else (encodeHRLQInput I).getD (i + 1 - 1) 0) = _
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  -- Helper for indexing into the 7 concatenated blocks of `encodeHRLQInput I`.
  let b0 : List ℕ := [m, n, E]
  let b1 : List ℕ := List.ofFn I.lower
  let b2 : List ℕ := List.ofFn I.quota
  let b3 : List ℕ := csrOffsets resLists
  let b4 : List ℕ := resLists.flatten
  let b5 : List ℕ := csrOffsets hospLists
  let b6 : List ℕ := hospLists.flatten
  have henc : encodeHRLQInput I = (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) ++ b6 := rfl
  have hl0 : b0.length = 3 := rfl
  have hl1 : b1.length = n := List.length_ofFn
  have hl2 : b2.length = n := List.length_ofFn
  have hl3 : b3.length = m + 1 := by simp [b3, length_csrOffsets, resLists]
  have hl4 : b4.length = E := hlenR
  have hl5 : b5.length = n + 1 := by simp [b5, length_csrOffsets, hospLists]
  have hl6 : b6.length = E := hlenH
  refine
    { mem_m := by
        rw [show (1 : ℕ) = 0 + 1 by rfl, hmem_at 0 (by rw [length_encodeHRLQInput]; omega)]
        simp [encodeHRLQInput]
      mem_n := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, hmem_at 1 (by rw [length_encodeHRLQInput]; omega)]
        simp [encodeHRLQInput]
      mem_E := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, hmem_at 2 (by rw [length_encodeHRLQInput]; omega)]
        simp [encodeHRLQInput]
      mem_lowers := fun h ↦ by
        have hlt : 3 + h.1 < (encodeHRLQInput I).length := by rw [length_encodeHRLQInput]; omega
        rw [show lowersBase + h.1 = (3 + h.1) + 1 by dsimp only [lowersBase]; omega, hmem_at _ hlt]
        simp_rw [henc]
        rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2, hl3]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2]; omega),
          List.getElem_append_left (by simp [hl0, hl1]),
          List.getElem_append_right (by simp [hl0])]
        simp [b1, hl0]
      mem_uppers := fun h ↦ by
        have hlt : 3 + n + h.1 < (encodeHRLQInput I).length := by rw [length_encodeHRLQInput]; omega
        rw [show uppersBase n + h.1 = (3 + n + h.1) + 1 by dsimp only [uppersBase]; omega,
          hmem_at _ hlt]
        simp_rw [henc]
        rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2, hl3]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2]; omega),
          List.getElem_append_right (by simp [hl0, hl1])]
        simp [b2, hl0, hl1]
      mem_resOff := fun r hr ↦ by
        have hlt : 3 + 2 * n + r < (encodeHRLQInput I).length := by
          rw [length_encodeHRLQInput]; omega
        rw [show resOffBase n + r = (3 + 2 * n + r) + 1 by dsimp only [resOffBase]; omega,
          hmem_at _ hlt]
        simp_rw [henc]
        rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2, hl3]; omega),
          List.getElem_append_right (by simp [hl0, hl1, hl2]; omega)]
        have hsub : 3 + 2 * n + r - ((b0 ++ b1) ++ b2).length = r := by simp [hl0, hl1, hl2]; omega
        simp_rw [hsub]
        exact (resOffVal_eq I hr).symm
      mem_resAdj := fun r j hj ↦ by
        have hltE : resOffVal I r.1 + j < E := by
          have h1 := resOffVal_succ I r
          have h2 := resOffVal_mono I (Nat.add_one_le_iff.2 r.2) le_rfl
          rw [resOffVal_last] at h2
          omega
        have hlt : 4 + m + 2 * n + resOffVal I r.1 + j < (encodeHRLQInput I).length := by
          rw [length_encodeHRLQInput]; omega
        rw [show resAdjBase m n + resOffVal I r.1 + j =
          (4 + m + 2 * n + resOffVal I r.1 + j) + 1 by dsimp only [resAdjBase]; omega,
          hmem_at _ hlt]
        simp_rw [henc]
        rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; omega),
          List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4]; omega),
          List.getElem_append_right (by simp [hl0, hl1, hl2, hl3]; omega)]
        have hsub : 4 + m + 2 * n + resOffVal I r.1 + j - (((b0 ++ b1) ++ b2) ++ b3).length =
            resOffVal I r.1 + j := by simp [hl0, hl1, hl2, hl3]; omega
        simp_rw [hsub]
        have hget := getElem_flatten_of_csr resLists r.1 j (by simp [resLists, r.2])
          (by simpa [resLists] using hj)
        have hoff : (csrOffsets resLists)[r.1]'(by rw [length_csrOffsets]; simp [resLists]) =
            resOffVal I r.1 := (resOffVal_eq I (le_of_lt r.2)).symm
        simp only [b4, hoff] at hget ⊢
        simpa [resLists] using hget
      mem_hospOff := fun h hh ↦ by
        have hlt : 4 + m + 2 * n + E + h < (encodeHRLQInput I).length := by
          rw [length_encodeHRLQInput]; omega
        rw [show hospOffBase m n E + h = (4 + m + 2 * n + E + h) + 1 by
          dsimp only [hospOffBase]; omega, hmem_at _ hlt]
        simp_rw [henc]
        rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; omega),
          List.getElem_append_right (by simp [hl0, hl1, hl2, hl3, hl4]; omega)]
        have hsub : 4 + m + 2 * n + E + h - ((((b0 ++ b1) ++ b2) ++ b3) ++ b4).length = h := by
          simp [hl0, hl1, hl2, hl3, hl4]; omega
        simp_rw [hsub]
        exact (hospOffVal_eq I hh).symm
      mem_hospAdj := fun h j hj ↦ by
        have hltE : hospOffVal I h.1 + j < E := by
          have h1 := hospOffVal_succ I h
          have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
          rw [hospOffVal_last] at h2
          omega
        have hlt : 5 + m + 3 * n + E + hospOffVal I h.1 + j < (encodeHRLQInput I).length := by
          rw [length_encodeHRLQInput]; omega
        rw [show hospAdjBase m n E + hospOffVal I h.1 + j =
            (5 + m + 3 * n + E + hospOffVal I h.1 + j) + 1 by dsimp only [hospAdjBase]; omega,
          hmem_at _ hlt]
        simp_rw [henc]
        rw [List.getElem_append_right (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; omega)]
        have hsub : 5 + m + 3 * n + E + hospOffVal I h.1 + j -
            (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5).length = hospOffVal I h.1 + j := by
          simp [hl0, hl1, hl2, hl3, hl4, hl5]; omega
        simp_rw [hsub]
        have hget := getElem_flatten_of_csr hospLists h.1 j (by simp [hospLists, h.2])
          (by simpa [hospLists] using hj)
        have hoff : (csrOffsets hospLists)[h.1]'(by rw [length_csrOffsets]; simp [hospLists]) =
            hospOffVal I h.1 := (hospOffVal_eq I (le_of_lt h.2)).symm
        simp only [b6, hoff] at hget ⊢
        simpa [hospLists] using hget }

/-! ### 4. Certified Range-Fill Primitive -/

/-- Single step of `hrlqFillRange`: write `val` to `base + idx` and increment `idx`. -/
@[expose] def hrlqFillStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((base, val), idx) => do
    Memory.write (base + idx) val
    pure (idx + 1)

/-- Fill `len` contiguous cells starting at `base` with `val`, for `d = ((base, val), len)`. -/
@[expose] def hrlqFillRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate hrlqFillStep d.1 d.2 0
  pure ()

private theorem hrlqFillStep_realizes :
    Realizes .exact hrlqFillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ ↦ 0) := by
  unfold hrlqFillStep
  realize
  · exact h.1
  · exact h.2

/-- Exact-basis Word-RAM realization certificate for `hrlqFillRange`. -/
theorem hrlqFillRange_realizes :
    Realizes .exact hrlqFillRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦ Fits w (d.1.1 + d.2)) (fun _ _ ↦ 0) := by
  unfold hrlqFillRange
  realize [hrlqFillStep_realizes]
  refine iterationSafe_of_stepInv (fun x ↦ hrlqFillStep (x.1.1, x.2)) _ w d
    (fun rem idx _ ↦ idx + rem = d.2) (fun rem idx t hsum ↦ ?_) (Nat.zero_add d.2)
  refine ⟨⟨h.of_le (by dsimp only; omega), h.of_le (by dsimp only; omega)⟩, ?_⟩
  dsimp only [hrlqFillStep]
  simp only [client_simps]
  omega

/-- Memory cost of `hrlqFillRange` is at most `len`. -/
theorem memoryCost_hrlqFillRange_le (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (hrlqFillRange d) s ≤ d.2 := by
  unfold hrlqFillRange
  have hit := memoryCost_iterate_le_of hrlqFillStep 1 d.1
    (fun idx t ↦ by unfold hrlqFillStep; exact le_rfl) d.2 0 s
  exact le_trans (memoryCost_bind_le hit fun _ t ↦ (memoryCost_pure () t).le) (by simp)

/-- Functional specification of `hrlqFillRange`: writes `val` on `[base, base + len)` and preserves
all other addresses. -/
theorem hrlqFillRange_spec (base val len : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (hrlqFillRange ((base, val), len))
    s'.frontier = s.frontier ∧
    (∀ i < len, s'.mem (base + i) = val) ∧
    (∀ a, (a < base ∨ base + len ≤ a) → s'.mem a = s.mem a) := by
  intro s'
  have hinv := iterate_invariant_of hrlqFillStep (base, val)
    (fun rem (idx : ℕ) t ↦ idx + rem = len ∧ t.frontier = s.frontier ∧
      (∀ i < idx, t.mem (base + i) = val) ∧
      (∀ a, (a < base ∨ base + len ≤ a) → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfr, hfill, hpres⟩ ↦ by
      unfold hrlqFillStep
      simp only [client_simps]
      refine ⟨by omega, hfr, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
      · by_cases h : i = idx
        · subst h; simp
        · rw [Function.update_of_ne (by omega)]; exact hfill i (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hpres a ha)
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  unfold s' hrlqFillRange
  simp only [client_simps]
  exact ⟨hinv.2.1, fun i hi ↦ hinv.2.2.1 i (by omega), hinv.2.2.2⟩

/-- History validity of `hrlqFillRange` when `[base, base + len)` lies below `s.frontier` and
`Fits w val`. -/
theorem validHistory_hrlqFillRange {w base val len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hb : base + len ≤ s.frontier) (hv : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (hrlqFillRange ((base, val), len))) := by
  unfold hrlqFillRange
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  have hinv : ∀ rem idx (t : Memory.State),
      idx + rem = len → Memory.WellFormed w t → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate hrlqFillStep (base, val) rem idx)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro idx t hsum htwf htfr
      simp only [iterate]
      refine validHistory_bind_step ?_ ?_
      · unfold hrlqFillStep
        exact validHistory_write_bind (by omega) hv (validHistory_pure _ _ _)
      · unfold hrlqFillStep
        simp only [client_simps]
        refine ih (idx + 1) _ (by omega) ?_ htfr
        exact ⟨htwf.1, fun a ↦ by
          dsimp only
          by_cases h : a = base + idx
          · subst h; simpa using hv
          · rw [Function.update_of_ne h]; exact htwf.2 a⟩
  exact hinv len 0 s (Nat.zero_add _) hwf rfl

end Papers.arxiv_2110_15559

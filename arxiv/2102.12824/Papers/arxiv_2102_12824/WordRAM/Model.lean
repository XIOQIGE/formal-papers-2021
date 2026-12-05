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
public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.BFSCorrect
public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Input
public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.TrieModel
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2102_12824.Algorithm
public import Papers.arxiv_2102_12824.Defs
public import Papers.arxiv_2102_12824.FailurePath

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# Pure Integer-State Model and Workspace Layout for Word-RAM `Build-HOG`

Defines the Word-RAM problem instance `HOGInput`, flat input encoding `HOGInput.encode`, workspace
memory layout and time/space bounds (`spaceBound`, `wordBound`, `buildHOGTime`), and the pure
integer-state models (`HTrie`, BFS queue completeness `bfs_queue_spec`, bottom-up `rCardModel`,
and `stateUp`) bridging `Cslib.Algorithms.WordRAM.AhoCorasick` and `Cslib.Algorithms.Lean.KMP` to
the combinatorial theorems of `FailurePath.lean`.

## Main definitions

* `Papers.«arxiv-2102.12824».HOGInput`, `HOGInput.Valid`, `HOGInput.encode`
* `Papers.«arxiv-2102.12824».HOGInput.spaceBound`, `HOGInput.wordBound`, `buildHOGTime`
* `Papers.«arxiv-2102.12824».HTrie`, `HTrie.build`, `HTrieExtraInv`
* `Papers.«arxiv-2102.12824».subPass`, `rCardModel`, `stateUp`

## Main results

* `Papers.«arxiv-2102.12824».HOGInput.Valid.inputFits`
* `Papers.«arxiv-2102.12824».HTrie.build_base_eq`, `HTrie.build_spec`
* `Papers.«arxiv-2102.12824».bfs_queue_spec`
* `Papers.«arxiv-2102.12824».rCardModel_spec`
* `Papers.«arxiv-2102.12824».stateUp_spec`, `stateUp_eq_of_borderLen`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.WordRAM.AhoCorasick

/-! ## Word-RAM instance, input encoding, and workspace layout -/

/-- Word-RAM input for `Build-HOG`: strict alphabet upper bound `alphabetSize` (`σ`) and
keyword list `patterns` (`P`). -/
structure HOGInput where
  /-- Strict upper bound `σ` on alphabet symbols (`Σ = {0, …, σ - 1}`). -/
  alphabetSize : ℕ
  /-- Input string list `P = [s₁, …, s_n]`. -/
  patterns : List (List ℕ)
  deriving DecidableEq, Repr

/-- Every symbol of every string in `inp.patterns` lies in `[0, inp.alphabetSize)`. -/
@[expose] def HOGInput.Valid (inp : HOGInput) : Prop :=
  ∀ p ∈ inp.patterns, ∀ a ∈ p, a < inp.alphabetSize

instance (inp : HOGInput) : Decidable inp.Valid :=
  inferInstanceAs (Decidable (∀ p ∈ inp.patterns, ∀ a ∈ p, a < inp.alphabetSize))

/-- `totalPatternLen` from `CslibFrontier` agrees definitionally with `totalLen`. -/
theorem totalPatternLen_eq_totalLen (P : List (List ℕ)) :
    totalPatternLen P = totalLen P := rfl

/-- Flat word-array input encoding `[σ, |P|, ‖P‖] ++ encodePatterns P`. -/
@[expose] def HOGInput.encode (inp : HOGInput) : List ℕ :=
  inp.alphabetSize :: inp.patterns.length :: totalLen inp.patterns ::
    encodePatterns inp.patterns

/-- Length of `inp.encode`. -/
@[simp]
theorem HOGInput.length_encode (inp : HOGInput) :
    inp.encode.length = 3 + inp.patterns.length + totalLen inp.patterns := by
  simp only [HOGInput.encode, List.length_cons, length_encodePatterns, totalPatternLen_eq_totalLen]
  omega

/-- Upper bound `maxS = ‖P‖ + 1` on the number of Aho–Corasick trie states. -/
@[expose] def HOGInput.maxS (inp : HOGInput) : ℕ := totalLen inp.patterns + 1

/-- Base address of the serialized pattern list (`4`). -/
@[expose] def HOGInput.patBase (_inp : HOGInput) : ℕ := 4

/-- Base address of the flat `maxS × σ` trie transition table. -/
@[expose] def HOGInput.trieBase (inp : HOGInput) : ℕ :=
  4 + inp.patterns.length + totalLen inp.patterns

/-- Base address of the flat `maxS × σ` BFS next-move table `delta`. -/
@[expose] def HOGInput.deltaBase (inp : HOGInput) : ℕ :=
  inp.trieBase + inp.maxS * inp.alphabetSize

/-- Base address of the `maxS`-word trie parent array. -/
@[expose] def HOGInput.parentBase (inp : HOGInput) : ℕ :=
  inp.deltaBase + inp.maxS * inp.alphabetSize

/-- Base address of the `maxS`-word trie depth array. -/
@[expose] def HOGInput.depthBase (inp : HOGInput) : ℕ :=
  inp.parentBase + inp.maxS

/-- Base address of the `maxS`-word witness pattern-index array. -/
@[expose] def HOGInput.patIdxBase (inp : HOGInput) : ℕ :=
  inp.depthBase + inp.maxS

/-- Base address of the `maxS`-word failure-link array. -/
@[expose] def HOGInput.failBase (inp : HOGInput) : ℕ :=
  inp.patIdxBase + inp.maxS

/-- Base address of the `maxS`-word BFS FIFO queue array. -/
@[expose] def HOGInput.queueBase (inp : HOGInput) : ℕ :=
  inp.failBase + inp.maxS

/-- Base address of the `maxS`-word terminal multiplicity array `leafCnt`. -/
@[expose] def HOGInput.leafCntBase (inp : HOGInput) : ℕ :=
  inp.queueBase + inp.maxS

/-- Base address of the `maxS`-word `|R(u)|` array. -/
@[expose] def HOGInput.rCardBase (inp : HOGInput) : ℕ :=
  inp.leafCntBase + inp.maxS

/-- Base address of the `maxS`-word `up(u)` array. -/
@[expose] def HOGInput.upBase (inp : HOGInput) : ℕ :=
  inp.rCardBase + inp.maxS

/-- Base address of the `maxS`-word `pnode_i` scratch array. -/
@[expose] def HOGInput.pnodeBase (inp : HOGInput) : ℕ :=
  inp.upBase + inp.maxS

/-- Base address of the `maxS`-word `border_i` scratch array. -/
@[expose] def HOGInput.borderBase (inp : HOGInput) : ℕ :=
  inp.pnodeBase + inp.maxS

/-- Base address of the `maxS`-word `marked` indicator array. -/
@[expose] def HOGInput.markedBase (inp : HOGInput) : ℕ :=
  inp.borderBase + inp.maxS

/-- Base address of the `maxS`-word `childSum` accumulator array. -/
@[expose] def HOGInput.childSumBase (inp : HOGInput) : ℕ :=
  inp.markedBase + inp.maxS

/-- Base address of the `maxS`-word nearest-marked-ancestor array. -/
@[expose] def HOGInput.nearAncBase (inp : HOGInput) : ℕ :=
  inp.childSumBase + inp.maxS

/-- Base address of the `maxS`-word nearest-marked-suffix array. -/
@[expose] def HOGInput.nearFailBase (inp : HOGInput) : ℕ :=
  inp.nearAncBase + inp.maxS

/-- Base address of the `maxS`-word dense HOG vertex-ID map. -/
@[expose] def HOGInput.hogIdBase (inp : HOGInput) : ℕ :=
  inp.nearFailBase + inp.maxS

/-- Base address of the length-prefixed output array encoding `HOG(P)`. -/
@[expose] def HOGInput.outBase (inp : HOGInput) : ℕ :=
  inp.hogIdBase + inp.maxS

/-- Total contiguous Word-RAM memory footprint bound `O((‖P‖ + 1) · σ + |P|)`:
all accessed and modified memory addresses lie strictly below `inp.spaceBound`. -/
@[expose] def HOGInput.spaceBound (inp : HOGInput) : ℕ :=
  inp.outBase + 2 + 4 * inp.maxS

/-- Word-width threshold guaranteeing every address, state ID, and intermediate value fits in
a `w`-bit machine word (`Fits w inp.wordBound`). -/
@[expose] def HOGInput.wordBound (inp : HOGInput) : ℕ :=
  inp.spaceBound + inp.alphabetSize + 8

/-- Explicit linear Word-RAM instruction bound `O((‖P‖ + 1) · σ + |P|)` for `buildHOGProgram`. -/
@[expose] def buildHOGTime (inp : HOGInput) : ℕ :=
  let S := inp.maxS
  80 * S * inp.alphabetSize + 360 * S + 140 * inp.patterns.length + 200

/-- Closed-form expression for `inp.spaceBound` showing linear `O((‖P‖ + 1) · σ + |P|)` space. -/
theorem HOGInput.spaceBound_eq (inp : HOGInput) :
    inp.spaceBound =
      2 * inp.maxS * inp.alphabetSize + 19 * inp.maxS +
        inp.patterns.length + totalLen inp.patterns + 6 := by
  dsimp only [HOGInput.spaceBound, HOGInput.outBase, HOGInput.hogIdBase, HOGInput.nearFailBase,
    HOGInput.nearAncBase, HOGInput.childSumBase, HOGInput.markedBase, HOGInput.borderBase,
    HOGInput.pnodeBase, HOGInput.upBase, HOGInput.rCardBase, HOGInput.leafCntBase,
    HOGInput.queueBase, HOGInput.failBase, HOGInput.patIdxBase, HOGInput.depthBase,
    HOGInput.parentBase, HOGInput.deltaBase, HOGInput.trieBase]
  ring

/-- Every address `v ≤ inp.spaceBound` fits in word width `w` when `Fits w inp.wordBound`. -/
theorem HOGInput.fits_of_le_spaceBound {inp : HOGInput} {w v : ℕ}
    (hw : Fits w inp.wordBound) (hv : v ≤ inp.spaceBound) : Fits w v :=
  hw.of_le (by dsimp only [HOGInput.wordBound]; omega)

/-- Every value `v ≤ inp.alphabetSize` fits in word width `w` when `Fits w inp.wordBound`. -/
theorem HOGInput.fits_of_le_alphabetSize {inp : HOGInput} {w v : ℕ}
    (hw : Fits w inp.wordBound) (hv : v ≤ inp.alphabetSize) : Fits w v :=
  hw.of_le (by dsimp only [HOGInput.wordBound]; omega)

/-- `Fits w inp.wordBound` follows from `inp.spaceBound + inp.alphabetSize + 8 < 2 ^ w`. -/
theorem HOGInput.fits_wordBound_of_lt {inp : HOGInput} {w : ℕ}
    (h : inp.spaceBound + inp.alphabetSize + 8 < 2 ^ w) : Fits w inp.wordBound := h

/-- `1 ≤ inp.maxS`. -/
theorem HOGInput.one_le_maxS (inp : HOGInput) : 1 ≤ inp.maxS :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- `totalLen inp.patterns < inp.maxS`. -/
theorem HOGInput.totalLen_lt_maxS (inp : HOGInput) : totalLen inp.patterns < inp.maxS :=
  Nat.lt_succ_self _

/-- When `1 ≤ totalLen inp.patterns`, `inp.maxS ≤ 2 * totalLen inp.patterns`. -/
theorem HOGInput.maxS_le_two_mul_totalLen (inp : HOGInput) (hpos : 1 ≤ totalLen inp.patterns) :
    inp.maxS ≤ 2 * totalLen inp.patterns := by
  dsimp only [HOGInput.maxS]; omega

/-- Pattern region offset `inp.patBase + i = i + 4`. -/
theorem HOGInput.patBase_add (inp : HOGInput) (i : ℕ) : inp.patBase + i = i + 4 := by
  dsimp only [HOGInput.patBase]; omega

/-- Adjacent workspace base-address recurrence identities for Phase 1 layout setup. -/
theorem HOGInput.layout_step_eqs (inp : HOGInput) :
    inp.maxS = totalLen inp.patterns + 1 ∧
    inp.patBase = 4 ∧
    inp.trieBase = inp.patBase + inp.patterns.length + totalLen inp.patterns ∧
    inp.deltaBase = inp.trieBase + inp.maxS * inp.alphabetSize ∧
    inp.parentBase = inp.deltaBase + inp.maxS * inp.alphabetSize ∧
    inp.depthBase = inp.parentBase + inp.maxS ∧
    inp.patIdxBase = inp.depthBase + inp.maxS ∧
    inp.failBase = inp.patIdxBase + inp.maxS ∧
    inp.queueBase = inp.failBase + inp.maxS ∧
    inp.leafCntBase = inp.queueBase + inp.maxS ∧
    inp.rCardBase = inp.leafCntBase + inp.maxS ∧
    inp.upBase = inp.rCardBase + inp.maxS ∧
    inp.pnodeBase = inp.upBase + inp.maxS ∧
    inp.borderBase = inp.pnodeBase + inp.maxS ∧
    inp.markedBase = inp.borderBase + inp.maxS ∧
    inp.childSumBase = inp.markedBase + inp.maxS ∧
    inp.nearAncBase = inp.childSumBase + inp.maxS ∧
    inp.nearFailBase = inp.nearAncBase + inp.maxS ∧
    inp.hogIdBase = inp.nearFailBase + inp.maxS ∧
    inp.outBase = inp.hogIdBase + inp.maxS :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- Width of the zero-cleared workspace span `[trieBase, outBase)`. -/
theorem HOGInput.outBase_sub_trieBase (inp : HOGInput) :
    inp.outBase - inp.trieBase = 2 * (inp.maxS * inp.alphabetSize) + 15 * inp.maxS := by
  dsimp only [HOGInput.outBase, HOGInput.hogIdBase, HOGInput.nearFailBase, HOGInput.nearAncBase,
    HOGInput.childSumBase, HOGInput.markedBase, HOGInput.borderBase, HOGInput.pnodeBase,
    HOGInput.upBase, HOGInput.rCardBase, HOGInput.leafCntBase, HOGInput.queueBase,
    HOGInput.failBase, HOGInput.patIdxBase, HOGInput.depthBase, HOGInput.parentBase,
    HOGInput.deltaBase]
  omega

/-- Closed-form `inp.spaceBound` expressed directly in terms of `totalLen inp.patterns`. -/
theorem HOGInput.spaceBound_eq_totalLen (inp : HOGInput) :
    inp.spaceBound =
      2 * (totalLen inp.patterns + 1) * inp.alphabetSize +
        20 * totalLen inp.patterns + inp.patterns.length + 25 := by
  have hsb := inp.spaceBound_eq
  dsimp only [HOGInput.maxS] at hsb
  omega

/-- Linear space bound `inp.spaceBound ≤ (4 * σ + 46) * ‖P‖` for nonempty-pattern input. -/
theorem HOGInput.spaceBound_le_linear (inp : HOGInput)
    (hlen : inp.patterns.length ≤ totalLen inp.patterns) (hpos : 1 ≤ totalLen inp.patterns) :
    inp.spaceBound ≤ (4 * inp.alphabetSize + 46) * totalLen inp.patterns := by
  have hsb := inp.spaceBound_eq_totalLen
  have hmul : (totalLen inp.patterns + 1) * inp.alphabetSize ≤
      (2 * totalLen inp.patterns) * inp.alphabetSize :=
    Nat.mul_le_mul_right inp.alphabetSize (by omega)
  nlinarith

/-- `buildHOGTime inp` is strictly positive. -/
theorem buildHOGTime_pos (inp : HOGInput) : 0 < buildHOGTime inp := by
  dsimp only [buildHOGTime]; omega

/-- Sum of the seven Word-RAM phase cost bounds fits within `buildHOGTime inp - 1`. -/
theorem buildHOGTime_ge_phases (inp : HOGInput) :
    (8 * inp.maxS * inp.alphabetSize + 60 * inp.maxS + 37) +
    ((25 * totalLen inp.patterns + 20 * inp.patterns.length + 6) +
    ((37 * inp.maxS * inp.alphabetSize + 10 * inp.maxS + 7) +
    ((20 * inp.maxS + 8) +
    ((60 * totalLen inp.patterns + 28 * inp.patterns.length + 4) +
    ((38 * totalLen inp.patterns + 12 * inp.patterns.length + 4) +
    (42 * inp.maxS + 25)))))) ≤
    buildHOGTime inp - 1 := by
  dsimp only [buildHOGTime, HOGInput.maxS]
  have hmul : 8 * (totalLen inp.patterns + 1) * inp.alphabetSize +
      37 * (totalLen inp.patterns + 1) * inp.alphabetSize ≤
      80 * (totalLen inp.patterns + 1) * inp.alphabetSize := by nlinarith
  omega

/-- Linear time bound `buildHOGTime inp ≤ (160 * σ + 1060) * ‖P‖`. -/
theorem buildHOGTime_le_linear (inp : HOGInput)
    (hlen : inp.patterns.length ≤ totalLen inp.patterns) (hpos : 1 ≤ totalLen inp.patterns) :
    buildHOGTime inp ≤ (160 * inp.alphabetSize + 1060) * totalLen inp.patterns := by
  dsimp only [buildHOGTime, HOGInput.maxS]
  have hmul : (totalLen inp.patterns + 1) * inp.alphabetSize ≤
      (2 * totalLen inp.patterns) * inp.alphabetSize :=
    Nat.mul_le_mul_right inp.alphabetSize (by omega)
  nlinarith

private theorem mem_encodePatterns_fits_aux {P : List (List ℕ)} {σ w B : ℕ}
    (hP : ∀ p ∈ P, ∀ a ∈ p, a < σ) (hw : Fits w B)
    (hM : totalLen P ≤ B) (hσ : σ ≤ B) :
    ∀ x ∈ encodePatterns P, Fits w x := by
  induction P with
  | nil => intro _ hx; exact absurd hx List.not_mem_nil
  | cons p ps ih =>
    intro x hx
    simp only [encodePatterns, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hxp | hxps
    · exact hw.of_le (by simp only [totalLen_cons] at hM; omega)
    · exact hw.of_le (by have := hP p List.mem_cons_self x hxp; omega)
    · exact ih (fun q hq => hP q (List.mem_cons_of_mem p hq))
        (by simp only [totalLen_cons] at hM; omega) x hxps

/-- Under `inp.Valid` and `Fits w inp.wordBound`, every word of `inp.encode` fits in width `w`. -/
theorem HOGInput.Valid.inputFits {inp : HOGInput} {w : ℕ} (hv : inp.Valid)
    (hw : Fits w inp.wordBound) : InputFits w inp.encode := by
  have hsb := inp.spaceBound_eq
  dsimp only [HOGInput.wordBound, HOGInput.maxS] at hw hsb
  refine ⟨hw.of_le (by rw [inp.length_encode]; omega), fun x hx => ?_⟩
  simp only [HOGInput.encode, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hpat
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact mem_encodePatterns_fits_aux hv hw (by omega) (by omega) x hpat

/-! ## Extended pure integer-state trie `HTrie` -/

/-- Extended pure integer-state trie wrapping `Cslib.Algorithms.WordRAM.AhoCorasick.PTrie` with
`parent`, `patIdx`, `leafCnt`, and initial `marked` arrays populated during Phase 2. -/
structure HTrie where
  /-- Underlying `CslibFrontier` Aho–Corasick integer-state trie. -/
  base : PTrie
  /-- Trie tree parent of each state (`parent 0 = 0`). -/
  parent : ℕ → ℕ
  /-- Index `i < |P|` of a pattern containing `strOf s` as a prefix. -/
  patIdx : ℕ → ℕ
  /-- Number of input patterns equal to `strOf u`. -/
  leafCnt : ℕ → ℕ
  /-- Initial `marked` indicator (`1` for root `0` and every pattern state `s_i`). -/
  marked : ℕ → ℕ

/-- Initial single-state `HTrie` with root `0` marked. -/
@[expose] def HTrie.init : HTrie where
  base := PTrie.init
  parent _ := 0
  patIdx _ := 0
  leafCnt _ := 0
  marked u := if u = 0 then 1 else 0

/-- Traverse or allocate child of state `u` on symbol `a` while inserting pattern `idx`. -/
@[expose] def HTrie.stepChar (H : HTrie) (idx u a : ℕ) : HTrie × ℕ :=
  let res := H.base.stepChar u a
  if H.base.trie u a = 0 then
    let s := H.base.numStates
    ({ base := res.1
       parent := Function.update H.parent s u
       patIdx := Function.update H.patIdx s idx
       leafCnt := H.leafCnt
       marked := H.marked }, res.2)
  else
    ({ H with base := res.1 }, res.2)

/-- Insert a character list into `H` starting at state `u` for pattern index `idx`. -/
@[expose] def HTrie.insertChars : HTrie → ℕ → ℕ → List ℕ → HTrie × ℕ
  | H, _, u, [] => (H, u)
  | H, idx, u, a :: as =>
    let res := H.stepChar idx u a
    res.1.insertChars idx res.2 as

/-- Insert pattern `p` (at index `idx`) from root `0`, incrementing `leafCnt[u]` and marking `u`. -/
@[expose] def HTrie.insertPat (H : HTrie) (idx : ℕ) (p : List ℕ) : HTrie :=
  let res := H.insertChars idx 0 p
  let base' :=
    if 0 < res.2 then { res.1.base with isTerm := Function.update res.1.base.isTerm res.2 1 }
    else res.1.base
  { base := base'
    parent := res.1.parent
    patIdx := res.1.patIdx
    leafCnt := Function.update res.1.leafCnt res.2 (res.1.leafCnt res.2 + 1)
    marked := Function.update res.1.marked res.2 1 }

/-- Insert a suffix of patterns starting at index `idx`. -/
@[expose] def HTrie.buildFrom : HTrie → ℕ → List (List ℕ) → HTrie
  | H, _, [] => H
  | H, idx, p :: ps => (H.insertPat idx p).buildFrom (idx + 1) ps

/-- Build the extended integer-state trie for `P`. -/
@[expose] def HTrie.build (P : List (List ℕ)) : HTrie :=
  HTrie.init.buildFrom 0 P

/-- `HTrie.init` has exactly one state (the root `0`). -/
theorem HTrie.init_numStates : HTrie.init.base.numStates = 1 := rfl

/-- `HTrie.init.marked` marks exactly root `0`. -/
theorem HTrie.init_marked_eq : HTrie.init.marked = Function.update (fun _ : ℕ => 0) 0 1 := by
  funext u; by_cases hu : u = 0 <;> simp [HTrie.init, hu]

/-- `HTrie.stepChar` updates the underlying `PTrie` identically to `PTrie.stepChar`. -/
theorem HTrie.stepChar_base (H : HTrie) (idx u a : ℕ) :
    (H.stepChar idx u a).1.base = (H.base.stepChar u a).1 := by
  dsimp only [HTrie.stepChar]; split_ifs <;> rfl

/-- `HTrie.stepChar` returns the same target state as `PTrie.stepChar`. -/
theorem HTrie.stepChar_snd (H : HTrie) (idx u a : ℕ) :
    (H.stepChar idx u a).2 = (H.base.stepChar u a).2 := by
  dsimp only [HTrie.stepChar]; split_ifs <;> rfl

/-- Allocation-branch projections of `HTrie.stepChar` when `H.base.trie u a = 0`. -/
theorem HTrie.stepChar_of_zero {H : HTrie} {idx u a : ℕ} (h0 : H.base.trie u a = 0) :
    (H.stepChar idx u a).1 =
      { base := (H.base.stepChar u a).1
        parent := Function.update H.parent H.base.numStates u
        patIdx := Function.update H.patIdx H.base.numStates idx
        leafCnt := H.leafCnt
        marked := H.marked } ∧
    (H.stepChar idx u a).1.base.numStates = H.base.numStates + 1 ∧
    (H.stepChar idx u a).2 = H.base.numStates := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [HTrie.stepChar]; simp only [h0, ↓reduceIte]
  · simp [HTrie.stepChar, PTrie.stepChar, h0]
  · simp [HTrie.stepChar, PTrie.stepChar, h0]

/-- Existing-edge projections of `HTrie.stepChar` when `H.base.trie u a ≠ 0`. -/
theorem HTrie.stepChar_of_ne_zero {H : HTrie} {idx u a : ℕ} (h0 : H.base.trie u a ≠ 0) :
    (H.stepChar idx u a).1 = H ∧ (H.stepChar idx u a).2 = H.base.trie u a := by
  cases H
  exact ⟨by simp [HTrie.stepChar, PTrie.stepChar, h0], by simp [HTrie.stepChar, PTrie.stepChar, h0]⟩

/-- `HTrie.insertChars` agrees with `PTrie.insertChars` on the base trie and endpoint state. -/
theorem HTrie.insertChars_base (H : HTrie) (idx u : ℕ) (cs : List ℕ) :
    (H.insertChars idx u cs).1.base = (H.base.insertChars u cs).1 ∧
    (H.insertChars idx u cs).2 = (H.base.insertChars u cs).2 := by
  induction cs generalizing H u with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    dsimp only [HTrie.insertChars, PTrie.insertChars, HTrie.stepChar]
    split_ifs <;> exact ih _ _

/-- `HTrie.insertChars` does not modify `leafCnt`. -/
theorem HTrie.insertChars_leafCnt (H : HTrie) (idx u : ℕ) (cs : List ℕ) :
    (H.insertChars idx u cs).1.leafCnt = H.leafCnt := by
  induction cs generalizing H u with
  | nil => rfl
  | cons a as ih =>
    dsimp only [HTrie.insertChars, HTrie.stepChar]
    split_ifs <;> exact ih _ _

/-- `HTrie.insertPat` agrees with `PTrie.insertPat` on the underlying `PTrie`. -/
theorem HTrie.insertPat_base (H : HTrie) (idx : ℕ) (p : List ℕ) :
    (H.insertPat idx p).base = H.base.insertPat p := by
  dsimp only [HTrie.insertPat, PTrie.insertPat]
  obtain ⟨hb, hu⟩ := H.insertChars_base idx 0 p
  rw [hb, hu]

/-- `HTrie.insertPat` preserves the state count produced by `HTrie.insertChars`. -/
theorem HTrie.insertPat_numStates (H : HTrie) (idx : ℕ) (p : List ℕ) :
    (H.insertPat idx p).base.numStates = (H.insertChars idx 0 p).1.base.numStates := by
  dsimp only [HTrie.insertPat]; split_ifs <;> rfl

private theorem HTrie.buildFrom_base (H : HTrie) (idx : ℕ) (ps : List (List ℕ)) :
    (H.buildFrom idx ps).base = ps.foldl PTrie.insertPat H.base := by
  induction ps generalizing H idx with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [HTrie.buildFrom, List.foldl_cons]
    rw [ih, HTrie.insertPat_base]

/-- `(HTrie.build P).base` is literally `PTrie.build P`. -/
theorem HTrie.build_base_eq (P : List (List ℕ)) : (HTrie.build P).base = PTrie.build P :=
  HTrie.init.buildFrom_base 0 P

/-- Structural invariant for the four extra arrays of `HTrie` on a prefix `Q` of `P`. -/
structure HTrieExtraInv (Q : List (List ℕ)) (H : HTrie) : Prop where
  parent_zero : H.parent 0 = 0
  parent_spec : ∀ s, 0 < s → s < H.base.numStates →
    H.parent s < s ∧ (H.base.strOf s).dropLast = H.base.strOf (H.parent s)
  patIdx_spec : ∀ s, 0 < s → s < H.base.numStates →
    H.patIdx s < Q.length ∧ H.base.strOf s = (Q.getD (H.patIdx s) []).take (H.base.depth s)
  leafCnt_spec : ∀ u < H.base.numStates,
    H.leafCnt u = (Finset.univ.filter fun i : Fin Q.length => Q[i] = H.base.strOf u).card
  marked_spec : ∀ u < H.base.numStates,
    H.marked u = if u = 0 ∨ H.base.strOf u ∈ Q then 1 else 0
  parent_oob : ∀ s, H.base.numStates ≤ s → H.parent s = 0
  patIdx_oob : ∀ s, H.base.numStates ≤ s → H.patIdx s = 0
  leafCnt_oob : ∀ s, H.base.numStates ≤ s → H.leafCnt s = 0
  marked_oob : ∀ s, H.base.numStates ≤ s → H.marked s = 0

private theorem HTrieExtraInv.init : HTrieExtraInv [] HTrie.init where
  parent_zero := rfl
  parent_spec := fun _ hpos hlt => by simp only [HTrie.init, PTrie.init] at hlt; omega
  patIdx_spec := fun _ hpos hlt => by simp only [HTrie.init, PTrie.init] at hlt; omega
  leafCnt_spec := fun _ _ => by simp [HTrie.init]
  marked_spec := fun u hlt => by
    have hu : u = 0 := by simp only [HTrie.init, PTrie.init] at hlt; omega
    simp [HTrie.init, hu]
  parent_oob := fun _ _ => rfl
  patIdx_oob := fun _ _ => rfl
  leafCnt_oob := fun _ _ => rfl
  marked_oob := fun s hs => by
    simp only [HTrie.init, PTrie.init] at hs ⊢
    simp [show s ≠ 0 by omega]

private theorem getD_eq_getElem {β : Type*} (l : List β) (i : ℕ) (d : β) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem insertChars_extra {σ : ℕ} {Q : List (List ℕ)} {p : List ℕ}
    (hp_val : ∀ a ∈ p, a < σ) :
    ∀ (pre suf : List ℕ) (H : HTrie) (u : ℕ),
      p = pre ++ suf →
      TreeInv σ H.base →
      u < H.base.numStates →
      H.base.strOf u = pre →
      (∀ s, 0 < s → s < H.base.numStates →
        H.parent s < s ∧ (H.base.strOf s).dropLast = H.base.strOf (H.parent s)) →
      (∀ s, 0 < s → s < H.base.numStates →
        H.patIdx s < (Q ++ [p]).length ∧
          H.base.strOf s = ((Q ++ [p]).getD (H.patIdx s) []).take (H.base.depth s)) →
      H.parent 0 = 0 →
      (∀ s, H.base.numStates ≤ s → H.parent s = 0) →
      (∀ s, H.base.numStates ≤ s → H.patIdx s = 0) →
      (∀ s, H.base.numStates ≤ s → H.leafCnt s = 0) →
      (∀ s, H.base.numStates ≤ s → H.marked s = 0) →
      let res := H.insertChars Q.length u suf
      TreeInv σ res.1.base ∧
      H.base.numStates ≤ res.1.base.numStates ∧
      res.2 < res.1.base.numStates ∧
      res.1.base.strOf res.2 = p ∧
      (∀ v < H.base.numStates, res.1.base.strOf v = H.base.strOf v) ∧
      res.1.leafCnt = H.leafCnt ∧
      res.1.marked = H.marked ∧
      res.1.parent 0 = 0 ∧
      (∀ s, 0 < s → s < res.1.base.numStates →
        res.1.parent s < s ∧ (res.1.base.strOf s).dropLast = res.1.base.strOf (res.1.parent s)) ∧
      (∀ s, 0 < s → s < res.1.base.numStates →
        res.1.patIdx s < (Q ++ [p]).length ∧
          res.1.base.strOf s = ((Q ++ [p]).getD (res.1.patIdx s) []).take (res.1.base.depth s)) ∧
      (∀ s, res.1.base.numStates ≤ s → res.1.parent s = 0) ∧
      (∀ s, res.1.base.numStates ≤ s → res.1.patIdx s = 0) ∧
      (∀ s, res.1.base.numStates ≤ s → res.1.leafCnt s = 0) ∧
      (∀ s, res.1.base.numStates ≤ s → res.1.marked s = 0) := by
  intro pre suf
  induction suf generalizing pre with
  | nil =>
    intro H u hp hT hu hstr hpar hpi hp0 hpo hpio hlo hmo
    rw [List.append_nil] at hp
    exact ⟨hT, le_rfl, hu, hstr.trans hp.symm, fun _ _ => rfl, rfl, rfl, hp0, hpar, hpi, hpo,
      hpio, hlo, hmo⟩
  | cons a as ih =>
    intro H u hp hT hu hstr hpar hpi hp0 hpo hpio hlo hmo
    have ha : a < σ := hp_val a (hp ▸ List.mem_append_right pre List.mem_cons_self)
    obtain ⟨hT₁, hle₁, _, _, hv_lt, hv_str, hpres₁⟩ := stepChar_spec hT hu ha
    dsimp only [HTrie.insertChars, HTrie.stepChar]
    split_ifs with h0
    · set s := H.base.numStates
      set H₁ : HTrie :=
        { base := (H.base.stepChar u a).1
          parent := Function.update H.parent s u
          patIdx := Function.update H.patIdx s Q.length
          leafCnt := H.leafCnt
          marked := H.marked }
      have hnum₁ : H₁.base.numStates = s + 1 := by simp [H₁, PTrie.stepChar, h0, s]
      have hstr₁_s : H₁.base.strOf s = H.base.strOf u ++ [a] := by
        simp [H₁, PTrie.stepChar, h0, s]
      have hres2 : (H.base.stepChar u a).2 = s := by simp [PTrie.stepChar, h0, s]
      have hpar₁ : ∀ t, 0 < t → t < H₁.base.numStates →
          H₁.parent t < t ∧ (H₁.base.strOf t).dropLast = H₁.base.strOf (H₁.parent t) := by
        intro t ht0 htl
        rw [hnum₁] at htl
        rcases Nat.lt_succ_iff_lt_or_eq.mp htl with hlt | rfl
        · have ⟨hp_lt, hp_eq⟩ := hpar t ht0 hlt
          simp only [H₁, Function.update_of_ne hlt.ne]
          rw [(hpres₁ t hlt).1, (hpres₁ _ (lt_trans hp_lt hlt)).1]
          exact ⟨hp_lt, hp_eq⟩
        · simp only [H₁, Function.update_self]
          refine ⟨hu, ?_⟩
          rw [hstr₁_s, List.dropLast_concat, (hpres₁ u hu).1]
      have hpi₁ : ∀ t, 0 < t → t < H₁.base.numStates →
          H₁.patIdx t < (Q ++ [p]).length ∧
            H₁.base.strOf t = ((Q ++ [p]).getD (H₁.patIdx t) []).take (H₁.base.depth t) := by
        intro t ht0 htl
        rw [hnum₁] at htl
        rcases Nat.lt_succ_iff_lt_or_eq.mp htl with hlt | rfl
        · have hdep_eq : H₁.base.depth t = H.base.depth t := by
            rw [hT₁.depth_eq t (by omega), (hpres₁ t hlt).1, hT.depth_eq t hlt]
          simp only [H₁, Function.update_of_ne hlt.ne]
          rw [(hpres₁ t hlt).1, hdep_eq]
          exact hpi t ht0 hlt
        · simp only [H₁, Function.update_self]
          have hget : (Q ++ [p]).getD Q.length [] = p := by
            rw [getD_eq_getElem _ _ _ (by simp), List.getElem_append_right le_rfl]
            simp
          refine ⟨by simp, ?_⟩
          rw [hget, hstr₁_s, hstr, hT₁.depth_eq s (by omega), hstr₁_s, hstr, hp,
            show pre ++ a :: as = (pre ++ [a]) ++ as by simp]
          rw [List.take_left]
      have hs_pos : 0 < s := hT.one_le
      have hstep := ih (pre ++ [a]) H₁ s (by simpa [List.append_assoc] using hp) hT₁
        (by omega) (hstr₁_s.trans (by rw [hstr])) hpar₁ hpi₁
        (by simp [H₁, Function.update_of_ne (Ne.symm hs_pos.ne'), hp0])
        (fun t ht => by
          rw [hnum₁] at ht
          simp only [H₁, Function.update_of_ne (by omega : t ≠ s)]
          exact hpo t (by omega))
        (fun t ht => by
          rw [hnum₁] at ht
          simp only [H₁, Function.update_of_ne (by omega : t ≠ s)]
          exact hpio t (by omega))
        (fun t ht => hlo t (le_trans hle₁ ht))
        (fun t ht => hmo t (le_trans hle₁ ht))
      rw [hres2]
      refine ⟨hstep.1, le_trans hle₁ hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, fun v hv => ?_,
        hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2⟩
      exact (hstep.2.2.2.2.1 v (lt_of_lt_of_le hv hle₁)).trans (hpres₁ v hv).1
    · set H₁ : HTrie := { H with base := (H.base.stepChar u a).1 }
      have hbase_eq : (H.base.stepChar u a).1 = H.base := by simp [PTrie.stepChar, h0]
      have hH₁_eq : H₁ = H := by cases H; simp [H₁, hbase_eq]
      rw [hH₁_eq]
      have hv_lt' : (H.base.stepChar u a).2 < H.base.numStates := by rwa [hbase_eq] at hv_lt
      have hv_str' : H.base.strOf (H.base.stepChar u a).2 = pre ++ [a] := by
        rw [← hstr]
        exact (congrArg (fun T : PTrie => T.strOf (H.base.stepChar u a).2) hbase_eq.symm).trans
          hv_str
      exact ih (pre ++ [a]) H (H.base.stepChar u a).2 (by simpa [List.append_assoc] using hp) hT
        hv_lt' hv_str' hpar hpi hp0 hpo hpio hlo hmo

private theorem card_filter_append_singleton {Q : List (List ℕ)} {p w : List ℕ} :
    (Finset.univ.filter fun i : Fin (Q ++ [p]).length => (Q ++ [p])[i] = w).card =
      (Finset.univ.filter fun i : Fin Q.length => Q[i] = w).card + if p = w then 1 else 0 := by
  have hlen : (Q ++ [p]).length = Q.length + 1 := by simp
  let e : Fin (Q.length + 1) ≃ Fin (Q ++ [p]).length := finCongr hlen.symm
  rw [← Finset.card_map e.symm.toEmbedding]
  have hmap : (Finset.univ.filter fun i : Fin (Q ++ [p]).length => (Q ++ [p])[i] = w).map
      e.symm.toEmbedding =
      Finset.univ.filter fun i : Fin (Q.length + 1) => (Q ++ [p])[i.val]'(by omega) = w := by
    ext i
    simp [e]
  have huniv : (Finset.univ : Finset (Fin (Q.length + 1))) =
      insert (Fin.last Q.length) (Finset.univ.map Fin.castSuccEmb) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  rw [hmap, huniv, Finset.filter_insert]
  have hlast_eq : (Q ++ [p])[Q.length]'(by simp) = p := by
    rw [List.getElem_append_right le_rfl]; simp
  have hcast : (Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (Q.length + 1) => (Q ++ [p])[i.val]'(by omega) = w) =
      (Finset.univ.filter fun i : Fin Q.length => Q[i] = w).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.coe_castSuccEmb]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      refine ⟨j, ?_, rfl⟩
      simpa [List.getElem_append_left j.isLt] using hj
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, rfl⟩, ?_⟩
      simpa [List.getElem_append_left j.isLt] using hj
  have hnot : Fin.last Q.length ∉
      (Finset.univ.filter fun i : Fin Q.length => Q[i] = w).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro j _ h
    exact (Fin.castSucc_lt_last j).ne h
  simp only [Fin.val_last, hlast_eq, hcast]
  split_ifs with hpw
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  · rw [Finset.card_map, Nat.add_zero]

private theorem HTrie.buildFrom_spec {σ : ℕ} :
    ∀ (ps Q : List (List ℕ)) (H : HTrie),
      (∀ q ∈ Q, ∀ a ∈ q, a < σ) →
      (∀ p ∈ ps, ∀ a ∈ p, a < σ) →
      H.base = PTrie.build Q →
      HTrieExtraInv Q H →
      HTrieExtraInv (Q ++ ps) (H.buildFrom Q.length ps)
  | [], Q, H, _, _, _, hE => by simpa [HTrie.buildFrom] using hE
  | p :: ps, Q, H, hQ_val, hval, hbase_eq, hE => by
    have hp_val : ∀ a ∈ p, a < σ := hval p List.mem_cons_self
    have hps_val : ∀ q ∈ ps, ∀ a ∈ q, a < σ := fun q hq => hval q (List.mem_cons_of_mem p hq)
    obtain ⟨hT, _, _, hcomp, _⟩ := hbase_eq ▸ build_trie_spec Q σ hQ_val
    have hpi_ext : ∀ s, 0 < s → s < H.base.numStates →
        H.patIdx s < (Q ++ [p]).length ∧
          H.base.strOf s = ((Q ++ [p]).getD (H.patIdx s) []).take (H.base.depth s) := by
      intro s hs0 hsl
      obtain ⟨hidx, htake⟩ := hE.patIdx_spec s hs0 hsl
      refine ⟨by simp; omega, ?_⟩
      rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_append_left hidx]
      rw [getD_eq_getElem _ _ _ hidx] at htake
      exact htake
    have hres := insertChars_extra hp_val [] p H 0 rfl hT hT.one_le hT.str_zero
      hE.parent_spec hpi_ext hE.parent_zero hE.parent_oob hE.patIdx_oob hE.leafCnt_oob hE.marked_oob
    obtain ⟨hT₁, hle₁, hu_lt, hu_str, hpres₁, hlc₁, hmk₁, hp0₁, hpar₁, hpi₁,
      hpo₁, hpio₁, hlo₁, hmo₁⟩ := hres
    set res := H.insertChars Q.length 0 p
    set H' := H.insertPat Q.length p
    have hbase_num : H'.base.numStates = res.1.base.numStates := by
      dsimp only [H', HTrie.insertPat]; split_ifs <;> rfl
    have hbase_str : H'.base.strOf = res.1.base.strOf := by
      dsimp only [H', HTrie.insertPat]; split_ifs <;> rfl
    have hbase_dep : H'.base.depth = res.1.base.depth := by
      dsimp only [H', HTrie.insertPat]; split_ifs <;> rfl
    have hnew_not_Q : ∀ v, H.base.numStates ≤ v → v < res.1.base.numStates →
        res.1.base.strOf v ∉ Q := by
      intro v hv_ge hv_lt hmQ
      obtain ⟨w, hw_lt, hw_str⟩ := hcomp _ (isNode_of_mem hmQ)
      have heq : w = v :=
        hT₁.str_inj w (lt_of_lt_of_le hw_lt hle₁) v hv_lt ((hpres₁ w hw_lt).trans hw_str)
      omega
    have hE' : HTrieExtraInv (Q ++ [p]) H' :=
      { parent_zero := hp0₁
        parent_spec := fun s hs0 hsl => by
          rw [hbase_num] at hsl; rw [hbase_str]; exact hpar₁ s hs0 hsl
        patIdx_spec := fun s hs0 hsl => by
          rw [hbase_num] at hsl; rw [hbase_str, hbase_dep]; exact hpi₁ s hs0 hsl
        leafCnt_spec := fun v hv => by
          rw [hbase_num] at hv; rw [hbase_str]
          change Function.update res.1.leafCnt res.2 (res.1.leafCnt res.2 + 1) v = _
          rw [card_filter_append_singleton]
          by_cases hvu : v = res.2
          · subst hvu
            rw [Function.update_self, hu_str, hlc₁]
            simp only [↓reduceIte]
            rcases lt_or_ge res.2 H.base.numStates with hlt | hge
            · rw [hE.leafCnt_spec res.2 hlt, ← hpres₁ res.2 hlt, hu_str]
            · rw [hE.leafCnt_oob res.2 hge]
              have hnotQ := hnew_not_Q res.2 hge hu_lt
              have hempty : (Finset.univ.filter fun i : Fin Q.length => Q[i] = p) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun i _ hi =>
                  hnotQ (hu_str.symm ▸ hi ▸ List.getElem_mem _)
              rw [hempty, Finset.card_empty]
          · rw [Function.update_of_ne hvu, hlc₁]
            have hne_p : p ≠ res.1.base.strOf v := fun heq =>
              hvu (hT₁.str_inj v hv res.2 hu_lt (heq.symm.trans hu_str.symm))
            simp only [hne_p, ↓reduceIte, Nat.add_zero]
            rcases lt_or_ge v H.base.numStates with hlt | hge
            · rw [hE.leafCnt_spec v hlt, ← hpres₁ v hlt]
            · rw [hE.leafCnt_oob v hge]
              have hnotQ := hnew_not_Q v hge hv
              have hempty :
                  (Finset.univ.filter fun i : Fin Q.length => Q[i] = res.1.base.strOf v) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun i _ hi =>
                  hnotQ (hi ▸ List.getElem_mem _)
              rw [hempty, Finset.card_empty]
        marked_spec := fun v hv => by
          rw [hbase_num] at hv; rw [hbase_str]
          change Function.update res.1.marked res.2 1 v = _
          by_cases hvu : v = res.2
          · subst hvu
            rw [Function.update_self, hu_str]
            simp
          · rw [Function.update_of_ne hvu, hmk₁]
            have hne_p : res.1.base.strOf v ≠ p := fun heq =>
              hvu (hT₁.str_inj v hv res.2 hu_lt (heq.trans hu_str.symm))
            rcases lt_or_ge v H.base.numStates with hlt | hge
            · rw [hE.marked_spec v hlt, ← hpres₁ v hlt]
              simp only [List.mem_append, List.mem_singleton, hne_p, or_false]
            · rw [hE.marked_oob v hge]
              have hne0 : v ≠ 0 := by have := hT.one_le; omega
              have hnotQ := hnew_not_Q v hge hv
              simp only [List.mem_append, List.mem_singleton, hne0, hnotQ, hne_p, or_self,
                ↓reduceIte]
        parent_oob := fun s hs => by rw [hbase_num] at hs; exact hpo₁ s hs
        patIdx_oob := fun s hs => by rw [hbase_num] at hs; exact hpio₁ s hs
        leafCnt_oob := fun s hs => by
          rw [hbase_num] at hs
          change Function.update res.1.leafCnt res.2 _ s = 0
          rw [Function.update_of_ne (by omega), hlo₁ s hs]
        marked_oob := fun s hs => by
          rw [hbase_num] at hs
          change Function.update res.1.marked res.2 _ s = 0
          rw [Function.update_of_ne (by omega), hmo₁ s hs] }
    have hbase' : H'.base = PTrie.build (Q ++ [p]) := by
      rw [HTrie.insertPat_base, hbase_eq]
      simp only [PTrie.build, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hQp_val : ∀ q ∈ Q ++ [p], ∀ a ∈ q, a < σ := by
      intro q hq a ha
      rcases List.mem_append.mp hq with hqQ | hqp
      · exact hQ_val q hqQ a ha
      · exact hp_val a (List.mem_singleton.mp hqp ▸ ha)
    have hrec := HTrie.buildFrom_spec ps (Q ++ [p]) H' hQp_val hps_val hbase' hE'
    have hlenQ : (Q ++ [p]).length = Q.length + 1 := by simp
    simpa [HTrie.buildFrom, hlenQ, List.append_assoc] using hrec

/-- Complete specification of `HTrie.build P`. -/
theorem HTrie.build_spec (P : List (List ℕ)) (σ : ℕ)
    (hvalid : ∀ p ∈ P, ∀ a ∈ p, a < σ) :
    HTrieExtraInv P (HTrie.build P) := by
  simpa [HTrie.build] using
    HTrie.buildFrom_spec P [] HTrie.init (fun _ h => absurd h List.not_mem_nil) hvalid rfl
      HTrieExtraInv.init

/-! ## BFS queue completeness and depth monotonicity -/

/-- `PBFS.build (PTrie.build P) σ` enumerates all `T.numStates - 1` non-root trie states in
non-decreasing depth order (`queue[0..qTail)`). -/
theorem bfs_queue_spec (P : List (List ℕ)) (σ : ℕ) (hvalid : ∀ p ∈ P, ∀ a ∈ p, a < σ) :
    let T := PTrie.build P
    let B := PBFS.build T σ
    B.qTail = T.numStates - 1 ∧
    (∀ i < B.qTail, 0 < B.queue i ∧ B.queue i < T.numStates) ∧
    (∀ i < B.qTail, ∀ j < B.qTail, B.queue i = B.queue j → i = j) ∧
    (∀ w, 0 < w → w < T.numStates → ∃ i < B.qTail, B.queue i = w) ∧
    (∀ i j, i ≤ j → j < B.qTail → T.depth (B.queue i) ≤ T.depth (B.queue j)) := by
  obtain ⟨hT, _, _, _, hterm⟩ := build_trie_spec P σ hvalid
  have hchar := trie_char_pos_iff P σ hvalid
  set T := PTrie.build P
  set B₀ := PBFS.rootLoop T σ 0 PBFS.init
  obtain ⟨hBFS₀, hqh₀⟩ := bfsInv_rootLoop hT hchar hterm
  have houter : ∀ (fuel : ℕ) (B : PBFS), BFSInv P σ T B → T.numStates ≤ B.qHead + fuel →
      BFSInv P σ T (PBFS.outerLoop T σ fuel B) ∧
        (PBFS.outerLoop T σ fuel B).qHead = (PBFS.outerLoop T σ fuel B).qTail := by
    intro fuel
    induction fuel with
    | zero =>
      intro B hinv hle
      have hqt : B.qTail < T.numStates := by
        have hcard : ((Finset.range B.qTail).image B.queue).card = B.qTail := by
          rw [Finset.card_image_of_injOn fun i hi j hj h =>
            hinv.q_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h, Finset.card_range]
        have hsub : (Finset.range B.qTail).image B.queue ⊆ (Finset.range T.numStates).erase 0 := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hb := hinv.q_bounds i (Finset.mem_range.mp hi)
          exact Finset.mem_erase.mpr ⟨hb.1.ne', Finset.mem_range.mpr hb.2⟩
        have hle' := Finset.card_le_card hsub
        rw [hcard, Finset.card_erase_of_mem (Finset.mem_range.mpr hT.one_le), Finset.card_range]
          at hle'
        have := hT.one_le
        omega
      have := hinv.qHead_le
      exact ⟨hinv, by omega⟩
    | succ fuel' ih =>
      intro B hinv hle
      dsimp only [PBFS.outerLoop]
      split_ifs with hlt
      · obtain ⟨hinv', hqh'⟩ := outerStep_spec hT hchar hterm hinv hlt
        exact ih _ hinv' (by omega)
      · exact ⟨hinv, by have := hinv.qHead_le; omega⟩
  obtain ⟨hFinal, hqh_eq⟩ : BFSInv P σ T (PBFS.build T σ) ∧
      (PBFS.build T σ).qHead = (PBFS.build T σ).qTail :=
    houter T.numStates B₀ hBFS₀ (by omega)
  set B := PBFS.build T σ
  have hexp_eq_disc : B.expAt B.qHead = B.disc := by simp only [PBFS.expAt, PBFS.disc, hqh_eq]
  have hall_disc : ∀ w < T.numStates, w ∈ B.disc := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      rcases Nat.eq_zero_or_pos w with rfl | hpos
      · exact Finset.mem_insert_self 0 _
      · obtain ⟨u, huw, c, hc, htuc, _⟩ := hT.parent_exists w hpos hw
        exact (hFinal.disc_iff w hw).mpr
          (Or.inr ⟨u, hexp_eq_disc.symm ▸ ih u huw (lt_trans huw hw), c, hc, htuc⟩)
  have hsurj : ∀ w, 0 < w → w < T.numStates → ∃ i < B.qTail, B.queue i = w := by
    intro w hw0 hw_lt
    have hmem := hall_disc w hw_lt
    simp only [PBFS.disc, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hmem
    exact hmem.resolve_left hw0.ne'
  have hcard : B.qTail = T.numStates - 1 := by
    have hdisc_eq : B.disc = Finset.range T.numStates := by
      ext w
      simp only [Finset.mem_range]
      refine ⟨fun hw => ?_, hall_disc w⟩
      simp only [PBFS.disc, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hw
      rcases hw with rfl | ⟨i, hi, rfl⟩
      · exact hT.one_le
      · exact (hFinal.q_bounds i hi).2
    have h0_not : 0 ∉ (Finset.range B.qTail).image B.queue := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro i hi h0
      exact (hFinal.q_bounds i hi).1.ne' h0
    have hcard_img : ((Finset.range B.qTail).image B.queue).card = B.qTail := by
      rw [Finset.card_image_of_injOn fun i hi j hj h =>
        hFinal.q_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h, Finset.card_range]
    have h1 := congrArg Finset.card hdisc_eq
    rw [PBFS.disc, Finset.card_insert_of_notMem h0_not, hcard_img, Finset.card_range] at h1
    omega
  exact ⟨hcard, hFinal.q_bounds, hFinal.q_inj, hsurj, hFinal.q_mono⟩

/-! ## Bottom-up `|R(u)|` model (`subPass`, `rCardModel`) -/

/-- One bottom-up accumulation sweep `u = k, k - 1, …, 1`: adds `sub[u]` into `sub[parent[u]]`. -/
@[expose] def subPass (parent : ℕ → ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, sub => sub
  | k + 1, sub =>
    subPass parent k (Function.update sub (parent (k + 1)) (sub (parent (k + 1)) + sub (k + 1)))

/-- Pure bottom-up `|R(u)|` model: accumulates subtree pattern counts then subtracts `leafCnt`. -/
@[expose] def rCardModel (H : HTrie) (u : ℕ) : ℕ :=
  subPass H.parent (H.base.numStates - 1) H.leafCnt u - H.leafCnt u

/-- Highest ancestor of state `x` strictly below threshold `k` along `parent`. -/
private def ancBelow (parent : ℕ → ℕ) (N : ℕ)
    (hpar : ∀ s, 0 < s → s < N → parent s < s) (k x : ℕ) : ℕ :=
  if _h : k ≤ x ∧ 0 < x ∧ x < N then
    ancBelow parent N hpar k (parent x)
  else x
termination_by x
decreasing_by exact hpar x _h.2.1 _h.2.2

private theorem ancBelow_of_lt {parent : ℕ → ℕ} {N : ℕ}
    (hpar : ∀ s, 0 < s → s < N → parent s < s) {k x : ℕ} (hx : x < k) :
    ancBelow parent N hpar k x = x := by
  rw [ancBelow]
  simp [show ¬(k ≤ x ∧ 0 < x ∧ x < N) by omega]

private theorem ancBelow_of_ge {parent : ℕ → ℕ} {N : ℕ}
    (hpar : ∀ s, 0 < s → s < N → parent s < s) {k x : ℕ}
    (h1 : k ≤ x) (h2 : 0 < x) (h3 : x < N) :
    ancBelow parent N hpar k x = ancBelow parent N hpar k (parent x) := by
  rw [ancBelow]
  simp [h1, h2, h3]

private theorem ancBelow_step {parent : ℕ → ℕ} {N : ℕ}
    (hpar : ∀ s, 0 < s → s < N → parent s < s) {k x : ℕ}
    (hk : 0 < k) (hkn : k < N) (hxn : x < N) :
    ancBelow parent N hpar k x =
      if ancBelow parent N hpar (k + 1) x = k then parent k
      else ancBelow parent N hpar (k + 1) x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hxk : x < k
    · rw [ancBelow_of_lt hpar hxk, ancBelow_of_lt hpar (by omega)]
      simp [show x ≠ k by omega]
    · by_cases hxeq : x = k
      · subst hxeq
        rw [ancBelow_of_lt hpar (Nat.lt_succ_self x)]
        simp only [↓reduceIte]
        rw [ancBelow_of_ge hpar le_rfl hk hkn, ancBelow_of_lt hpar (hpar x hk hkn)]
      · have hgt : k + 1 ≤ x := by omega
        have hx0 : 0 < x := by omega
        rw [ancBelow_of_ge hpar (by omega) hx0 hxn, ancBelow_of_ge hpar hgt hx0 hxn]
        exact ih (parent x) (hpar x hx0 hxn) (lt_trans (hpar x hx0 hxn) hxn)

private theorem prefix_iff_ancBelow_eq {σ : ℕ} {P : List (List ℕ)} {H : HTrie}
    (hT : TreeInv σ H.base) (hE : HTrieExtraInv P H)
    {u x : ℕ} (hu : u < H.base.numStates) (hx : x < H.base.numStates) :
    H.base.strOf u <+: H.base.strOf x ↔
      ancBelow H.parent H.base.numStates (fun s hs0 hsl => (hE.parent_spec s hs0 hsl).1)
        (u + 1) x = u := by
  have hpar : ∀ s, 0 < s → s < H.base.numStates → H.parent s < s :=
    fun s hs0 hsl => (hE.parent_spec s hs0 hsl).1
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hux : x ≤ u
    · rw [ancBelow_of_lt hpar (by omega)]
      constructor
      · intro hpref
        by_contra hne
        have hanc_le : ∀ w < H.base.numStates, ∀ y < H.base.numStates,
            H.base.strOf w <+: H.base.strOf y → w ≤ y := by
          intro w hw y
          induction y using Nat.strongRecOn with
          | ind y ihy =>
            intro hy hwy
            by_cases heq : w = y
            · omega
            · have hne_str : H.base.strOf w ≠ H.base.strOf y := fun h =>
                heq (hT.str_inj w hw y hy h)
              have hy0 : 0 < y := Nat.pos_of_ne_zero fun hyz => by
                subst hyz; rw [hT.str_zero] at hwy hne_str
                exact hne_str (List.prefix_nil.mp hwy)
              have hlen_lt : (H.base.strOf w).length < (H.base.strOf y).length :=
                (isProperPrefix_iff_length_lt.mp ⟨hwy, hne_str⟩).2
              have hle_dl : (H.base.strOf w).length ≤ (H.base.strOf y).dropLast.length := by
                rw [List.length_dropLast]; omega
              have hpref_par : H.base.strOf w <+: H.base.strOf (H.parent y) := by
                rw [← (hE.parent_spec y hy0 hy).2]
                exact prefix_of_prefix_length_le hwy (List.dropLast_prefix _) hle_dl
              have hpy := hpar y hy0 hy
              exact le_trans (ihy (H.parent y) hpy (lt_trans hpy hy) hpref_par) hpy.le
        have := hanc_le u hu x hx hpref
        omega
      · rintro rfl; exact List.prefix_rfl
    · have hx0 : 0 < x := by omega
      rw [ancBelow_of_ge hpar (by omega) hx0 hx]
      have hpy := hpar x hx0 hx
      refine Iff.trans ?_ (ih (H.parent x) hpy (lt_trans hpy hx))
      have hne_str : H.base.strOf u ≠ H.base.strOf x := fun h =>
        (by omega : u ≠ x) (hT.str_inj u hu x hx h)
      rw [← (hE.parent_spec x hx0 hx).2]
      constructor
      · intro hpref
        have hlen_lt : (H.base.strOf u).length < (H.base.strOf x).length :=
          (isProperPrefix_iff_length_lt.mp ⟨hpref, hne_str⟩).2
        have hle_dl : (H.base.strOf u).length ≤ (H.base.strOf x).dropLast.length := by
          rw [List.length_dropLast]; omega
        exact prefix_of_prefix_length_le hpref (List.dropLast_prefix _) hle_dl
      · intro hpref
        exact hpref.trans (List.dropLast_prefix _)

/-- Bottom-up sweep correctness: `subPass H.parent (numStates - 1) H.leafCnt u` counts patterns
having `strOf u` as a (not necessarily proper) prefix, and `rCardModel H u = |R(strOf u)|`. -/
theorem rCardModel_spec (P : List (List ℕ)) (σ : ℕ) (hvalid : ∀ p ∈ P, ∀ a ∈ p, a < σ) :
    let H := HTrie.build P
    (∀ u < H.base.numStates,
      subPass H.parent (H.base.numStates - 1) H.leafCnt u =
        (Finset.univ.filter fun i : Fin P.length => H.base.strOf u <+: P[i]).card) ∧
    (∀ u < H.base.numStates,
      H.leafCnt u ≤ subPass H.parent (H.base.numStates - 1) H.leafCnt u ∧
        subPass H.parent (H.base.numStates - 1) H.leafCnt u ≤ P.length ∧
        rCardModel H u = (properPrefixSet P (H.base.strOf u)).card) := by
  set H := HTrie.build P
  have hbase : H.base = PTrie.build P := HTrie.build_base_eq P
  obtain ⟨hT, _, _, hcomp, _⟩ := hbase ▸ build_trie_spec P σ hvalid
  have hE := HTrie.build_spec P σ hvalid
  have hpar : ∀ s, 0 < s → s < H.base.numStates → H.parent s < s :=
    fun s hs0 hsl => (hE.parent_spec s hs0 hsl).1
  have hend_ex : ∀ i : Fin P.length, ∃ s < H.base.numStates, H.base.strOf s = P[i] := fun i =>
    hcomp P[i] (isNode_of_mem (List.getElem_mem _))
  classical
  let endSt : Fin P.length → ℕ := fun i => (hend_ex i).choose
  have hend_lt : ∀ i : Fin P.length, endSt i < H.base.numStates :=
    fun i => (hend_ex i).choose_spec.1
  have hend_str : ∀ i : Fin P.length, H.base.strOf (endSt i) = P[i] :=
    fun i => (hend_ex i).choose_spec.2
  have hsweep : ∀ (k : ℕ) (sub : ℕ → ℕ), k < H.base.numStates →
      (∀ v ≤ k, sub v = (Finset.univ.filter fun i : Fin P.length =>
          ancBelow H.parent H.base.numStates hpar (k + 1) (endSt i) = v).card) →
      (∀ v, k < v → v < H.base.numStates → sub v = (Finset.univ.filter fun i : Fin P.length =>
          ancBelow H.parent H.base.numStates hpar (v + 1) (endSt i) = v).card) →
      ∀ u < H.base.numStates, subPass H.parent k sub u =
        (Finset.univ.filter fun i : Fin P.length =>
          ancBelow H.parent H.base.numStates hpar (u + 1) (endSt i) = u).card := by
    intro k
    induction k with
    | zero =>
      intro sub _ hle hgt u hu
      dsimp only [subPass]
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · exact hle 0 le_rfl
      · exact hgt u hu0 hu
    | succ k' ih =>
      intro sub hkn hle hgt
      dsimp only [subPass]
      set p := H.parent (k' + 1)
      have hp_lt : p < k' + 1 := hpar (k' + 1) (Nat.succ_pos k') hkn
      set sub' := Function.update sub p (sub p + sub (k' + 1))
      refine ih sub' (by omega) (fun v hv => ?_) (fun v hv1 hv2 => ?_)
      · by_cases hvp : v = p
        · subst hvp
          simp only [sub', Function.update_self]
          rw [hle p (by omega), hle (k' + 1) le_rfl]
          have hdisj : Disjoint
              (Finset.univ.filter fun i : Fin P.length =>
                ancBelow H.parent H.base.numStates hpar (k' + 2) (endSt i) = p)
              (Finset.univ.filter fun i : Fin P.length =>
                ancBelow H.parent H.base.numStates hpar (k' + 2) (endSt i) = k' + 1) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            omega
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ancBelow_step hpar (Nat.succ_pos k') hkn (hend_lt i)]
          split_ifs with heq
          · exact ⟨fun _ => rfl, fun _ => Or.inr heq⟩
          · exact ⟨fun h => h.resolve_right heq, fun h => Or.inl h⟩
        · simp only [sub', Function.update_of_ne hvp]
          rw [hle v (by omega)]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ancBelow_step hpar (Nat.succ_pos k') hkn (hend_lt i)]
          split_ifs with heq
          · exact ⟨fun h => absurd (h.symm.trans heq) (by omega), fun h => absurd h.symm hvp⟩
          · rfl
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hv1) with rfl | hvgt
        · simp only [sub', Function.update_of_ne (Ne.symm hp_lt.ne)]
          exact hle (k' + 1) le_rfl
        · simp only [sub', Function.update_of_ne (by omega : v ≠ p)]
          exact hgt v hvgt hv2
  have hsub_eq : ∀ u < H.base.numStates,
      subPass H.parent (H.base.numStates - 1) H.leafCnt u =
        (Finset.univ.filter fun i : Fin P.length => H.base.strOf u <+: P[i]).card := by
    intro u hu
    have h1le := hT.one_le
    have h1 := hsweep (H.base.numStates - 1) H.leafCnt (by omega)
      (fun v hv => by
        have hv_lt : v < H.base.numStates := by omega
        rw [hE.leafCnt_spec v hv_lt]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ancBelow_of_lt hpar (by have := hend_lt i; omega)]
        exact ⟨fun h => hT.str_inj _ (hend_lt i) v hv_lt
          ((hend_str i).trans h), fun h => by rw [← hend_str i, h]⟩)
      (fun v hv1 hv2 => by omega) u hu
    rw [h1]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hend_str i, prefix_iff_ancBelow_eq hT hE hu (hend_lt i)]
  refine ⟨hsub_eq, fun u hu => ?_⟩
  have hsub_u := hsub_eq u hu
  have hlc_u := hE.leafCnt_spec u hu
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin P.length => IsProperPrefix (H.base.strOf u) P[i])
      (Finset.univ.filter fun i : Fin P.length => P[i] = H.base.strOf u) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact hi1.2 hi2.symm
  have hunion :
      (Finset.univ.filter fun i : Fin P.length => H.base.strOf u <+: P[i]) =
      (Finset.univ.filter fun i : Fin P.length => IsProperPrefix (H.base.strOf u) P[i]) ∪
      (Finset.univ.filter fun i : Fin P.length => P[i] = H.base.strOf u) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      by_cases heq : H.base.strOf u = P[i]
      · exact Or.inr heq.symm
      · exact Or.inl ⟨hp, heq⟩
    · rintro (⟨hp, _⟩ | heq)
      · exact hp
      · rw [heq]
  have hpp : properPrefixSet P (H.base.strOf u) =
      Finset.univ.filter (fun i : Fin P.length => IsProperPrefix (H.base.strOf u) P[i]) := by
    ext i
    simp only [mem_properPrefixSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hadd : (properPrefixSet P (H.base.strOf u)).card + H.leafCnt u =
      subPass H.parent (H.base.numStates - 1) H.leafCnt u := by
    rw [hsub_u, hlc_u, hunion, Finset.card_union_of_disjoint hdisj, hpp]
  have hle_P : subPass H.parent (H.base.numStates - 1) H.leafCnt u ≤ P.length := by
    rw [hsub_u]
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact ⟨by omega, hle_P, by dsimp only [rCardModel]; omega⟩

/-! ## Integer-state `up` function (`stateUp`) -/

/-- Integer trie-state counterpart of `up P`: for `0 < u < T.numStates`, `stateUp P T u` is the
unique state `w < T.numStates` with `up P (T.strOf u) = some (T.strOf w)` (`0` at `u = 0`). -/
def stateUp (P : List (List ℕ)) (T : PTrie) (u : ℕ) : ℕ :=
  ((List.range T.numStates).find? fun w => decide (up P (T.strOf u) = some (T.strOf w))).getD 0

/-- Specification of `stateUp`: agrees with `up P`, strictly decreases depth, and is uniquely
characterized among states `< T.numStates`. -/
theorem stateUp_spec (P : List (List ℕ)) (σ : ℕ) (hvalid : ∀ p ∈ P, ∀ a ∈ p, a < σ) :
    let T := PTrie.build P
    ∀ u < T.numStates, 0 < u →
      stateUp P T u < T.numStates ∧
      up P (T.strOf u) = some (T.strOf (stateUp P T u)) ∧
      T.depth (stateUp P T u) < T.depth u ∧
      ∀ w < T.numStates, up P (T.strOf u) = some (T.strOf w) → w = stateUp P T u := by
  dsimp only
  obtain ⟨hT, _, hnode, hcomp, _⟩ := build_trie_spec P σ hvalid
  set T := PTrie.build P
  intro u hu hu0
  have hne : T.strOf u ≠ [] := hT.str_ne_nil u hu0 hu
  have hup_eq := up_eq_take_maxBorderLen (hnode u hu) hne
  set b := (T.strOf u).take (maxBorderLen (T.strOf u))
  have hb_node : IsNode P b := (hnode u hu).of_prefix (List.take_prefix _ _)
  obtain ⟨w₀, hw₀_lt, hw₀_str⟩ := hcomp b hb_node
  have hsome : ((List.range T.numStates).find?
      fun w => decide (up P (T.strOf u) = some (T.strOf w))).isSome := by
    rw [List.find?_isSome]
    exact ⟨w₀, List.mem_range.mpr hw₀_lt,
      decide_eq_true (hup_eq.trans (congrArg some hw₀_str.symm))⟩
  obtain ⟨w₁, hw₁⟩ := Option.isSome_iff_exists.mp hsome
  have hget : stateUp P T u = w₁ := by rw [stateUp, hw₁]; rfl
  have hmem₁ := List.mem_of_find?_eq_some hw₁
  have hpred₁ : up P (T.strOf u) = some (T.strOf w₁) := by
    have hdec := List.find?_some hw₁
    exact of_decide_eq_true hdec
  have hw₁_lt : w₁ < T.numStates := List.mem_range.mp hmem₁
  have hdep_lt : T.depth w₁ < T.depth u := by
    rw [hT.depth_eq w₁ hw₁_lt, hT.depth_eq u hu]
    have hlen_pos : 0 < (T.strOf u).length := List.length_pos_iff.mpr hne
    have hblt := maxBorderLen_lt_length hlen_pos
    have hstreq : T.strOf w₁ = b := Option.some.inj (hpred₁.symm.trans hup_eq)
    rw [hstreq, List.length_take_of_le hblt.le]
    exact hblt
  rw [hget]
  refine ⟨hw₁_lt, hpred₁, hdep_lt, fun w hw hupw => ?_⟩
  exact hT.str_inj w hw w₁ hw₁_lt (Option.some.inj (hupw.symm.trans hpred₁))

/-- Bridge from Equation (3) (`up_take_eq_borderLen`): for `p ∈ P` and `1 ≤ ℓ ≤ p.length`, if
`strOf u = p.take ℓ` and `strOf w = p.take (borderLen p ℓ)`, then
`w = stateUp P (PTrie.build P) u`. -/
theorem stateUp_eq_of_borderLen {P : List (List ℕ)} {σ : ℕ}
    (hvalid : ∀ p ∈ P, ∀ a ∈ p, a < σ) {p : List ℕ} (hp : p ∈ P)
    {ℓ u w : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓp : ℓ ≤ p.length)
    (hu : u < (PTrie.build P).numStates) (hw : w < (PTrie.build P).numStates)
    (hsu : (PTrie.build P).strOf u = p.take ℓ)
    (hsw : (PTrie.build P).strOf w = p.take (borderLen p ℓ)) :
    w = stateUp P (PTrie.build P) u := by
  obtain ⟨hT, _, _, _, _⟩ := build_trie_spec P σ hvalid
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun hu_z => by
    subst hu_z
    have h0 := hT.str_zero
    rw [hsu] at h0
    have := congrArg List.length h0
    rw [List.length_take_of_le hℓp, List.length_nil] at this
    omega
  have hup := (up_take_eq_borderLen hp hℓ1 hℓp).trans (congrArg some hsw.symm)
  rw [← hsu] at hup
  exact (stateUp_spec P σ hvalid u hu hu0).2.2.2 w hw hup

end Papers.arxiv_2102_12824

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

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.PreservesMask
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2102_12824.WordRAM.Model

import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Structured Word-RAM Implementation of Algorithm 1 (`Build-HOG`)

Defines the `Fin 36` register layout (`HOGReg`), the persistent layout invariant (`HOGLayoutInv`),
and all six structured `Code .standard 36` phases implementing **Algorithm 1** (`alg:computehog`,
`main.tex:251-280`) on the standard Word RAM:

1. `setupAndClearCode`: decode header `(σ, |P|, ‖P‖)`, compute all scratch-array base addresses,
   and zero-fill `[trieBase, outBase)`.
2. `buildTrieCode`: build the Aho–Corasick trie `trie`, `parent`, `depth`, `patIdx`, `leafCnt`,
   initial `rCard`, and initial `marked`.
3. `bfsBuildCode`: build breadth-first `delta`, `fail`, and FIFO `queue`.
4. `computeRCardCode` & `computeUpCode`: compute `|R(u)|` bottom-up and `up(u)` via KMP border
   arrays (`main.tex:245, 256-258`).
5. `markHOGCode`: run Algorithm 1's `for i / while u ≠ root` marking pass using the `childSum`
   accumulator (`main.tex:261-276`).
6. `contractAndEmitCode`: single BFS-order contraction of unmarked trie nodes emitting the flat
   length-prefixed `HOG(P)` representation at `HOGReg.out` (`main.tex:277, 282`).

## Main definitions

* `Papers.«arxiv-2102.12824».HOGReg`
* `Papers.«arxiv-2102.12824».HOGLayoutInv`
* `Papers.«arxiv-2102.12824».buildHOGCode`, `buildHOGProgram`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM

/-! ## Register layout (`Fin 36`, `Basis.standard`) -/

/- Named register aliases (`Fin 36`) for the Word-RAM `Build-HOG` program. -/
namespace HOGReg

/-- Alphabet size register `σ`. -/
abbrev sigma : Fin 36 := 0
/-- Pattern count register `|P|`. -/
abbrev numPat : Fin 36 := 1
/-- Total pattern length register `‖P‖`. -/
abbrev totPat : Fin 36 := 2
/-- Maximum trie state count register `maxS = ‖P‖ + 1`. -/
abbrev maxS : Fin 36 := 3
/-- Base address register for `encodePatterns P` (`4`). -/
abbrev patBase : Fin 36 := 4
/-- Base address register for `trie[maxS × σ]`. -/
abbrev trieBase : Fin 36 := 5
/-- Base address register for `delta[maxS × σ]`. -/
abbrev deltaBase : Fin 36 := 6
/-- Base address register for `parent[maxS]`. -/
abbrev parentBase : Fin 36 := 7
/-- Base address register for `depth[maxS]`. -/
abbrev depthBase : Fin 36 := 8
/-- Base address register for `patIdx[maxS]`. -/
abbrev patIdxBase : Fin 36 := 9
/-- Base address register for `fail[maxS]`. -/
abbrev failBase : Fin 36 := 10
/-- Base address register for `queue[maxS]`. -/
abbrev queueBase : Fin 36 := 11
/-- Base address register for `leafCnt[maxS]`. -/
abbrev leafCntBase : Fin 36 := 12
/-- Base address register for `rCard[maxS]`. -/
abbrev rCardBase : Fin 36 := 13
/-- Base address register for `up[maxS]`. -/
abbrev upBase : Fin 36 := 14
/-- Base address register for `pnode[maxS]`. -/
abbrev pnodeBase : Fin 36 := 15
/-- Base address register for `border[maxS]`. -/
abbrev borderBase : Fin 36 := 16
/-- Base address register for `marked[maxS]`. -/
abbrev markedBase : Fin 36 := 17
/-- Base address register for `childSum[maxS]`. -/
abbrev childSumBase : Fin 36 := 18
/-- Base address register for `nearAnc[maxS]`. -/
abbrev nearAncBase : Fin 36 := 19
/-- Base address register for `nearFail[maxS]`. -/
abbrev nearFailBase : Fin 36 := 20
/-- Base address register for `hogId[maxS]`. -/
abbrev hogIdBase : Fin 36 := 21
/-- Output length-prefixed array base address register (`inp.outBase`). -/
abbrev out : Fin 36 := 22
/-- Constant-zero register (`0`). -/
abbrev zero : Fin 36 := 23
/-- Constant-one register (`1`). -/
abbrev one : Fin 36 := 24
/-- Persistent trie state count register (`T.numStates`, written in Phase 2). -/
abbrev numStates : Fin 36 := 25
/-- Scratch register `r0`. -/
abbrev r0 : Fin 36 := 26
/-- Scratch register `r1`. -/
abbrev r1 : Fin 36 := 27
/-- Scratch register `r2`. -/
abbrev r2 : Fin 36 := 28
/-- Scratch register `r3`. -/
abbrev r3 : Fin 36 := 29
/-- Scratch register `r4`. -/
abbrev r4 : Fin 36 := 30
/-- Scratch register `r5`. -/
abbrev r5 : Fin 36 := 31
/-- Scratch register `r6`. -/
abbrev r6 : Fin 36 := 32
/-- Scratch register `r7`. -/
abbrev r7 : Fin 36 := 33
/-- Scratch register `r8`. -/
abbrev r8 : Fin 36 := 34
/-- Scratch register `r9`. -/
abbrev r9 : Fin 36 := 35

end HOGReg

open HOGReg

/-- Persistent register invariant asserting that read-only layout registers `0..24` hold `inp`'s
constants and workspace base addresses. -/
structure HOGLayoutInv (inp : HOGInput) (x : Data 36) : Prop where
  h_sigma : x.regs sigma = inp.alphabetSize
  h_numPat : x.regs numPat = inp.patterns.length
  h_totPat : x.regs totPat = totalLen inp.patterns
  h_maxS : x.regs maxS = inp.maxS
  h_patBase : x.regs patBase = inp.patBase
  h_trieBase : x.regs trieBase = inp.trieBase
  h_deltaBase : x.regs deltaBase = inp.deltaBase
  h_parentBase : x.regs parentBase = inp.parentBase
  h_depthBase : x.regs depthBase = inp.depthBase
  h_patIdxBase : x.regs patIdxBase = inp.patIdxBase
  h_failBase : x.regs failBase = inp.failBase
  h_queueBase : x.regs queueBase = inp.queueBase
  h_leafCntBase : x.regs leafCntBase = inp.leafCntBase
  h_rCardBase : x.regs rCardBase = inp.rCardBase
  h_upBase : x.regs upBase = inp.upBase
  h_pnodeBase : x.regs pnodeBase = inp.pnodeBase
  h_borderBase : x.regs borderBase = inp.borderBase
  h_markedBase : x.regs markedBase = inp.markedBase
  h_childSumBase : x.regs childSumBase = inp.childSumBase
  h_nearAncBase : x.regs nearAncBase = inp.nearAncBase
  h_nearFailBase : x.regs nearFailBase = inp.nearFailBase
  h_hogIdBase : x.regs hogIdBase = inp.hogIdBase
  h_out : x.regs out = inp.outBase
  h_zero : x.regs zero = 0
  h_one : x.regs one = 1

/-- Preserve `HOGLayoutInv` across any structured block writing only to registers `≥ 25`. -/
theorem HOGLayoutInv.of_preserves {inp : HOGInput} {x y : Data 36} {w t : ℕ}
    {c : Code .standard 36} (hL : HOGLayoutInv inp x) (he : ExecWithin w c x y t)
    (hk : 25 ≤ c.writeStart := by decide) : HOGLayoutInv inp y where
  h_sigma := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_sigma
  h_numPat := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_numPat
  h_totPat := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_totPat
  h_maxS := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_maxS
  h_patBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_patBase
  h_trieBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_trieBase
  h_deltaBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_deltaBase
  h_parentBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_parentBase
  h_depthBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_depthBase
  h_patIdxBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_patIdxBase
  h_failBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_failBase
  h_queueBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_queueBase
  h_leafCntBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_leafCntBase
  h_rCardBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_rCardBase
  h_upBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_upBase
  h_pnodeBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_pnodeBase
  h_borderBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_borderBase
  h_markedBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_markedBase
  h_childSumBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_childSumBase
  h_nearAncBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_nearAncBase
  h_nearFailBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_nearFailBase
  h_hogIdBase := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_hogIdBase
  h_out := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_out
  h_zero := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_zero
  h_one := (he.regs_eq (c.preserves_of_writeStart hk (by decide))).trans hL.h_one

/-! ## Phase 1: Header decode and scratch-table zero-fill -/

/-- Decode `(σ, |P|, ‖P‖)` from header addresses `1..3`. -/
@[expose] def hogSetupHeaderCode : Code .standard 36 := ram[
  zero ← #0;
  one ← #1;
  r0 ← #1; sigma ← *r0;
  r0 ← #2; numPat ← *r0;
  r0 ← #3; totPat ← *r0;
  maxS ← totPat + one;
  patBase ← #4 ]

/-- Compute all scratch-array base addresses in registers `5..22` and set `r1 := trieBase`. -/
@[expose] def hogSetupBaseCode : Code .standard 36 := ram[
  trieBase ← patBase + numPat;
  trieBase ← trieBase + totPat;
  r0 ← maxS * sigma;
  deltaBase ← trieBase + r0;
  parentBase ← deltaBase + r0;
  depthBase ← parentBase + maxS;
  patIdxBase ← depthBase + maxS;
  failBase ← patIdxBase + maxS;
  queueBase ← failBase + maxS;
  leafCntBase ← queueBase + maxS;
  rCardBase ← leafCntBase + maxS;
  upBase ← rCardBase + maxS;
  pnodeBase ← upBase + maxS;
  borderBase ← pnodeBase + maxS;
  markedBase ← borderBase + maxS;
  childSumBase ← markedBase + maxS;
  nearAncBase ← childSumBase + maxS;
  nearFailBase ← nearAncBase + maxS;
  hogIdBase ← nearFailBase + maxS;
  out ← hogIdBase + maxS;
  r1 ← trieBase ]

/-- Phase 1: initialize layout registers and zero-fill `[trieBase, outBase)`. -/
@[expose] def hogSetupAndClearCode : Code .standard 36 :=
  .seq (.seq hogSetupHeaderCode hogSetupBaseCode) (zeroFill r1 out zero one)

/-! ## Phase 2: Extended Aho–Corasick trie construction -/

/-- Branch allocating a fresh trie state if `trie[u, c] = 0`, or moving to existing child `r6`. -/
@[expose] def hogTrieCharBranchCode : Code .standard 36 :=
  .branch (.lt zero r6)
    (ram[ r3 ← r6 ])
    (ram[
      *r5 ← numStates;
      r7 ← parentBase + numStates;
      *r7 ← r3;
      r7 ← depthBase + r3;
      r7 ← *r7;
      r7 ← r7 + one;
      r8 ← depthBase + numStates;
      *r8 ← r7;
      r7 ← patIdxBase + numStates;
      *r7 ← r0;
      r3 ← numStates;
      numStates ← numStates + one ])

/-- Inner trie insertion step processing one character `c = *r1`. -/
@[expose] def hogTrieCharStepCode : Code .standard 36 :=
  .seq
    (ram[
      r4 ← *r1;
      r1 ← r1 + one;
      r2 ← r2 - one;
      r5 ← r3 * sigma;
      r5 ← r5 + r4;
      r5 ← trieBase + r5;
      r6 ← *r5 ])
    hogTrieCharBranchCode

/-- Outer trie insertion step parsing one length-prefixed pattern `s_i` (`r0 = i`). -/
@[expose] def hogTriePatStepCode : Code .standard 36 :=
  .seq
    (ram[
      r2 ← *r1;
      r1 ← r1 + one;
      r3 ← #0 ])
    (.seq
      (.loop (.lt zero r2) hogTrieCharStepCode)
      (ram[
        r5 ← leafCntBase + r3;
        r6 ← *r5;
        r6 ← r6 + one;
        *r5 ← r6;
        r5 ← rCardBase + r3;
        r6 ← *r5;
        r6 ← r6 + one;
        *r5 ← r6;
        r5 ← markedBase + r3;
        *r5 ← one;
        r0 ← r0 + one ]))

/-- Phase 2: build the extended Aho–Corasick trie and mark root `0` plus all patterns `s_i`. -/
@[expose] def hogBuildTrieCode : Code .standard 36 :=
  .seq
    (ram[
      numStates ← #1;
      *markedBase ← one;
      r0 ← #0;
      r1 ← patBase ])
    (.loop (.lt r0 numPat) hogTriePatStepCode)

/-! ## Phase 3: Breadth-first failure-link and queue construction -/

/-- Depth-1 BFS step initializing `delta[0, r4]` and enqueueing children of root `0`. -/
@[expose] def hogBfsRootStepCode : Code .standard 36 :=
  .seq (ram[ r5 ← trieBase + r4; r5 ← *r5 ])
    (.branch (.lt zero r5)
      (ram[
        r6 ← deltaBase + r4; *r6 ← r5;
        r6 ← failBase + r5; *r6 ← zero;
        r6 ← queueBase + r1; *r6 ← r5;
        r1 ← r1 + one;
        r4 ← r4 + one ])
      (ram[
        r6 ← deltaBase + r4; *r6 ← zero;
        r4 ← r4 + one ]))

/-- Inner BFS step over symbol `r4` of dequeued state `r2` (failure link in `r3`). -/
@[expose] def hogBfsInnerStepCode : Code .standard 36 :=
  .seq
    (ram[
      r5 ← r2 * sigma; r5 ← r5 + r4;
      r6 ← trieBase + r5; r6 ← *r6;
      r7 ← r3 * sigma; r7 ← r7 + r4; r7 ← deltaBase + r7; r7 ← *r7;
      r8 ← deltaBase + r5 ])
    (.branch (.lt zero r6)
      (ram[
        *r8 ← r6;
        r9 ← failBase + r6; *r9 ← r7;
        r9 ← queueBase + r1; *r9 ← r6;
        r1 ← r1 + one;
        r4 ← r4 + one ])
      (ram[
        *r8 ← r7;
        r4 ← r4 + one ]))

/-- Outer BFS step dequeuing state `r2 = queue[r0]` and sweeping `a ∈ [0, σ)`. -/
@[expose] def hogBfsOuterStepCode : Code .standard 36 :=
  .seq
    (ram[
      r2 ← queueBase + r0; r2 ← *r2;
      r0 ← r0 + one;
      r3 ← failBase + r2; r3 ← *r3;
      r4 ← #0 ])
    (.loop (.lt r4 sigma) hogBfsInnerStepCode)

/-- Phase 3: breadth-first construction of `delta`, `fail`, and FIFO `queue`. -/
@[expose] def hogBfsBuildCode : Code .standard 36 :=
  .seq
    (.seq (ram[ r0 ← #0; r1 ← #0; r4 ← #0 ]) (.loop (.lt r4 sigma) hogBfsRootStepCode))
    (.loop (.lt r0 r1) hogBfsOuterStepCode)

/-! ## Phase 4: Bottom-up `|R(u)|` and KMP-based `up(u)` -/

/-- Bottom-up sweep step adding `rCard[r0]` into `rCard[parent[r0]]`. -/
@[expose] def hogSubPassStepCode : Code .standard 36 := ram[
  r1 ← parentBase + r0; r1 ← *r1;
  r2 ← rCardBase + r0; r2 ← *r2;
  r3 ← rCardBase + r1; r4 ← *r3; r4 ← r4 + r2; *r3 ← r4;
  r0 ← r0 - one ]

/-- Subtract `leafCnt[r0]` from accumulated subtree count `rCard[r0]`. -/
@[expose] def hogSubLeafStepCode : Code .standard 36 := ram[
  r1 ← rCardBase + r0; r2 ← *r1;
  r3 ← leafCntBase + r0; r3 ← *r3;
  r2 ← r2 - r3; *r1 ← r2;
  r0 ← r0 + one ]

/-- Phase 4a: compute `|R(u)|` for every trie state `u < numStates`. -/
@[expose] def hogComputeRCardCode : Code .standard 36 :=
  .seq
    (.seq (ram[ r0 ← numStates - one ]) (.loop (.lt zero r0) hogSubPassStepCode))
    (.seq (ram[ r0 ← #0 ]) (.loop (.lt r0 numStates) hogSubLeafStepCode))

/-- Walk trie along `s_i[0..r2)` filling `pnode[0..r2]`. -/
@[expose] def hogFillPnodeStepCode : Code .standard 36 := ram[
  r5 ← r1 + r3; r5 ← *r5;
  r6 ← r4 * sigma; r6 ← r6 + r5; r6 ← trieBase + r6; r4 ← *r6;
  r3 ← r3 + one;
  r6 ← pnodeBase + r3; *r6 ← r4 ]

/-- Single KMP fallback step updating `r4` (`k`) for character `r5` (`s_i[q]`). -/
@[expose] def hogKmpFallbackBody : Code .standard 36 :=
  .branch (.lt zero r4)
    (.seq (ram[ r7 ← r1 + r4; r7 ← *r7 ])
      (.branch (.eq r7 r5)
        (ram[ r6 ← #0 ])
        (ram[ r7 ← r4 - one; r7 ← borderBase + r7; r4 ← *r7 ])))
    (ram[ r6 ← #0 ])

/-- Single KMP prefix-table step computing `border[r3]` (`q ∈ [1, len)`). -/
@[expose] def hogKmpStepCode : Code .standard 36 :=
  .seq
    (ram[ r5 ← r1 + r3; r5 ← *r5; r6 ← #1 ])
    (.seq
      (.loop (.lt zero r6) hogKmpFallbackBody)
      (.seq
        (ram[ r7 ← r1 + r4; r7 ← *r7 ])
        (.seq
          (.branch (.eq r7 r5) (ram[ r4 ← r4 + one ]) (ram[ r4 ← #0 ]))
          (ram[ r7 ← borderBase + r3; *r7 ← r4; r3 ← r3 + one ]))))

/-- Assign `up[pnode[r3 + 1]] := pnode[border[r3]]` using Equation (3) (`main.tex:245`). -/
@[expose] def hogAssignUpStepCode : Code .standard 36 := ram[
  r4 ← borderBase + r3; r4 ← *r4;
  r5 ← pnodeBase + r4; r5 ← *r5;
  r3 ← r3 + one;
  r6 ← pnodeBase + r3; r6 ← *r6;
  r7 ← upBase + r6; *r7 ← r5 ]

/-- Nonempty-pattern body for Phase 4b: fill `pnode`, compute KMP `border`, and set `up`. -/
@[expose] def hogUpNonemptyCode : Code .standard 36 :=
  .seq
    (.seq (ram[ *pnodeBase ← zero; r3 ← #0; r4 ← #0 ])
      (.loop (.lt r3 r2) hogFillPnodeStepCode))
    (.seq
      (.seq (ram[ *borderBase ← zero; r3 ← #1; r4 ← #0 ])
        (.loop (.lt r3 r2) hogKmpStepCode))
      (.seq (ram[ r3 ← #0 ])
        (.loop (.lt r3 r2) hogAssignUpStepCode)))

/-- Outer loop step of Phase 4b processing pattern `s_i` (`r0 = i`, `r1 = patPtr`). -/
@[expose] def hogUpPatStepCode : Code .standard 36 :=
  .seq
    (ram[ r2 ← *r1; r1 ← r1 + one ])
    (.seq
      (.branch (.lt zero r2) hogUpNonemptyCode (ram[ r3 ← #0 ]))
      (ram[ r1 ← r1 + r2; r0 ← r0 + one ]))

/-- Phase 4b: compute `up(u)` for every non-root trie state `u` using KMP border arrays. -/
@[expose] def hogComputeUpCode : Code .standard 36 :=
  .seq (ram[ r0 ← #0; r1 ← patBase ]) (.loop (.lt r0 numPat) hogUpPatStepCode)

/-! ## Phase 5: Algorithm 1 marking loop (`main.tex:261-276`) -/

/-- Walk one character of `s_i` along `trie` to locate the trie state of `s_i`. -/
@[expose] def hogWalkPatStepCode : Code .standard 36 := ram[
  r4 ← *r1; r1 ← r1 + one; r2 ← r2 - one;
  r5 ← r3 * sigma; r5 ← r5 + r4; r5 ← trieBase + r5; r3 ← *r5 ]

/-- One iteration of Algorithm 1's `while u ≠ root` loop (`r3 = u`) using `childSum`. -/
@[expose] def hogMarkWhileStepCode : Code .standard 36 :=
  .seq
    (ram[
      r4 ← rCardBase + r3; r4 ← *r4;
      r5 ← childSumBase + r3; r6 ← *r5;
      r7 ← r4 - r6 ])
    (.seq
      (.branch (.lt zero r7)
        (ram[ r8 ← markedBase + r3; *r8 ← one ])
        (ram[ r8 ← #0 ]))
      (.seq
        (ram[
          *r5 ← zero;
          r8 ← upBase + r3; r8 ← *r8 ])
        (.seq
          (.branch (.lt zero r8)
            (ram[ r9 ← childSumBase + r8; r6 ← *r9; r6 ← r6 + r4; *r9 ← r6 ])
            (ram[ r6 ← #0 ]))
          (ram[ r8 ← failBase + r3; r3 ← *r8 ]))))

/-- Outer loop step of Phase 5: locate `s_i` in the trie and run the failure-path marking loop. -/
@[expose] def hogMarkPatStepCode : Code .standard 36 :=
  .seq
    (ram[ r2 ← *r1; r1 ← r1 + one; r3 ← #0 ])
    (.seq
      (.loop (.lt zero r2) hogWalkPatStepCode)
      (.seq
        (.loop (.lt zero r3) hogMarkWhileStepCode)
        (ram[ r0 ← r0 + one ])))

/-- Phase 5: mark all `Ov(P)` nodes via Algorithm 1 (`main.tex:261-276`). -/
@[expose] def hogMarkCode : Code .standard 36 :=
  .seq (ram[ r0 ← #0; r1 ← patBase ]) (.loop (.lt r0 numPat) hogMarkPatStepCode)

/-! ## Phase 6: BFS contraction and output emission (`main.tex:277, 282`) -/

/-- Branch for a marked state `r4` in Phase 6: assign dense ID and emit 4 output words. -/
@[expose] def hogContractMarkedCode : Code .standard 36 :=
  .seq
    (ram[
      r8 ← nearAncBase + r4; *r8 ← r4;
      r8 ← nearFailBase + r4; *r8 ← r4;
      r8 ← hogIdBase + r4; *r8 ← r2;
      r2 ← r2 + one ])
    (.seq (ram[ r8 ← hogIdBase + r5; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ])
      (.seq (ram[ r8 ← hogIdBase + r6; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ])
        (.seq (ram[ r8 ← patIdxBase + r4; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ])
          (ram[ r8 ← depthBase + r4; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ]))))

/-- Single BFS contraction step processing `r4 = queue[r0]`. -/
@[expose] def hogContractStepCode : Code .standard 36 :=
  .seq
    (ram[
      r4 ← queueBase + r0; r4 ← *r4;
      r5 ← parentBase + r4; r5 ← *r5; r5 ← nearAncBase + r5; r5 ← *r5;
      r6 ← failBase + r4; r6 ← *r6; r6 ← nearFailBase + r6; r6 ← *r6;
      r7 ← markedBase + r4; r7 ← *r7 ])
    (.seq
      (.branch (.lt zero r7)
        hogContractMarkedCode
        (ram[
          r8 ← nearAncBase + r4; *r8 ← r5;
          r8 ← nearFailBase + r4; *r8 ← r6 ]))
      (ram[ r0 ← r0 + one ]))

/-- Phase 6: single BFS pass contracting unmarked trie nodes and writing length-prefixed
`encodeHOG inp` at `HOGReg.out`. -/
@[expose] def hogContractAndEmitCode : Code .standard 36 :=
  .seq
    (ram[
      r0 ← #0;
      r1 ← numStates - one;
      r2 ← #1;
      r3 ← out + one; r3 ← r3 + one;
      *r3 ← zero; r3 ← r3 + one;
      *r3 ← zero; r3 ← r3 + one;
      *r3 ← zero; r3 ← r3 + one;
      *r3 ← zero; r3 ← r3 + one ])
    (.seq
      (.loop (.lt r0 r1) hogContractStepCode)
      (ram[
        r8 ← out + one;
        *r8 ← r2;
        r9 ← r3 - r8;
        *out ← r9 ]))

/-! ## Complete Word-RAM program (`buildHOGCode`, `buildHOGProgram`) -/

/-- Complete structured Word-RAM implementation of **Algorithm 1** (`Build-HOG`,
`main.tex:251-280`), composing Phases 1–6 sequentially. -/
@[expose] def buildHOGCode : Code .standard 36 :=
  .seq hogSetupAndClearCode <|
  .seq hogBuildTrieCode <|
  .seq hogBfsBuildCode <|
  .seq hogComputeRCardCode <|
  .seq hogComputeUpCode <|
  .seq hogMarkCode hogContractAndEmitCode

/-- Complete flat Word-RAM program computing `encodeHOG inp` from `inp.encode` at `HOGReg.out`. -/
@[expose] def buildHOGProgram : Program .standard 36 :=
  buildHOGCode.program out

/-- A structured execution of `buildHOGCode` embeds directly into flat runs of `buildHOGProgram`. -/
theorem buildHOGProgram_runs_of_exec {w m : ℕ} {d y : Data 36}
    (he : Exec w buildHOGCode d y m) :
    Runs w buildHOGProgram ⟨0, d⟩ ⟨buildHOGCode.size, y⟩ m := by
  simpa [buildHOGProgram] using
    he.runs (pc := 0) (p := buildHOGCode.program out) (Program.Contains.self _).append_left

/-- Reaching `pc = buildHOGCode.size` in `buildHOGProgram` halts with `y.regs HOGReg.out`. -/
theorem buildHOGProgram_step_halt {w : ℕ} {y : Data 36} :
    step w buildHOGProgram ⟨buildHOGCode.size, y⟩ = .halt (y.regs out) :=
  step_halt (by simp [buildHOGProgram, Code.program])

/-! ## Atomic straight-line step specifications -/

/-- Step specification for `hogSetupHeaderCode` (Phase 1 header decoding). -/
theorem exec_hogSetupHeaderCode {inp : HOGInput} {w : ℕ} {d₀ : Data 36}
    (hf1 : Fits w 1) (hf2 : Fits w 2) (hf3 : Fits w 3) (hf4 : Fits w 4)
    (hfms : Fits w inp.maxS)
    (hm1 : d₀.mem 1 = inp.alphabetSize) (hm2 : d₀.mem 2 = inp.patterns.length)
    (hm3 : d₀.mem 3 = totalLen inp.patterns) :
    ∃ x₁, ExecWithin w hogSetupHeaderCode d₀ x₁ 10 ∧
      x₁.regs zero = 0 ∧ x₁.regs one = 1 ∧
      x₁.regs sigma = inp.alphabetSize ∧ x₁.regs numPat = inp.patterns.length ∧
      x₁.regs totPat = totalLen inp.patterns ∧ x₁.regs maxS = inp.maxS ∧
      x₁.regs patBase = inp.patBase ∧ x₁.mem = d₀.mem := by
  obtain ⟨hms, hpb, _⟩ := inp.layout_step_eqs
  refine WP.exists_execWithin ?_
  unfold hogSetupHeaderCode
  wram_exec [hf1, hf2, hf3, hf4, hm1, hm2, hm3, hms ▸ hfms]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [hms], by wram_simp [hpb], by wram_simp⟩

/-- Step specification for `hogSetupBaseCode` (Phase 1 base-address register setup). -/
theorem exec_hogSetupBaseCode {inp : HOGInput} {w : ℕ} {x₁ : Data 36}
    (hz : x₁.regs zero = 0) (ho : x₁.regs one = 1)
    (hsig : x₁.regs sigma = inp.alphabetSize) (hnp : x₁.regs numPat = inp.patterns.length)
    (htp : x₁.regs totPat = totalLen inp.patterns) (hms : x₁.regs maxS = inp.maxS)
    (hpb : x₁.regs patBase = inp.patBase)
    (hfit_le : ∀ v ≤ inp.spaceBound, Fits w v)
    (hle : inp.outBase ≤ inp.spaceBound)
    (hmul_le : inp.maxS * inp.alphabetSize ≤ inp.spaceBound) :
    ∃ x₂, ExecWithin w hogSetupBaseCode x₁ x₂ 21 ∧
      HOGLayoutInv inp x₂ ∧ x₂.regs r1 = inp.trieBase ∧ x₂.mem = x₁.mem := by
  obtain ⟨_, _, htr, hde, hpa, hdp, hpi, hfa, hqu, hlc, hrc, hup, hpn, hbd, hmk, hcs, hna, hnf,
    hid, hob⟩ := inp.layout_step_eqs
  have h18 : inp.hogIdBase ≤ inp.spaceBound := le_trans (hob ▸ Nat.le_add_right _ _) hle
  have h17 : inp.nearFailBase ≤ inp.spaceBound := le_trans (hid ▸ Nat.le_add_right _ _) h18
  have h16 : inp.nearAncBase ≤ inp.spaceBound := le_trans (hnf ▸ Nat.le_add_right _ _) h17
  have h15 : inp.childSumBase ≤ inp.spaceBound := le_trans (hna ▸ Nat.le_add_right _ _) h16
  have h14 : inp.markedBase ≤ inp.spaceBound := le_trans (hcs ▸ Nat.le_add_right _ _) h15
  have h13 : inp.borderBase ≤ inp.spaceBound := le_trans (hmk ▸ Nat.le_add_right _ _) h14
  have h12 : inp.pnodeBase ≤ inp.spaceBound := le_trans (hbd ▸ Nat.le_add_right _ _) h13
  have h11 : inp.upBase ≤ inp.spaceBound := le_trans (hpn ▸ Nat.le_add_right _ _) h12
  have h10 : inp.rCardBase ≤ inp.spaceBound := le_trans (hup ▸ Nat.le_add_right _ _) h11
  have h9 : inp.leafCntBase ≤ inp.spaceBound := le_trans (hrc ▸ Nat.le_add_right _ _) h10
  have h8 : inp.queueBase ≤ inp.spaceBound := le_trans (hlc ▸ Nat.le_add_right _ _) h9
  have h7 : inp.failBase ≤ inp.spaceBound := le_trans (hqu ▸ Nat.le_add_right _ _) h8
  have h6 : inp.patIdxBase ≤ inp.spaceBound := le_trans (hfa ▸ Nat.le_add_right _ _) h7
  have h5 : inp.depthBase ≤ inp.spaceBound := le_trans (hpi ▸ Nat.le_add_right _ _) h6
  have h4 : inp.parentBase ≤ inp.spaceBound := le_trans (hdp ▸ Nat.le_add_right _ _) h5
  have h3 : inp.deltaBase ≤ inp.spaceBound := le_trans (hpa ▸ Nat.le_add_right _ _) h4
  have h2 : inp.trieBase ≤ inp.spaceBound := le_trans (hde ▸ Nat.le_add_right _ _) h3
  have h1 : inp.patBase + inp.patterns.length ≤ inp.spaceBound :=
    le_trans (htr ▸ Nat.le_add_right _ _) h2
  refine WP.exists_execWithin ?_
  unfold hogSetupBaseCode
  wram_exec [hpb, hnp, htp, hms, hsig, hfit_le _ hmul_le,
    ← htr, ← hde, ← hpa, ← hdp, ← hpi, ← hfa, ← hqu, ← hlc, ← hrc,
    ← hup, ← hpn, ← hbd, ← hmk, ← hcs, ← hna, ← hnf, ← hid, ← hob,
    hfit_le _ h1, hfit_le _ h2, hfit_le _ h3, hfit_le _ h4, hfit_le _ h5, hfit_le _ h6,
    hfit_le _ h7, hfit_le _ h8, hfit_le _ h9, hfit_le _ h10, hfit_le _ h11, hfit_le _ h12,
    hfit_le _ h13, hfit_le _ h14, hfit_le _ h15, hfit_le _ h16, hfit_le _ h17, hfit_le _ h18,
    hfit_le _ hle]
  refine ⟨?_, by wram_simp [← htr], by wram_simp⟩
  constructor <;> wram_simp [← htr, ← hde, ← hpa, ← hdp, ← hpi, ← hfa, ← hqu, ← hlc, ← hrc,
    ← hup, ← hpn, ← hbd, ← hmk, ← hcs, ← hna, ← hnf, ← hid, ← hob] <;> assumption

/-- Allocation-branch step specification for `hogTrieCharStepCode` (`trie[u, c] = 0`). -/
theorem exec_hogTrieCharStepCode_zero {inp : HOGInput} {w idx u c ns dep rem : ℕ}
    {x : Data 36} (hL : HOGLayoutInv inp x)
    (hns : x.regs numStates = ns) (hr0 : x.regs r0 = idx)
    (hr2 : x.regs r2 = rem + 1) (hr3 : x.regs r3 = u)
    (hread_c : x.mem (x.regs r1) = c)
    (htrie_read : x.mem (inp.trieBase + (u * inp.alphabetSize + c)) = 0)
    (hdep_cell : x.mem (inp.depthBase + u) = dep)
    (h43 : inp.depthBase + u ≠ inp.parentBase + ns)
    (h41 : inp.depthBase + u ≠ inp.trieBase + (u * inp.alphabetSize + c))
    (hf_r1 : Fits w (x.regs r1 + 1)) (hf_rem : Fits w rem)
    (hf_mul : Fits w (u * inp.alphabetSize)) (hf_uc : Fits w (u * inp.alphabetSize + c))
    (hf_tr : Fits w (inp.trieBase + (u * inp.alphabetSize + c)))
    (hf_par : Fits w (inp.parentBase + ns)) (hf_dep_u : Fits w (inp.depthBase + u))
    (hf_dep1 : Fits w (dep + 1)) (hf_dep_s : Fits w (inp.depthBase + ns))
    (hf_pi : Fits w (inp.patIdxBase + ns)) (hf_ns1 : Fits w (ns + 1)) :
    ∃ x₁, ExecWithin w hogTrieCharStepCode x x₁ 23 ∧
      x₁.regs numStates = ns + 1 ∧ x₁.regs r0 = idx ∧
      x₁.regs r1 = x.regs r1 + 1 ∧ x₁.regs r2 = rem ∧ x₁.regs r3 = ns ∧
      x₁.mem = Function.update
        (Function.update
          (Function.update
            (Function.update x.mem (inp.trieBase + (u * inp.alphabetSize + c)) ns)
            (inp.parentBase + ns) u)
          (inp.depthBase + ns) (dep + 1))
        (inp.patIdxBase + ns) idx := by
  refine WP.exists_execWithin ?_
  unfold hogTrieCharStepCode hogTrieCharBranchCode
  wram_exec [hL.h_zero, hL.h_one, hL.h_sigma, hL.h_trieBase, hL.h_parentBase,
    hL.h_depthBase, hL.h_patIdxBase, hns, hr0, hr2, hr3, hread_c, htrie_read,
    Data.set_mem_apply, Data.write_mem_of_ne h43, Data.write_mem_of_ne h41, hdep_cell,
    hf_r1, hf_rem, hf_mul, hf_uc, hf_tr, hf_par, hf_dep_u, hf_dep1, hf_dep_s, hf_pi, hf_ns1]
  exact ⟨by wram_simp, by wram_simp [hr0], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- Existing-edge step specification for `hogTrieCharStepCode` (`0 < trie[u, c]`). -/
theorem exec_hogTrieCharStepCode_pos {inp : HOGInput} {w idx u c ns rem nxt : ℕ}
    {x : Data 36} (hL : HOGLayoutInv inp x)
    (hns : x.regs numStates = ns) (hr0 : x.regs r0 = idx)
    (hr2 : x.regs r2 = rem + 1) (hr3 : x.regs r3 = u)
    (hread_c : x.mem (x.regs r1) = c)
    (htrie_read : x.mem (inp.trieBase + (u * inp.alphabetSize + c)) = nxt)
    (hpos : 0 < nxt)
    (hf_r1 : Fits w (x.regs r1 + 1)) (hf_rem : Fits w rem)
    (hf_mul : Fits w (u * inp.alphabetSize)) (hf_uc : Fits w (u * inp.alphabetSize + c))
    (hf_tr : Fits w (inp.trieBase + (u * inp.alphabetSize + c))) :
    ∃ x₁, ExecWithin w hogTrieCharStepCode x x₁ 23 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = idx ∧
      x₁.regs r1 = x.regs r1 + 1 ∧ x₁.regs r2 = rem ∧ x₁.regs r3 = nxt ∧ x₁.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold hogTrieCharStepCode hogTrieCharBranchCode
  wram_exec [hL.h_zero, hL.h_one, hL.h_sigma, hL.h_trieBase, hns, hr0, hr2, hr3,
    hread_c, htrie_read, hpos, hf_r1, hf_rem, hf_mul, hf_uc, hf_tr]
  exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp⟩

/-- Present-child step specification for `hogBfsRootStepCode` (`0 < trie[0, a]`). -/
theorem exec_hogBfsRootStepCode_pos {inp : HOGInput} {w ns qt a s : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns) (hr0 : x.regs r0 = 0)
    (hr1 : x.regs r1 = qt) (hr4 : x.regs r4 = a)
    (htrie : x.mem (inp.trieBase + a) = s) (hs : 0 < s)
    (hfta : Fits w (inp.trieBase + a)) (hfda : Fits w (inp.deltaBase + a))
    (hfa1 : Fits w (a + 1)) (hff : Fits w (inp.failBase + s))
    (hfq : Fits w (inp.queueBase + qt)) (hfqt1 : Fits w (qt + 1)) :
    ∃ x₁, ExecWithin w hogBfsRootStepCode x x₁ 12 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = 0 ∧ x₁.regs r1 = qt + 1 ∧ x₁.regs r4 = a + 1 ∧
      x₁.mem = Function.update
        (Function.update
          (Function.update x.mem (inp.deltaBase + (0 * inp.alphabetSize + a)) s)
          (inp.failBase + s) 0)
        (inp.queueBase + qt) s := by
  refine WP.exists_execWithin ?_
  unfold hogBfsRootStepCode
  wram_exec [hL.h_zero, hL.h_one, hL.h_trieBase, hL.h_deltaBase, hL.h_failBase, hL.h_queueBase,
    hns, hr0, hr1, hr4, htrie, hs, hfta, hfda, hfa1, hff, hfq, hfqt1]
  exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp, by wram_simp,
    by wram_simp [Nat.zero_mul, Nat.zero_add]⟩

/-- Absent-child step specification for `hogBfsRootStepCode` (`trie[0, a] = 0`). -/
theorem exec_hogBfsRootStepCode_zero {inp : HOGInput} {w ns qt a : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns) (hr0 : x.regs r0 = 0)
    (hr1 : x.regs r1 = qt) (hr4 : x.regs r4 = a)
    (htrie : x.mem (inp.trieBase + a) = 0)
    (hfta : Fits w (inp.trieBase + a)) (hfda : Fits w (inp.deltaBase + a))
    (hfa1 : Fits w (a + 1)) :
    ∃ x₁, ExecWithin w hogBfsRootStepCode x x₁ 12 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = 0 ∧ x₁.regs r1 = qt ∧ x₁.regs r4 = a + 1 ∧
      x₁.mem = Function.update x.mem (inp.deltaBase + (0 * inp.alphabetSize + a)) 0 := by
  refine WP.exists_execWithin ?_
  unfold hogBfsRootStepCode
  wram_exec [hL.h_zero, hL.h_one, hL.h_trieBase, hL.h_deltaBase,
    hns, hr0, hr1, hr4, htrie, hfta, hfda, hfa1]
  exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp [hr1], by wram_simp,
    by wram_simp [Nat.zero_mul, Nat.zero_add]⟩

/-- Present-child step specification for `hogBfsInnerStepCode` (`0 < trie[r, a]`). -/
theorem exec_hogBfsInnerStepCode_pos {inp : HOGInput} {w ns qh qt r fr a s dval : ℕ}
    {x : Data 36} (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns)
    (hr0 : x.regs r0 = qh) (hr1 : x.regs r1 = qt) (hr2 : x.regs r2 = r)
    (hr3 : x.regs r3 = fr) (hr4 : x.regs r4 = a)
    (htrie : x.mem (inp.trieBase + (r * inp.alphabetSize + a)) = s)
    (hdelta : x.mem (inp.deltaBase + (fr * inp.alphabetSize + a)) = dval) (hs : 0 < s)
    (hfa1 : Fits w (a + 1))
    (hf_rm : Fits w (r * inp.alphabetSize)) (hf_rma : Fits w (r * inp.alphabetSize + a))
    (hf_tr : Fits w (inp.trieBase + (r * inp.alphabetSize + a)))
    (hf_frm : Fits w (fr * inp.alphabetSize)) (hf_frma : Fits w (fr * inp.alphabetSize + a))
    (hf_dfr : Fits w (inp.deltaBase + (fr * inp.alphabetSize + a)))
    (hf_dr : Fits w (inp.deltaBase + (r * inp.alphabetSize + a)))
    (hf_fs : Fits w (inp.failBase + s)) (hf_qt : Fits w (inp.queueBase + qt))
    (hf_qt1 : Fits w (qt + 1)) :
    ∃ x₁, ExecWithin w hogBfsInnerStepCode x x₁ 21 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = qh ∧ x₁.regs r1 = qt + 1 ∧
      x₁.regs r2 = r ∧ x₁.regs r3 = fr ∧ x₁.regs r4 = a + 1 ∧
      x₁.mem = Function.update
        (Function.update
          (Function.update x.mem (inp.deltaBase + (r * inp.alphabetSize + a)) s)
          (inp.failBase + s) dval)
        (inp.queueBase + qt) s := by
  refine WP.exists_execWithin ?_
  unfold hogBfsInnerStepCode
  wram_exec [hL.h_zero, hL.h_one, hL.h_sigma, hL.h_trieBase, hL.h_deltaBase,
    hL.h_failBase, hL.h_queueBase, hns, hr0, hr1, hr2, hr3, hr4, htrie, hdelta, hs, hfa1,
    hf_rm, hf_rma, hf_tr, hf_frm, hf_frma, hf_dfr, hf_dr, hf_fs, hf_qt, hf_qt1]
  exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp, by wram_simp [hr2],
    by wram_simp [hr3], by wram_simp, by wram_simp⟩

/-- Absent-child step specification for `hogBfsInnerStepCode` (`trie[r, a] = 0`). -/
theorem exec_hogBfsInnerStepCode_zero {inp : HOGInput} {w ns qh qt r fr a dval : ℕ}
    {x : Data 36} (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns)
    (hr0 : x.regs r0 = qh) (hr1 : x.regs r1 = qt) (hr2 : x.regs r2 = r)
    (hr3 : x.regs r3 = fr) (hr4 : x.regs r4 = a)
    (htrie : x.mem (inp.trieBase + (r * inp.alphabetSize + a)) = 0)
    (hdelta : x.mem (inp.deltaBase + (fr * inp.alphabetSize + a)) = dval)
    (hfa1 : Fits w (a + 1))
    (hf_rm : Fits w (r * inp.alphabetSize)) (hf_rma : Fits w (r * inp.alphabetSize + a))
    (hf_tr : Fits w (inp.trieBase + (r * inp.alphabetSize + a)))
    (hf_frm : Fits w (fr * inp.alphabetSize)) (hf_frma : Fits w (fr * inp.alphabetSize + a))
    (hf_dfr : Fits w (inp.deltaBase + (fr * inp.alphabetSize + a)))
    (hf_dr : Fits w (inp.deltaBase + (r * inp.alphabetSize + a))) :
    ∃ x₁, ExecWithin w hogBfsInnerStepCode x x₁ 21 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = qh ∧ x₁.regs r1 = qt ∧
      x₁.regs r2 = r ∧ x₁.regs r3 = fr ∧ x₁.regs r4 = a + 1 ∧
      x₁.mem = Function.update x.mem (inp.deltaBase + (r * inp.alphabetSize + a)) dval := by
  refine WP.exists_execWithin ?_
  unfold hogBfsInnerStepCode
  wram_exec [hL.h_zero, hL.h_one, hL.h_sigma, hL.h_trieBase, hL.h_deltaBase,
    hns, hr0, hr1, hr2, hr3, hr4, htrie, hdelta, hfa1,
    hf_rm, hf_rma, hf_tr, hf_frm, hf_frma, hf_dfr, hf_dr]
  exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr2],
    by wram_simp [hr3], by wram_simp, by wram_simp⟩

/-- Step specification for `hogSubPassStepCode` (Phase 4a bottom-up subtree accumulation). -/
theorem exec_hogSubPassStepCode {inp : HOGInput} {w ns k' p rk rp : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns) (hr0 : x.regs r0 = k' + 1)
    (hpar : x.mem (inp.parentBase + (k' + 1)) = p)
    (hrk : x.mem (inp.rCardBase + (k' + 1)) = rk) (hrp : x.mem (inp.rCardBase + p) = rp)
    (hf_par : Fits w (inp.parentBase + (k' + 1))) (hf_rk : Fits w (inp.rCardBase + (k' + 1)))
    (hf_rp : Fits w (inp.rCardBase + p)) (hf_sum : Fits w (rp + rk)) (hf_k' : Fits w k') :
    ∃ x₁, ExecWithin w hogSubPassStepCode x x₁ 9 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = k' ∧
      x₁.mem = Function.update x.mem (inp.rCardBase + p) (rp + rk) := by
  refine WP.exists_execWithin ?_
  unfold hogSubPassStepCode
  wram_exec [hL.h_one, hL.h_parentBase, hL.h_rCardBase, hns, hr0, hpar, hrk, hrp,
    hf_par, hf_rk, hf_rp, hf_sum, hf_k']
  exact ⟨by wram_simp [hns], by wram_simp, by wram_simp⟩

/-- Step specification for `hogSubLeafStepCode` (Phase 4a subtracting `leafCnt`). -/
theorem exec_hogSubLeafStepCode {inp : HOGInput} {w ns u rv lv : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns) (hr0 : x.regs r0 = u)
    (hrc : x.mem (inp.rCardBase + u) = rv) (hlc : x.mem (inp.leafCntBase + u) = lv)
    (hf_rc : Fits w (inp.rCardBase + u)) (hf_lc : Fits w (inp.leafCntBase + u))
    (hf_sub : Fits w (rv - lv)) (hf_u1 : Fits w (u + 1)) :
    ∃ x₁, ExecWithin w hogSubLeafStepCode x x₁ 7 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = u + 1 ∧
      x₁.mem = Function.update x.mem (inp.rCardBase + u) (rv - lv) := by
  refine WP.exists_execWithin ?_
  unfold hogSubLeafStepCode
  wram_exec [hL.h_one, hL.h_rCardBase, hL.h_leafCntBase, hns, hr0, hrc, hlc,
    hf_rc, hf_lc, hf_sub, hf_u1]
  exact ⟨by wram_simp [hns], by wram_simp, by wram_simp⟩

/-- Step specification for `hogFillPnodeStepCode` (Phase 4b `pnode` table fill). -/
theorem exec_hogFillPnodeStepCode {inp : HOGInput} {w ns plen l u c u' : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns)
    (hr2 : x.regs r2 = plen) (hr3 : x.regs r3 = l) (hr4 : x.regs r4 = u)
    (hc : x.mem (x.regs r1 + l) = c)
    (htrie : x.mem (inp.trieBase + (u * inp.alphabetSize + c)) = u')
    (hf_r1l : Fits w (x.regs r1 + l))
    (hf_um : Fits w (u * inp.alphabetSize)) (hf_umc : Fits w (u * inp.alphabetSize + c))
    (hf_tr : Fits w (inp.trieBase + (u * inp.alphabetSize + c)))
    (hf_l1 : Fits w (l + 1)) (hf_pn : Fits w (inp.pnodeBase + (l + 1))) :
    ∃ x₁, ExecWithin w hogFillPnodeStepCode x x₁ 10 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = x.regs r0 ∧ x₁.regs r1 = x.regs r1 ∧
      x₁.regs r2 = plen ∧ x₁.regs r3 = l + 1 ∧ x₁.regs r4 = u' ∧
      x₁.mem = Function.update x.mem (inp.pnodeBase + (l + 1)) u' := by
  refine WP.exists_execWithin ?_
  unfold hogFillPnodeStepCode
  wram_exec [hL.h_one, hL.h_sigma, hL.h_trieBase, hL.h_pnodeBase, hns, hr2, hr3, hr4,
    hc, htrie, hf_r1l, hf_um, hf_umc, hf_tr, hf_l1, hf_pn]
  exact ⟨by wram_simp [hns], by wram_simp, by wram_simp, by wram_simp [hr2], by wram_simp,
    by wram_simp, by wram_simp⟩

/-- Zero-border exit step specification for `hogKmpFallbackBody` (`k = 0`). -/
theorem exec_hogKmpFallbackBody_zero {inp : HOGInput} {w : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hr4 : x.regs r4 = 0) :
    ∃ x₁, ExecWithin w hogKmpFallbackBody x x₁ 3 ∧
      x₁.regs r4 = 0 ∧ x₁.regs r6 = 0 ∧ x₁.mem = x.mem ∧
      (∀ reg : Fin 36, reg ≠ r4 → reg ≠ r6 → reg ≠ r7 → x₁.regs reg = x.regs reg) := by
  refine WP.exists_execWithin ?_
  unfold hogKmpFallbackBody
  wram_exec [hL.h_zero, hr4]
  exact ⟨by wram_simp [hr4], by wram_simp, by wram_simp,
    fun reg _ h2 _ => by simp only [Data.set_regs, Function.update_of_ne h2]⟩

/-- Character-match exit step specification for `hogKmpFallbackBody` (`0 < k`, `p[k] = ch`). -/
theorem exec_hogKmpFallbackBody_match {inp : HOGInput} {w k ch : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hr4 : x.regs r4 = k) (hk : 0 < k)
    (hread : x.mem (x.regs r1 + k) = ch) (hmatch : ch = x.regs r5)
    (hf_addr : Fits w (x.regs r1 + k)) :
    ∃ x₁, ExecWithin w hogKmpFallbackBody x x₁ 5 ∧
      x₁.regs r4 = k ∧ x₁.regs r6 = 0 ∧ x₁.mem = x.mem ∧
      (∀ reg : Fin 36, reg ≠ r4 → reg ≠ r6 → reg ≠ r7 → x₁.regs reg = x.regs reg) := by
  refine WP.exists_execWithin ?_
  unfold hogKmpFallbackBody
  wram_exec [hL.h_zero, hr4, hk, hread, hmatch, hf_addr]
  exact ⟨by wram_simp [hr4], by wram_simp, by wram_simp,
    fun reg _ h2 h3 => by simp only [Data.set_regs, Function.update_of_ne h2,
      Function.update_of_ne h3]⟩

/-- Mismatch fallback step specification for `hogKmpFallbackBody` (`0 < k`, `p[k] ≠ ch`). -/
theorem exec_hogKmpFallbackBody_step {inp : HOGInput} {w k ch k' : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hr4 : x.regs r4 = k) (hr6 : x.regs r6 = 1) (hk : 0 < k)
    (hread : x.mem (x.regs r1 + k) = ch) (hmis : ch ≠ x.regs r5)
    (hpi : x.mem (inp.borderBase + (k - 1)) = k')
    (hf_addr : Fits w (x.regs r1 + k)) (hf_km1 : Fits w (k - 1))
    (hf_bd : Fits w (inp.borderBase + (k - 1))) :
    ∃ x₁, ExecWithin w hogKmpFallbackBody x x₁ 8 ∧
      x₁.regs r4 = k' ∧ x₁.regs r6 = 1 ∧ x₁.mem = x.mem ∧
      (∀ reg : Fin 36, reg ≠ r4 → reg ≠ r6 → reg ≠ r7 → x₁.regs reg = x.regs reg) := by
  refine WP.exists_execWithin ?_
  unfold hogKmpFallbackBody
  wram_exec [hL.h_zero, hL.h_one, hL.h_borderBase, hr4, hr6, hk, hread, hmis, hpi,
    hf_addr, hf_km1, hf_bd]
  exact ⟨by wram_simp, by wram_simp [hr6], by wram_simp,
    fun reg h1 _ h3 => by simp only [Data.set_regs, Function.update_of_ne h1,
      Function.update_of_ne h3]⟩

/-- Step specification for `hogAssignUpStepCode` (Phase 4b writing `up[pnode[j+1]]`). -/
theorem exec_hogAssignUpStepCode {inp : HOGInput} {w ns plen j b wSt uSt : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns)
    (hr2 : x.regs r2 = plen) (hr3 : x.regs r3 = j)
    (hbd : x.mem (inp.borderBase + j) = b)
    (hpn_b : x.mem (inp.pnodeBase + b) = wSt) (hpn_j1 : x.mem (inp.pnodeBase + (j + 1)) = uSt)
    (hf_bd : Fits w (inp.borderBase + j)) (hf_pnb : Fits w (inp.pnodeBase + b))
    (hf_j1 : Fits w (j + 1)) (hf_pnj1 : Fits w (inp.pnodeBase + (j + 1)))
    (hf_up : Fits w (inp.upBase + uSt)) :
    ∃ x₁, ExecWithin w hogAssignUpStepCode x x₁ 9 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = x.regs r0 ∧ x₁.regs r1 = x.regs r1 ∧
      x₁.regs r2 = plen ∧ x₁.regs r3 = j + 1 ∧
      x₁.mem = Function.update x.mem (inp.upBase + uSt) wSt := by
  refine WP.exists_execWithin ?_
  unfold hogAssignUpStepCode
  wram_exec [hL.h_one, hL.h_borderBase, hL.h_pnodeBase, hL.h_upBase, hns, hr2, hr3,
    hbd, hpn_b, hpn_j1, hf_bd, hf_pnb, hf_j1, hf_pnj1, hf_up]
  exact ⟨by wram_simp [hns], by wram_simp, by wram_simp, by wram_simp [hr2],
    by wram_simp, by wram_simp⟩

/-- Step specification for `hogWalkPatStepCode` (Phase 5 walking a pattern through the trie). -/
theorem exec_hogWalkPatStepCode {inp : HOGInput} {w ns rem u c u' : ℕ} {x : Data 36}
    (hL : HOGLayoutInv inp x) (hns : x.regs numStates = ns)
    (hr2 : x.regs r2 = rem + 1) (hr3 : x.regs r3 = u)
    (hc : x.mem (x.regs r1) = c)
    (htrie : x.mem (inp.trieBase + (u * inp.alphabetSize + c)) = u')
    (hf_r1 : Fits w (x.regs r1 + 1)) (hf_rem : Fits w rem)
    (hf_um : Fits w (u * inp.alphabetSize)) (hf_umc : Fits w (u * inp.alphabetSize + c))
    (hf_tr : Fits w (inp.trieBase + (u * inp.alphabetSize + c))) :
    ∃ x₁, ExecWithin w hogWalkPatStepCode x x₁ 9 ∧
      x₁.regs numStates = ns ∧ x₁.regs r0 = x.regs r0 ∧ x₁.regs r1 = x.regs r1 + 1 ∧
      x₁.regs r2 = rem ∧ x₁.regs r3 = u' ∧ x₁.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold hogWalkPatStepCode
  wram_exec [hL.h_one, hL.h_sigma, hL.h_trieBase, hns, hr2, hr3, hc, htrie,
    hf_r1, hf_rem, hf_um, hf_umc, hf_tr]
  exact ⟨by wram_simp [hns], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

end Papers.arxiv_2102_12824

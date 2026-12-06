module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.SquaresPrep
public import Papers.arxiv_2112_14980.WordRAM.SquaresEmit

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize

/-!
# Streaming Word-RAM Program for Axis-Parallel Square Enumeration

Implements the deterministic `O(n √n)`-time, `O(n)`-space streaming Word-RAM algorithm of
Section 2 (`main.tex:189–206`) using a single `O(n)`-word workspace allocated once during
initialization and reused across all batches.

## Main definitions

* `SquaresCursor`: 7-word register cursor `(done, outBuf, base, n, stage, idxI, idxJ)`.
* `squaresInitProg`: allocates the `39 n + 16`-word workspace, compresses `(x, y, x+y, y-x)`,
  computes `r = ⌊√n⌋`, sorts by `(x, y)`, and marks short/long columns.
* `squaresStepProg`: emits one batch of up to `2 n` squares from Stage 0 (short columns) or
  Stage 1 (rows of long-column points) in `O(n)` operations and zero dynamic allocation.

## Main results

* `squaresInitProg_realizesBounded`, `squaresStepProg_realizesBounded`: frontier-bounded Word-RAM
  realization certificates compiling directly via `StreamingEnumerator.ofRealizesBounded`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Workspace Layout and 7-Word Streaming Cursor -/

/-- Raw `x`-coordinate array base address. -/
abbrev sqRawX (b _n : ℕ) : ℕ := b
/-- Raw `y`-coordinate array base address. -/
abbrev sqRawY (b n : ℕ) : ℕ := b + n
/-- Raw `(x + y)`-diagonal array base address. -/
abbrev sqRawS (b n : ℕ) : ℕ := b + 2 * n
/-- Raw `(y - x)`-diagonal array base address. -/
abbrev sqRawD (b n : ℕ) : ℕ := b + 3 * n
/-- Compressed `x`-label array base address. -/
abbrev sqLblX (b n : ℕ) : ℕ := b + 4 * n
/-- Compressed `y`-label array base address. -/
abbrev sqLblY (b n : ℕ) : ℕ := b + 5 * n
/-- Compressed `(x + y)`-label array base address. -/
abbrev sqLblS (b n : ℕ) : ℕ := b + 6 * n
/-- Compressed `(y - x)`-label array base address. -/
abbrev sqLblD (b n : ℕ) : ℕ := b + 7 * n
/-- Sorted point-index array base address. -/
abbrev sqOrd (b n : ℕ) : ℕ := b + 8 * n
/-- Short-column indicator array base address. -/
abbrev sqIsShort (b n : ℕ) : ℕ := b + 9 * n
/-- Run-end array base address. -/
abbrev sqRunEnd (b n : ℕ) : ℕ := b + 10 * n
/-- First pair-endpoint batch array base address. -/
abbrev sqQA (b n : ℕ) : ℕ := b + 11 * n
/-- Second pair-endpoint batch array base address. -/
abbrev sqQB (b n : ℕ) : ℕ := b + 12 * n
/-- Primary 2-key lookup table base address. -/
abbrev sqKey0 (b n : ℕ) : ℕ := b + 13 * n
/-- Secondary 2-key lookup table base address. -/
abbrev sqKey1 (b n : ℕ) : ℕ := b + 16 * n
/-- Radix-sort index buffer base address. -/
abbrev sqArr (b n : ℕ) : ℕ := b + 19 * n
/-- Radix-sort scratch buffer base address. -/
abbrev sqTmp (b n : ℕ) : ℕ := b + 22 * n
/-- Counting-sort histogram buffer base address. -/
abbrev sqCnt (b n : ℕ) : ℕ := b + 25 * n
/-- Sum-diagonal match results buffer base address. -/
abbrev sqMatchS (b n : ℕ) : ℕ := b + 26 * n
/-- Difference-diagonal match results buffer base address. -/
abbrev sqMatchD (b n : ℕ) : ℕ := b + 28 * n
/-- Length-prefixed output batch buffer base address. -/
abbrev sqOutBuf (b n : ℕ) : ℕ := b + 30 * n
/-- Two-word key-pointer table base address. -/
abbrev sqKeyPtrs (b n : ℕ) : ℕ := b + 38 * n + 1
/-- Stage-1 filtered point-count word address. -/
abbrev sqMetaM (b n : ℕ) : ℕ := b + 38 * n + 5
/-- Total allocated scratch workspace size (`39 * n + 16`). -/
abbrev sqAllocSz (n : ℕ) : ℕ := 39 * n + 16

theorem sqRawX_addr (b n : ℕ) : sqRawX b n = b := rfl
theorem sqRawY_addr (b n : ℕ) : sqRawY b n = b + n := rfl
theorem sqRawS_addr (b n : ℕ) : sqRawS b n = b + 2 * n := rfl
theorem sqRawD_addr (b n : ℕ) : sqRawD b n = b + 3 * n := rfl
theorem sqLblX_addr (b n : ℕ) : sqLblX b n = b + 4 * n := rfl
theorem sqLblY_addr (b n : ℕ) : sqLblY b n = b + 5 * n := rfl
theorem sqLblS_addr (b n : ℕ) : sqLblS b n = b + 6 * n := rfl
theorem sqLblD_addr (b n : ℕ) : sqLblD b n = b + 7 * n := rfl
theorem sqOrd_addr (b n : ℕ) : sqOrd b n = b + 8 * n := rfl
theorem sqIsShort_addr (b n : ℕ) : sqIsShort b n = b + 9 * n := rfl
theorem sqRunEnd_addr (b n : ℕ) : sqRunEnd b n = b + 10 * n := rfl
theorem sqQA_addr (b n : ℕ) : sqQA b n = b + 11 * n := rfl
theorem sqQB_addr (b n : ℕ) : sqQB b n = b + 12 * n := rfl
theorem sqKey0_addr (b n : ℕ) : sqKey0 b n = b + 13 * n := rfl
theorem sqKey1_addr (b n : ℕ) : sqKey1 b n = b + 16 * n := rfl
theorem sqArr_addr (b n : ℕ) : sqArr b n = b + 19 * n := rfl
theorem sqTmp_addr (b n : ℕ) : sqTmp b n = b + 22 * n := rfl
theorem sqCnt_addr (b n : ℕ) : sqCnt b n = b + 25 * n := rfl
theorem sqMatchS_addr (b n : ℕ) : sqMatchS b n = b + 26 * n := rfl
theorem sqMatchD_addr (b n : ℕ) : sqMatchD b n = b + 28 * n := rfl
theorem sqOutBuf_addr (b n : ℕ) : sqOutBuf b n = b + 30 * n := rfl
theorem sqKeyPtrs_addr (b n : ℕ) : sqKeyPtrs b n = b + 38 * n + 1 := rfl
theorem sqMetaM_addr (b n : ℕ) : sqMetaM b n = b + 38 * n + 5 := rfl
theorem sqAllocSz_size (n : ℕ) : sqAllocSz n = 39 * n + 16 := rfl

/-- Streaming cursor for `squaresInitProg` / `squaresStepProg` with `done` at register `0` and
`outBuf` at register `1`. -/
structure SquaresCursor where
  /-- `0` while batches remain, `1` once enumeration finishes. -/
  done : ℕ
  /-- Length-prefixed output batch buffer address (`sqOutBuf base n`). -/
  outBuf : ℕ
  /-- Base address of the single allocated `O(n)`-word workspace. -/
  base : ℕ
  /-- Number of input points `n`. -/
  n : ℕ
  /-- Current stage: `0` for short-column pairs, `1` for long-column horizontal pairs. -/
  stage : ℕ
  /-- Current outer pair-generation cursor `idxI`. -/
  idxI : ℕ
  /-- Current inner pair-generation cursor `idxJ`. -/
  idxJ : ℕ

/-- Word-encoding equivalence for `SquaresCursor`. -/
@[expose] def SquaresCursor.equiv :
    SquaresCursor ≃ ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) where
  toFun c := (c.done, (c.outBuf, (c.base, (c.n, (c.stage, (c.idxI, c.idxJ))))))
  invFun := fun (d, (o, (b, (n, (st, (i, j)))))) ↦ ⟨d, o, b, n, st, i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding SquaresCursor := .ofEquiv SquaresCursor.equiv

theorem squaresCursor_width : WordEncoding.width SquaresCursor = 7 := rfl

theorem squaresCursor_encode_zero (c : SquaresCursor) :
    WordEncoding.encode c ⟨0, by decide⟩ = c.done := rfl

theorem squaresCursor_encode_one (c : SquaresCursor) :
    WordEncoding.encode c ⟨1, by decide⟩ = c.outBuf := rfl

/-! ### Initialization and Batch-Step Programs -/

/-- One-time `O(n log n)`-time, `O(n)`-space initialization for axis-parallel square enumeration. -/
@[expose] def squaresInitProg (_ : Unit) : Memory.Prog SquaresCursor := do
  let n ← Memory.read 1
  let base ← Memory.alloc (sqAllocSz n)
  if n = 0 then
    Memory.write (sqOutBuf base n) 0
    pure ⟨1, sqOutBuf base n, base, 0, 0, 0, 1⟩
  else
    fillRawSquaresProg (base, n)
    compressProg ⟨sqRawX base n, sqOrd base n, sqTmp base n, sqLblX base n, n⟩
    compressProg ⟨sqRawY base n, sqOrd base n, sqTmp base n, sqLblY base n, n⟩
    compressProg ⟨sqRawS base n, sqOrd base n, sqTmp base n, sqLblS base n, n⟩
    compressProg ⟨sqRawD base n, sqOrd base n, sqTmp base n, sqLblD base n, n⟩
    let r ← intRootProg ⟨2, n⟩
    initIotaProg ⟨sqOrd base n, n⟩
    sortBy2KeysProg
      ⟨sqOrd base n, sqTmp base n, sqCnt base n, sqKeyPtrs base n,
       sqLblX base n, sqLblY base n, n, n⟩
    markRunsProg ⟨sqOrd base n, sqLblX base n, sqIsShort base n, sqRunEnd base n, n, n, r⟩
    Memory.write (sqMetaM base n) n
    Memory.write (sqOutBuf base n) 0
    pure ⟨0, sqOutBuf base n, base, n, 0, 0, 1⟩

/-- Stage 0 → Stage 1 transition: filter long-column points, sort by `(y, x)`, and mark row runs. -/
@[expose] def squaresTransitionProg (bn : ℕ × ℕ) : Memory.Prog SquaresCursor := do
  let b := bn.1
  let n := bn.2
  let m ← filterZeroProg ⟨sqIsShort b n, sqOrd b n, n⟩
  Memory.write (sqMetaM b n) m
  if m = 0 then
    pure ⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩
  else
    sortBy2KeysProg
      ⟨sqOrd b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n, sqLblY b n, sqLblX b n, m, n⟩
    markRunsProg ⟨sqOrd b n, sqLblY b n, sqTmp b n, sqRunEnd b n, m, n, m⟩
    pure ⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩

/-- Stage 0 batch step: process up to `n` short-column vertical pairs and transition when exhausted.
-/
@[expose] def squaresStepStage0Prog (c : SquaresCursor) : Memory.Prog SquaresCursor := do
  let b := c.base
  let n := c.n
  let gen ← genPairsProg ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, n, n, c.idxI, c.idxJ⟩
  let nextI := gen.1
  let nextJ := gen.2.1
  let q := gen.2.2
  buildDualQueriesProg
    ⟨sqLblY b n, sqLblS b n, sqQA b n, sqQB b n, sqKey0 b n, sqKey1 b n, n, q⟩
  lookup2Prog
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchS b n, n, 2 * q⟩
  buildDualQueriesProg
    ⟨sqLblY b n, sqLblD b n, sqQB b n, sqQA b n, sqKey0 b n, sqKey1 b n, n, q⟩
  lookup2Prog
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchD b n, n, 2 * q⟩
  emitStage0Prog
    ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqIsShort b n, sqOutBuf b n, n, q⟩
  if nextI < n then
    pure ⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩
  else
    squaresTransitionProg (b, n)

/-- Stage 1 batch step: process up to `n` horizontal long-column pairs and terminate when done. -/
@[expose] def squaresStepStage1Prog (c : SquaresCursor) : Memory.Prog SquaresCursor := do
  let b := c.base
  let n := c.n
  let m ← Memory.read (sqMetaM b n)
  let gen ← genPairsProg ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, m, n, c.idxI, c.idxJ⟩
  let nextI := gen.1
  let nextJ := gen.2.1
  let q := gen.2.2
  buildDualQueriesProg
    ⟨sqLblX b n, sqLblS b n, sqQA b n, sqQB b n, sqKey0 b n, sqKey1 b n, n, q⟩
  lookup2Prog
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchS b n, n, 2 * q⟩
  buildDualQueriesProg
    ⟨sqLblX b n, sqLblD b n, sqQB b n, sqQA b n, sqKey0 b n, sqKey1 b n, n, q⟩
  lookup2Prog
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchD b n, n, 2 * q⟩
  emitStage1Prog ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqOutBuf b n, q⟩
  if nextI < m then
    pure ⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩
  else
    pure ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩

/-- Single `O(n)`-time, zero-allocation batch step for axis-parallel square enumeration. -/
@[expose] def squaresStepProg (c : SquaresCursor) : Memory.Prog SquaresCursor :=
  if c.stage = 0 then squaresStepStage0Prog c else squaresStepStage1Prog c

theorem squaresInitProg_eq : squaresInitProg () = (do
    let n ← Memory.read 1
    let base ← Memory.alloc (sqAllocSz n)
    if n = 0 then
      Memory.write (sqOutBuf base n) 0
      pure ⟨1, sqOutBuf base n, base, 0, 0, 0, 1⟩
    else
      fillRawSquaresProg (base, n)
      compressProg ⟨sqRawX base n, sqOrd base n, sqTmp base n, sqLblX base n, n⟩
      compressProg ⟨sqRawY base n, sqOrd base n, sqTmp base n, sqLblY base n, n⟩
      compressProg ⟨sqRawS base n, sqOrd base n, sqTmp base n, sqLblS base n, n⟩
      compressProg ⟨sqRawD base n, sqOrd base n, sqTmp base n, sqLblD base n, n⟩
      let r ← intRootProg ⟨2, n⟩
      initIotaProg ⟨sqOrd base n, n⟩
      sortBy2KeysProg
        ⟨sqOrd base n, sqTmp base n, sqCnt base n, sqKeyPtrs base n,
         sqLblX base n, sqLblY base n, n, n⟩
      markRunsProg ⟨sqOrd base n, sqLblX base n, sqIsShort base n, sqRunEnd base n, n, n, r⟩
      Memory.write (sqMetaM base n) n
      Memory.write (sqOutBuf base n) 0
      pure ⟨0, sqOutBuf base n, base, n, 0, 0, 1⟩) := rfl

theorem squaresTransitionProg_eq (bn : ℕ × ℕ) : squaresTransitionProg bn = (do
    let b := bn.1
    let n := bn.2
    let m ← filterZeroProg ⟨sqIsShort b n, sqOrd b n, n⟩
    Memory.write (sqMetaM b n) m
    if m = 0 then
      pure ⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩
    else
      sortBy2KeysProg
        ⟨sqOrd b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n, sqLblY b n, sqLblX b n, m, n⟩
      markRunsProg ⟨sqOrd b n, sqLblY b n, sqTmp b n, sqRunEnd b n, m, n, m⟩
      pure ⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩) := rfl

theorem squaresStepStage0Prog_eq (c : SquaresCursor) : squaresStepStage0Prog c = (do
    let b := c.base
    let n := c.n
    let gen ← genPairsProg ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, n, n, c.idxI, c.idxJ⟩
    let nextI := gen.1
    let nextJ := gen.2.1
    let q := gen.2.2
    buildDualQueriesProg
      ⟨sqLblY b n, sqLblS b n, sqQA b n, sqQB b n, sqKey0 b n, sqKey1 b n, n, q⟩
    lookup2Prog
      ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
       sqMatchS b n, n, 2 * q⟩
    buildDualQueriesProg
      ⟨sqLblY b n, sqLblD b n, sqQB b n, sqQA b n, sqKey0 b n, sqKey1 b n, n, q⟩
    lookup2Prog
      ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
       sqMatchD b n, n, 2 * q⟩
    emitStage0Prog
      ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqIsShort b n, sqOutBuf b n, n, q⟩
    if nextI < n then
      pure ⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩
    else
      squaresTransitionProg (b, n)) := rfl

theorem squaresStepStage1Prog_eq (c : SquaresCursor) : squaresStepStage1Prog c = (do
    let b := c.base
    let n := c.n
    let m ← Memory.read (sqMetaM b n)
    let gen ← genPairsProg ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, m, n, c.idxI, c.idxJ⟩
    let nextI := gen.1
    let nextJ := gen.2.1
    let q := gen.2.2
    buildDualQueriesProg
      ⟨sqLblX b n, sqLblS b n, sqQA b n, sqQB b n, sqKey0 b n, sqKey1 b n, n, q⟩
    lookup2Prog
      ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
       sqMatchS b n, n, 2 * q⟩
    buildDualQueriesProg
      ⟨sqLblX b n, sqLblD b n, sqQB b n, sqQA b n, sqKey0 b n, sqKey1 b n, n, q⟩
    lookup2Prog
      ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
       sqMatchD b n, n, 2 * q⟩
    emitStage1Prog ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqOutBuf b n, q⟩
    if nextI < m then
      pure ⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩
    else
      pure ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩) := rfl

theorem squaresStepProg_stage0 {c : SquaresCursor} (h : c.stage = 0) :
    squaresStepProg c = squaresStepStage0Prog c := by
  simp [squaresStepProg, h]

theorem squaresStepProg_stage1 {c : SquaresCursor} (h : c.stage ≠ 0) :
    squaresStepProg c = squaresStepStage1Prog c := by
  simp [squaresStepProg, h]

/-! ### Structural Safety Preconditions -/

/-- Structural Word-RAM safety precondition for `squaresInitProg`. -/
@[expose] def SquaresInitSafe (w : ℕ) (_ : Unit) (s : Memory.State) : Prop :=
  let n := s.mem 1
  2 + 2 * n ≤ s.frontier ∧
  Fits w (s.frontier + sqAllocSz n + 40) ∧
  (∀ i < n,
    (∃ x y : ℤ, s.mem (2 + 2 * i) = Signed.encode x ∧ s.mem (2 + 2 * i + 1) = Signed.encode y) ∧
    Fits w (s.mem (2 + 2 * i) + s.mem (2 + 2 * i + 1) + 3))

/-- Structural Word-RAM safety precondition for `squaresStepProg`. -/
@[expose] def SquaresStepSafe (w : ℕ) (c : SquaresCursor) (s : Memory.State) : Prop :=
  let b := c.base
  let n := c.n
  0 < n ∧
  b + sqAllocSz n ≤ s.frontier ∧
  Fits w (b + sqAllocSz n + 40) ∧
  (∀ p < n,
    s.mem (sqLblX b n + p) < n ∧ s.mem (sqLblY b n + p) < n ∧
    s.mem (sqLblS b n + p) < n ∧ s.mem (sqLblD b n + p) < n) ∧
  (if c.stage = 0 then
    c.idxI ≤ n ∧ c.idxI + 1 ≤ c.idxJ ∧
    (∀ i < n, s.mem (sqOrd b n + i) < n) ∧
    (∀ i < n, i + 1 ≤ s.mem (sqRunEnd b n + i) ∧ s.mem (sqRunEnd b n + i) ≤ n)
  else
    let m := s.mem (sqMetaM b n)
    m ≤ n ∧ c.idxI ≤ m ∧ c.idxI + 1 ≤ c.idxJ ∧
    (∀ i < m, s.mem (sqOrd b n + i) < n) ∧
    (∀ i < m, i + 1 ≤ s.mem (sqRunEnd b n + i) ∧ s.mem (sqRunEnd b n + i) ≤ m))

/-! ### Phase Helpers Shared by `RealizesBounded` and Functional Correctness -/

private theorem pairsFromRow_lt {ord runEnd : ℕ → ℕ} {m n i j : ℕ}
    (hord : ∀ k < m, ord k < n) (hre : runEnd i ≤ m) (hi : i < m) :
    ∀ p ∈ pairsFromRow ord runEnd i j, p.1 < n ∧ p.2 < n := by
  intro p hp
  simp only [pairsFromRow_eq_map, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨t, ht, rfl⟩
  exact ⟨hord i hi, hord (j + t) (by omega)⟩

theorem allPairsFrom_mem_lt {ord runEnd : ℕ → ℕ} {m n i j : ℕ}
    (hord : ∀ k < m, ord k < n) (hre : ∀ k < m, runEnd k ≤ m) :
    ∀ p ∈ allPairsFrom ord runEnd m i j, p.1 < n ∧ p.2 < n := by
  intro p hp
  rw [allPairsFrom_eq_ite] at hp
  split_ifs at hp with hi
  · rcases List.mem_append.mp hp with h1 | h2
    · exact pairsFromRow_lt hord (hre i hi) hi p h1
    · simp only [List.mem_flatMap, List.mem_range] at h2
      rcases h2 with ⟨d, hd, hpd⟩
      exact pairsFromRow_lt hord (hre (i + 1 + d) (by omega)) (by omega) p hpd
  · simp at hp

private theorem signed_fits_add_sub {w : ℕ} {x y : ℤ}
    (h : Fits w (Signed.encode x + Signed.encode y + 3)) :
    Fits w (Signed.encode x) ∧ Fits w (Signed.encode y) ∧
    Fits w (Signed.encode (x + y)) ∧ Fits w (Signed.encode (y - x)) := by
  refine ⟨h.of_le (by omega), h.of_le (by omega), h.of_le ?_, h.of_le ?_⟩ <;>
    (unfold Signed.encode; split_ifs <;> omega)

/-- Complete non-empty initialization phase certificate for `squaresInitProg`, used both by
`squaresInitProg_realizesBounded` and by `squaresInitProg_spec`. -/
theorem sqInit_phases {w : ℕ} {s : Memory.State} (px py : ℕ → ℤ)
    (_hn0 : s.mem 1 ≠ 0)
    (hfr_in : 2 + 2 * s.mem 1 ≤ s.frontier)
    (hfit : Fits w (s.frontier + sqAllocSz (s.mem 1) + 2))
    (hin : ∀ i < s.mem 1, s.mem (2 + 2 * i) = Signed.encode (px i) ∧
      s.mem (2 + 2 * i + 1) = Signed.encode (py i))
    (hinF : ∀ i < s.mem 1, Fits w (Signed.encode (px i) + Signed.encode (py i) + 3))
    (hwf : Memory.WellFormed w s) :
    let n := s.mem 1
    let b := s.frontier
    let s1 : Memory.State := ⟨clear s.mem b (sqAllocSz n), b + sqAllocSz n⟩
    let s2 := (Memory.spec 0).clientState s1 (fillRawSquaresProg (b, n))
    let s3 := (Memory.spec 0).clientState s2
      (compressProg ⟨sqRawX b n, sqOrd b n, sqTmp b n, sqLblX b n, n⟩)
    let s4 := (Memory.spec 0).clientState s3
      (compressProg ⟨sqRawY b n, sqOrd b n, sqTmp b n, sqLblY b n, n⟩)
    let s5 := (Memory.spec 0).clientState s4
      (compressProg ⟨sqRawS b n, sqOrd b n, sqTmp b n, sqLblS b n, n⟩)
    let s6 := (Memory.spec 0).clientState s5
      (compressProg ⟨sqRawD b n, sqOrd b n, sqTmp b n, sqLblD b n, n⟩)
    let s7 := (Memory.spec 0).clientState s6 (intRootProg ⟨2, n⟩)
    let r := (Memory.spec 0).clientResult s6 (intRootProg ⟨2, n⟩)
    let s8 := (Memory.spec 0).clientState s7 (initIotaProg ⟨sqOrd b n, n⟩)
    let s9 := (Memory.spec 0).clientState s8
      (sortBy2KeysProg ⟨sqOrd b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
        sqLblX b n, sqLblY b n, n, n⟩)
    CompressValid ⟨sqRawX b n, sqOrd b n, sqTmp b n, sqLblX b n, n⟩ s2 ∧
    CompressValid ⟨sqRawY b n, sqOrd b n, sqTmp b n, sqLblY b n, n⟩ s3 ∧
    CompressValid ⟨sqRawS b n, sqOrd b n, sqTmp b n, sqLblS b n, n⟩ s4 ∧
    CompressValid ⟨sqRawD b n, sqOrd b n, sqTmp b n, sqLblD b n, n⟩ s5 ∧
    SortBy2KeysValid ⟨sqOrd b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
      sqLblX b n, sqLblY b n, n, n⟩ s8 ∧
    MarkRunsValid ⟨sqOrd b n, sqLblX b n, sqIsShort b n, sqRunEnd b n, n, n, r⟩ s9 ∧
    s6.frontier = b + sqAllocSz n ∧
    (∀ i < n,
      s6.mem (sqLblX b n + i) < n ∧ s6.mem (sqLblY b n + i) < n ∧
      s6.mem (sqLblS b n + i) < n ∧ s6.mem (sqLblD b n + i) < n) ∧
    (∀ i < n, ∀ j < n,
      (s6.mem (sqLblX b n + i) = s6.mem (sqLblX b n + j) ↔ px i = px j) ∧
      (s6.mem (sqLblX b n + i) < s6.mem (sqLblX b n + j) ↔ px i < px j) ∧
      (s6.mem (sqLblY b n + i) = s6.mem (sqLblY b n + j) ↔ py i = py j) ∧
      (s6.mem (sqLblY b n + i) < s6.mem (sqLblY b n + j) ↔ py i < py j) ∧
      (s6.mem (sqLblS b n + i) = s6.mem (sqLblS b n + j) ↔ px i + py i = px j + py j) ∧
      (s6.mem (sqLblD b n + i) = s6.mem (sqLblD b n + j) ↔ py i - px i = py j - px j)) := by
  dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd, sqIsShort,
    sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD, sqOutBuf,
    sqKeyPtrs, sqMetaM, sqAllocSz] at hfit ⊢
  let n := s.mem 1
  let b := s.frontier
  let s1 : Memory.State := ⟨clear s.mem b (39 * n + 16), b + (39 * n + 16)⟩
  have hs1_wf : Memory.WellFormed w s1 := by
    refine ⟨hfit.of_le (by dsimp only [s1, b, n]; omega), fun a ↦ ?_⟩
    by_cases ho : (Block.mk b (39 * n + 16)).Owns a
    · simp only [s1, clear_of_owns ho]; exact fits_zero w
    · simp only [s1, clear_of_not_owns ho]; exact hwf.2 a
  have hin1 : ∀ i < n, s1.mem (2 + 2 * i) = Signed.encode (px i) ∧
      s1.mem (2 + 2 * i + 1) = Signed.encode (py i) := fun i hi ↦ by
    have hno0 : ¬ (Block.mk b (39 * n + 16)).Owns (2 + 2 * i) := by
      simp only [Block.Owns, b, n]; omega
    have hno1 : ¬ (Block.mk b (39 * n + 16)).Owns (2 + 2 * i + 1) := by
      simp only [Block.Owns, b, n]; omega
    simp only [s1, clear_of_not_owns hno0, clear_of_not_owns hno1]
    exact hin i hi
  obtain ⟨hv_raw, hm_raw, hraw_v, _⟩ :=
    fillRawSquaresProg_spec (w := w) (s := s1) b n px py
      (by dsimp only [s1, b, n]; omega) (by dsimp only [s1, b, n]; omega)
      hin1 (fun i hi ↦ signed_fits_add_sub (hinF i hi))
  let s2 := (Memory.spec 0).clientState s1 (fillRawSquaresProg (b, n))
  have hs2_wf : Memory.WellFormed w s2 := wellFormed_clientState _ hs1_wf hv_raw
  have hs2_fr : s2.frontier = b + (39 * n + 16) := hm_raw.1
  have hcvX : CompressValid ⟨b, b + 8 * n, b + 22 * n, b + 4 * n, n⟩ s2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_, Or.inr ?_⟩
      <;> (try dsimp only) <;> omega
  obtain ⟨hv_cX, hm_cX, hlt_X, heq_X, hlt_ordX, _⟩ :=
    compressProg_spec (w := w) ⟨b, b + 8 * n, b + 22 * n, b + 4 * n, n⟩
      hcvX hs2_wf (hfit.of_le (by dsimp only; omega))
  dsimp only at hm_cX hlt_X heq_X hlt_ordX
  let s3 := (Memory.spec 0).clientState s2
    (compressProg ⟨b, b + 8 * n, b + 22 * n, b + 4 * n, n⟩)
  have hs3_wf : Memory.WellFormed w s3 := wellFormed_clientState _ hs2_wf hv_cX
  have hs3_fr : s3.frontier = b + (39 * n + 16) := by rw [hm_cX.1, hs2_fr]
  have hcvY : CompressValid ⟨b + n, b + 8 * n, b + 22 * n, b + 5 * n, n⟩ s3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_, Or.inr ?_⟩
      <;> (try dsimp only) <;> omega
  obtain ⟨hv_cY, hm_cY, hlt_Y, heq_Y, hlt_ordY, _⟩ :=
    compressProg_spec (w := w) ⟨b + n, b + 8 * n, b + 22 * n, b + 5 * n, n⟩
      hcvY hs3_wf (hfit.of_le (by dsimp only; omega))
  dsimp only at hm_cY hlt_Y heq_Y hlt_ordY
  let s4 := (Memory.spec 0).clientState s3
    (compressProg ⟨b + n, b + 8 * n, b + 22 * n, b + 5 * n, n⟩)
  have hs4_wf : Memory.WellFormed w s4 := wellFormed_clientState _ hs3_wf hv_cY
  have hs4_fr : s4.frontier = b + (39 * n + 16) := by rw [hm_cY.1, hs3_fr]
  have hcvS : CompressValid ⟨b + 2 * n, b + 8 * n, b + 22 * n, b + 6 * n, n⟩ s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_, Or.inr ?_⟩
      <;> (try dsimp only) <;> omega
  obtain ⟨hv_cS, hm_cS, hlt_S, heq_S, _, _⟩ :=
    compressProg_spec (w := w) ⟨b + 2 * n, b + 8 * n, b + 22 * n, b + 6 * n, n⟩
      hcvS hs4_wf (hfit.of_le (by dsimp only; omega))
  dsimp only at hm_cS hlt_S heq_S
  let s5 := (Memory.spec 0).clientState s4
    (compressProg ⟨b + 2 * n, b + 8 * n, b + 22 * n, b + 6 * n, n⟩)
  have hs5_wf : Memory.WellFormed w s5 := wellFormed_clientState _ hs4_wf hv_cS
  have hs5_fr : s5.frontier = b + (39 * n + 16) := by rw [hm_cS.1, hs4_fr]
  have hcvD : CompressValid ⟨b + 3 * n, b + 8 * n, b + 22 * n, b + 7 * n, n⟩ s5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_, Or.inr ?_⟩
      <;> (try dsimp only) <;> omega
  obtain ⟨hv_cD, hm_cD, hlt_D, heq_D, _, _⟩ :=
    compressProg_spec (w := w) ⟨b + 3 * n, b + 8 * n, b + 22 * n, b + 7 * n, n⟩
      hcvD hs5_wf (hfit.of_le (by dsimp only; omega))
  dsimp only at hm_cD hlt_D heq_D
  let s6 := (Memory.spec 0).clientState s5
    (compressProg ⟨b + 3 * n, b + 8 * n, b + 22 * n, b + 7 * n, n⟩)
  have hs6_wf : Memory.WellFormed w s6 := wellFormed_clientState _ hs5_wf hv_cD
  have hs6_fr : s6.frontier = b + (39 * n + 16) := by rw [hm_cD.1, hs5_fr]
  -- Preserve earlier labels through later `compressProg` calls.
  have hlX6 : ∀ i < n, s6.mem (b + 4 * n + i) = s3.mem (b + 4 * n + i) := fun i hi ↦ by
    rw [hm_cD.2 _ (by omega) (by omega) (by omega),
      hm_cS.2 _ (by omega) (by omega) (by omega),
      hm_cY.2 _ (by omega) (by omega) (by omega)]
  have hlY6 : ∀ i < n, s6.mem (b + 5 * n + i) = s4.mem (b + 5 * n + i) := fun i hi ↦ by
    rw [hm_cD.2 _ (by omega) (by omega) (by omega),
      hm_cS.2 _ (by omega) (by omega) (by omega)]
  have hlS6 : ∀ i < n, s6.mem (b + 6 * n + i) = s5.mem (b + 6 * n + i) := fun i hi ↦
    hm_cD.2 _ (by omega) (by omega) (by omega)
  have hrawY3 : ∀ i < n, s3.mem (b + n + i) = Signed.encode (py i) := fun i hi ↦ by
    rw [hm_cX.2 _ (by omega) (by omega) (by omega)]; exact (hraw_v i hi).2.1
  have hrawS4 : ∀ i < n, s4.mem (b + 2 * n + i) = Signed.encode (px i + py i) := fun i hi ↦ by
    rw [hm_cY.2 _ (by omega) (by omega) (by omega), hm_cX.2 _ (by omega) (by omega) (by omega)]
    exact (hraw_v i hi).2.2.1
  have hrawD5 : ∀ i < n, s5.mem (b + 3 * n + i) = Signed.encode (py i - px i) := fun i hi ↦ by
    rw [hm_cS.2 _ (by omega) (by omega) (by omega), hm_cY.2 _ (by omega) (by omega) (by omega),
      hm_cX.2 _ (by omega) (by omega) (by omega)]
    exact (hraw_v i hi).2.2.2
  have hl_lt6 : ∀ i < n,
      s6.mem (b + 4 * n + i) < n ∧ s6.mem (b + 5 * n + i) < n ∧
      s6.mem (b + 6 * n + i) < n ∧ s6.mem (b + 7 * n + i) < n := fun i hi ↦
    ⟨by rw [hlX6 i hi]; exact hlt_X i hi,
     by rw [hlY6 i hi]; exact hlt_Y i hi,
     by rw [hlS6 i hi]; exact hlt_S i hi,
     hlt_D i hi⟩
  -- `intRootProg` leaves memory unchanged; `initIotaProg` fills `ord`; `sortBy2KeysProg` permutes.
  obtain ⟨_, hs7_eq, _, _⟩ := intRootProg_spec (w := w) (s := s6) ⟨2, n⟩ (by omega)
  let s7 := (Memory.spec 0).clientState s6 (intRootProg ⟨2, n⟩)
  have hs7_eq' : s7 = s6 := hs7_eq
  have hs7_fr : s7.frontier = b + (39 * n + 16) := by rw [hs7_eq', hs6_fr]
  have hs7_wf : Memory.WellFormed w s7 := by rw [hs7_eq']; exact hs6_wf
  obtain ⟨hv_io, hm_io, hio_v, _⟩ :=
    initIotaProg_spec (w := w) (s := s7) ⟨b + 8 * n, n⟩ (by dsimp only; omega)
      (hfit.of_le (by dsimp only; omega))
  dsimp only at hm_io hio_v
  let s8 := (Memory.spec 0).clientState s7 (initIotaProg ⟨b + 8 * n, n⟩)
  have hs8_fr : s8.frontier = b + (39 * n + 16) := by rw [hm_io.1, hs7_fr]
  have hs8_wf : Memory.WellFormed w s8 := wellFormed_clientState _ hs7_wf hv_io
  have hs8_lblX : ∀ v < n, s8.mem (b + 4 * n + v) = s6.mem (b + 4 * n + v) := fun v hv ↦ by
    rw [hm_io.2 _ (by omega), hs7_eq']
  have hs8_lblY : ∀ v < n, s8.mem (b + 5 * n + v) = s6.mem (b + 5 * n + v) := fun v hv ↦ by
    rw [hm_io.2 _ (by omega), hs7_eq']
  have hsb2v : SortBy2KeysValid ⟨b + 8 * n, b + 22 * n, b + 25 * n, b + 38 * n + 1,
      b + 4 * n, b + 5 * n, n, n⟩ s8 := by
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inr (by dsimp only; omega), Or.inr (by dsimp only; omega), Or.inr (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      fun i hi ↦ by dsimp only at hi ⊢; rw [hio_v i hi]; exact hi,
      fun v hv ↦ by
        dsimp only at hv ⊢
        exact ⟨by rw [hs8_lblX v hv]; exact (hl_lt6 v hv).1,
               by rw [hs8_lblY v hv]; exact (hl_lt6 v hv).2.1⟩⟩
  obtain ⟨_, hs9_fr_eq, hs9_frame, ⟨σ, hσ_eq, _⟩, _⟩ :=
    sortBy2KeysProg_spec (w := w) ⟨b + 8 * n, b + 22 * n, b + 25 * n, b + 38 * n + 1,
      b + 4 * n, b + 5 * n, n, n⟩ hsb2v hs8_wf
      (hfit.of_le (by dsimp only; omega)) (hfit.of_le (by dsimp only; omega))
      (hfit.of_le (by dsimp only; omega))
  let s9 := (Memory.spec 0).clientState s8
    (sortBy2KeysProg ⟨b + 8 * n, b + 22 * n, b + 25 * n, b + 38 * n + 1,
      b + 4 * n, b + 5 * n, n, n⟩)
  have hs9_fr : s9.frontier = b + (39 * n + 16) := by rw [hs9_fr_eq, hs8_fr]
  have hmrv : MarkRunsValid ⟨b + 8 * n, b + 4 * n, b + 9 * n, b + 10 * n, n, n,
      (Memory.spec 0).clientResult s6 (intRootProg ⟨2, n⟩)⟩ s9 := by
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      fun i hi ↦ ?_, fun i hi j hj heq ↦ ?_⟩
    · dsimp only at hi ⊢
      have h1 : s9.mem (b + 8 * n + i) = s8.mem (b + 8 * n + (σ ⟨i, hi⟩).1) := hσ_eq ⟨i, hi⟩
      rw [h1, hio_v (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2]; exact (σ ⟨i, hi⟩).2
    · dsimp only at hi hj heq ⊢
      have h1 : s9.mem (b + 8 * n + i) = (σ ⟨i, hi⟩).1 :=
        (hσ_eq ⟨i, hi⟩).trans (hio_v (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2)
      have h2 : s9.mem (b + 8 * n + j) = (σ ⟨j, hj⟩).1 :=
        (hσ_eq ⟨j, hj⟩).trans (hio_v (σ ⟨j, hj⟩).1 (σ ⟨j, hj⟩).2)
      have hσij : σ ⟨i, hi⟩ = σ ⟨j, hj⟩ := Fin.ext (by omega)
      exact congrArg Fin.val (σ.injective hσij)
  refine ⟨hcvX, hcvY, hcvS, hcvD, hsb2v, hmrv, hs6_fr, hl_lt6, ?_⟩
  intro i hi j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlX6 i hi, hlX6 j hj, heq_X i hi j hj, (hraw_v i hi).1, (hraw_v j hj).1]
    exact ⟨fun h ↦ Signed.encode_injective h, congrArg Signed.encode⟩
  · rw [hlX6 i hi, hlX6 j hj, hlt_ordX i hi j hj, (hraw_v i hi).1, (hraw_v j hj).1,
      signedLt_encode_iff]
  · rw [hlY6 i hi, hlY6 j hj, heq_Y i hi j hj, hrawY3 i hi, hrawY3 j hj]
    exact ⟨fun h ↦ Signed.encode_injective h, congrArg Signed.encode⟩
  · rw [hlY6 i hi, hlY6 j hj, hlt_ordY i hi j hj, hrawY3 i hi, hrawY3 j hj, signedLt_encode_iff]
  · rw [hlS6 i hi, hlS6 j hj, heq_S i hi j hj, hrawS4 i hi, hrawS4 j hj]
    exact ⟨fun h ↦ Signed.encode_injective h, congrArg Signed.encode⟩
  · rw [heq_D i hi j hj, hrawD5 i hi, hrawD5 j hj]
    exact ⟨fun h ↦ Signed.encode_injective h, congrArg Signed.encode⟩

/-- Shared dual-lookup phase helper for both Stage 0 and Stage 1 of `squaresStepProg`:
given `(m, src0A, src1A, src0B, src1B)` inside the workspace, certifies `genPairs`,
`buildDualQueries` + `lookup2` (×2), and `emitStage0`/`emitStage1` entry conditions. -/
theorem sqStep_lookup_phases {w : ℕ} {s : Memory.State}
    (b n m idxI idxJ src0A src1A src0B src1B : ℕ)
    (_hn : 0 < n) (hm : m ≤ n) (hi : idxI ≤ m) (hij : idxI + 1 ≤ idxJ)
    (hfr : b + sqAllocSz n ≤ s.frontier)
    (hfit : Fits w (b + sqAllocSz n + 2))
    (hsrc_loc :
      src0A + n ≤ sqOrd b n ∧ b ≤ src0A ∧ src1A + n ≤ sqOrd b n ∧ b ≤ src1A ∧
      src0B + n ≤ sqOrd b n ∧ b ≤ src0B ∧ src1B + n ≤ sqOrd b n ∧ b ≤ src1B)
    (hsrc_lt : ∀ p < n,
      s.mem (src0A + p) < n ∧ s.mem (src1A + p) < n ∧
      s.mem (src0B + p) < n ∧ s.mem (src1B + p) < n)
    (hord_lt : ∀ i < m, s.mem (sqOrd b n + i) < n)
    (hre_b : ∀ i < m, i + 1 ≤ s.mem (sqRunEnd b n + i) ∧ s.mem (sqRunEnd b n + i) ≤ m)
    (hwf : Memory.WellFormed w s) :
    let gpArgs : GenPairsArgs := ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, m, n, idxI, idxJ⟩
    let gen := (Memory.spec 0).clientResult s (genPairsProg gpArgs)
    let q := gen.2.2
    let s1 := (Memory.spec 0).clientState s (genPairsProg gpArgs)
    let bd1Args : BuildDualArgs :=
      ⟨src0A, src1A, sqQA b n, sqQB b n, sqKey0 b n, sqKey1 b n, n, q⟩
    let s2 := (Memory.spec 0).clientState s1 (buildDualQueriesProg bd1Args)
    let lu1Args : Lookup2Args :=
      ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
       sqMatchS b n, n, 2 * q⟩
    let s3 := (Memory.spec 0).clientState s2 (lookup2Prog lu1Args)
    let bd2Args : BuildDualArgs :=
      ⟨src0B, src1B, sqQB b n, sqQA b n, sqKey0 b n, sqKey1 b n, n, q⟩
    let s4 := (Memory.spec 0).clientState s3 (buildDualQueriesProg bd2Args)
    let lu2Args : Lookup2Args :=
      ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
       sqMatchD b n, n, 2 * q⟩
    let s5 := (Memory.spec 0).clientState s4 (lookup2Prog lu2Args)
    GenPairsValid gpArgs s ∧
    BuildDualValid bd1Args s1 ∧
    Lookup2Valid lu1Args s2 ∧
    BuildDualValid bd2Args s3 ∧
    Lookup2Valid lu2Args s4 ∧
    EmitStage0Valid
      ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqIsShort b n, sqOutBuf b n, n, q⟩ s5 ∧
    EmitStage1Valid ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqOutBuf b n, q⟩ s5 ∧
    q ≤ n ∧ gen.1 ≤ m ∧ gen.1 + 1 ≤ gen.2.1 ∧ (gen.1 = m ∨ q = n) ∧
    s5.frontier = s.frontier ∧
    (∀ a, a < sqQA b n → s5.mem a = s.mem a) ∧
    (∀ a, sqOutBuf b n + (8 * n + 1) ≤ a → a ≠ sqKeyPtrs b n → a ≠ sqKeyPtrs b n + 1 →
      s5.mem a = s.mem a) ∧
    (∀ t < q, s5.mem (sqQA b n + t) = s1.mem (sqQA b n + t) ∧
      s5.mem (sqQB b n + t) = s1.mem (sqQB b n + t)) ∧
    (∀ k < 2 * q, s5.mem (sqMatchS b n + k) = s3.mem (sqMatchS b n + k)) ∧
    Memory.WellFormed w s5 ∧
    memoryCost (genPairsProg gpArgs) s +
      memoryCost (buildDualQueriesProg bd1Args) s1 +
      memoryCost (lookup2Prog lu1Args) s2 +
      memoryCost (buildDualQueriesProg bd2Args) s3 +
      memoryCost (lookup2Prog lu2Args) s4 ≤ 240 * n + 12 := by
  dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd, sqIsShort,
    sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD, sqOutBuf,
    sqKeyPtrs, sqMetaM, sqAllocSz] at hfr hfit hsrc_loc hord_lt hre_b ⊢
  let gpArgs : GenPairsArgs := ⟨b + 8 * n, b + 10 * n, b + 11 * n, b + 12 * n, m, n, idxI, idxJ⟩
  have hgpv : GenPairsValid gpArgs s := by
    dsimp only [gpArgs]
    refine ⟨?_, hm, hi, hij, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      hre_b⟩ <;> (try dsimp only) <;> omega
  obtain ⟨hv_gp, hm_gp, hni_le, hnj_ge, hq_le, hdone_or, hpairs_eq, hc_gp⟩ :=
    genPairsProg_spec (w := w) gpArgs hgpv hwf
  dsimp only [gpArgs] at hm_gp hni_le hnj_ge hq_le hdone_or hpairs_eq hc_gp
  let gen := (Memory.spec 0).clientResult s (genPairsProg gpArgs)
  let q := gen.2.2
  have hq_le' : q ≤ n := hq_le
  let s1 := (Memory.spec 0).clientState s (genPairsProg gpArgs)
  have hs1_wf : Memory.WellFormed w s1 := wellFormed_clientState _ hwf hv_gp
  have hs1_fr : s1.frontier = s.frontier := hm_gp.1
  have hq_lt_n : ∀ t < q, s1.mem (b + 11 * n + t) < n ∧ s1.mem (b + 12 * n + t) < n := by
    intro t ht
    have hmem : (s1.mem (b + 11 * n + t), s1.mem (b + 12 * n + t)) ∈
        allPairsFrom (fun i ↦ s.mem (b + 8 * n + i)) (fun i ↦ s.mem (b + 10 * n + i))
          m idxI idxJ := by
      rw [hpairs_eq, List.mem_append]; left
      rw [List.mem_ofFn]; exact ⟨⟨t, ht⟩, rfl⟩
    exact allPairsFrom_mem_lt hord_lt (fun k hk ↦ (hre_b k hk).2) _ hmem
  have hsrc_s1 : ∀ p < n,
      s1.mem (src0A + p) = s.mem (src0A + p) ∧ s1.mem (src1A + p) = s.mem (src1A + p) ∧
      s1.mem (src0B + p) = s.mem (src0B + p) ∧ s1.mem (src1B + p) = s.mem (src1B + p) :=
    fun p hp ↦ ⟨hm_gp.2 _ (by omega) (by omega), hm_gp.2 _ (by omega) (by omega),
      hm_gp.2 _ (by omega) (by omega), hm_gp.2 _ (by omega) (by omega)⟩
  let bd1Args : BuildDualArgs :=
    ⟨src0A, src1A, b + 11 * n, b + 12 * n, b + 13 * n, b + 16 * n, n, q⟩
  have hbd1v : BuildDualValid bd1Args s1 := by
    dsimp only [bd1Args]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, hq_lt_n⟩ <;> (dsimp only; omega)
  obtain ⟨hv_bd1, hm_bd1, hbd1_base, hbd1_q, hc_bd1⟩ :=
    buildDualQueriesProg_spec (w := w) bd1Args hbd1v hs1_wf
  dsimp only [bd1Args] at hm_bd1 hbd1_base hbd1_q hc_bd1
  let s2 := (Memory.spec 0).clientState s1 (buildDualQueriesProg bd1Args)
  have hs2_wf : Memory.WellFormed w s2 := wellFormed_clientState _ hs1_wf hv_bd1
  have hs2_fr : s2.frontier = s.frontier := by rw [hm_bd1.1, hs1_fr]
  let lu1Args : Lookup2Args :=
    ⟨b + 13 * n, b + 16 * n, b + 19 * n, b + 22 * n, b + 25 * n, b + 38 * n + 1,
     b + 26 * n, n, 2 * q⟩
  have hlu1v : Lookup2Valid lu1Args s2 := by
    dsimp only [lu1Args]
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inr (by dsimp only; omega), ?_⟩
    intro x hx; dsimp only at hx ⊢
    by_cases hxn : x < n
    · obtain ⟨h0, h1⟩ := hbd1_base x hxn
      rw [h0, h1, (hsrc_s1 x hxn).1, (hsrc_s1 x hxn).2.1]
      exact ⟨(hsrc_lt x hxn).1, (hsrc_lt x hxn).2.1⟩
    · let t := (x - n) / 2
      have ht : t < q := by omega
      obtain ⟨hq0, hq1, hq2, hq3⟩ := hbd1_q t ht
      obtain ⟨ha_lt, hb_lt⟩ := hq_lt_n t ht
      by_cases hev : (x - n) % 2 = 0
      · have hx_eq : x = n + 2 * t := by omega
        rw [hx_eq, hq0, hq1, (hsrc_s1 _ ha_lt).1, (hsrc_s1 _ hb_lt).2.1]
        exact ⟨(hsrc_lt _ ha_lt).1, (hsrc_lt _ hb_lt).2.1⟩
      · have hx_eq : x = n + 2 * t + 1 := by omega
        rw [hx_eq, hq2, hq3, (hsrc_s1 _ hb_lt).1, (hsrc_s1 _ ha_lt).2.1]
        exact ⟨(hsrc_lt _ hb_lt).1, (hsrc_lt _ ha_lt).2.1⟩
  obtain ⟨hv_lu1, hs3_fr_eq, hs3_frame, _, hc_lu1⟩ :=
    lookup2Prog_spec (w := w) lu1Args hlu1v hs2_wf
      (hfit.of_le (by dsimp only [lu1Args]; omega)) (hfit.of_le (by dsimp only [lu1Args]; omega))
      (hfit.of_le (by dsimp only [lu1Args]; omega))
  dsimp only [lu1Args] at hs3_frame hc_lu1
  let s3 := (Memory.spec 0).clientState s2 (lookup2Prog lu1Args)
  have hs3_wf : Memory.WellFormed w s3 := wellFormed_clientState _ hs2_wf hv_lu1
  have hs3_fr : s3.frontier = s.frontier := by rw [hs3_fr_eq, hs2_fr]
  have hs3_pre : ∀ a, a < b + 13 * n → s3.mem a = s1.mem a := fun a ha ↦ by
    rw [hs3_frame a (by omega) (by omega) (by omega) (by omega) (by omega),
      hm_bd1.2 a (by omega) (by omega)]
  let bd2Args : BuildDualArgs :=
    ⟨src0B, src1B, b + 12 * n, b + 11 * n, b + 13 * n, b + 16 * n, n, q⟩
  have hbd2v : BuildDualValid bd2Args s3 := by
    dsimp only [bd2Args]
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega,
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      fun t ht ↦ by
        dsimp only at ht ⊢
        rw [hs3_pre _ (by omega), hs3_pre _ (by omega)]; exact (hq_lt_n t ht).symm⟩
  obtain ⟨hv_bd2, hm_bd2, hbd2_base, hbd2_q, hc_bd2⟩ :=
    buildDualQueriesProg_spec (w := w) bd2Args hbd2v hs3_wf
  dsimp only [bd2Args] at hm_bd2 hbd2_base hbd2_q hc_bd2
  let s4 := (Memory.spec 0).clientState s3 (buildDualQueriesProg bd2Args)
  have hs4_wf : Memory.WellFormed w s4 := wellFormed_clientState _ hs3_wf hv_bd2
  have hs4_fr : s4.frontier = s.frontier := by rw [hm_bd2.1, hs3_fr]
  let lu2Args : Lookup2Args :=
    ⟨b + 13 * n, b + 16 * n, b + 19 * n, b + 22 * n, b + 25 * n, b + 38 * n + 1,
     b + 28 * n, n, 2 * q⟩
  have hlu2v : Lookup2Valid lu2Args s4 := by
    dsimp only [lu2Args]
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inr (by dsimp only; omega), ?_⟩
    intro x hx; dsimp only at hx ⊢
    by_cases hxn : x < n
    · obtain ⟨h0, h1⟩ := hbd2_base x hxn
      rw [h0, h1, hs3_pre _ (by omega), hs3_pre _ (by omega),
        (hsrc_s1 x hxn).2.2.1, (hsrc_s1 x hxn).2.2.2]
      exact ⟨(hsrc_lt x hxn).2.2.1, (hsrc_lt x hxn).2.2.2⟩
    · let t := (x - n) / 2
      have ht : t < q := by omega
      obtain ⟨hq0, hq1, hq2, hq3⟩ := hbd2_q t ht
      have hqa3 : s3.mem (b + 11 * n + t) = s1.mem (b + 11 * n + t) := hs3_pre _ (by omega)
      have hqb3 : s3.mem (b + 12 * n + t) = s1.mem (b + 12 * n + t) := hs3_pre _ (by omega)
      obtain ⟨ha_lt, hb_lt⟩ := hq_lt_n t ht
      by_cases hev : (x - n) % 2 = 0
      · have hx_eq : x = n + 2 * t := by omega
        rw [hx_eq, hq0, hq1, hqa3, hqb3, hs3_pre _ (by omega), hs3_pre _ (by omega),
          (hsrc_s1 _ hb_lt).2.2.1, (hsrc_s1 _ ha_lt).2.2.2]
        exact ⟨(hsrc_lt _ hb_lt).2.2.1, (hsrc_lt _ ha_lt).2.2.2⟩
      · have hx_eq : x = n + 2 * t + 1 := by omega
        rw [hx_eq, hq2, hq3, hqa3, hqb3, hs3_pre _ (by omega), hs3_pre _ (by omega),
          (hsrc_s1 _ ha_lt).2.2.1, (hsrc_s1 _ hb_lt).2.2.2]
        exact ⟨(hsrc_lt _ ha_lt).2.2.1, (hsrc_lt _ hb_lt).2.2.2⟩
  obtain ⟨hv_lu2, hs5_fr_eq, hs5_frame, hlu2_res, hc_lu2⟩ :=
    lookup2Prog_spec (w := w) lu2Args hlu2v hs4_wf
      (hfit.of_le (by dsimp only [lu2Args]; omega)) (hfit.of_le (by dsimp only [lu2Args]; omega))
      (hfit.of_le (by dsimp only [lu2Args]; omega))
  dsimp only [lu2Args] at hs5_frame hlu2_res hc_lu2
  let s5 := (Memory.spec 0).clientState s4 (lookup2Prog lu2Args)
  have hs5_wf : Memory.WellFormed w s5 := wellFormed_clientState _ hs4_wf hv_lu2
  have hs5_fr : s5.frontier = s.frontier := by rw [hs5_fr_eq, hs4_fr]
  have hs5_md_le : ∀ k < 2 * q, s5.mem (b + 28 * n + k) ≤ n := by
    intro k hk
    cases hval : s5.mem (b + 28 * n + k) with
    | zero => exact Nat.zero_le _
    | succ p => have := ((hlu2_res k hk).2 p hval).1; omega
  have he0v : EmitStage0Valid
      ⟨b + 11 * n, b + 12 * n, b + 26 * n, b + 28 * n, b + 9 * n, b + 30 * n, n, q⟩ s5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      hs5_md_le⟩ <;> (dsimp only; omega)
  have he1v : EmitStage1Valid
      ⟨b + 11 * n, b + 12 * n, b + 26 * n, b + 28 * n, b + 30 * n, q⟩ s5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
      <;> (dsimp only; omega)
  refine ⟨hgpv, hbd1v, hlu1v, hbd2v, hlu2v, he0v, he1v, hq_le, hni_le, hnj_ge, hdone_or, hs5_fr,
    ?_, ?_, ?_, ?_, hs5_wf, ?_⟩
  · intro a ha
    rw [hs5_frame a (by omega) (by omega) (by omega) (by omega) (by omega),
      hm_bd2.2 a (by omega) (by omega), hs3_pre a (by omega), hm_gp.2 a (by omega) (by omega)]
  · intro a ha hne1 hne2
    rw [hs5_frame a (by omega) (by omega) (by omega) (by omega) (by omega),
      hm_bd2.2 a (by omega) (by omega),
      hs3_frame a (by omega) (by omega) (by omega) (by omega) (by omega),
      hm_bd1.2 a (by omega) (by omega), hm_gp.2 a (by omega) (by omega)]
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [hs5_frame _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hm_bd2.2 _ (by omega) (by omega), hs3_pre _ (by omega)]
    · rw [hs5_frame _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hm_bd2.2 _ (by omega) (by omega), hs3_pre _ (by omega)]
  · intro k hk
    rw [hs5_frame _ (by omega) (by omega) (by omega) (by omega) (by omega),
      hm_bd2.2 _ (by omega) (by omega)]
  · have h1 : memoryCost (genPairsProg gpArgs) s ≤ 12 * n := hc_gp
    have h2 : memoryCost (buildDualQueriesProg bd1Args) s1 ≤ 4 * n + 10 * q := hc_bd1
    have h3 : memoryCost (lookup2Prog lu1Args) s2 ≤ 37 * n + 31 * (2 * q) + 4 := hc_lu1
    have h4 : memoryCost (buildDualQueriesProg bd2Args) s3 ≤ 4 * n + 10 * q := hc_bd2
    have h5 : memoryCost (lookup2Prog lu2Args) s4 ≤ 37 * n + 31 * (2 * q) + 4 := hc_lu2
    change memoryCost (genPairsProg gpArgs) s +
      memoryCost (buildDualQueriesProg bd1Args) s1 +
      memoryCost (lookup2Prog lu1Args) s2 +
      memoryCost (buildDualQueriesProg bd2Args) s3 +
      memoryCost (lookup2Prog lu2Args) s4 ≤ 240 * n + 12
    omega

/-! ### Frontier-Bounded Realization Certificates -/

/-- Frontier-bounded Word-RAM realization certificate for `squaresInitProg`. -/
theorem squaresInitProg_realizesBounded :
    RealizesBounded .exact squaresInitProg WordEncoding.encode WordEncoding.encode
      SquaresInitSafe (fun _ _ ↦ 0) := by
  have hraw := fillRawSquaresProg_realizesBounded
  have hcmp := compressProg_realizesBounded
  have hrt := intRootProg_realizesBounded
  have hio := initIotaProg_realizesBounded
  have hsb2 := sortBy2KeysProg_realizesBounded
  have hmr := markRunsProg_realizesBounded
  unfold squaresInitProg
  realize
  all_goals
    obtain ⟨hfr_in, hfit, hinF⟩ := h
    try (dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd,
      sqIsShort, sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD,
      sqOutBuf, sqKeyPtrs, sqMetaM, sqAllocSz] at hfit ⊢; exact hfit.of_le (by omega))
    try exact hfr_in
    try (intro i hi
         have hno0 : ¬ (Block.mk s.frontier (sqAllocSz (s.mem 1))).Owns (2 + 2 * i) := by
           simp only [Block.Owns]; omega
         have hno1 : ¬ (Block.mk s.frontier (sqAllocSz (s.mem 1))).Owns (2 + 2 * i + 1) := by
           simp only [Block.Owns]; omega
         simp only [clear_of_not_owns hno0, clear_of_not_owns hno1]
         exact hinF i hi)
  all_goals
    let px : ℕ → ℤ := fun i ↦ if hi : i < s.mem 1 then Classical.choose (hinF i hi).1 else 0
    let py : ℕ → ℤ := fun i ↦
      if hi : i < s.mem 1 then Classical.choose (Classical.choose_spec (hinF i hi).1) else 0
    have hxy : ∀ i < s.mem 1, s.mem (2 + 2 * i) = Signed.encode (px i) ∧
        s.mem (2 + 2 * i + 1) = Signed.encode (py i) := fun i hi ↦ by
      simp only [px, py, hi, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hinF i hi).1)
    have hxyF : ∀ i < s.mem 1, Fits w (Signed.encode (px i) + Signed.encode (py i) + 3) :=
      fun i hi ↦ by rw [← (hxy i hi).1, ← (hxy i hi).2]; exact (hinF i hi).2
    have hch := sqInit_phases px py (by assumption) hfr_in
      (hfit.of_le (by dsimp only [sqAllocSz]; omega)) hxy hxyF hmem
    first
    | exact hch.1
    | exact hch.2.1
    | exact hch.2.2.1
    | exact hch.2.2.2.1
    | exact hch.2.2.2.2.1
    | exact hch.2.2.2.2.2.1

private theorem squaresTransitionProg_realizesBounded :
    RealizesBounded .exact squaresTransitionProg WordEncoding.encode WordEncoding.encode
      (fun w bn s ↦
        let b := bn.1; let n := bn.2
        0 < n ∧ b + sqAllocSz n ≤ s.frontier ∧ Fits w (b + sqAllocSz n + 40) ∧
        (∀ p < n, s.mem (sqLblX b n + p) < n ∧ s.mem (sqLblY b n + p) < n))
      (fun _ _ ↦ 0) := by
  have hfz := filterZeroProg_realizesBounded
  have hsb2 := sortBy2KeysProg_realizesBounded
  have hmr := markRunsProg_realizesBounded
  unfold squaresTransitionProg
  realize
  all_goals
    obtain ⟨hn, hfr, hfit, hlbl⟩ := h
    dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd, sqIsShort,
      sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD, sqOutBuf,
      sqKeyPtrs, sqMetaM, sqAllocSz] at hfr hfit hlbl ⊢
    try exact hfit.of_le (by omega)
  all_goals
    obtain ⟨hv_fz, hm_fz, hm_le, hfz_inc, hfz_mem, _, _⟩ :=
      filterZeroProg_spec (w := w) (s := s) ⟨d.1 + 9 * d.2, d.1 + 8 * d.2, d.2⟩
        (by dsimp only; omega) (by dsimp only; omega) (Or.inr (by dsimp only; omega))
        (hfit.of_le (by dsimp only; omega))
    dsimp only at hm_fz hm_le hfz_inc hfz_mem
    let m := (Memory.spec 0).clientResult s (filterZeroProg ⟨d.1 + 9 * d.2, d.1 + 8 * d.2, d.2⟩)
    let s1 := (Memory.spec 0).clientState s (filterZeroProg ⟨d.1 + 9 * d.2, d.1 + 8 * d.2, d.2⟩)
    let s2 : Memory.State := ⟨Function.update s1.mem (d.1 + 38 * d.2 + 5) m, s1.frontier⟩
    have hm_le' : m ≤ d.2 := hm_le
    have hs1_wf : Memory.WellFormed w s1 := wellFormed_clientState _ hmem hv_fz
    have hs1_fr : s1.frontier = s.frontier := hm_fz.1
    have hsb2v : SortBy2KeysValid
        ⟨d.1 + 8 * d.2, d.1 + 22 * d.2, d.1 + 25 * d.2, d.1 + 38 * d.2 + 1,
         d.1 + 5 * d.2, d.1 + 4 * d.2, m, d.2⟩ s2 := by
      dsimp only [s2]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
        Or.inr (by dsimp only; omega), Or.inr (by dsimp only; omega), Or.inr (by dsimp only; omega),
        Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
        Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
        Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
        fun i hi' ↦ ?_, fun v hv' ↦ ?_⟩
      · dsimp only at hi' ⊢
        simp only [Function.update_of_ne (by omega : d.1 + 8 * d.2 + i ≠ d.1 + 38 * d.2 + 5)]
        exact (hfz_mem i hi').1
      · dsimp only at hv' ⊢
        simp only [Function.update_of_ne (by omega : d.1 + 5 * d.2 + v ≠ d.1 + 38 * d.2 + 5),
          Function.update_of_ne (by omega : d.1 + 4 * d.2 + v ≠ d.1 + 38 * d.2 + 5)]
        rw [hm_fz.2 _ (by omega), hm_fz.2 _ (by omega)]
        exact ⟨(hlbl v hv').2, (hlbl v hv').1⟩
    first
    | exact hfit.of_le (by omega)
    | exact hsb2v
    | (have hs2_wf : Memory.WellFormed w s2 :=
         ⟨by rw [show s2.frontier = s.frontier from hs1_fr]; exact hmem.1, fun a ↦ by
           by_cases ha : a = d.1 + 38 * d.2 + 5
           · subst ha; simpa [s2] using hfit.of_le (by omega)
           · simp only [s2, Function.update_of_ne ha]; exact hs1_wf.2 a⟩
       obtain ⟨_, hfr3, _, ⟨σ, hσ_eq, _⟩, _⟩ :=
         sortBy2KeysProg_spec (w := w)
           ⟨d.1 + 8 * d.2, d.1 + 22 * d.2, d.1 + 25 * d.2, d.1 + 38 * d.2 + 1,
            d.1 + 5 * d.2, d.1 + 4 * d.2, m, d.2⟩ hsb2v hs2_wf
           (hfit.of_le (by dsimp only; omega)) (hfit.of_le (by dsimp only; omega))
           (hfit.of_le (by dsimp only; omega))
       have hfr3' : ((Memory.spec 0).clientState s2
           (sortBy2KeysProg
             ⟨d.1 + 8 * d.2, d.1 + 22 * d.2, d.1 + 25 * d.2, d.1 + 38 * d.2 + 1,
              d.1 + 5 * d.2, d.1 + 4 * d.2, m, d.2⟩)).frontier = s.frontier :=
         hfr3.trans hs1_fr
       refine ⟨by dsimp only; rw [hfr3']; omega, by dsimp only; rw [hfr3']; omega,
         by dsimp only; rw [hfr3']; omega, by dsimp only; rw [hfr3']; omega,
         Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
         Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
         Or.inr (by dsimp only; omega), fun i hi' ↦ ?_, fun i hi' j hj' heq ↦ ?_⟩
       · dsimp only at hi' ⊢
         have h1 := hσ_eq ⟨i, hi'⟩
         dsimp only at h1
         have hσi : (σ ⟨i, hi'⟩).1 < m := (σ ⟨i, hi'⟩).2
         rw [h1]
         simp only [s2, Function.update_of_ne (by omega :
           d.1 + 8 * d.2 + (σ ⟨i, hi'⟩).1 ≠ d.1 + 38 * d.2 + 5)]
         exact (hfz_mem (σ ⟨i, hi'⟩).1 hσi).1
       · dsimp only at hi' hj' heq ⊢
         have h1 := hσ_eq ⟨i, hi'⟩
         have h2 := hσ_eq ⟨j, hj'⟩
         dsimp only at h1 h2
         have hσi : (σ ⟨i, hi'⟩).1 < m := (σ ⟨i, hi'⟩).2
         have hσj : (σ ⟨j, hj'⟩).1 < m := (σ ⟨j, hj'⟩).2
         rw [h1, h2] at heq
         simp only [s2, Function.update_of_ne (by omega :
           d.1 + 8 * d.2 + (σ ⟨i, hi'⟩).1 ≠ d.1 + 38 * d.2 + 5),
           Function.update_of_ne (by omega :
           d.1 + 8 * d.2 + (σ ⟨j, hj'⟩).1 ≠ d.1 + 38 * d.2 + 5)] at heq
         dsimp only [s1] at heq
         have hσ_eq_ij : σ ⟨i, hi'⟩ = σ ⟨j, hj'⟩ := by
           rcases lt_trichotomy (σ ⟨i, hi'⟩).1 (σ ⟨j, hj'⟩).1 with hlt | he | hgt
           · have := hfz_inc (σ ⟨i, hi'⟩).1 hσi (σ ⟨j, hj'⟩).1 hσj hlt; omega
           · exact Fin.ext he
           · have := hfz_inc (σ ⟨j, hj'⟩).1 hσj (σ ⟨i, hi'⟩).1 hσi hgt; omega
         exact congrArg Fin.val (σ.injective hσ_eq_ij))

private theorem squaresStepStage0Prog_realizesBounded :
    RealizesBounded .exact squaresStepStage0Prog WordEncoding.encode WordEncoding.encode
      (fun w c s ↦ c.stage = 0 ∧ SquaresStepSafe w c s) (fun _ _ ↦ 0) := by
  have hgp := genPairsProg_realizesBounded
  have hbd := buildDualQueriesProg_realizesBounded
  have hlu := lookup2Prog_realizesBounded
  have he0 := emitStage0Prog_realizesBounded
  have htr := squaresTransitionProg_realizesBounded
  unfold squaresStepStage0Prog
  realize
  all_goals
    obtain ⟨hstage, hn, hfr, hfit, hlbl, hst⟩ := h
    simp only [hstage, ↓reduceIte] at hst
    try (dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd,
      sqIsShort, sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD,
      sqOutBuf, sqKeyPtrs, sqMetaM, sqAllocSz] at hfr hfit ⊢; exact hfit.of_le (by omega))
    try exact hn
  all_goals
    obtain ⟨hi, hij, hord, hre⟩ := hst
    have hch := sqStep_lookup_phases d.base d.n d.n d.idxI d.idxJ
      (sqLblY d.base d.n) (sqLblS d.base d.n) (sqLblY d.base d.n) (sqLblD d.base d.n)
      hn le_rfl hi hij hfr (hfit.of_le (by dsimp only [sqAllocSz]; omega))
      ⟨by dsimp only [sqLblY, sqOrd]; omega, by dsimp only [sqLblY]; omega,
       by dsimp only [sqLblS, sqOrd]; omega, by dsimp only [sqLblS]; omega,
       by dsimp only [sqLblY, sqOrd]; omega, by dsimp only [sqLblY]; omega,
       by dsimp only [sqLblD, sqOrd]; omega, by dsimp only [sqLblD]; omega⟩
      (fun p hp ↦ ⟨(hlbl p hp).2.1, (hlbl p hp).2.2.1, (hlbl p hp).2.1, (hlbl p hp).2.2.2⟩)
      hord hre hmem
    have hq_le := hch.2.2.2.2.2.2.2.1
    first
    | exact hch.1
    | exact hch.2.1
    | exact hch.2.2.1
    | exact hch.2.2.2.1
    | exact hch.2.2.2.2.1
    | exact hch.2.2.2.2.2.1
    | (dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd,
        sqIsShort, sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD,
        sqOutBuf, sqKeyPtrs, sqMetaM, sqAllocSz] at hfit hq_le ⊢; exact hfit.of_le (by omega))
    | (obtain ⟨_, hm_e0, _, _⟩ :=
         emitStage0Prog_spec (w := w) _ hch.2.2.2.2.2.1 hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
           (hfit.of_le (by dsimp only [sqAllocSz] at hfit ⊢; dsimp only [sqRawX, sqOrd, sqRunEnd,
             sqQA, sqQB] at hq_le ⊢; omega))
       first
       | (rw [hm_e0.1, hch.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfr)
       | (intro p hp
          dsimp only [sqLblX, sqLblY, sqQA, sqOutBuf] at hm_e0 ⊢
          rw [hm_e0.2 _ (by omega),
            hch.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (by dsimp only [sqQA]; omega),
            hm_e0.2 _ (by omega),
            hch.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (by dsimp only [sqQA]; omega)]
          exact ⟨(hlbl p hp).1, (hlbl p hp).2.1⟩))

private theorem squaresStepStage1Prog_realizesBounded :
    RealizesBounded .exact squaresStepStage1Prog WordEncoding.encode WordEncoding.encode
      (fun w c s ↦ c.stage ≠ 0 ∧ SquaresStepSafe w c s) (fun _ _ ↦ 0) := by
  have hgp := genPairsProg_realizesBounded
  have hbd := buildDualQueriesProg_realizesBounded
  have hlu := lookup2Prog_realizesBounded
  have he1 := emitStage1Prog_realizesBounded
  unfold squaresStepStage1Prog
  realize
  all_goals
    obtain ⟨hstage, hn, hfr, hfit, hlbl, hst⟩ := h
    simp only [hstage, ↓reduceIte] at hst
    try (dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd,
      sqIsShort, sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD,
      sqOutBuf, sqKeyPtrs, sqMetaM, sqAllocSz] at hfr hfit ⊢; exact hfit.of_le (by omega))
  all_goals
    obtain ⟨hm, hi, hij, hord, hre⟩ := hst
    have hch := sqStep_lookup_phases d.base d.n (s.mem (sqMetaM d.base d.n)) d.idxI d.idxJ
      (sqLblX d.base d.n) (sqLblS d.base d.n) (sqLblX d.base d.n) (sqLblD d.base d.n)
      hn hm hi hij hfr (hfit.of_le (by dsimp only [sqAllocSz]; omega))
      ⟨by dsimp only [sqLblX, sqOrd]; omega, by dsimp only [sqLblX]; omega,
       by dsimp only [sqLblS, sqOrd]; omega, by dsimp only [sqLblS]; omega,
       by dsimp only [sqLblX, sqOrd]; omega, by dsimp only [sqLblX]; omega,
       by dsimp only [sqLblD, sqOrd]; omega, by dsimp only [sqLblD]; omega⟩
      (fun p hp ↦ ⟨(hlbl p hp).1, (hlbl p hp).2.2.1, (hlbl p hp).1, (hlbl p hp).2.2.2⟩)
      hord hre hmem
    have hq_le := hch.2.2.2.2.2.2.2.1
    first
    | exact hch.1
    | exact hch.2.1
    | exact hch.2.2.1
    | exact hch.2.2.2.1
    | exact hch.2.2.2.2.1
    | (dsimp only [sqRawX, sqRawY, sqRawS, sqRawD, sqLblX, sqLblY, sqLblS, sqLblD, sqOrd,
        sqIsShort, sqRunEnd, sqQA, sqQB, sqKey0, sqKey1, sqArr, sqTmp, sqCnt, sqMatchS, sqMatchD,
        sqOutBuf, sqKeyPtrs, sqMetaM, sqAllocSz] at hfit hq_le hm ⊢; exact hfit.of_le (by omega))

/-- Frontier-bounded Word-RAM realization certificate for `squaresStepProg`. -/
theorem squaresStepProg_realizesBounded :
    RealizesBounded .exact squaresStepProg WordEncoding.encode WordEncoding.encode
      SquaresStepSafe (fun _ _ ↦ 0) := by
  have hs0 := squaresStepStage0Prog_realizesBounded
  have hs1 := squaresStepStage1Prog_realizesBounded
  unfold squaresStepProg
  realize
  · exact hc
  · exact h
  · exact hc
  · exact h

end Papers.arxiv_2112_14980

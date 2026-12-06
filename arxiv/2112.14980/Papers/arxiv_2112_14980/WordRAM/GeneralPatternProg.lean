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

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternEmit
public import Papers.arxiv_2112_14980.WordRAM.GeneralPattern1DProg

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Streaming Word-RAM Programs and Realization Certificates

This module assembles the deterministic streaming Word-RAM initialization program (`patInitProg`)
and batch-step program (`patStepProg`) for Theorem 3.2 (`main.tex:99–101, 294–296`) in dimension
`d ≥ 2`, together with their `RealizesBounded` Word-RAM realization certificates (`work = 0` on
every batch step; single `O_Q(n)` workspace allocation during initialization).

## Main definitions

* `PatCursor`: 10-word register cursor
  `(done, outBuf, base, n, root, stage, thresh, needSetup, idxI, idxJ)`.
* `patInitProg`: allocates `patAllocSz d e n`, compresses all `(2 + e) * d` linear functionals,
  computes `root = intRoot d n`, radix-sorts `ord` by `(σ_d, …, σ_1)`, and precomputes all `d`
  heavy-flat membership tables `patIsHeavy[0..d-1]`.
* `patStageSetupProg`: `O_d(n)` stage initializer (`needSetup = 1`) computing `flatEnd`, `heavyRep`,
  `gEnd` (masked by `patIsHeavy[stage]` for `stage < d` or constant `n` for `stage = d`),
  `nextHeavy`, and the initial `idxJ`.
* `patBatchProg`, `patStepProg`: `O_Q(n)` batch step generating up to `n` heavy-flat pairs,
  resolving `p₁`, `p₀`, simplex vertices `p₂..p_d`, and extra points `q_0..q_{e-1}`, and emitting
  surviving tuples into `patOut`.
* `PatInitSafe`, `PatStepSafe`: structural Word-RAM safety preconditions.

## Main results

* `succ_intRoot_pow_pred_le`: `(intRoot d n + 1) ^ (d - 1) ≤ 2 ^ d * n + 1`.
* `patInitProg_realizesBounded`, `patStepProg_realizesBounded`: exact frontier-bounded Word-RAM
  realization certificates compiling directly into `StreamingEnumerator.ofRealizesBounded`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Threshold Word-Size Bound and 10-Word Streaming Cursor -/

/-- The largest stage threshold `(intRoot d n + 1) ^ (d - 1)` is linear in `n`:
`(intRoot d n + 1) ^ (d - 1) ≤ 2 ^ d * n + 1`, so all stage thresholds fit in `O_d(log n)` bits. -/
theorem succ_intRoot_pow_pred_le (d n : ℕ) (hd : 1 ≤ d) :
    (intRoot d n + 1) ^ (d - 1) ≤ 2 ^ d * n + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hr0 : intRoot d 0 = 0 := by
      have h1 := intRoot_pow_le (n := 0) hd
      by_contra h
      have hpos : 0 < (intRoot d 0) ^ d := Nat.pow_pos (Nat.pos_of_ne_zero h)
      omega
    rw [hr0]; simp
  · have hr1 : 1 ≤ intRoot d n := by
      have h2 := lt_intRoot_succ_pow (n := n) hd
      by_contra h
      have h0 : intRoot d n = 0 := by omega
      rw [h0] at h2; simp at h2; omega
    have hle2 : intRoot d n + 1 ≤ 2 * intRoot d n := by omega
    calc (intRoot d n + 1) ^ (d - 1)
        ≤ (2 * intRoot d n) ^ (d - 1) := Nat.pow_le_pow_left hle2 _
      _ = 2 ^ (d - 1) * (intRoot d n) ^ (d - 1) := Nat.mul_pow _ _ _
      _ ≤ 2 ^ d * (intRoot d n) ^ d :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right hr1 (by omega))
      _ ≤ 2 ^ d * n := Nat.mul_le_mul_left _ (intRoot_pow_le hd)
      _ ≤ 2 ^ d * n + 1 := Nat.le_succ _

/-- Streaming cursor for `patInitProg` / `patStepProg` with `done` at register `0` and
`outBuf` at register `1`. -/
structure PatCursor where
  /-- Termination flag (`1` when all stages finish). -/ done : ℕ
  /-- Output batch buffer base address (`patOut base d e n`). -/ outBuf : ℕ
  /-- Base address of the single allocated `O_Q(n)`-word workspace. -/ base : ℕ
  /-- Number of input points `n`. -/ n : ℕ
  /-- Precomputed integer `d`-th root `⌊n^(1/d)⌋`. -/ root : ℕ
  /-- Current stage index `k ∈ {1, …, d}`. -/ stage : ℕ
  /-- Current stage flat-size threshold `(root + 1)^(stage - 1)`. -/ thresh : ℕ
  /-- `1` if the current stage still needs setup, `0` during batch streaming. -/ needSetup : ℕ
  /-- Current outer heavy-pair row index `idxI`. -/ idxI : ℕ
  /-- Current inner heavy-pair index `idxJ`. -/ idxJ : ℕ

/-- Word-encoding equivalence for `PatCursor`. -/
@[expose] def PatCursor.equiv :
    PatCursor ≃ ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))))) where
  toFun c := (c.done, (c.outBuf, (c.base, (c.n, (c.root,
    (c.stage, (c.thresh, (c.needSetup, (c.idxI, c.idxJ)))))))))
  invFun := fun (d, (o, (b, (n, (r, (st, (th, (ns, (i, j))))))))) ↦
    ⟨d, o, b, n, r, st, th, ns, i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PatCursor := .ofEquiv PatCursor.equiv

theorem patCursor_width : WordEncoding.width PatCursor = 10 := rfl

theorem patCursor_encode_zero (c : PatCursor) :
    WordEncoding.encode c ⟨0, by decide⟩ = c.done := rfl

theorem patCursor_encode_one (c : PatCursor) :
    WordEncoding.encode c ⟨1, by decide⟩ = c.outBuf := rfl

/-! ### Initialization, Stage Setup, and Batch Step Programs -/

/-- One-time `O_Q(n log n)`-time, `O_Q(n)`-space initialization for `d ≥ 2` scaled-copy
enumeration. -/
@[expose] def patInitProg (d e : ℕ) (funcs : List (List (ℕ × ℤ))) (_ : Unit) :
    Memory.Prog PatCursor := do
  let n ← Memory.read 1
  let b ← Memory.alloc (patAllocSz d e n)
  if n < d + 1 then
    Memory.write (patOut b d e n) 0
    pure ⟨1, patOut b d e n, b, n, 0, 1, 1, 1, 0, 0⟩
  else
    compressAllFuncsProg funcs ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩
    let root ← intRootProg ⟨d, n⟩
    initIotaProg ⟨patOrd b n, n⟩
    writePrefixKeyPtrsProg d e (b, n)
    radixSortMultiProg
      ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩
    precomputeHeavyProg d e ((b, n), root)
    Memory.write (patOut b d e n) 0
    pure ⟨0, patOut b d e n, b, n, root, 1, 1, 1, 0, 0⟩

/-- `O_d(n)`-time, zero-allocation stage setup (`needSetup = 1`) for Stage `c.stage ∈ {1, …, d}`. -/
@[expose] def patStageSetupProg (d e : ℕ) (c : PatCursor) : Memory.Prog PatCursor := do
  let b := c.base
  let n := c.n
  writePrefixKeyPtrsProg d e (b, n)
  markFlatRunsProg ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n,
    patHeavyRep b d e n, patFlatEnd b d e n, d - c.stage + 1, n, c.thresh⟩
  if c.stage < d then
    markFlatRunsProg ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n,
      patDummyRep b d e n, patGEnd b d e n, d - c.stage, n, 1⟩
    maskHeavyEndProg ⟨patOrd b n, patIsHeavy b d e n c.stage, patGEnd b d e n, n⟩
  else
    fillConstProg ⟨patGEnd b d e n, n, n⟩
  buildNextHeavyProg ⟨patHeavyRep b d e n, patNextHeavy b d e n, n⟩
  let fe0 ← Memory.read (patFlatEnd b d e n)
  let j0 ← Memory.read (patNextHeavy b d e n + fe0)
  Memory.write (patOut b d e n) 0
  pure ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, 0, j0⟩

/-- Inner lookup and emission sequence for a single batch of `q` heavy pairs. -/
@[expose] def patBatchWorkProg (d e : ℕ) (extraAR : List (ℕ × ℕ)) (args : PatBatchStageArgs) :
    Memory.Prog Unit := do
  lookupP1Prog d e args
  lookupP0Prog d e ⟨args.b, args.n, args.q⟩
  lookupSimplexVertsProg d e ⟨args.b, args.n, args.q⟩
  lookupExtrasProg d e extraAR ⟨args.b, args.n, args.q⟩
  emitPatBatchProg d e args

/-- `O_Q(n)`-time, zero-allocation batch step (`needSetup = 0`) emitting up to `n` candidate pairs
from Stage `c.stage`. -/
@[expose] def patBatchProg (d e : ℕ) (extraAR : List (ℕ × ℕ)) (c : PatCursor) :
    Memory.Prog PatCursor := do
  let b := c.base
  let n := c.n
  let gen ← genHeavyPairsProg
    ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
     patQU b d e n, patQW b d e n, n, n, c.idxI, c.idxJ⟩
  let nextI := gen.1
  let nextJ := gen.2.1
  let q := gen.2.2
  patBatchWorkProg d e extraAR ⟨b, n, q, c.stage⟩
  if nextI < n then
    pure ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩
  else if c.stage < d then
    pure ⟨0, patOut b d e n, b, n, c.root, c.stage + 1, c.thresh * (c.root + 1), 1, 0, 0⟩
  else
    pure ⟨1, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩

/-- Unified streaming step program dispatching stage setup vs. batch enumeration. -/
@[expose] def patStepProg (d e : ℕ) (extraAR : List (ℕ × ℕ)) (c : PatCursor) :
    Memory.Prog PatCursor :=
  if c.needSetup = 1 then patStageSetupProg d e c else patBatchProg d e extraAR c

theorem patInitProg_eq (d e : ℕ) (funcs : List (List (ℕ × ℤ))) :
    patInitProg d e funcs () = (do
      let n ← Memory.read 1
      let b ← Memory.alloc (patAllocSz d e n)
      if n < d + 1 then
        Memory.write (patOut b d e n) 0
        pure ⟨1, patOut b d e n, b, n, 0, 1, 1, 1, 0, 0⟩
      else
        compressAllFuncsProg funcs ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩
        let root ← intRootProg ⟨d, n⟩
        initIotaProg ⟨patOrd b n, n⟩
        writePrefixKeyPtrsProg d e (b, n)
        radixSortMultiProg
          ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩
        precomputeHeavyProg d e ((b, n), root)
        Memory.write (patOut b d e n) 0
        pure ⟨0, patOut b d e n, b, n, root, 1, 1, 1, 0, 0⟩) := rfl

theorem patStageSetupProg_eq (d e : ℕ) (c : PatCursor) :
    patStageSetupProg d e c = (do
      let b := c.base
      let n := c.n
      writePrefixKeyPtrsProg d e (b, n)
      markFlatRunsProg ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n,
        patHeavyRep b d e n, patFlatEnd b d e n, d - c.stage + 1, n, c.thresh⟩
      if c.stage < d then
        markFlatRunsProg ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n,
          patDummyRep b d e n, patGEnd b d e n, d - c.stage, n, 1⟩
        maskHeavyEndProg ⟨patOrd b n, patIsHeavy b d e n c.stage, patGEnd b d e n, n⟩
      else
        fillConstProg ⟨patGEnd b d e n, n, n⟩
      buildNextHeavyProg ⟨patHeavyRep b d e n, patNextHeavy b d e n, n⟩
      let fe0 ← Memory.read (patFlatEnd b d e n)
      let j0 ← Memory.read (patNextHeavy b d e n + fe0)
      Memory.write (patOut b d e n) 0
      pure ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, 0, j0⟩) := rfl

theorem patBatchWorkProg_eq (d e : ℕ) (extraAR : List (ℕ × ℕ)) (args : PatBatchStageArgs) :
    patBatchWorkProg d e extraAR args = (do
      lookupP1Prog d e args
      lookupP0Prog d e ⟨args.b, args.n, args.q⟩
      lookupSimplexVertsProg d e ⟨args.b, args.n, args.q⟩
      lookupExtrasProg d e extraAR ⟨args.b, args.n, args.q⟩
      emitPatBatchProg d e args) := rfl

theorem patBatchProg_eq (d e : ℕ) (extraAR : List (ℕ × ℕ)) (c : PatCursor) :
    patBatchProg d e extraAR c = (do
      let b := c.base
      let n := c.n
      let gen ← genHeavyPairsProg
        ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
         patQU b d e n, patQW b d e n, n, n, c.idxI, c.idxJ⟩
      let nextI := gen.1
      let nextJ := gen.2.1
      let q := gen.2.2
      patBatchWorkProg d e extraAR ⟨b, n, q, c.stage⟩
      if nextI < n then
        pure ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩
      else if c.stage < d then
        pure ⟨0, patOut b d e n, b, n, c.root, c.stage + 1, c.thresh * (c.root + 1), 1, 0, 0⟩
      else
        pure ⟨1, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩) := rfl

theorem patStepProg_setup (d e : ℕ) (extraAR : List (ℕ × ℕ)) {c : PatCursor}
    (h : c.needSetup = 1) :
    patStepProg d e extraAR c = patStageSetupProg d e c := by
  simp [patStepProg, h]

theorem patStepProg_batch (d e : ℕ) (extraAR : List (ℕ × ℕ)) {c : PatCursor}
    (h : c.needSetup ≠ 1) :
    patStepProg d e extraAR c = patBatchProg d e extraAR c := by
  simp [patStepProg, h]

/-! ### Structural Safety Preconditions -/

/-- Structural Word-RAM safety precondition for `patInitProg`. -/
@[expose] def PatInitSafe (d e : ℕ) (funcs : List (List (ℕ × ℤ))) (w : ℕ) (_ : Unit)
    (s : Memory.State) : Prop :=
  let n := s.mem 1
  2 ≤ d ∧
  funcs.length = patNumFuncs d e ∧
  (∀ f ∈ funcs, ∀ jc ∈ f, jc.1 < d) ∧
  2 + d * n ≤ s.frontier ∧
  Fits w (s.frontier + patAllocSz d e n + 40) ∧
  Fits w (2 ^ d * n + 4) ∧
  ∃ M : ℕ,
    Fits w (2 * (maxLinCombMag funcs * (M + 1)) + 4) ∧
    (∀ a < 2 + d * n, 2 ≤ a → s.mem a ≠ 1 ∧ s.mem a / 2 ≤ M)

/-- Structural Word-RAM safety precondition for `patStepProg`. -/
@[expose] def PatStepSafe (d e : ℕ) (w : ℕ) (c : PatCursor) (s : Memory.State) : Prop :=
  let b := c.base
  let n := c.n
  2 ≤ d ∧
  d + 1 ≤ n ∧
  1 ≤ c.stage ∧ c.stage ≤ d ∧
  c.thresh = (c.root + 1) ^ (c.stage - 1) ∧
  Fits w ((c.root + 1) ^ (d - 1)) ∧
  Fits w (c.root + 1) ∧
  PatLblsBounded b d e n s ∧
  Fits w (b + patAllocSz d e n + 40) ∧
  (∀ i < n, s.mem (patOrd b n + i) < n) ∧
  (∀ i < n, ∀ j < n, s.mem (patOrd b n + i) = s.mem (patOrd b n + j) → i = j) ∧
  (c.needSetup = 1 ∨
    (∃ isRep : ℕ → ℕ, GenHeavyPairsValid
      ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
       patQU b d e n, patQW b d e n, n, n, c.idxI, c.idxJ⟩ isRep s))

/-! ### Arithmetic & Framing Helpers for Realization Certificates -/

private def decodeSignedNat (u : ℕ) : ℤ :=
  if u % 2 = 0 then (u / 2 : ℕ) else -((u / 2 : ℕ) : ℤ)

private theorem signed_encode_decodeSignedNat {u : ℕ} (hu : u ≠ 1) :
    Signed.encode (decodeSignedNat u) = u := by
  unfold decodeSignedNat Signed.encode
  by_cases h0 : u % 2 = 0
  · simp only [h0, ↓reduceIte]; split_ifs <;> omega
  · simp only [h0, ↓reduceIte]
    have hneg : -((u / 2 : ℕ) : ℤ) < 0 := by omega
    simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega

private theorem natAbs_decodeSignedNat (u : ℕ) : (decodeSignedNat u).natAbs = u / 2 := by
  unfold decodeSignedNat
  by_cases h0 : u % 2 = 0
  · simp only [h0, ↓reduceIte, Int.natAbs_natCast]
  · simp only [h0, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

private theorem evalLinComb_natAbs_le {d M : ℕ} (f : List (ℕ × ℤ)) (p : Fin d → ℤ)
    (hM : ∀ j : Fin d, (p j).natAbs ≤ M) :
    (evalLinComb f p).natAbs ≤ evalLinCombMag f * M := by
  induction f with
  | nil => simp [evalLinComb_nil, evalLinCombMag_nil]
  | cons jc rest ih =>
    rcases jc with ⟨j, c⟩
    simp only [evalLinComb_cons, evalLinCombMag_cons, Nat.add_mul]
    have h1 := Int.natAbs_add_le (if hj : j < d then c * p ⟨j, hj⟩ else 0) (evalLinComb rest p)
    have h2 : (if hj : j < d then c * p ⟨j, hj⟩ else 0).natAbs ≤ c.natAbs * M := by
      split_ifs with hj
      · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hM ⟨j, hj⟩)
      · simp
    omega

private theorem evalLinCombMag_le_max {f : List (ℕ × ℤ)} {fs : List (List (ℕ × ℤ))} (hf : f ∈ fs) :
    evalLinCombMag f ≤ maxLinCombMag fs := by
  induction fs with
  | nil => simp at hf
  | cons g rest ih =>
    rcases List.mem_cons.mp hf with rfl | hr
    · exact Nat.le_max_left _ _
    · exact (ih hr).trans (Nat.le_max_right _ _)

private theorem allHeavyPairsFrom_mem_lt {ord flatEnd gEnd isRep : ℕ → ℕ} {n i j : ℕ}
    (hord : ∀ k < n, ord k < n) (hge : ∀ k < n, gEnd k ≤ n) :
    ∀ p ∈ allHeavyPairsFrom ord flatEnd gEnd isRep n i j, p.1 < n ∧ p.2 < n := by
  have hrow : ∀ r s, r < n → ∀ p ∈ heavyPairsFromRow ord isRep gEnd r s, p.1 < n ∧ p.2 < n := by
    intro r s hr p hp
    simp only [heavyPairsFromRow_eq_map, List.mem_map, List.mem_filter, List.mem_range] at hp
    rcases hp with ⟨u, ⟨⟨t, ht, rfl⟩, _⟩, rfl⟩
    have hge_r := hge r hr
    exact ⟨hord r hr, hord (s + t) (by omega)⟩
  intro p hp
  rw [allHeavyPairsFrom_eq_ite] at hp
  split_ifs at hp with hi
  · rcases List.mem_append.mp hp with h1 | h2
    · exact hrow i j hi p h1
    · rcases List.mem_flatMap.mp h2 with ⟨t, ht, hpt⟩
      rw [List.mem_range] at ht
      exact hrow (i + 1 + t) (flatEnd (i + 1 + t)) (by omega) p hpt
  · simp at hp

private theorem pat_layout_le {b d e n : ℕ} (_hd2 : 2 ≤ d) :
    patOrd b n + n ≤ b + patAllocSz d e n ∧
    patTmp1 b n + n ≤ b + patAllocSz d e n ∧
    patIsHeavyBase b d e n ≤ b + patAllocSz d e n ∧
    patFlatEnd b d e n + n ≤ b + patAllocSz d e n ∧
    patGEnd b d e n + n ≤ b + patAllocSz d e n ∧
    patHeavyRep b d e n + n ≤ b + patAllocSz d e n ∧
    patDummyRep b d e n + n ≤ b + patAllocSz d e n ∧
    patDummyHeavy b d e n + n ≤ b + patAllocSz d e n ∧
    patNextHeavy b d e n + (n + 1) ≤ b + patAllocSz d e n ∧
    patQU b d e n + n ≤ b + patAllocSz d e n ∧
    patQW b d e n + n ≤ b + patAllocSz d e n ∧
    patCnt b d e n + n ≤ b + patAllocSz d e n ∧
    patKeyPtrs b d e n + d ≤ b + patAllocSz d e n ∧
    patOut b d e n + 1 ≤ b + patAllocSz d e n := by
  refine ⟨by simp only [patOrd_addr, patAllocSz_size]; omega,
    by simp only [patTmp1_addr, patAllocSz_size]; omega,
    by simp only [patIsHeavyBase_addr, patAllocSz_size]; omega,
    by simp only [patFlatEnd_addr, patAllocSz_size]; omega,
    by simp only [patGEnd_addr, patAllocSz_size]; omega,
    by simp only [patHeavyRep_addr, patAllocSz_size]; omega,
    by simp only [patDummyRep_addr, patAllocSz_size]; omega,
    by simp only [patDummyHeavy_addr, patAllocSz_size]; omega,
    by simp only [patNextHeavy_addr, patAllocSz_size]; omega,
    by simp only [patQU_addr, patAllocSz_size]; omega,
    by simp only [patQW_addr, patAllocSz_size]; omega,
    by simp only [patCnt_addr, patAllocSz_size]; omega,
    by simp only [patKeyPtrs_addr, patAllocSz_size]; omega,
    by simp only [patOut_addr, patAllocSz_size]; omega⟩

/-- Helper building `MarkFlatValid` for stage setup (`patFlatEnd` + `patHeavyRep`, or
`patGEnd` + `patDummyRep`). -/
theorem mk_markFlatValid_stage {b d e n p thresh : ℕ} {s : Memory.State}
    (hp : p ≤ d) (hfr : b + patAllocSz d e n ≤ s.frontier)
    (hkp : ∀ c < d, s.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c))
    (hord_lt : ∀ i < n, s.mem (patOrd b n + i) < n)
    (hord_inj : ∀ i < n, ∀ j < n, s.mem (patOrd b n + i) = s.mem (patOrd b n + j) → i = j) :
    MarkFlatValid ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n,
      patHeavyRep b d e n, patFlatEnd b d e n, p, n, thresh⟩ s ∧
    MarkFlatValid ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n,
      patDummyRep b d e n, patGEnd b d e n, p, n, 1⟩ s := by
  have hk_all : ∀ c < p,
      s.mem (patKeyPtrs b d e n + c) + n ≤ s.frontier ∧
      (s.mem (patKeyPtrs b d e n + c) + n ≤ patFlatEnd b d e n ∨
        patFlatEnd b d e n + n ≤ s.mem (patKeyPtrs b d e n + c)) ∧
      (s.mem (patKeyPtrs b d e n + c) + n ≤ patGEnd b d e n ∨
        patGEnd b d e n + n ≤ s.mem (patKeyPtrs b d e n + c)) := by
    intro c hc
    rw [hkp c (by omega)]
    have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
    have hl_end := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl_lt
    have his_le : patIsHeavyBase b d e n ≤ b + patAllocSz d e n := by
      simp only [patIsHeavyBase_addr, patAllocSz_size]; omega
    have his_fe : patIsHeavyBase b d e n ≤ patFlatEnd b d e n := by
      simp only [patIsHeavyBase_addr, patFlatEnd_addr]; omega
    have his_ge : patIsHeavyBase b d e n ≤ patGEnd b d e n := by
      simp only [patIsHeavyBase_addr, patGEnd_addr]; omega
    exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
  constructor
  · refine ⟨by dsimp only; simp only [patOrd_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patKeyPtrs_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patDummyHeavy_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patHeavyRep_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patFlatEnd_addr, patAllocSz_size] at *; omega,
      Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
      Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
      Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
      Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patDummyHeavy_addr]; omega),
      Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patHeavyRep_addr]; omega),
      Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patFlatEnd_addr]; omega),
      Or.inr (by dsimp only; simp only [patDummyHeavy_addr, patHeavyRep_addr]; omega),
      Or.inr (by dsimp only; simp only [patDummyHeavy_addr, patFlatEnd_addr]; omega),
      Or.inr (by dsimp only; simp only [patHeavyRep_addr, patFlatEnd_addr]; omega),
      fun c hc ↦ ⟨(hk_all c hc).1, (hk_all c hc).2.1⟩, hord_lt, hord_inj⟩
  · refine ⟨by dsimp only; simp only [patOrd_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patKeyPtrs_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patDummyHeavy_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patDummyRep_addr, patAllocSz_size] at *; omega,
      by dsimp only; simp only [patGEnd_addr, patAllocSz_size] at *; omega,
      Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
      Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
      Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
      Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patDummyHeavy_addr]; omega),
      Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patDummyRep_addr]; omega),
      Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patGEnd_addr]; omega),
      Or.inr (by dsimp only; simp only [patDummyHeavy_addr, patDummyRep_addr]; omega),
      Or.inr (by dsimp only; simp only [patDummyHeavy_addr, patGEnd_addr]; omega),
      Or.inr (by dsimp only; simp only [patDummyRep_addr, patGEnd_addr]; omega),
      fun c hc ↦ ⟨(hk_all c hc).1, (hk_all c hc).2.2⟩, hord_lt, hord_inj⟩

/-! ### Phase Helpers for `RealizesBounded` Certificates -/

private theorem patInit_phases {w d e : ℕ} {funcs : List (List (ℕ × ℤ))} {s : Memory.State}
    (hsafe : PatInitSafe d e funcs w () s) (hwf : Memory.WellFormed w s)
    (hn_ge : d + 1 ≤ s.mem 1) :
    let n := s.mem 1
    let b := s.frontier
    let s1 : Memory.State := ⟨clear s.mem b (patAllocSz d e n), b + patAllocSz d e n⟩
    let s2 := (Memory.spec 0).clientState s1
      (compressAllFuncsProg funcs ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩)
    let root := (Memory.spec 0).clientResult s2 (intRootProg ⟨d, n⟩)
    let s3 := (Memory.spec 0).clientState s2 (intRootProg ⟨d, n⟩)
    let s4 := (Memory.spec 0).clientState s3 (initIotaProg ⟨patOrd b n, n⟩)
    let s5 := (Memory.spec 0).clientState s4 (writePrefixKeyPtrsProg d e (b, n))
    let s6 := (Memory.spec 0).clientState s5
      (radixSortMultiProg ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩)
    (∃ M : ℕ,
      CompressAllValid funcs ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩ s1 ∧
      Fits w (patLblBase b n + funcs.length * (2 * n)) ∧
      Fits w (3 * n + 2) ∧
      Fits w (2 * (maxLinCombMag funcs * (M + 1)) + 4) ∧
      (∀ a < 2 + d * n, 2 ≤ a → s1.mem a ≠ 1 ∧ s1.mem a / 2 ≤ M)) ∧
    RadixSortValid ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩ s5 ∧
    PrecompHeavyTopPre d e w ((b, n), root) s6 := by
  intro n b s1 s2 root s3 s4 s5 s6
  obtain ⟨hd2, hflen, hfidx, hfr_in, hfit, h2dn, M, hMF, hM⟩ := hsafe
  have hlay := pat_layout_le (b := b) (d := d) (e := e) (n := n) hd2
  have hs1_in : ∀ a < 2 + d * n, s1.mem a = s.mem a := fun a ha ↦ by
    have hno : ¬ (Block.mk b (patAllocSz d e n)).Owns a := by
      simp only [Block.Owns]; dsimp only [b, n] at *; omega
    exact clear_of_not_owns hno
  have hs1_wf : Memory.WellFormed w s1 := by
    refine ⟨hfit.of_le (by dsimp only [s1, b, n]; omega), fun a ↦ ?_⟩
    by_cases hown : (Block.mk b (patAllocSz d e n)).Owns a
    · have hsub : a = b + (a - b) := by simp only [Block.Owns] at hown; omega
      have hlt : a - b < patAllocSz d e n := by simp only [Block.Owns] at hown; omega
      change Fits w (clear s.mem b (patAllocSz d e n) a)
      rw [hsub]
      change Fits w ((Block.mk b (patAllocSz d e n)).read (clear s.mem b (patAllocSz d e n))
        ⟨a - b, hlt⟩)
      rw [Block.realizes_clear s.mem b (patAllocSz d e n) ⟨a - b, hlt⟩]
      exact fits_zero w
    · change Fits w (clear s.mem b (patAllocSz d e n) a)
      rw [clear_of_not_owns hown]; exact hwf.2 a
  have hcv : CompressAllValid funcs ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩ s1 :=
    ⟨hfidx, hfr_in, by rw [patRaw_addr, patOrd_addr],
     by simp only [patOrd_addr]; omega,
      by simp only [patTmp1_addr, patLblBase_addr]; omega,
      by rw [hflen]; exact hlay.2.2.1⟩
  let P : List (Fin d → ℤ) :=
    List.ofFn (fun p : Fin n ↦ fun j : Fin d ↦ decodeSignedNat (s.mem (2 + d * p.1 + j.1)))
  have hPlen : P.length = n := by simp [P]
  have hPmem : ∀ p (hp : p < P.length), ∀ j (hj : j < d),
      s1.mem (2 + d * p + j) = Signed.encode ((P[p]'hp) ⟨j, hj⟩) := by
    intro p hp j hj
    have hp_n : p < n := hPlen ▸ hp
    have hlt : 2 + d * p + j < 2 + d * n := by
      have hmul : d * (p + 1) ≤ d * n := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_succ] at hmul; omega
    rw [hs1_in _ hlt]
    simp only [P, List.getElem_ofFn]
    exact (signed_encode_decodeSignedNat (hM _ hlt (by omega)).1).symm
  have hPfit : ∀ f ∈ funcs, ∀ p (hp : p < P.length),
      Fits w (Signed.encode (evalLinComb f (P[p]'hp))) := by
    intro f hf p hp
    have hp_n : p < n := hPlen ▸ hp
    have hbound : (evalLinComb f (P[p]'hp)).natAbs ≤ evalLinCombMag f * M :=
      evalLinComb_natAbs_le f _ (fun j ↦ by
        simp only [P, List.getElem_ofFn, natAbs_decodeSignedNat]
        have hlt : 2 + d * p + j.1 < 2 + d * n := by
          have hmul : d * (p + 1) ≤ d * n := Nat.mul_le_mul_left d (by omega)
          rw [Nat.mul_succ] at hmul; have := j.isLt; omega
        exact (hM _ hlt (by omega)).2)
    have hmag : evalLinCombMag f ≤ maxLinCombMag funcs := evalLinCombMag_le_max hf
    have hle1 : evalLinCombMag f * M ≤ maxLinCombMag funcs * (M + 1) :=
      Nat.mul_le_mul hmag (Nat.le_succ M)
    have hle2 : Signed.encode (evalLinComb f (P[p]'hp)) ≤
        2 * (maxLinCombMag funcs * (M + 1)) + 4 := by
      unfold Signed.encode; split_ifs <;> omega
    exact hMF.of_le hle2
  obtain ⟨hv2, hs2_fr, _, hs2_lbl, _, _⟩ :=
    compressAllFuncsProg_spec (w := w) funcs
      ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩
      rfl hPlen.symm hcv hs1_wf (hfit.of_le (by simp only [patAllocSz_size]; omega)) hPmem hPfit
  have hs2_wf : Memory.WellFormed w s2 := wellFormed_clientState _ hs1_wf hv2
  have hs2_fr' : s2.frontier = b + patAllocSz d e n := hs2_fr
  obtain ⟨hv3, hs3_eq, hroot_eq, _⟩ := intRootProg_spec (w := w) ⟨d, n⟩ (s := s2)
    (by rw [hs2_fr']; simp only [patAllocSz_size]; omega)
  have hs3_eq' : s3 = s2 := hs3_eq
  have hroot_eq' : root = intRoot d n := hroot_eq
  obtain ⟨hv4, hm4, hio4, _⟩ := initIotaProg_spec (w := w) ⟨patOrd b n, n⟩ (s := s3)
    (by rw [hs3_eq', hs2_fr']; exact hlay.1) (hfit.of_le (by simp only [patAllocSz_size]; omega))
  have hs4_wf : Memory.WellFormed w s4 := wellFormed_clientState _ (hs3_eq' ▸ hs2_wf) hv4
  have hs4_fr : s4.frontier = b + patAllocSz d e n := hm4.1.trans (hs3_eq' ▸ hs2_fr')
  obtain ⟨hv5, hm5, hkp5, _⟩ := writePrefixKeyPtrsProg_spec (w := w) (d := d) (e := e)
    (by omega) b n (s := s4) (by rw [hs4_fr]; simp only [patAllocSz_size]; omega)
    (by rw [hs4_fr]) (hfit.of_le (by dsimp only [b, n]; omega))
  have hs5_wf : Memory.WellFormed w s5 := wellFormed_clientState _ hs4_wf hv5
  have hs5_fr : s5.frontier = b + patAllocSz d e n := hm5.1.trans hs4_fr
  have hs5_ord : ∀ i < n, s5.mem (patOrd b n + i) = i := fun i hi ↦ by
    rw [hm5.2 _ (Or.inl (by simp only [patOrd_addr]; omega))]
    exact hio4 i hi
  have hs5_lbl : ∀ l < patNumFuncs d e, ∀ p < n, s5.mem (patLbl b n l + p) < n := fun l hl p hp ↦ by
    have hle := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
    have his_le : patIsHeavyBase b d e n ≤ patKeyPtrs b d e n := by
      simp only [patKeyPtrs_addr, patIsHeavyBase_addr]; omega
    rw [hm5.2 _ (Or.inl (by omega)),
      hm4.2 _ (Or.inr (by simp only [patOrd_addr]; omega)), hs3_eq']
    have h2 := hs2_lbl l (hflen.symm ▸ hl) p (hPlen.symm ▸ hp)
    rw [hPlen] at h2
    simpa only [patLbl_addr, patLblBase_addr] using h2
  have hrv5 : RadixSortValid
      ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩ s5 := by
    refine ⟨by rw [hs5_fr]; exact hlay.1, by rw [hs5_fr]; exact hlay.2.1,
      by rw [hs5_fr]; exact hlay.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hs5_fr]; exact hlay.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Or.inl (by simp only [patOrd_addr]; omega),
      Or.inl (by simp only [patOrd_addr]; omega),
      Or.inl (by simp only [patCnt_addr, patTmp1_addr]; omega),
      Or.inr (by simp only [patOrd_addr]; omega),
      Or.inr (by simp only [patKeyPtrs_addr, patTmp1_addr]; omega),
      Or.inr (by simp only [patKeyPtrs_addr, patCnt_addr]; omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc i hi
      dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi, hs5_fr]
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
      have := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl_lt
      have : patIsHeavyBase b d e n ≤ b + patAllocSz d e n := hlay.2.2.1
      omega
    · intro c hc i hi
      dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      right; simp only [patOrd_addr]; omega
    · intro c hc i hi
      dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      right; simp only [patLbl_addr, patTmp1_addr]; omega
    · intro c hc i hi
      dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      left
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
      have := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl_lt
      have : patIsHeavyBase b d e n ≤ patCnt b d e n := by
        simp only [patCnt_addr, patIsHeavyBase_addr]; omega
      omega
    · intro c hc i hi
      dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
      exact hs5_lbl _ hl_lt i hi
  obtain ⟨_, hm6, ⟨σ, hσ_eq, _⟩, _⟩ := radixSortMultiProg_spec (w := w)
    ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩
    hrv5 hs5_wf (hfit.of_le (by simp only [patAllocSz_size]; omega))
  have hs6_ord : ∀ i (hi : i < n), s6.mem (patOrd b n + i) = (σ ⟨i, hi⟩).1 := fun i hi ↦ by
    have h1 := hσ_eq ⟨i, hi⟩; dsimp only at h1; rw [h1, hs5_ord _ (σ ⟨i, hi⟩).2]
  have hs6_kp : ∀ c < d, s6.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c) :=
    fun c hc ↦ by
      rw [hm6.2 _ (Or.inr (by simp only [patOrd_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patCnt_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patTmp1_addr]; omega))]
      exact hkp5 c hc
  have hpow : Fits w ((root + 1) ^ (d - 1)) := by
    rw [hroot_eq']
    exact h2dn.of_le ((succ_intRoot_pow_pred_le d n (by omega)).trans (by dsimp only [n]; omega))
  have hr1 : Fits w (root + 1) := by
    have hle : root + 1 ≤ (root + 1) ^ (d - 1) :=
      le_self_pow₀ (Nat.succ_pos root) (by omega)
    exact hpow.of_le hle
  refine ⟨⟨M, hcv, hfit.of_le (by rw [hflen]; exact hlay.2.2.1.trans (by dsimp only [b, n]; omega)),
      hfit.of_le (by simp only [patAllocSz_size]; omega), hMF,
      fun a ha1 ha2 ↦ by rw [hs1_in a ha1]; exact hM a ha1 ha2⟩,
    hrv5, ⟨hpow, hr1, by rw [hm6.1, hs5_fr], hfit.of_le (by dsimp only [b, n]; omega), hs6_kp,
      fun i hi ↦ by rw [hs6_ord i hi]; exact (σ ⟨i, hi⟩).2,
      fun i hi j hj heq ↦ by
        rw [hs6_ord i hi, hs6_ord j hj] at heq
        exact congrArg Fin.val (σ.injective (Fin.ext heq))⟩⟩

/-- Frontier-bounded Word-RAM realization certificate for `patInitProg`. -/
theorem patInitProg_realizesBounded (dim e : ℕ) (funcs : List (List (ℕ × ℤ))) :
    RealizesBounded .exact (patInitProg dim e funcs) WordEncoding.encode WordEncoding.encode
      (PatInitSafe dim e funcs) (fun _ _ ↦ 0) := by
  have hcmp := compressAllFuncsProg_realizesBounded funcs
  have hrt := intRootProg_realizesBounded
  have hio := initIotaProg_realizesBounded
  have hkp := writePrefixKeyPtrsProg_realizesBounded dim e
  have hrx := radixSortMultiProg_realizesBounded
  have hph := precomputeHeavyProg_realizesBounded dim e
  unfold patInitProg
  realize
  all_goals
    obtain ⟨hd2, hflen, hfidx, hfr_in, hfit, h2dn, M, hMF, hM⟩ := h
    have hlay := pat_layout_le (b := s.frontier) (d := dim) (e := e) (n := s.mem 1) hd2
    have h2d := two_mul_le_patNumFuncs dim e
    try exact ⟨by omega, hfit.of_le (by dsimp only; omega)⟩
    try exact hfit.of_le (by simp only [patAllocSz_size]; omega)
    try exact hfit.of_le (by simp only [patAllocSz_size, patOrd_addr, patOut_addr] at *; omega)
  all_goals
    have hsafe : PatInitSafe dim e funcs w () s :=
      ⟨hd2, hflen, hfidx, hfr_in, hfit, h2dn, M, hMF, hM⟩
    have hph_all := patInit_phases hsafe hmem (by omega)
    dsimp only at hph_all
    first
    | exact hph_all.1
    | exact hph_all.2.1
    | exact hph_all.2.2

private theorem patStageSetupProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (patStageSetupProg dim e) WordEncoding.encode WordEncoding.encode
      (fun w c s ↦ c.needSetup = 1 ∧ PatStepSafe dim e w c s) (fun _ _ ↦ 0) := by
  have hkp := writePrefixKeyPtrsProg_realizesBounded dim e
  have hmf := markFlatRunsProg_realizesBounded
  have hmh := maskHeavyEndProg_realizesBounded
  have hfc := fillConstProg_realizesBounded
  have hnh := buildNextHeavyProg_realizesBounded
  unfold patStageSetupProg
  realize
  all_goals
    obtain ⟨_, hd2, hn, hst1, hstd, hth, hpow, hr1, hlb, hfit, hord_lt, hord_inj, _⟩ := h
    have hlay := pat_layout_le (b := d.base) (d := dim) (e := e) (n := d.n) hd2
    have h2d := two_mul_le_patNumFuncs dim e
    try exact hstd
    try exact ⟨by omega, hfit.of_le (by dsimp only; omega)⟩
    try exact ⟨hfit.of_le (by simp only [patAllocSz_size]; omega),
      hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega)⟩
    try exact hfit.of_le (by simp only [patAllocSz_size]; omega)
    try exact hfit.of_le (by simp only [patAllocSz_size, patOrd_addr, patOut_addr] at *; omega)
    try (have hih_le : d.base + 3 * d.n + patNumFuncs dim e * (2 * d.n) + d.stage * d.n ≤
           patFlatEnd d.base dim e d.n := by
           have := Nat.mul_le_mul_right d.n hstd; simp only [patFlatEnd_addr]; omega
         exact hfit.of_le (by omega))
  all_goals
    obtain ⟨_, hm1, hkp1, _⟩ := writePrefixKeyPtrsProg_spec (w := w) (d := dim) (e := e)
      (by omega) d.base d.n hlb.1 hlb.2.1 (hfit.of_le (by omega))
    let s1 := (Memory.spec 0).clientState s (writePrefixKeyPtrsProg dim e (d.base, d.n))
    have hs1_ord : ∀ i < d.n, s1.mem (patOrd d.base d.n + i) =
        s.mem (patOrd d.base d.n + i) := fun i hi ↦
      hm1.2 _ (Or.inl (by simp only [patOrd_addr]; omega))
    have hmv1 := mk_markFlatValid_stage (b := d.base) (d := dim) (e := e) (n := d.n)
      (p := dim - d.stage + 1) (thresh := d.thresh) (s := s1) (by omega)
      (by rw [hm1.1]; exact hlb.2.1) hkp1
      (fun i hi ↦ by rw [hs1_ord i hi]; exact hord_lt i hi)
      (fun i hi j hj heq ↦ by rw [hs1_ord i hi, hs1_ord j hj] at heq; exact hord_inj i hi j hj heq)
    obtain ⟨_, hm2, hm2_re, _⟩ := markFlatRunsProg_spec (w := w)
      ⟨patOrd d.base d.n, patKeyPtrs d.base dim e d.n, patDummyHeavy d.base dim e d.n,
       patHeavyRep d.base dim e d.n, patFlatEnd d.base dim e d.n,
       dim - d.stage + 1, d.n, d.thresh⟩ hmv1.1
      (hfit.of_le (by simp only [patAllocSz_size]; omega))
      (hfit.of_le (by simp only [patAllocSz_size]; omega))
    dsimp only at hm2 hm2_re
    let s2 := (Memory.spec 0).clientState s1 (markFlatRunsProg
      ⟨patOrd d.base d.n, patKeyPtrs d.base dim e d.n, patDummyHeavy d.base dim e d.n,
       patHeavyRep d.base dim e d.n, patFlatEnd d.base dim e d.n,
       dim - d.stage + 1, d.n, d.thresh⟩)
    have hs2_ord : ∀ i < d.n, s2.mem (patOrd d.base d.n + i) =
        s.mem (patOrd d.base d.n + i) := fun i hi ↦ by
      rw [hm2.2 _ (Or.inl (by simp only [patOrd_addr]; omega))
        (Or.inl (by simp only [patOrd_addr]; omega))
        (Or.inl (by simp only [patOrd_addr]; omega))]
      exact hs1_ord i hi
    have hs2_kp : ∀ c < dim, s2.mem (patKeyPtrs d.base dim e d.n + c) =
        patLbl d.base d.n (2 * dim - 1 - c) := fun c hc ↦ by
      rw [hm2.2 _ (Or.inr (by simp only [patKeyPtrs_addr, patDummyHeavy_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patHeavyRep_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patFlatEnd_addr]; omega))]
      exact hkp1 c hc
    have hfe0_le : s2.mem (patFlatEnd d.base dim e d.n) ≤ d.n := by
      have h0 := (hm2_re 0 (by omega)).1
      simp only [Nat.add_zero] at h0
      rw [h0]
      exact (flatEndFn_spec _ d.n (d.n - 0) 0 (by omega) (Nat.le_succ _)).2.1
    first
    | exact ⟨hfit.of_le (by simp only [patAllocSz_size]; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega), hmv1.1⟩
    | (have hmv2 := mk_markFlatValid_stage (b := d.base) (d := dim) (e := e) (n := d.n)
         (p := dim - d.stage) (thresh := 1) (s := s2) (by omega)
         (by rw [hm2.1, hm1.1]; exact hlb.2.1) hs2_kp
         (fun i hi ↦ by rw [hs2_ord i hi]; exact hord_lt i hi)
         (fun i hi j hj heq ↦ by
           rw [hs2_ord i hi, hs2_ord j hj] at heq; exact hord_inj i hi j hj heq)
       exact ⟨hfit.of_le (by simp only [patAllocSz_size]; omega), hfit.of_le (by dsimp only; omega),
         hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
         hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega), hmv2.2⟩)
    | (have hmv2 := mk_markFlatValid_stage (b := d.base) (d := dim) (e := e) (n := d.n)
         (p := dim - d.stage) (thresh := 1) (s := s2) (by omega)
         (by rw [hm2.1, hm1.1]; exact hlb.2.1) hs2_kp
         (fun i hi ↦ by rw [hs2_ord i hi]; exact hord_lt i hi)
         (fun i hi j hj heq ↦ by
           rw [hs2_ord i hi, hs2_ord j hj] at heq; exact hord_inj i hi j hj heq)
       obtain ⟨_, hm3, _, _⟩ := markFlatRunsProg_spec (w := w)
         ⟨patOrd d.base d.n, patKeyPtrs d.base dim e d.n, patDummyHeavy d.base dim e d.n,
          patDummyRep d.base dim e d.n, patGEnd d.base dim e d.n, dim - d.stage, d.n, 1⟩
         hmv2.2 (hfit.of_le (by simp only [patAllocSz_size]; omega))
         (hfit.of_le (by simp only [patAllocSz_size]; omega))
       dsimp only at hm3
       have hih_end : patIsHeavy d.base dim e d.n d.stage + d.n ≤
           patFlatEnd d.base dim e d.n :=
         patIsHeavy_end_le_flatEnd (by assumption)
       refine ⟨hfit.of_le (by simp only [patAllocSz_size]; omega),
         hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
         hfit.of_le (by dsimp only; omega),
         Or.inl (by simp only [patOrd_addr]; omega),
         fun i hi ↦ ?_⟩
       dsimp only at hi ⊢
       rw [hm3.2 _ (Or.inl (by simp only [patOrd_addr]; omega))
         (Or.inl (by simp only [patOrd_addr]; omega))
         (Or.inl (by simp only [patOrd_addr]; omega)),
         hs2_ord i hi]
       exact hord_lt i hi)
    | (have hfe_pres : ∀ sMid : Memory.State,
         (∀ a, (a < patGEnd d.base dim e d.n ∨ patGEnd d.base dim e d.n + d.n ≤ a) →
           (a < patDummyRep d.base dim e d.n ∨ patDummyRep d.base dim e d.n + d.n ≤ a) →
           (a < patDummyHeavy d.base dim e d.n ∨ patDummyHeavy d.base dim e d.n + d.n ≤ a) →
           (a < patNextHeavy d.base dim e d.n ∨
             patNextHeavy d.base dim e d.n + (d.n + 1) ≤ a) →
           sMid.mem a = s2.mem a) →
         Fits w (patNextHeavy d.base dim e d.n + sMid.mem (patFlatEnd d.base dim e d.n)) := by
         intro sMid hpr
         have heq : sMid.mem (patFlatEnd d.base dim e d.n) =
             s2.mem (patFlatEnd d.base dim e d.n) :=
           hpr _ (Or.inl (by simp only [patGEnd_addr, patFlatEnd_addr]; omega))
             (Or.inl (by simp only [patDummyRep_addr, patFlatEnd_addr]; omega))
             (Or.inl (by simp only [patDummyHeavy_addr, patFlatEnd_addr]; omega))
             (Or.inl (by simp only [patNextHeavy_addr, patFlatEnd_addr]; omega))
         rw [heq]; exact hfit.of_le (by omega)
       apply hfe_pres; intro a hg hdr hdh hnh
       have hfr_nh : ∀ s3 : Memory.State, s3.frontier = s.frontier →
           ((Memory.spec 0).clientState s3 (buildNextHeavyProg
             ⟨patHeavyRep d.base dim e d.n, patNextHeavy d.base dim e d.n, d.n⟩)).mem a =
             s3.mem a := fun s3 hs3f ↦ by
         have hm_nh := (buildNextHeavyProg_spec (w := w) (s := s3)
           ⟨patHeavyRep d.base dim e d.n, patNextHeavy d.base dim e d.n, d.n⟩
           (by dsimp only; rw [hs3f]; have := hlb.2.1; omega)
           (by dsimp only; rw [hs3f]; have := hlb.2.1; omega)
           (Or.inl (by simp only [patNextHeavy_addr, patHeavyRep_addr]; omega))
           (hfit.of_le (by simp only [patAllocSz_size]; omega))).2.1
         exact hm_nh.2 a hnh
       first
       | (have hlt : d.stage < dim := by assumption
          have hmv2 := mk_markFlatValid_stage (b := d.base) (d := dim) (e := e) (n := d.n)
            (p := dim - d.stage) (thresh := 1) (s := s2) (by omega)
            (by rw [hm2.1, hm1.1]; exact hlb.2.1) hs2_kp
            (fun i hi ↦ by rw [hs2_ord i hi]; exact hord_lt i hi)
            (fun i hi j hj heq ↦ by
              rw [hs2_ord i hi, hs2_ord j hj] at heq; exact hord_inj i hi j hj heq)
          obtain ⟨_, hm3, _, _⟩ := markFlatRunsProg_spec (w := w)
            ⟨patOrd d.base d.n, patKeyPtrs d.base dim e d.n, patDummyHeavy d.base dim e d.n,
             patDummyRep d.base dim e d.n, patGEnd d.base dim e d.n, dim - d.stage, d.n, 1⟩
            hmv2.2 (hfit.of_le (by simp only [patAllocSz_size]; omega))
            (hfit.of_le (by simp only [patAllocSz_size]; omega))
          dsimp only at hm3
          let s3 := (Memory.spec 0).clientState s2 (markFlatRunsProg
            ⟨patOrd d.base d.n, patKeyPtrs d.base dim e d.n, patDummyHeavy d.base dim e d.n,
             patDummyRep d.base dim e d.n, patGEnd d.base dim e d.n, dim - d.stage, d.n, 1⟩)
          have hih_end : patIsHeavy d.base dim e d.n d.stage + d.n ≤
              patFlatEnd d.base dim e d.n := patIsHeavy_end_le_flatEnd hlt
          obtain ⟨_, hm4, _, _⟩ := maskHeavyEndProg_spec (w := w) (s := s3)
            ⟨patOrd d.base d.n, patIsHeavy d.base dim e d.n d.stage,
             patGEnd d.base dim e d.n, d.n⟩
            (by dsimp only; rw [hm3.1, hm2.1, hm1.1]; have := hlb.2.1; omega)
            (by dsimp only; rw [hm3.1, hm2.1, hm1.1]; have := hlb.2.1; omega)
            (by dsimp only; rw [hm3.1, hm2.1, hm1.1]; have := hlb.2.1; omega)
            (Or.inl (by simp only [patOrd_addr]; omega))
            (Or.inl (by dsimp only
                        have : patFlatEnd d.base dim e d.n ≤ patGEnd d.base dim e d.n := by
                          simp only [patGEnd_addr, patFlatEnd_addr]; omega
                        omega))
            (fun i hi ↦ by
              dsimp only at hi ⊢
              rw [hm3.2 _ (Or.inl (by simp only [patOrd_addr]; omega))
                (Or.inl (by simp only [patOrd_addr]; omega))
                (Or.inl (by simp only [patOrd_addr]; omega)), hs2_ord i hi]
              exact hord_lt i hi)
            (hfit.of_le (by simp only [patAllocSz_size]; omega))
          dsimp only at hm4
          rw [hfr_nh _ (hm4.1.trans (hm3.1.trans (hm2.1.trans hm1.1))), hm4.2 a hg,
            hm3.2 a hdh hdr hg])
       | (obtain ⟨_, hm3, _, _⟩ := fillConstProg_spec (w := w) (s := s2)
            ⟨patGEnd d.base dim e d.n, d.n, d.n⟩
            (by dsimp only; rw [hm2.1, hm1.1]; have := hlb.2.1; omega)
            (hfit.of_le (by simp only [patAllocSz_size]; omega))
          dsimp only at hm3
          rw [hfr_nh _ (hm3.1.trans (hm2.1.trans hm1.1)), hm3.2 a hg]))

private theorem patBatchWorkProg_realizesBounded (dim e : ℕ) (extraAR : List (ℕ × ℕ))
    (hlen : extraAR.length ≤ e) (hvalid : ExtraARValid dim extraAR) :
    RealizesBounded .exact (patBatchWorkProg dim e extraAR) WordEncoding.encode WordEncoding.encode
      (LookupP1Pre dim e) (fun _ _ ↦ 0) := by
  have hp1 := lookupP1Prog_realizesBounded dim e
  have hp0 := lookupP0Prog_realizesBounded dim e
  have hsv := lookupSimplexVertsProg_realizesBounded dim e
  have hex := lookupExtrasProg_realizesBounded dim e extraAR hlen hvalid
  have hem := emitPatBatchProg_realizesBounded dim e
  unfold patBatchWorkProg
  realize
  all_goals
    obtain ⟨hd2, hst1, hstd, hq_le, hs1_lb, hfit, hqu, hqw⟩ := h
    try exact ⟨hd2, hst1, hstd, hq_le, hs1_lb, hfit, hqu, hqw⟩
  all_goals
    obtain ⟨hv2, hp2, hm1_spec, _⟩ := lookupP1Prog_spec (w := w) hd2 d (s := s)
      hst1 hstd hq_le hs1_lb hmem hfit hqu hqw
    let s2 := (Memory.spec 0).clientState s (lookupP1Prog dim e d)
    have hs2_wf : Memory.WellFormed w s2 := wellFormed_clientState _ hmem hv2
    have hs2_lb : PatLblsBounded d.b dim e d.n s2 := hp2.preserves_lblsBounded hs1_lb
    have hs2_qu : ∀ t < d.q, s2.mem (patQU d.b dim e d.n + t) < d.n := fun t ht ↦ by
      rw [hp2.2.2.2.1 _ (by simp only [patQU_addr, patIsHeavyBase_addr]; omega)
        (by simp only [patArr_addr, patQU_addr]; omega)]
      exact hqu t ht
    have hs2_m1 : ∀ t < d.q, s2.mem (patMatch d.b dim e d.n 1 + t) ≤ d.n := fun t ht ↦ by
      cases hval : s2.mem (patMatch d.b dim e d.n 1 + t) with
      | zero => omega
      | succ p => exact ((hm1_spec t ht).2 p hval).1
    obtain ⟨hv3, hp3, hm0_spec, _⟩ := lookupP0Prog_spec (w := w) hd2
      ⟨d.b, d.n, d.q⟩ (s := s2) hq_le hs2_lb hs2_wf hfit hs2_qu hs2_m1
    dsimp only at hp3 hm0_spec
    let s3 := (Memory.spec 0).clientState s2 (lookupP0Prog dim e ⟨d.b, d.n, d.q⟩)
    have hs3_wf : Memory.WellFormed w s3 := wellFormed_clientState _ hs2_wf hv3
    have hs3_lb : PatLblsBounded d.b dim e d.n s3 := hp3.preserves_lblsBounded hs2_lb
    have hs3_m0 : ∀ t < d.q, s3.mem (patMatch d.b dim e d.n 0 + t) ≤ d.n := fun t ht ↦ by
      cases hval : s3.mem (patMatch d.b dim e d.n 0 + t) with
      | zero => omega
      | succ p => exact ((hm0_spec t ht).2 p hval).1
    have hs3_m1 : ∀ t < d.q, s3.mem (patMatch d.b dim e d.n 1 + t) ≤ d.n := fun t ht ↦ by
      rw [hp3.2.2.2.2.1 1 (by simp only [patCardOf_val]; omega) (by omega) t (by omega)]
      exact hs2_m1 t ht
    obtain ⟨hv4, hp4, hmsv_spec, _⟩ := lookupSimplexVertsAux_spec (w := w) hd2 (dim - 1) le_rfl
      ⟨d.b, d.n, d.q⟩ (s := s3) hq_le hs3_lb hs3_wf hfit hs3_m0 hs3_m1
    dsimp only at hp4 hmsv_spec
    let s4 := (Memory.spec 0).clientState s3 (lookupSimplexVertsProg dim e ⟨d.b, d.n, d.q⟩)
    have hs4_wf : Memory.WellFormed w s4 := wellFormed_clientState _ hs3_wf hv4
    have hs4_lb : PatLblsBounded d.b dim e d.n s4 := hp4.preserves_lblsBounded hs3_lb
    have hs4_m012 : ∀ m < 3, ∀ t < d.q, s4.mem (patMatch d.b dim e d.n m + t) ≤ d.n := by
      intro m hm t ht
      dsimp only [s4]; rw [lookupSimplexVertsProg_eq]
      interval_cases m
      · rw [hp4.2.2.2.2.1 0 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t (by omega)]
        exact hs3_m0 t ht
      · rw [hp4.2.2.2.2.1 1 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t (by omega)]
        exact hs3_m1 t ht
      · exact (hmsv_spec 1 le_rfl (by omega) t ht).1
    obtain ⟨_, hp5, _, _⟩ := lookupExtrasAux_spec (w := w) hd2 extraAR 0 (by omega) hvalid
      ⟨d.b, d.n, d.q⟩ (s := s4) hq_le hs4_lb hs4_wf hfit hs4_m012
    dsimp only at hp5
    let s5 := (Memory.spec 0).clientState s4 (lookupExtrasProg dim e extraAR ⟨d.b, d.n, d.q⟩)
    have hs5_m1 : ∀ t < d.q, s5.mem (patMatch d.b dim e d.n 1 + t) ≤ d.n := fun t ht ↦ by
      dsimp only [s5]; rw [lookupExtrasProg_eq]
      rw [hp5.2.2.2.2.1 1 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t (by omega)]
      exact hs4_m012 1 (by omega) t ht
    first
    | exact ⟨hd2, hq_le, hs2_lb, hfit, hs2_qu, hs2_m1⟩
    | exact ⟨hd2, hq_le, hs3_lb, hfit, hs3_m0, hs3_m1⟩
    | exact ⟨hd2, hq_le, hs4_lb, hfit, hs4_m012⟩
    | exact ⟨hd2, hstd, hq_le,
        by rw [lookupExtrasProg_eq, hp5.1]; exact hs4_lb.1,
        by rw [lookupExtrasProg_eq, hp5.1]; exact hs4_lb.2.1,
        hfit, hs5_m1⟩

private theorem patBatchProg_realizesBounded (dim e : ℕ) (extraAR : List (ℕ × ℕ))
    (hlen : extraAR.length ≤ e) (hvalid : ExtraARValid dim extraAR) :
    RealizesBounded .exact (patBatchProg dim e extraAR) WordEncoding.encode WordEncoding.encode
      (fun w c s ↦ c.needSetup ≠ 1 ∧ PatStepSafe dim e w c s) (fun _ _ ↦ 0) := by
  have hgp := genHeavyPairsProg_realizesBounded
  have hwk := patBatchWorkProg_realizesBounded dim e extraAR hlen hvalid
  unfold patBatchProg
  realize
  all_goals
    obtain ⟨hns, hd2, hn, hst1, hstd, hth, hpow, hr1, hlb, hfit, hord_lt, hord_inj, hghp⟩ := h
    rcases hghp with h1 | ⟨isRep, hgv⟩
    · exact (hns h1).elim
    have hlay := pat_layout_le (b := d.base) (d := dim) (e := e) (n := d.n) hd2
    have h2d := two_mul_le_patNumFuncs dim e
    try exact hfit.of_le (by simp only [patAllocSz_size]; omega)
    try exact hr1
    try exact ⟨hfit.of_le (by simp only [patAllocSz_size]; omega),
      hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
      hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
      hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega), isRep, hgv⟩
  all_goals
    let gpArgs : GenHeavyPairsArgs :=
      ⟨patOrd d.base d.n, patFlatEnd d.base dim e d.n, patGEnd d.base dim e d.n,
       patNextHeavy d.base dim e d.n, patQU d.base dim e d.n, patQW d.base dim e d.n,
       d.n, d.n, d.idxI, d.idxJ⟩
    obtain ⟨hv1, hm1, _, _, _, hq_le, _, hpairs1, _⟩ :=
      genHeavyPairsProg_spec (w := w) gpArgs hgv hmem
    dsimp only [gpArgs] at hm1 hq_le hpairs1
    let res := (Memory.spec 0).clientResult s (genHeavyPairsProg gpArgs)
    let s1 := (Memory.spec 0).clientState s (genHeavyPairsProg gpArgs)
    have hs1_lb : PatLblsBounded d.base dim e d.n s1 := by
      refine ⟨by rw [hm1.1]; exact hlb.1, by rw [hm1.1]; exact hlb.2.1, fun l hl p hp ↦ ?_⟩
      have hle := patLbl_end_le_isHeavyBase (b := d.base) (d := dim) (e := e) (n := d.n) hl
      have his_qu : patIsHeavyBase d.base dim e d.n ≤ patQU d.base dim e d.n := by
        simp only [patQU_addr, patIsHeavyBase_addr]; omega
      have his_qw : patIsHeavyBase d.base dim e d.n ≤ patQW d.base dim e d.n := by
        simp only [patQW_addr, patIsHeavyBase_addr]; omega
      rw [hm1.2 _ (Or.inl (by omega)) (Or.inl (by omega))]
      exact hlb.2.2 l hl p hp
    have hs1_quw : (∀ t < res.2.2, s1.mem (patQU d.base dim e d.n + t) < d.n) ∧
        (∀ t < res.2.2, s1.mem (patQW d.base dim e d.n + t) < d.n) := by
      have hmem_pair : ∀ t (ht : t < res.2.2),
          (s1.mem (patQU d.base dim e d.n + t), s1.mem (patQW d.base dim e d.n + t)) ∈
            allHeavyPairsFrom (fun i ↦ s.mem (patOrd d.base d.n + i))
              (fun i ↦ s.mem (patFlatEnd d.base dim e d.n + i))
              (fun i ↦ s.mem (patGEnd d.base dim e d.n + i))
              isRep d.n d.idxI d.idxJ := fun t ht ↦ by
        dsimp only [s1, res, gpArgs] at ht ⊢
        rw [hpairs1]
        apply List.mem_append_left
        rw [List.mem_ofFn]
        exact ⟨⟨t, ht⟩, rfl⟩
      have hge_b : ∀ k < d.n, s.mem (patGEnd d.base dim e d.n + k) ≤ d.n :=
        fun k hk ↦ (hgv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2
      exact ⟨fun t ht ↦ (allHeavyPairsFrom_mem_lt hord_lt hge_b _ (hmem_pair t ht)).1,
        fun t ht ↦ (allHeavyPairsFrom_mem_lt hord_lt hge_b _ (hmem_pair t ht)).2⟩
    first
    | exact ⟨hd2, hst1, hstd, hq_le, hs1_lb, hfit.of_le (by dsimp only; omega),
        hs1_quw.1, hs1_quw.2⟩
    | (rw [hth, ← pow_succ]; exact hpow.of_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Frontier-bounded Word-RAM realization certificate for `patStepProg`. -/
theorem patStepProg_realizesBounded (dim e : ℕ) (extraAR : List (ℕ × ℕ))
    (hlen : extraAR.length ≤ e) (hvalid : ExtraARValid dim extraAR) :
    RealizesBounded .exact (patStepProg dim e extraAR) WordEncoding.encode WordEncoding.encode
      (PatStepSafe dim e) (fun _ _ ↦ 0) := by
  have hs := patStageSetupProg_realizesBounded dim e
  have hb := patBatchProg_realizesBounded dim e extraAR hlen hvalid
  unfold patStepProg
  realize
  · exact h.2.2.2.2.2.2.2.2.1.of_le (by simp only [patAllocSz_size]; omega)
  · exact hc
  · exact h
  · exact hc
  · exact h

end Papers.arxiv_2112_14980

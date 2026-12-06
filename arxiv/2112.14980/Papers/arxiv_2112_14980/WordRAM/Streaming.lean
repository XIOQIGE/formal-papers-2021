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

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Basic

import CslibFrontier.Computability.WordRAM.Realization.Program
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Tactic.FinIndex

/-!
# Space-Bounded Streaming Word-RAM Enumeration Model

In Bernstine and Mizrahi (`arXiv:2112.14980v1`), enumeration algorithms report up to
`Θ(n ^ (1 + 1 / d))` geometric copies while using only `O(n)` words of working memory by
processing candidate pairs in reusable batches of size `O(n)` (`main.tex:195–204, 222, 270–272`).

This module packages this batched streaming execution directly on top of `Cslib.WordRAM`
(`Code .standard r`, `ExecBounded`, `Data.init`, `outputList`), without introducing any new
machine semantics:

## Main definitions

* `StreamingEnumerator`: a fixed, deterministic (`IsRandFree`), width-blind (`¬ReadsWidth`) pair
  `(initCode, nextBatchCode)` of `Cslib.WordRAM.Code .standard r` fragments together with fixed
  `frontierReg`, `doneReg`, and `outBufReg` registers.
* `StreamingEnumerator.RunBatches`: inductive multi-batch execution of `nextBatchCode` under a
  uniform memory-address bound `spaceBound` (`ExecBounded w spaceBound`), emitting a sequence of
  `outputList` word batches until `doneReg ≠ 0`.
* `StreamingEnumerator.RunsWithin`: end-to-end streaming execution from `Data.init words` using
  total space `< spaceBound` and total Word-RAM instructions `≤ timeBound`.

## Main results

* `StreamingEnumerator.ofRealizesBounded`: compiles any `Memory.Prog` pair
  `(initProg : Unit → Memory.Prog Cursor, stepProg : Cursor → Memory.Prog Cursor)` certified by
  `RealizesBounded .exact` into a concrete `StreamingEnumerator r` on `Basis.standard` whose
  every `load` and `store` stays strictly below the `O(n)` memory frontier and whose total
  Word-RAM instruction count is bounded by a fixed constant multiple of the summed `memoryCost`
  and local work across initialization and all batches.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Replace any unreachable `.rand` node in a `Code B r` with a register no-op so deterministic
code satisfies `Code.IsRandFree` while preserving all `ExecBoundedExact` runs. -/
@[expose] def stripRandCode {B : Basis} {r : ℕ} (idle : Fin r) : Code B r → Code B r
  | .op o => .op o
  | .seq c₁ c₂ => .seq (stripRandCode idle c₁) (stripRandCode idle c₂)
  | .branch g p q => .branch g (stripRandCode idle p) (stripRandCode idle q)
  | .loop g body => .loop g (stripRandCode idle body)
  | .rand _ _ => .op (.copy idle idle)

theorem isRandFree_stripRandCode {B : Basis} {r : ℕ} (idle : Fin r) (c : Code B r) :
    (stripRandCode idle c).IsRandFree := by
  induction c with
  | op _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | loop _ _ ih => exact ih
  | rand _ _ => trivial

theorem not_readsWidth_stripRandCode {B : Basis} {r : ℕ} (idle : Fin r) {c : Code B r}
    (hc : ¬c.ReadsWidth) : ¬(stripRandCode idle c).ReadsWidth := by
  induction c with
  | op o => exact hc
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [Code.ReadsWidth, not_or] at hc
    simp only [stripRandCode, Code.ReadsWidth, not_or]
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | branch g c₁ c₂ ih₁ ih₂ =>
    simp only [Code.ReadsWidth, not_or] at hc
    simp only [stripRandCode, Code.ReadsWidth, not_or]
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | loop g body ih =>
    exact ih hc
  | rand _ _ =>
    simp [stripRandCode, Code.ReadsWidth, Op.ReadsWidth]

theorem execBoundedExact_stripRandCode {B : Basis} {r w L : ℕ} (idle : Fin r)
    {c : Code B r} {x y : Data r} {n : ℕ}
    (h : ExecBoundedExact w L c x y n) :
    ExecBoundedExact w L (stripRandCode idle c) x y n := by
  induction h with
  | op hacc heval => exact .op hacc heval
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hg _ ih => exact .branch_pos hg ih
  | branch_neg hg _ ih => exact .branch_neg hg ih
  | loop_exit hg => exact .loop_exit hg
  | loop_iter hg _ _ ih₁ ih₂ => exact .loop_iter hg ih₁ ih₂

theorem execBounded_stripRandCode {B : Basis} {r w L T : ℕ} (idle : Fin r)
    {c : Code B r} {x y : Data r} (h : ExecBounded w L c x y T) :
    ExecBounded w L (stripRandCode idle c) x y T := by
  rcases h with ⟨n, hn, he⟩
  exact ⟨n, hn, execBoundedExact_stripRandCode idle he⟩

/-- A deterministic, width-blind streaming Word-RAM enumerator with `r` registers on
`Cslib.WordRAM.Basis.standard`.

Starting from `Data.init words`, `initCode` runs once to allocate and initialize the `O(n)`-word
workspace and cursor. Each subsequent invocation of `nextBatchCode` while `doneReg = 0` computes
one batch into the length-prefixed `outputList` at `outBufReg` and advances the cursor in place,
with every `load` and `store` strictly below the shared space bound. -/
structure StreamingEnumerator (r : ℕ) where
  /-- Initialization routine run once on `Data.init words`. -/
  initCode : Code .standard r
  /-- Batch-step routine run repeatedly until `doneReg ≠ 0`. -/
  nextBatchCode : Code .standard r
  /-- Register holding the memory frontier. -/
  frontierReg : Fin r
  /-- Register holding `0` while more batches remain and a nonzero value once finished. -/
  doneReg : Fin r
  /-- Register holding the base address of the current batch's length-prefixed `outputList`. -/
  outBufReg : Fin r
  /-- Both routines are width-blind (`¬ReadsWidth`). -/
  not_readsWidth : ¬initCode.ReadsWidth ∧ ¬nextBatchCode.ReadsWidth
  /-- Both routines are strictly deterministic (`IsRandFree`). -/
  isRandFree : initCode.IsRandFree ∧ nextBatchCode.IsRandFree

/-- Multi-batch streaming execution of `E.nextBatchCode` from machine state `x` with every memory
access strictly below `spaceBound`, emitting `batches` in `steps` total Word-RAM instructions. -/
inductive StreamingEnumerator.RunBatches {r : ℕ} (E : StreamingEnumerator r)
    (w spaceBound : ℕ) : Data r → List (List ℕ) → ℕ → Prop
  | done {x : Data r} (hdone : x.regs E.doneReg ≠ 0) :
      E.RunBatches w spaceBound x [] 0
  | step {x y : Data r} {t restSteps : ℕ} {restBatches : List (List ℕ)}
      (hnotdone : x.regs E.doneReg = 0)
      (hexec : ExecBounded w spaceBound E.nextBatchCode x y t)
      (hnext : E.RunBatches w spaceBound y restBatches restSteps) :
      E.RunBatches w spaceBound x (outputList y.mem (y.regs E.outBufReg) :: restBatches)
        (t + restSteps)

/-- Complete streaming Word-RAM run of `E` on `Data.init words` using total memory strictly below
`spaceBound` (`ExecBounded w spaceBound`) and at most `timeBound` total Word-RAM instructions,
emitting the sequence of word batches `batches`. -/
@[expose] def StreamingEnumerator.RunsWithin {r : ℕ} (E : StreamingEnumerator r)
    (w : ℕ) (words : List ℕ) (batches : List (List ℕ)) (timeBound spaceBound : ℕ) : Prop :=
  ∃ (x₀ : Data r) (tInit tLoop : ℕ),
    ExecBounded w spaceBound E.initCode (Data.init words) x₀ tInit ∧
    E.RunBatches w spaceBound x₀ batches tLoop ∧
    tInit + tLoop ≤ timeBound

theorem StreamingEnumerator.RunBatches.mono_space {r : ℕ} {E : StreamingEnumerator r}
    {w L₁ L₂ : ℕ} {x : Data r} {batches : List (List ℕ)} {steps : ℕ}
    (h : E.RunBatches w L₁ x batches steps) (hL : L₁ ≤ L₂) :
    E.RunBatches w L₂ x batches steps := by
  induction h with
  | done hdone => exact .done hdone
  | step hnd hexec _ ih => exact .step hnd (hexec.mono_bound hL) ih

theorem StreamingEnumerator.RunsWithin.mono {r : ℕ} {E : StreamingEnumerator r}
    {w : ℕ} {words : List ℕ} {batches : List (List ℕ)} {T₁ T₂ L₁ L₂ : ℕ}
    (h : E.RunsWithin w words batches T₁ L₁) (hT : T₁ ≤ T₂) (hL : L₁ ≤ L₂) :
    E.RunsWithin w words batches T₂ L₂ := by
  obtain ⟨x₀, tInit, tLoop, hI, hLrun, hle⟩ := h
  exact ⟨x₀, tInit, tLoop, hI.mono_bound hL, hLrun.mono_space hL, hle.trans hT⟩

/-- Abstract streaming execution of a `Memory.Prog` pair `(initProg, stepProg)` on `Memory.spec`,
tracking valid memory histories, the emitted batches, summed `memoryCost + work`, and peak
memory frontier. -/
inductive MemoryBatchRun {Cursor : Type} (stepProg : Cursor → Memory.Prog Cursor)
    (doneOf outBufOf : Cursor → ℕ) (safeStep : ℕ → Cursor → Memory.State → Prop)
    (workStep : Cursor → Memory.State → ℕ) (w : ℕ) :
    Cursor → Memory.State → List (List ℕ) → ℕ → ℕ → Prop
  | done {c : Cursor} {s : Memory.State} (hdone : doneOf c ≠ 0) :
      MemoryBatchRun stepProg doneOf outBufOf safeStep workStep w c s [] 0 s.frontier
  | step {c : Cursor} {s : Memory.State} {restBatches : List (List ℕ)}
      {restCost restPeak : ℕ}
      (hnotdone : doneOf c = 0)
      (hsafe : safeStep w c s)
      (hval : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (stepProg c)))
      (hnext : MemoryBatchRun stepProg doneOf outBufOf safeStep workStep w
        ((Memory.spec 0).clientResult s (stepProg c))
        ((Memory.spec 0).clientState s (stepProg c))
        restBatches restCost restPeak) :
      MemoryBatchRun stepProg doneOf outBufOf safeStep workStep w c s
        (outputList ((Memory.spec 0).clientState s (stepProg c)).mem
          (outBufOf ((Memory.spec 0).clientResult s (stepProg c))) :: restBatches)
        ((memoryCost (stepProg c) s + workStep c s + 1) + restCost)
        (max ((Memory.spec 0).clientState s (stepProg c)).frontier restPeak)

private theorem inputPrefix_zero_execBounded {r w : ℕ} (frontier ptr : Fin r)
    (hp : ptr ≠ frontier) (words : List ℕ)
    (hw : Fits w (words.length + 1)) (hin : InputFits w words) :
    ∃ y, ExecBounded w (words.length + 1)
        (inputPrefix frontier ptr (fun i : Fin 0 ↦ i.elim0)) (Data.init words) y 5 ∧
      y.Bounded w ∧ memoryState frontier y = Memory.State.init words := by
  let x : Data r := Data.init words
  let x₁ := x.set ptr 0
  let x₂ := x₁.set frontier words.length
  let x₃ := x₂.set ptr 1
  let x₄ := x₃.set frontier (words.length + 1)
  have e₁ : ExecBounded (B := .exact) w (words.length + 1) (.op (.const ptr 0)) x x₁ 1 :=
    ExecBounded.op (B := .exact) (o := .const ptr 0) trivial
      (by simp [Op.eval_const, Data.put_of_fits (fits_zero w), x₁])
  have e₂ : ExecBounded (B := .exact) w (words.length + 1) (.op (.load frontier ptr)) x₁ x₂ 1 :=
    ExecBounded.op (B := .exact) (o := .load frontier ptr)
      (by change x₁.regs ptr < words.length + 1; simp [x₁])
      (by simp [Op.eval_load, x₁, x₂, x])
  have e₃ : ExecBounded (B := .exact) w (words.length + 1) (.op (.const ptr 1)) x₂ x₃ 1 :=
    ExecBounded.op (B := .exact) (o := .const ptr 1) trivial
      (by simp [Op.eval_const, Data.put_of_fits (hw.of_le (Nat.le_add_left 1 words.length)), x₃])
  have e₄ : ExecBounded (B := .exact) w (words.length + 1)
      (.op (.exactBin .add frontier frontier ptr)) x₃ x₄ 1 :=
    ExecBounded.op (B := .exact) (o := .exactBin .add frontier frontier ptr) trivial
      (by simp [Op.eval_exactBin, BinOp.evalExact, x₄, x₃, x₂, hp.symm, Data.put_of_fits hw])
  have e₅ : ExecBounded (B := .exact) w (words.length + 1) (.op (.copy ptr ptr)) x₄ x₄ 1 :=
    ExecBounded.op (B := .exact) (o := .copy ptr ptr) trivial (by simp [Op.eval_copy, Data.set])
  have he : ExecBounded w (words.length + 1)
      (inputPrefix frontier ptr (fun i : Fin 0 ↦ i.elim0)) x x₄ 5 :=
    (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))).mono (by omega)
  refine ⟨x₄, he, he.bounded (Data.Bounded.init hin), ?_⟩
  apply Memory.State.ext
  · rfl
  · change x₄.regs frontier = words.length + 1
    simp [x₄]

private theorem inputPrefix_zero_not_readsWidth {r : ℕ} (frontier ptr : Fin r) :
    ¬(inputPrefix frontier ptr (fun i : Fin 0 ↦ i.elim0)).ReadsWidth := by
  simp [inputPrefix, inputLoads, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin, Basis.exact]

/-- Compile any `RealizesBounded .exact`-certified initialization and batch-step `Memory.Prog`
pair into a concrete, width-blind, deterministic `StreamingEnumerator r` on `Basis.standard`.

`cursorEnc` must place `doneOf c` at coordinate `0` and `outBufOf c` at coordinate `1`
(assuming `2 ≤ l`). Every Word-RAM memory access stays strictly below the peak memory frontier,
and total instructions are bounded by `C * (initCharge + loopCharge + 1)`. -/
theorem StreamingEnumerator.ofRealizesBounded
    {Cursor : Type} {l : ℕ} (hl : 2 ≤ l)
    (cursorEnc : Cursor ↪ (Fin l → ℕ))
    (doneOf outBufOf : Cursor → ℕ)
    (hdone_enc : ∀ c, cursorEnc c ⟨0, by omega⟩ = doneOf c)
    (hout_enc : ∀ c, cursorEnc c ⟨1, by omega⟩ = outBufOf c)
    {initProg : Unit → Memory.Prog Cursor}
    {stepProg : Cursor → Memory.Prog Cursor}
    {safeInit : ℕ → Unit → Memory.State → Prop}
    {workInit : Unit → Memory.State → ℕ}
    {safeStep : ℕ → Cursor → Memory.State → Prop}
    {workStep : Cursor → Memory.State → ℕ}
    (hInit : RealizesBounded .exact initProg (WordEncoding.encode (α := Unit)) cursorEnc
      safeInit workInit)
    (hStep : RealizesBounded .exact stepProg cursorEnc cursorEnc safeStep workStep) :
    ∃ r C : ℕ, ∃ E : StreamingEnumerator r,
      ∀ (w : ℕ) (words : List ℕ) (batches : List (List ℕ)) (loopCost loopPeak : ℕ),
        Fits w (words.length + 1) →
        InputFits w words →
        safeInit w () (Memory.State.init words) →
        (Memory.spec w).ValidHistory (Memory.State.init words)
          ((Memory.spec w).clientHistory (Memory.State.init words) (initProg ())) →
        let c₀ := (Memory.spec 0).clientResult (Memory.State.init words) (initProg ())
        let s₀ := (Memory.spec 0).clientState (Memory.State.init words) (initProg ())
        MemoryBatchRun stepProg doneOf outBufOf safeStep workStep w c₀ s₀
          batches loopCost loopPeak →
        let initCharge := memoryCost (initProg ()) (Memory.State.init words) +
          workInit () (Memory.State.init words) + 1
        E.RunsWithin w words batches
          (C * (initCharge + loopCost + 1)) (max s₀.frontier loopPeak) := by
  obtain ⟨n₁, C₁, emit₁, hSpec₁⟩ := hInit
  obtain ⟨n₂, C₂, emit₂, hSpec₂⟩ := hStep
  let nMax := max n₁ n₂
  -- Register layout:
  --   0                  : frontierReg
  --   1                  : ptrReg (for inputPrefix / copyBank idle)
  --   2 .. 2+l-1         : curReg (live Cursor registers; curReg 0 = done, curReg 1 = outBuf)
  --   2+l .. 2+2l+nMax   : stepTmp (l + nMax + 1 scratch/output registers for stepProg)
  let r : ℕ := 2 + l + (l + nMax + 1)
  let frontierReg : Fin r := ⟨0, by omega⟩
  let ptrReg : Fin r := ⟨1, by omega⟩
  let curReg : Fin l → Fin r := fun i ↦ ⟨2 + i.val, by omega⟩
  let initTmp : Fin (l + n₁ + 1) → Fin r := fun j ↦
    if h : j.val < l then curReg ⟨j.val, h⟩
    else ⟨2 + l + (j.val - l), by omega⟩
  let stepTmp : Fin (l + n₂ + 1) → Fin r := fun j ↦ ⟨2 + l + j.val, by omega⟩
  let stepOut : Fin l → Fin r := fun i ↦ stepTmp (Fin.castAdd (n₂ + 1) i)
  have hcur_inj : Function.Injective curReg := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [curReg] at this; omega)
  have hinitTmp_inj : Function.Injective initTmp := by
    intro a b h
    have hv := congrArg Fin.val h
    by_cases ha : a.val < l <;> by_cases hb : b.val < l <;>
      simp only [initTmp, curReg, ha, hb, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
  have hstepTmp_inj : Function.Injective stepTmp := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [stepTmp] at this; omega)
  have hptr_ne_fr : ptrReg ≠ frontierReg := by
    intro h; have := congrArg Fin.val h; simp [ptrReg, frontierReg] at this
  have hinit_not_fr : ∀ j, initTmp j ≠ frontierReg := by
    intro j h
    have hv := congrArg Fin.val h
    by_cases hj : j.val < l <;> simp only [initTmp, curReg, frontierReg, hj, ↓reduceDIte] at hv <;>
      omega
  have hstep_not_fr : ∀ j, stepTmp j ≠ frontierReg := by
    intro j h; have hv := congrArg Fin.val h; dsimp [stepTmp, frontierReg] at hv; omega
  have hcur_not_fr : ∀ i, curReg i ≠ frontierReg := by
    intro i h; have hv := congrArg Fin.val h; dsimp [curReg, frontierReg] at hv; omega
  have hcur_disj_step : ∀ i j, curReg i ≠ stepTmp j := by
    intro i j h; have hv := congrArg Fin.val h; dsimp [curReg, stepTmp] at hv; omega
  have hstepOut_disj_cur : ∀ i j, stepOut i ≠ curReg j := fun i j h ↦
    hcur_disj_step j (Fin.castAdd (n₂ + 1) i) h.symm
  let src0 : Fin 0 → Fin r := fun i ↦ i.elim0
  have hSpec₁' := hSpec₁ frontierReg src0 initTmp hinitTmp_inj (fun i ↦ i.elim0) hinit_not_fr
    (fun i ↦ i.elim0)
  have hSpec₂' := hSpec₂ frontierReg curReg stepTmp hstepTmp_inj hcur_disj_step hstep_not_fr
    hcur_not_fr
  let rawInit : Code .exact r :=
    .seq (inputPrefix frontierReg ptrReg src0) (emit₁ frontierReg src0 initTmp)
  let rawStep : Code .exact r :=
    .seq (emit₂ frontierReg curReg stepTmp) (copyBank stepOut curReg ptrReg)
  let initCode : Code .standard r :=
    stripRandCode ptrReg (rawInit.mapSimulates .exactStandard)
  let nextBatchCode : Code .standard r :=
    stripRandCode ptrReg (rawStep.mapSimulates .exactStandard)
  have hInit_nrw : ¬initCode.ReadsWidth := by
    apply not_readsWidth_stripRandCode
    intro h
    have h' := Code.readsWidth_of_mapSimulates .exactStandard h
    simp only [rawInit, Code.ReadsWidth] at h'
    rcases h' with h1 | h2
    · exact inputPrefix_zero_not_readsWidth frontierReg ptrReg h1
    · exact hSpec₁'.1 h2
  have hStep_nrw : ¬nextBatchCode.ReadsWidth := by
    apply not_readsWidth_stripRandCode
    intro h
    have h' := Code.readsWidth_of_mapSimulates .exactStandard h
    simp only [rawStep, Code.ReadsWidth] at h'
    rcases h' with h1 | h2
    · exact hSpec₂'.1 h1
    · exact copyBank_not_readsWidth stepOut curReg ptrReg h2
  let E : StreamingEnumerator r := {
    initCode := initCode
    nextBatchCode := nextBatchCode
    frontierReg := frontierReg
    doneReg := curReg ⟨0, by omega⟩
    outBufReg := curReg ⟨1, by omega⟩
    not_readsWidth := ⟨hInit_nrw, hStep_nrw⟩
    isRandFree := ⟨isRandFree_stripRandCode _ _, isRandFree_stripRandCode _ _⟩
  }
  let C : ℕ := max (C₁ + 5) (C₂ + l + 1)
  refine ⟨r, C, E, ?_⟩
  intro w words batches loopCost loopPeak hw hin hsafeInit hvalInit c₀ s₀ hrun initCharge
  -- Phase 1: Execute `initCode` from `Data.init words`.
  obtain ⟨x_pre, hpre_exec, hpre_bdd, hpre_mem⟩ :=
    inputPrefix_zero_execBounded frontierReg ptrReg hptr_ne_fr words hw hin
  have harg0 : x_pre.regs ∘ src0 = WordEncoding.encode () := funext fun i ↦ i.elim0
  obtain ⟨x₀, hx₀_exec, hx₀_mem, hx₀_out, _⟩ :=
    hSpec₁'.2 w () x_pre hpre_bdd harg0 (hpre_mem.symm ▸ hsafeInit) (hpre_mem.symm ▸ hvalInit)
  rw [hpre_mem] at hx₀_exec hx₀_mem hx₀_out
  have hfr_init_le : words.length + 1 ≤ s₀.frontier := by
    have hfr := Memory.frontier_le_run (w := 0) (Memory.State.init words)
      ((Memory.spec 0).clientHistory (Memory.State.init words) (initProg ()))
    have hs0_eq : ((Memory.spec 0).run (Memory.State.init words)
        ((Memory.spec 0).clientHistory (Memory.State.init words) (initProg ()))).1 = s₀ := by
      simp [s₀, StateTransitionSpec.run_runClient, StateTransitionSpec.clientState]
    rw [hs0_eq] at hfr
    simpa [Memory.State.init, Nat.add_comm] using hfr
  have hx₀_fr : x₀.regs frontierReg = s₀.frontier := by
    rw [clientState_width] at hx₀_mem
    have := congrArg Memory.State.frontier hx₀_mem
    simpa [memoryState, s₀] using this
  have hS : s₀.frontier ≤ max s₀.frontier loopPeak := le_max_left _ _
  have hpre_mono : ExecBounded w (max s₀.frontier loopPeak)
      (inputPrefix frontierReg ptrReg src0) (Data.init words) x_pre 5 :=
    hpre_exec.mono_bound (hfr_init_le.trans hS)
  have hx₀_mono : ExecBounded w (max s₀.frontier loopPeak)
      (emit₁ frontierReg src0 initTmp) x_pre x₀ (C₁ * initCharge) := by
    have h1 : ExecBounded w s₀.frontier
        (emit₁ frontierReg src0 initTmp) x_pre x₀ (C₁ * initCharge) := by
      simpa [Realizes.execBounded, hx₀_fr, initCharge] using hx₀_exec
    exact h1.mono_bound hS
  have hInit_exec : ExecBounded w (max s₀.frontier loopPeak)
      E.initCode (Data.init words) x₀ (5 + C₁ * initCharge) :=
    execBounded_stripRandCode ptrReg ((hpre_mono.seq hx₀_mono).mapSimulates .exactStandard)
  have hx₀_bdd : x₀.Bounded w := hx₀_exec.bounded hpre_bdd
  have hx₀_cur : x₀.regs ∘ curReg = cursorEnc c₀ := by
    funext i
    have hi := hx₀_out i
    have htmp_eq : initTmp (Fin.castAdd (n₁ + 1) i) = curReg i := by
      simp [initTmp, i.isLt]
    rw [htmp_eq, clientResult_width] at hi
    exact hi
  -- Phase 2: Induct over `MemoryBatchRun` to execute `E.RunBatches`.
  have hLoop : ∀ {c : Cursor} {s : Memory.State} {bs : List (List ℕ)} {cost peak : ℕ},
      MemoryBatchRun stepProg doneOf outBufOf safeStep workStep w c s bs cost peak →
      ∀ (x : Data r) (S : ℕ),
        x.Bounded w →
        memoryState frontierReg x = s →
        x.regs ∘ curReg = cursorEnc c →
        peak ≤ S →
        ∃ tLoop, E.RunBatches w S x bs tLoop ∧ tLoop ≤ (C₂ + l + 1) * cost := by
    intro c s bs cost peak hmr
    induction hmr with
    | @done c _ hdone =>
      intro x S _ _ hcur _
      refine ⟨0, .done ?_, Nat.zero_le _⟩
      have h0 : x.regs E.doneReg = doneOf c := by
        change (x.regs ∘ curReg) ⟨0, by omega⟩ = _
        rw [hcur, hdone_enc]
      rw [h0]
      exact hdone
    | @step c s restBatches restCost restPeak hnotdone hsafe hval hnext ih =>
      intro x S hxbdd hxmem hcur hpeakS
      obtain ⟨y₁, hy₁_exec, hy₁_mem, hy₁_out, hy₁_frame⟩ :=
        hSpec₂'.2 w c x hxbdd hcur (hxmem.symm ▸ hsafe) (hxmem.symm ▸ hval)
      rw [hxmem] at hy₁_exec hy₁_mem hy₁_out
      let c' := (Memory.spec 0).clientResult s (stepProg c)
      let s' := (Memory.spec 0).clientState s (stepProg c)
      have hy₁_fr : y₁.regs frontierReg = s'.frontier := by
        rw [clientState_width] at hy₁_mem
        have := congrArg Memory.State.frontier hy₁_mem
        simpa [memoryState, s'] using this
      have hy₁_bdd : y₁.Bounded w := hy₁_exec.bounded hxbdd
      obtain ⟨y₂, hy₂_within, hy₂_mem, hy₂_regs, hy₂_frame⟩ :=
        copyBank_exec stepOut curReg ptrReg hcur_inj hstepOut_disj_cur w y₁
      have hy₂_exec : ExecBounded w S (copyBank stepOut curReg ptrReg) y₁ y₂ (l + 1) :=
        ExecBounded.of_execWithin_regOnly (copyBank_isRegOnlyCode _ _ _) hy₂_within
      have hy₁_mono : ExecBounded w S (emit₂ frontierReg curReg stepTmp) x y₁
          (C₂ * (memoryCost (stepProg c) s + workStep c s + 1)) := by
        have h1 : ExecBounded w s'.frontier (emit₂ frontierReg curReg stepTmp) x y₁
            (C₂ * (memoryCost (stepProg c) s + workStep c s + 1)) := by
          simpa [Realizes.execBounded, hy₁_fr] using hy₁_exec
        exact h1.mono_bound ((le_max_left s'.frontier restPeak).trans hpeakS)
      have hstep_exec : ExecBounded w S E.nextBatchCode x y₂
          (C₂ * (memoryCost (stepProg c) s + workStep c s + 1) + (l + 1)) :=
        execBounded_stripRandCode ptrReg ((hy₁_mono.seq hy₂_exec).mapSimulates .exactStandard)
      have hy₂_bdd : y₂.Bounded w := hy₂_exec.bounded hy₁_bdd
      have hy₂_mstate : memoryState frontierReg y₂ = s' := by
        apply Memory.State.ext
        · change y₂.mem = s'.mem
          rw [hy₂_mem]
          rw [clientState_width] at hy₁_mem
          have := congrArg Memory.State.mem hy₁_mem
          simpa [memoryState, s'] using this
        · change y₂.regs frontierReg = s'.frontier
          rw [hy₂_frame frontierReg (fun j ↦ hcur_not_fr j)]
          exact hy₁_fr
      have hy₂_cur : y₂.regs ∘ curReg = cursorEnc c' := by
        funext i
        change y₂.regs (curReg i) = cursorEnc c' i
        rw [hy₂_regs i]
        simpa [stepOut, clientResult_width, c'] using hy₁_out i
      obtain ⟨tRest, hRest, htRest_le⟩ :=
        ih y₂ S hy₂_bdd hy₂_mstate hy₂_cur ((le_max_right s'.frontier restPeak).trans hpeakS)
      have hx_notdone : x.regs E.doneReg = 0 := by
        change (x.regs ∘ curReg) ⟨0, by omega⟩ = 0
        rw [hcur, hdone_enc]
        exact hnotdone
      have hout_eq : outputList y₂.mem (y₂.regs E.outBufReg) =
          outputList s'.mem (outBufOf c') := by
        have hmem_eq : y₂.mem = s'.mem := congrArg Memory.State.mem hy₂_mstate
        have hreg_eq : y₂.regs E.outBufReg = outBufOf c' := by
          change (y₂.regs ∘ curReg) ⟨1, by omega⟩ = outBufOf c'
          rw [hy₂_cur, hout_enc]
        rw [hmem_eq, hreg_eq]
      let stepCharge := memoryCost (stepProg c) s + workStep c s + 1
      refine ⟨C₂ * stepCharge + (l + 1) + tRest, ?_, ?_⟩
      · rw [← hout_eq]
        exact .step hx_notdone hstep_exec hRest
      · have h1 : C₂ * stepCharge + (l + 1) ≤ (C₂ + l + 1) * stepCharge := by
          have hs1 : 1 ≤ stepCharge := Nat.le_add_left 1 _
          nlinarith
        have h2 : (C₂ + l + 1) * (stepCharge + restCost) =
            (C₂ + l + 1) * stepCharge + (C₂ + l + 1) * restCost := Nat.mul_add _ _ _
        change C₂ * stepCharge + (l + 1) + tRest ≤ (C₂ + l + 1) * (stepCharge + restCost)
        omega
  have hx₀_mstate : memoryState frontierReg x₀ = s₀ := by
    rw [clientState_width] at hx₀_mem
    exact hx₀_mem
  obtain ⟨tLoop, hLoop_run, htLoop_le⟩ :=
    hLoop hrun x₀ (max s₀.frontier loopPeak) hx₀_bdd hx₀_mstate hx₀_cur (le_max_right _ _)
  refine ⟨x₀, 5 + C₁ * initCharge, tLoop, hInit_exec, hLoop_run, ?_⟩
  have hC1 : C₁ + 5 ≤ C := le_max_left _ _
  have hC2 : C₂ + l + 1 ≤ C := le_max_right _ _
  have hi1 : 1 ≤ initCharge := Nat.le_add_left 1 _
  have hinit_le : 5 + C₁ * initCharge ≤ C * initCharge := by nlinarith
  have hloop_le : tLoop ≤ C * loopCost := htLoop_le.trans (Nat.mul_le_mul_right loopCost hC2)
  have hsum : C * initCharge + C * loopCost ≤ C * (initCharge + loopCost + 1) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left C (Nat.le_succ _)
  omega

end Papers.arxiv_2112_14980

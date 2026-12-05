module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.DynGraphDB
public import Papers.arxiv_2101_01945.RAMUndoLog

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Enumerator Embedding & Undo-Rollback Harness

Provides a reusable, frame-preserving Word-RAM harness for embedding any `E : RAMDynamicEnumerator`
inside a host reduction (such as `OMv` in Theorem 6.3(1)/7.6(1) and `Triangle` in Theorem
6.3(2)/7.6(2)) so that:
- `E`'s persistent state lives in registers `≥ 40` and memory slice `15` (banks
  `Nat.pair 15 b ≥ 225`);
- `E`'s redirected 4-bank input `(D₀, q)` lives in host banks `0..3` (with bank `14` permanently
  zero for out-of-range bank reads `b ≥ 4`);
- `dynEnumUndoCollect E` checkpoints `E`'s registers into bank `6`, executes `E.enumInit` and up to
  `regs 19` calls to `E.enumNext` under `RAMProg.withUndoLog` (logging into banks `7, 8, 9`),
  records emitted pairs into host banks `4, 5` with count in register `20`, and then unwinds all
  logged writes (`RAMProg.undoUnwind`) and restores `E`'s registers (`RAMProg.restoreRegs`),
  leaving `E`'s persistent state bit-for-bit identical to before the enumeration.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Redirected input bank-length register map: banks `0..3` live in registers `10..13`;
all `b ≥ 4` read the zero register `28`. -/
@[expose] def dbLenReg (b : ℕ) : ℕ := if b < 4 then 10 + b else 28

theorem dbLenReg_eq (b : ℕ) :
    dbLenReg b = if b < 4 then 10 + b else 28 := rfl

/-- Redirected input bank-index register map: banks `0..3` live in registers `14..17` (holding
`0..3`); all `b ≥ 4` read register `29` (holding empty bank `14`). -/
@[expose] def dbInBankReg (b : ℕ) : ℕ := if b < 4 then 14 + b else 29

theorem dbInBankReg_eq (b : ℕ) :
    dbInBankReg b = if b < 4 then 14 + b else 29 := rfl

/-- Embed a sub-program `p` of a `RAMDynamicEnumerator` at register offset `40`, memory slice
register `18` (slice `15`), with redirected 4-bank input `(dbLenReg, dbInBankReg)`. -/
@[expose] def dynEmbedProg (p : RAMProg) : RAMProg :=
  p.embedSub 40 (.reg 18) dbLenReg (fun b ↦ .reg (dbInBankReg b))

theorem dynEmbedProg_eq (p : RAMProg) :
    dynEmbedProg p = p.embedSub 40 (.reg 18) dbLenReg (fun b ↦ .reg (dbInBankReg b)) := rfl

/-- Number of registers of `E` checkpointed around undo-logged enumeration: covers every register
written by `E.enumInit` or `E.enumNext`. -/
@[expose] def dynEnumSaveCount (E : RAMDynamicEnumerator) : ℕ :=
  max E.enumInit.maxWriteReg E.enumNext.maxWriteReg

theorem dbLenReg_lt40 (b : ℕ) : dbLenReg b < 40 := by
  dsimp only [dbLenReg]; split_ifs <;> omega

theorem dbInBankReg_lt40 (b : ℕ) : dbInBankReg b < 40 := by
  dsimp only [dbInBankReg]; split_ifs <;> omega

private theorem avoids_shiftRegs_ge40 {P : ℕ → Prop} (hP : ∀ r, P r → r < 40) :
    ∀ e : RAMExpr, (e.shiftRegs 40).AvoidsRegs P
  | .lit _ | .inLen _ => trivial
  | .reg r => fun h ↦ by have := hP _ h; omega
  | .binOp _ e₁ e₂ => ⟨avoids_shiftRegs_ge40 hP e₁, avoids_shiftRegs_ge40 hP e₂⟩

theorem runEnumFrom_go_eq_of_le (E : RAMDynamicEnumerator) (inp : RAMInput) :
    ∀ {f₁ f₂ : ℕ} {st : RAMState}, f₁ ≤ f₂ →
      (RAMDynamicEnumerator.runEnumFrom.go E inp f₁ st).2.2.2 = true →
      RAMDynamicEnumerator.runEnumFrom.go E inp f₂ st =
        RAMDynamicEnumerator.runEnumFrom.go E inp f₁ st
  | 0, _, _, _, hd => by simp [RAMDynamicEnumerator.runEnumFrom_go_zero] at hd
  | _ + 1, 0, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, st, hle, hd => by
    simp only [
      RAMDynamicEnumerator.runEnumFrom_go_succ] at hd ⊢
    split_ifs with h0
    · rfl
    · simp only [h0, ↓reduceIte] at hd
      rw [runEnumFrom_go_eq_of_le E inp (Nat.le_of_succ_le_succ hle) hd]

theorem enumTraceWordBounded_of_le (E : RAMDynamicEnumerator) (inp : RAMInput) (B : ℕ) :
    ∀ {f₁ f₂ t0 : ℕ} {st : RAMState}, f₁ ≤ f₂ →
      (RAMDynamicEnumerator.runEnumFrom.go E inp f₁ st).2.2.2 = true →
      E.EnumTraceWordBounded inp B f₁ t0 st →
      E.EnumTraceWordBounded inp B f₂ t0 st
  | 0, _, _, _, _, hd, _ => by simp [RAMDynamicEnumerator.runEnumFrom_go_zero] at hd
  | _ + 1, 0, _, _, hle, _, _ => by omega
  | f₁ + 1, f₂ + 1, t0, st, hle, hd, hwb => by
    simp only [
      RAMDynamicEnumerator.runEnumFrom_go_succ] at hd
    simp only [
      RAMDynamicEnumerator.EnumTraceWordBounded_succ] at hwb ⊢
    refine ⟨hwb.1, ?_⟩
    by_cases h0 : (E.enumNext.exec inp st).1.regs E.hasItemReg = 0
    · exact Or.inl h0
    · simp only [h0, ↓reduceIte] at hd
      rcases hwb.2 with h0' | hrest
      · exact absurd h0' h0
      · exact Or.inr (enumTraceWordBounded_of_le E inp B (Nat.le_of_succ_le_succ hle) hd hrest)

theorem replayUndo_untouched_bank {bB bA bV : ℕ} {log : ℕ → ℕ → ℕ} {b a : ℕ} :
    ∀ (k : ℕ) (m : ℕ → ℕ → ℕ), (∀ i < k, log bB i ≠ b) →
      replayUndo bB bA bV log k m b a = m b a
  | 0, _, _ => rfl
  | k + 1, m, h => by
    dsimp only [replayUndo_zero, replayUndo_succ]
    rw [replayUndo_untouched_bank k _ (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))]
    have hne : b ≠ log bB k := (h k (Nat.lt_succ_self k)).symm
    simp [hne]

private theorem avoids_redirectInExpr {P : ℕ → Prop}
    (hlen : ∀ b, ¬ P (dbLenReg b)) :
    ∀ e : RAMExpr, e.AvoidsRegs P → (e.redirectIn dbLenReg).AvoidsRegs P
  | .lit _, _ => trivial
  | .reg _, h => h
  | .inLen b, _ => hlen b
  | .binOp _ e₁ e₂, ⟨h₁, h₂⟩ =>
    ⟨avoids_redirectInExpr hlen e₁ h₁, avoids_redirectInExpr hlen e₂ h₂⟩

private theorem avoids_dynEmbedProg {P : ℕ → Prop}
    (h40 : ∀ r, P r → r < 40) (h18 : ¬ P 18)
    (hlen : ∀ b, ¬ P (dbLenReg b)) (hin : ∀ b, ¬ P (dbInBankReg b)) :
    ∀ p : RAMProg, (dynEmbedProg p).AvoidsRegs P := by
  have he : ∀ e : RAMExpr, ((e.shiftRegs 40).redirectIn dbLenReg).AvoidsRegs P :=
    fun e ↦ avoids_redirectInExpr hlen _ (avoids_shiftRegs_ge40 h40 e)
  intro p
  induction p with
  | skip => trivial
  | assign r e =>
    exact ⟨fun h ↦ by have := h40 _ h; omega, he e⟩
  | readIn r b idx =>
    exact ⟨fun h ↦ by have := h40 _ h; omega, hin b, he idx⟩
  | load r b a =>
    exact ⟨fun h ↦ by have := h40 _ h; omega, ⟨h18, he b⟩, he a⟩
  | store b a v =>
    exact ⟨⟨h18, he b⟩, he a, he v⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite c _ _ ih₁ ih₂ => exact ⟨he c, ih₁, ih₂⟩
  | forRange rIdx bound _ ih =>
    exact ⟨fun h ↦ by have := h40 _ h; omega, he bound, ih⟩
  | whileFuel fuel cond _ ih =>
    exact ⟨he fuel, he cond, ih⟩

/-- Host-state invariant coupling a host `RAMState` `stH` with the simulated state `stE` of an
embedded `RAMDynamicEnumerator` on 4-bank input `inpDB` (`numBanks = 4`). -/
@[expose] def DynHostInv (inpDB : RAMInput) (stE stH : RAMState) : Prop :=
  stH.regs 18 = 15 ∧
  (∀ b, stH.regs (dbLenReg b) = inpDB.bankLen b) ∧
  (∀ b < 4, stH.regs (14 + b) = b) ∧
  stH.regs 29 = 14 ∧
  (∀ b a, stH.mem (stH.regs (dbInBankReg b)) a = inpDB.read b a) ∧
  (∀ r, stH.regs (40 + r) = stE.regs r) ∧
  (∀ b a, stH.mem (Nat.pair 15 b) a = stE.mem b a)

theorem DynHostInv.inBankReg_lt15 {inpDB : RAMInput} {stE stH : RAMState}
    (h : DynHostInv inpDB stE stH) (b : ℕ) : stH.regs (dbInBankReg b) < 15 := by
  dsimp only [dbInBankReg]
  split_ifs with hb
  · rw [h.2.2.1 b hb]; omega
  · rw [h.2.2.2.1]; omega

theorem DynHostInv.inBank_ne_slice {inpDB : RAMInput} {stE stH : RAMState}
    (h : DynHostInv inpDB stE stH) (b b' : ℕ) :
    stH.regs (dbInBankReg b) ≠ Nat.pair (stH.regs 18) b' := by
  rw [h.1]
  have h1 := h.inBankReg_lt15 b
  have h2 := nat_pair_ge_sq_left 15 b'
  omega

/-- Execute any embedded program `dynEmbedProg p` preserving `DynHostInv`, host registers `< 40`,
and all host banks outside slice `15`. -/
theorem exec_dynEmbedProg (p : RAMProg) (inpDB inpHost : RAMInput) (stE stH : RAMState)
    (hInv : DynHostInv inpDB stE stH) :
    let (tE, sE, mE) := p.exec inpDB stE
    let (tH, sH, mH) := (dynEmbedProg p).exec inpHost stH
    DynHostInv inpDB tE tH ∧
    (∀ r < 40, tH.regs r = stH.regs r) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair 15 b') → tH.mem b a = stH.mem b a) ∧
    sH ≤ 3 * sE ∧
    mH ≤ (max (max 15 mE) (inpDB.baseBound + 1) + 2) ^ 2 := by
  have hsim := RAMProg.exec_embedSub p 40 18 (by omega) dbLenReg dbLenReg_lt40
    dbInBankReg dbInBankReg_lt40 inpDB inpHost stE stH
    hInv.2.2.2.2.2.1
    (by simpa [hInv.1] using hInv.2.2.2.2.2.2)
    hInv.2.1
    hInv.2.2.2.2.1
    (fun b b' ↦ hInv.inBank_ne_slice b b')
    (fun b ↦ by rw [hInv.1]; have := hInv.inBankReg_lt15 b; omega)
  rw [hInv.1] at hsim
  rcases hpE : p.exec inpDB stE with ⟨tE, sE, mE⟩
  rcases hpH : (dynEmbedProg p).exec inpHost stH with ⟨tH, sH, mH⟩
  dsimp only at hsim
  rw [hpE, show (p.embedSub 40 (.reg 18) dbLenReg (fun b ↦ .reg (dbInBankReg b))).exec inpHost stH =
    (tH, sH, mH) from hpH] at hsim
  dsimp only at hsim
  rcases hsim with ⟨hregs, hfr, hmem, hfm, hsH, hmH⟩
  refine ⟨⟨(hfr 18 (by omega)).trans hInv.1,
    fun b ↦ (hfr (dbLenReg b) (dbLenReg_lt40 b)).trans (hInv.2.1 b),
    fun b hb ↦ (hfr (14 + b) (by omega)).trans (hInv.2.2.1 b hb),
    (hfr 29 (by omega)).trans hInv.2.2.2.1,
    fun b a ↦ ?_, hregs, hmem⟩, hfr, hfm, hsH, hmH⟩
  rw [hfr (dbInBankReg b) (dbInBankReg_lt40 b)]
  rw [hfm _ a (fun b' ↦ by have := hInv.inBank_ne_slice b b'; rw [hInv.1] at this; exact this)]
  exact hInv.2.2.2.2.1 b a

/-- Embedded single-update program: writes `(tagE, a1E, a2E, a3E)` into `E`'s update registers and
executes `dynEmbedProg E.update`. -/
@[expose] def dynEmbedUpdate (E : RAMDynamicEnumerator)
    (tagE a1E a2E a3E : RAMExpr) : RAMProg :=
  RAMProg.seqList
    [ .assign (40 + E.updTagReg) tagE
    , .assign (40 + E.updArg1Reg) a1E
    , .assign (40 + E.updArg2Reg) a2E
    , .assign (40 + E.updArg3Reg) a3E
    , dynEmbedProg E.update ]

theorem dynEmbedUpdate_eq (E : RAMDynamicEnumerator) (tagE a1E a2E a3E : RAMExpr) :
    dynEmbedUpdate E tagE a1E a2E a3E =
      RAMProg.seqList
        [ .assign (40 + E.updTagReg) tagE
        , .assign (40 + E.updArg1Reg) a1E
        , .assign (40 + E.updArg2Reg) a2E
        , .assign (40 + E.updArg3Reg) a3E
        , dynEmbedProg E.update ] := rfl

/-- Undo-logged dynamic enumeration + full state rollback program:
- Reads fuel from register `19`.
- Saves `dynEnumSaveCount E` registers of `E` into bank `6`.
- Runs `E.enumInit` and up to `regs 19` calls to `E.enumNext` with undo logging in banks `7, 8, 9`,
  recording emitted pairs into banks `4, 5` with count in register `20`.
- Unwinds banks `7, 8, 9` (`undoUnwind`) and restores `E`'s registers from bank `6` (`restoreRegs`),
  restoring `E`'s entire persistent state bit-for-bit. -/
@[expose] def dynEnumUndoCollect (E : RAMDynamicEnumerator) : RAMProg :=
  let R := dynEnumSaveCount E
  let initLog := (dynEmbedProg E.enumInit).withUndoLog 22 23 24 25 7 8 9
  let nextLog := (dynEmbedProg E.enumNext).withUndoLog 22 23 24 25 7 8 9
  RAMProg.seqList
    [ RAMProg.saveRegs 40 6 R
    , .assign 22 (.lit 0)
    , .assign 20 (.lit 0)
    , .assign 21 (.lit 1)
    , initLog
    , .whileFuel (.reg 19) (.reg 21)
        (RAMProg.seqList
          [ nextLog
          , .ite (.reg (40 + E.hasItemReg))
              (RAMProg.seqList
                [ .store (.lit 4) (.reg 20) (.reg (40 + E.outFstReg))
                , .store (.lit 5) (.reg 20) (.reg (40 + E.outSndReg))
                , .assign 20 (.binOp .add (.reg 20) (.lit 1)) ])
              (.assign 21 (.lit 0)) ])
    , RAMProg.undoUnwind 22 26 27 23 24 25 7 8 9
    , RAMProg.restoreRegs 40 6 R ]

private theorem undo_avoids_dynEmbed (p : RAMProg) :
    (dynEmbedProg p).AvoidsRegs (fun r ↦ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25) :=
  avoids_dynEmbedProg (P := fun r ↦ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25)
    (fun _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> omega)
    (by decide)
    (fun b h ↦ by
      dsimp only [dbLenReg] at h; split_ifs at h <;> rcases h with h | h | h | h <;> omega)
    (fun b h ↦ by
      dsimp only [dbInBankReg] at h; split_ifs at h <;> rcases h with h | h | h | h <;> omega)
    p

private theorem undo_preserves_dynEmbed (p : RAMProg) :
    (dynEmbedProg p).PreservesRegs (fun r ↦ r = 18 ∨ ∃ b, r = dbInBankReg b) :=
  RAMProg.preservesRegs_embedSub p 40 (.reg 18) dbLenReg (fun b ↦ .reg (dbInBankReg b))
    (fun r hr ↦ by
      rcases hr with rfl | ⟨b, rfl⟩
      · omega
      · exact dbInBankReg_lt40 b)

/-- Helper: memory values of `stH` outside `{7, 8, 9}` are bounded by `M` if all banks `< 15`
and `stE`'s slice are bounded by `M`. -/
private theorem undo_step_trace_go (E : RAMDynamicEnumerator) (inpDB inpHost : RAMInput)
    (B : ℕ) (hB_inp : inpDB.baseBound ≤ B) :
    let nextEmb := dynEmbedProg E.enumNext
    let nextLog := nextEmb.withUndoLog 22 23 24 25 7 8 9
    let body := RAMProg.seqList
      [ nextLog
      , .ite (.reg (40 + E.hasItemReg))
          (RAMProg.seqList
            [ .store (.lit 4) (.reg 20) (.reg (40 + E.outFstReg))
            , .store (.lit 5) (.reg 20) (.reg (40 + E.outSndReg))
            , .assign 20 (.binOp .add (.reg 20) (.lit 1)) ])
          (.assign 21 (.lit 0)) ]
    ∀ (fuel : ℕ) (m₀ : ℕ → ℕ → ℕ) (k M t0 cnt : ℕ) (stE stSim stLog : RAMState)
      (items : List (ℕ × ℕ)) (dTrace mTrace : ℕ) (done : Bool),
      DynHostInv inpDB stE stSim →
      UndoInv 22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b) m₀ k M stSim stLog →
      stSim.regs 20 = cnt →
      stSim.regs 21 = 1 →
      (∀ b a, b ≠ 4 → b ≠ 5 → b ≠ 7 → b ≠ 8 → b ≠ 9 →
        (∀ b', b ≠ Nat.pair 15 b') → stSim.mem b a = m₀ b a) →
      (∀ r, stE.regs r ≤ M) →
      (∀ b a, stE.mem b a ≤ M) →
      E.EnumTraceWordBounded inpDB B fuel t0 stE →
      RAMDynamicEnumerator.runEnumFrom.go E inpDB fuel stE = (items, dTrace, mTrace, done) →
      done = true →
      let (tLog, sW, mW) := RAMProg.execWhile (.reg 21) inpHost (body.exec inpHost) fuel stLog
      let M_big := max M (max (cnt + items.length + 1)
        ((max (max 15 (max B ((B + (t0 + (items.length + 1) * dTrace) + 2) ^ E.wExp)))
          (inpDB.baseBound + 1) + 2) ^ 2))
      ∃ tE tSim,
        DynHostInv inpDB tE tSim ∧
        tLog.regs 22 ≤ k + 3 * (items.length + 1) * dTrace ∧
        (∀ r, r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → tLog.regs r = tSim.regs r) ∧
        (∀ b, b ≠ 7 → b ≠ 8 → b ≠ 9 → ∀ a, tLog.mem b a = tSim.mem b a) ∧
        (∀ i < tLog.regs 22,
          tLog.mem 7 i ≠ 7 ∧ tLog.mem 7 i ≠ 8 ∧ tLog.mem 7 i ≠ 9 ∧
          tLog.mem 7 i ≤ M_big ∧ tLog.mem 8 i ≤ M_big ∧ tLog.mem 9 i ≤ M_big ∧
          15 * 15 ≤ tLog.mem 7 i) ∧
        (∀ r, E.enumNext.maxWriteReg ≤ r → tE.regs r = stE.regs r) ∧
        (∀ r < 40, r ≠ 20 → r ≠ 21 → tSim.regs r = stSim.regs r) ∧
        tSim.regs 20 = cnt + items.length ∧
        (∀ i < cnt, tSim.mem 4 i = stSim.mem 4 i ∧ tSim.mem 5 i = stSim.mem 5 i) ∧
        (∀ i (hi : i < items.length), (tSim.mem 4 (cnt + i), tSim.mem 5 (cnt + i)) = items[i]) ∧
        (∀ b a, b ≠ 4 → b ≠ 5 → b ≠ 7 → b ≠ 8 → b ≠ 9 →
          (∀ b', b ≠ Nat.pair 15 b') → tSim.mem b a = m₀ b a) ∧
        (∀ b a, b ≠ 4 → b ≠ 5 → b ≠ 7 → b ≠ 8 → b ≠ 9 →
          replayUndo 7 8 9 tLog.mem (tLog.regs 22) tLog.mem b a = m₀ b a) ∧
        sW ≤ (items.length + 1) * (45 * dTrace + 10) ∧
        mW ≤ max 9 (max M_big (k + 3 * (items.length + 1) * dTrace + 1)) := by
  intro nextEmb nextLog body fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgoEq hdone
    simp only [RAMDynamicEnumerator.runEnumFrom_go_zero,
      Prod.mk.injEq] at hgoEq
    rw [← hgoEq.2.2.2] at hdone; exact absurd hdone Bool.false_ne_true
  | succ fuel ih =>
    intro m₀ k M t0 cnt stE stSim stLog items dTrace mTrace done hHost hUndo h20 h21 hOther
      hEr hEm htwb hgoEq hdone
    rcases hnxE : E.enumNext.exec inpDB stE with ⟨stE1, sE1, mE1⟩
    simp only [
      RAMDynamicEnumerator.EnumTraceWordBounded_succ, hnxE] at htwb
    rcases htwb with ⟨hmE1_wb, htwb_next⟩
    have hsim := exec_dynEmbedProg E.enumNext inpDB inpHost stE stSim hHost
    rcases hnxS : nextEmb.exec inpHost stSim with ⟨stSim1, sSim1, mSim1⟩
    rw [hnxE, show (dynEmbedProg E.enumNext).exec inpHost stSim = (stSim1, sSim1, mSim1) from hnxS]
      at hsim
    dsimp only at hsim
    rcases hsim with ⟨hHost1, hfr1, hfm1, hsSim1, hmSim1⟩
    have hlog := RAMProg.exec_withUndoLog (dynEmbedProg E.enumNext) inpHost 22 23 24 25 7 8 9 18 15
      (fun r ↦ ∃ b, r = dbInBankReg b) (by omega) (by omega) (by omega)
      (undo_avoids_dynEmbed E.enumNext)
      (RAMProg.accessesOutside_embedSub E.enumNext 40 18 dbLenReg dbInBankReg)
      (undo_preserves_dynEmbed E.enumNext) m₀ k M stSim stLog hUndo
    rcases hnxL : nextLog.exec inpHost stLog with ⟨stLog1, sLog1, mLog1⟩
    rw [show (dynEmbedProg E.enumNext).exec inpHost stSim = (stSim1, sSim1, mSim1) from hnxS,
      show ((dynEmbedProg E.enumNext).withUndoLog 22 23 24 25 7 8 9).exec inpHost stLog =
        (stLog1, sLog1, mLog1) from hnxL] at hlog
    dsimp only at hlog
    rcases hlog with ⟨hUndo1, hsLog1, hmLog1⟩
    have hStE1_ge : ∀ r, E.enumNext.maxWriteReg ≤ r → stE1.regs r = stE.regs r := fun r hr ↦ by
      have := RAMProg.exec_regs_ge_maxWriteReg E.enumNext inpDB stE hr
      rw [hnxE] at this; exact this
    have hStE1_bd := RAMProg.state_le_max_exec E.enumNext inpDB stE M hEr hEm
    rw [hnxE] at hStE1_bd; dsimp only at hStE1_bd
    have hlog_r21 : stLog.regs 21 = 1 :=
      (hUndo.2.2.2.1 21 (by decide) (by decide) (by decide) (by decide)).trans h21
    have hlog1_has : stLog1.regs (40 + E.hasItemReg) = stE1.regs E.hasItemReg := by
      rw [hUndo1.2.2.2.1 (40 + E.hasItemReg) (by omega) (by omega) (by omega) (by omega)]
      exact hHost1.2.2.2.2.2.1 E.hasItemReg
    have hSim1_20 : stSim1.regs 20 = cnt := (hfr1 20 (by omega)).trans h20
    have hSim1_21 : stSim1.regs 21 = 1 := (hfr1 21 (by omega)).trans h21
    have hLog1_20 : stLog1.regs 20 = cnt :=
      (hUndo1.2.2.2.1 20 (by decide) (by decide) (by decide) (by decide)).trans hSim1_20
    have hPair_ne4 : ∀ b', (4 : ℕ) ≠ Nat.pair 15 b' := fun b' h ↦ by
      have := nat_pair_ge_sq_left 15 b'; omega
    have hPair_ne5 : ∀ b', (5 : ℕ) ≠ Nat.pair 15 b' := fun b' h ↦ by
      have := nat_pair_ge_sq_left 15 b'; omega
    have hOther1 : ∀ b a, b ≠ 4 → b ≠ 5 → b ≠ 7 → b ≠ 8 → b ≠ 9 →
        (∀ b', b ≠ Nat.pair 15 b') → stSim1.mem b a = m₀ b a := fun b a h4 h5 h7 h8 h9 hp ↦
      (hfm1 b a hp).trans (hOther b a h4 h5 h7 h8 h9 hp)
    by_cases hflag : stE1.regs E.hasItemReg = 0
    · -- Termination branch: `go` returns `([], 1 + sE1, mE1, true)`
      have hgo : RAMDynamicEnumerator.runEnumFrom.go E inpDB (fuel + 1) stE =
          ([], 1 + sE1, mE1, true) := by
        simp [RAMDynamicEnumerator.runEnumFrom_go_succ,
          hnxE, hflag]
      rw [hgo] at hgoEq
      rcases Prod.mk.inj hgoEq with ⟨rfl, hgoEq2⟩
      rcases Prod.mk.inj hgoEq2 with ⟨rfl, hgoEq3⟩
      rcases Prod.mk.inj hgoEq3 with ⟨rfl, rfl⟩
      have hbody : body.exec inpHost stLog =
          (stLog1.setReg 21 0, sLog1 + 2, max mLog1 (max 0 0)) := by
        dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [hnxL]; dsimp only
        simp only [hlog1_has, hflag, ne_eq, not_true_eq_false, ↓reduceIte]
      have hwhile : RAMProg.execWhile (.reg 21) inpHost (body.exec inpHost) (fuel + 1) stLog =
          (stLog1.setReg 21 0, 1 + (sLog1 + 2) + (if fuel = 0 then 0 else 1),
            max 1 (max (max mLog1 (max 0 0)) 0)) := by
        cases fuel with
        | zero =>
          simp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ,
            RAMExpr.eval_reg,
            RAMExpr.ops_reg,
            RAMExpr.maxVal_reg, hlog_r21,
            one_ne_zero, ↓reduceIte, hbody, Nat.add_zero]
        | succ f' =>
          simp only [RAMProg.execWhile_succ,
            RAMExpr.eval_reg,
            RAMExpr.ops_reg,
            RAMExpr.maxVal_reg, hlog_r21,
            one_ne_zero, ↓reduceIte, hbody, RAMState.setReg_regs_self, Nat.succ_ne_zero,
            max_self]
      rw [hwhile]; dsimp only
      set M_big := max M (max (cnt + 0 + 1)
        ((max (max 15 (max B ((B + (t0 + (0 + 1) * (1 + sE1)) + 2) ^ E.wExp)))
          (inpDB.baseBound + 1) + 2) ^ 2))
      have hmE1_le : mE1 ≤ (B + (t0 + (0 + 1) * (1 + sE1)) + 2) ^ E.wExp := by
        simpa [Nat.one_mul, Nat.add_assoc] using hmE1_wb
      have hmSim1_M : mSim1 ≤ M_big := by
        have h1 : mSim1 ≤ (max (max 15 (max B ((B + (t0 + (0 + 1) * (1 + sE1)) + 2) ^ E.wExp)))
            (inpDB.baseBound + 1) + 2) ^ 2 :=
          hmSim1.trans (Nat.pow_le_pow_left (by omega) 2)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hHost1' : DynHostInv inpDB stE1 (stSim1.setReg 21 0) :=
        ⟨by simp [hHost1.1],
         fun b ↦ by rw [RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg]; split_ifs <;> omega)]
                    exact hHost1.2.1 b,
         fun b hb ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hHost1.2.2.1 b hb,
         by simp [hHost1.2.2.2.1],
         fun b a ↦ by
           rw [RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg]; split_ifs <;> omega)]
           exact hHost1.2.2.2.2.1 b a,
         fun r ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hHost1.2.2.2.2.2.1 r,
         hHost1.2.2.2.2.2.2⟩
      have hUndo1m := hUndo1.mono (by omega : k + sSim1 ≤ k + 3 * (0 + 1) * (1 + sE1))
        (max_le (le_max_left _ _) hmSim1_M)
      refine ⟨stE1, stSim1.setReg 21 0, hHost1',
        by simp [hUndo1m.1],
        fun r h22 h23 h24 h25 ↦ by
          by_cases hr21 : r = 21
          · subst hr21; simp
          · simp [RAMState.setReg_eq, hr21, hUndo1m.2.2.2.1 r h22 h23 h24 h25],
        hUndo1m.2.2.2.2.1,
        by simpa using hUndo1m.2.2.2.2.2.2.2,
        hStE1_ge,
        fun r hr40 hr20 hr21 ↦ (RAMState.setReg_regs_ne _ hr21 _).trans (hfr1 r hr40),
        by simp [hSim1_20],
        fun i hi ↦ ⟨hfm1 4 i hPair_ne4, hfm1 5 i hPair_ne5⟩,
        fun i hi ↦ absurd hi (Nat.not_lt_zero _),
        hOther1,
        fun b a _ _ h7 h8 h9 ↦ by simpa using hUndo1m.2.2.2.2.2.2.1 b h7 h8 h9 a,
        by simp only [List.length_nil]; split_ifs <;> omega, ?_⟩
      have h1_le : 1 ≤ M_big := (by omega : 1 ≤ cnt + 0 + 1).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      have hmLog1_le : mLog1 ≤ max 9 (max M_big (k + 3 * (0 + 1) * (1 + sE1) + 1)) := by
        have h9 : max 7 (max 8 9) = 9 := rfl
        rw [h9] at hmLog1
        refine hmLog1.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
        · exact (max_le (le_max_left _ _) hmSim1_M).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (by omega : k + sSim1 + 1 ≤ k + 3 * (0 + 1) * (1 + sE1) + 1).trans
            ((le_max_right _ _).trans (le_max_right _ _))
      repeat' first | apply max_le | exact hmLog1_le |
        exact h1_le.trans ((le_max_left _ _).trans (le_max_right _ _)) | omega
    · -- Emit-item branch: `stE1.regs E.hasItemReg ≠ 0`
      rcases hgoR : RAMDynamicEnumerator.runEnumFrom.go E inpDB fuel stE1 with
        ⟨rest, dRest, mRest, doneR⟩
      have hgo : RAMDynamicEnumerator.runEnumFrom.go E inpDB (fuel + 1) stE =
          ((stE1.regs E.outFstReg, stE1.regs E.outSndReg) :: rest,
           max (1 + sE1) dRest, max mE1 mRest, doneR) := by
        simp [RAMDynamicEnumerator.runEnumFrom_go_succ,
          hnxE, hflag, hgoR]
      rw [hgo] at hgoEq
      rcases Prod.mk.inj hgoEq with ⟨rfl, hgoEq2⟩
      rcases Prod.mk.inj hgoEq2 with ⟨rfl, hgoEq3⟩
      rcases Prod.mk.inj hgoEq3 with ⟨rfl, rfl⟩
      have htwbR : E.EnumTraceWordBounded inpDB B fuel (t0 + 1 + sE1) stE1 := by
        rcases htwb_next with h0 | hok
        · exact absurd h0 hflag
        · exact hok
      set fstV := stE1.regs E.outFstReg
      set sndV := stE1.regs E.outSndReg
      set stSim2 := ((stSim1.setMem 4 cnt fstV).setMem 5 cnt sndV).setReg 20 (cnt + 1)
      set stLog2 := ((stLog1.setMem 4 cnt fstV).setMem 5 cnt sndV).setReg 20 (cnt + 1)
      have hLog1_fst : stLog1.regs (40 + E.outFstReg) = fstV :=
        (hUndo1.2.2.2.1 (40 + E.outFstReg) (by omega) (by omega) (by omega) (by omega)).trans
          (hHost1.2.2.2.2.2.1 E.outFstReg)
      have hLog1_snd : stLog1.regs (40 + E.outSndReg) = sndV :=
        (hUndo1.2.2.2.1 (40 + E.outSndReg) (by omega) (by omega) (by omega) (by omega)).trans
          (hHost1.2.2.2.2.2.1 E.outSndReg)
      have hbody : body.exec inpHost stLog =
          (stLog2, sLog1 + 5,
            max mLog1 (max (stE1.regs E.hasItemReg)
              (max (max 4 (max cnt fstV)) (max (max 5 (max cnt sndV))
                (max (cnt + 1) (max cnt 1)))))) := by
        dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [hnxL]; dsimp only
        simp only [hlog1_has, hflag, ne_eq, not_false_eq_true, ↓reduceIte,
          hLog1_20, hLog1_fst, hLog1_snd]
        exact Prod.ext rfl (Prod.ext rfl rfl)
      set m0' := fun b a ↦ if b = 5 ∧ a = cnt then sndV else if b = 4 ∧
        a = cnt then fstV else m₀ b a
      have hHost2 : DynHostInv inpDB stE1 stSim2 :=
        ⟨by simp [stSim2, hHost1.1],
         fun b ↦ by
           dsimp only [stSim2]
           rw [RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg]; split_ifs <;> omega)]
           exact hHost1.2.1 b,
         fun b hb ↦ by
           dsimp only [stSim2]
           rw [RAMState.setReg_regs_ne _ (by omega)]; exact hHost1.2.2.1 b hb,
         by simp [stSim2, hHost1.2.2.2.1],
         fun b a ↦ by
           dsimp only [stSim2]
           rw [RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg]; split_ifs <;> omega)]
           have hlt4 : stSim1.regs (dbInBankReg b) ≠ 4 ∧ stSim1.regs (dbInBankReg b) ≠ 5 := by
             dsimp only [dbInBankReg]; split_ifs with hb
             · rw [hHost1.2.2.1 b hb]; omega
             · rw [hHost1.2.2.2.1]; omega
           simp [RAMState.setMem_eq, hlt4.1, hlt4.2, hHost1.2.2.2.2.1 b a],
         fun r ↦ by
           dsimp only [stSim2]
           rw [RAMState.setReg_regs_ne _ (by omega)]; exact hHost1.2.2.2.2.2.1 r,
         fun b a ↦ by
           have h4 := (hPair_ne4 b).symm
           have h5 := (hPair_ne5 b).symm
           simp [stSim2, RAMState.setMem_eq, h4, h5, hHost1.2.2.2.2.2.2 b a]⟩
      set M1 := max (max M (max mE1 mSim1)) (max (max fstV sndV) (max cnt 1))
      have hM1_ge : max M mSim1 ≤ M1 :=
        (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans
          (le_max_left _ _)
      have hUndo2 : UndoInv 22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b) m0'
          (k + sSim1) M1 stSim2 stLog2 := by
        have hm := hUndo1.mono le_rfl hM1_ge
        rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        refine ⟨by simp [stLog2, h1], by simp [stSim2, h2],
          fun r hr ↦ by
            rcases hr with ⟨b, rfl⟩
            dsimp only [stSim2]
            rw [RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg]; split_ifs <;> omega)]
            exact h3 _ ⟨b, rfl⟩,
          fun r h22 h23 h24 h25 ↦ by
            by_cases hr20 : r = 20
            · subst hr20; simp [stSim2, stLog2]
            · simp [stSim2, stLog2, RAMState.setReg_eq, hr20, h4 r h22 h23 h24 h25],
          fun b h7' h8' h9' a ↦ by
            simp only [stSim2, stLog2, RAMState.setReg_mem, RAMState.setMem_eq]
            split_ifs <;> first | rfl | exact h5 b h7' h8' h9' a,
          fun b h7' h8' h9' a ↦ by
            simp only [stSim2, RAMState.setReg_mem, RAMState.setMem_eq]
            split_ifs
            · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
            · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
            · exact h6 b h7' h8' h9' a,
          fun b h7' h8' h9' a ↦ ?_,
          fun i hi ↦ by
            simp only [stLog2, RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 20),
              RAMState.setMem_regs] at hi
            simp only [stLog2, RAMState.setReg_mem, RAMState.setMem_eq,
              show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide,
              show (8 : ℕ) ≠ 4 by decide, show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 4 by decide,
              false_and, ↓reduceIte]
            exact h8 i hi⟩
        have htop2 : stLog2.regs 22 = stLog1.regs 22 := by simp [stLog2]
        rw [htop2]
        have hlog_eq : ∀ i < stLog1.regs 22,
            stLog2.mem 7 i = stLog1.mem 7 i ∧ stLog2.mem 8 i = stLog1.mem 8 i ∧
            stLog2.mem 9 i = stLog1.mem 9 i := fun i _ ↦ by
          simp [stLog2, RAMState.setMem_eq]
        rw [replayUndo_congr_log (stLog1.regs 22) stLog2.mem hlog_eq]
        by_cases hb5 : b = 5
        · subst hb5
          have hne5 : ∀ i < stLog1.regs 22, stLog1.mem 7 i ≠ 5 := fun i hi ↦ by
            have := (h8 i hi).2.2.2.2.2.2; omega
          rw [replayUndo_untouched_bank _ _ hne5]
          have h5_0 : stLog1.mem 5 a = m₀ 5 a := by
            have := h7 5 (by decide) (by decide) (by decide) a
            rwa [replayUndo_untouched_bank _ _ hne5] at this
          simp [stLog2, m0', RAMState.setMem_eq, h5_0]
        · by_cases hb4 : b = 4
          · subst hb4
            have hne4 : ∀ i < stLog1.regs 22, stLog1.mem 7 i ≠ 4 := fun i hi ↦ by
              have := (h8 i hi).2.2.2.2.2.2; omega
            rw [replayUndo_untouched_bank _ _ hne4]
            have h4_0 : stLog1.mem 4 a = m₀ 4 a := by
              have := h7 4 (by decide) (by decide) (by decide) a
              rwa [replayUndo_untouched_bank _ _ hne4] at this
            simp [stLog2, m0', RAMState.setMem_eq, h4_0]
          · have hm_eq : stLog2.mem b a = stLog1.mem b a := by
              simp [stLog2, RAMState.setMem_eq, hb4, hb5]
            rw [replayUndo_congr_mem _ hm_eq, h7 b h7' h8' h9' a]
            simp [m0', hb4, hb5]
      have hStE1_rM1 : ∀ r, stE1.regs r ≤ M1 := fun r ↦
        (hStE1_bd.1 r).trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
      have hStE1_mM1 : ∀ b a, stE1.mem b a ≤ M1 := fun b a ↦
        (hStE1_bd.2 b a).trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
      have hOther2 : ∀ b a, b ≠ 4 → b ≠ 5 → b ≠ 7 → b ≠ 8 → b ≠ 9 →
          (∀ b', b ≠ Nat.pair 15 b') → stSim2.mem b a = m0' b a := fun b a h4 h5 h7 h8 h9 hp ↦ by
        simp [stSim2, m0', RAMState.setMem_eq, h4, h5, hOther1 b a h4 h5 h7 h8 h9 hp]
      have hrec := ih m0' (k + sSim1) M1 (t0 + 1 + sE1) (cnt + 1) stE1 stSim2 stLog2
        rest dRest mRest doneR
        hHost2 hUndo2 (by simp [stSim2]) (by simp [stSim2, hSim1_21]) hOther2
        hStE1_rM1 hStE1_mM1 htwbR hgoR hdone
      rcases hwhileR : RAMProg.execWhile (.reg 21) inpHost (body.exec inpHost) fuel stLog2 with
        ⟨tLog, sWR, mWR⟩
      rw [hwhileR] at hrec; dsimp only at hrec
      rcases hrec with ⟨tE, tSim, htHost, htTop, htReg, htMem, htLog, htEge, htSimReg, ht20,
        htPrev, htItems, htOther, htReplay, hsWR, hmWR⟩
      dsimp [-ne_eq, RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      simp only [hlog_r21, one_ne_zero, ↓reduceIte]
      rw [hbody]; dsimp only
      rw [hwhileR]; dsimp only
      set dTot := max (1 + sE1) dRest
      set M_big := max M (max (cnt + (rest.length + 1) + 1)
        ((max (max 15 (max B ((B + (t0 + (rest.length + 1 + 1) * dTot) + 2) ^ E.wExp)))
          (inpDB.baseBound + 1) + 2) ^ 2))
      set M_rec := max M1 (max (cnt + 1 + rest.length + 1)
        ((max (max 15 (max B ((B + (t0 + 1 + sE1 + (rest.length + 1) * dRest) + 2) ^ E.wExp)))
          (inpDB.baseBound + 1) + 2) ^ 2))
      have hd1_le : 1 + sE1 ≤ dTot := le_max_left _ _
      have hdR_le : dRest ≤ dTot := le_max_right _ _
      have ht_time : t0 + 1 + sE1 + (rest.length + 1) * dRest ≤
          t0 + (rest.length + 1 + 1) * dTot := by
        have h1 : (rest.length + 1) * dRest ≤ (rest.length + 1) * dTot :=
          Nat.mul_le_mul_left _ hdR_le
        have h2 : (rest.length + 1 + 1) * dTot = (rest.length + 1) * dTot + dTot := by ring
        omega
      have hk_step : k + sSim1 + 3 * (rest.length + 1) * dRest ≤
          k + 3 * (rest.length + 1 + 1) * dTot := by
        have h1 : 3 * (rest.length + 1) * dRest ≤ 3 * (rest.length + 1) * dTot :=
          Nat.mul_le_mul_left _ hdR_le
        have h2 : 3 * (rest.length + 1 + 1) * dTot = 3 * (rest.length + 1) * dTot + 3 * dTot := by
          ring
        omega
      have hExp_mono : (B + (t0 + 1 + sE1 + (rest.length + 1) * dRest) + 2) ^ E.wExp ≤
          (B + (t0 + (rest.length + 1 + 1) * dTot) + 2) ^ E.wExp :=
        Nat.pow_le_pow_left (by omega) E.wExp
      have hmE1_exp : mE1 ≤ (B + (t0 + (rest.length + 1 + 1) * dTot) + 2) ^ E.wExp :=
        hmE1_wb.trans (Nat.pow_le_pow_left (by omega) E.wExp)
      have hSq_le : ∀ x, x ≤
        max 15 (max B ((B + (t0 + (rest.length + 1 + 1) * dTot) + 2) ^ E.wExp)) →
          x ≤ M_big := fun x hx ↦ by
        have h1 : x ≤ (max (max 15 (max B ((B + (t0 + (rest.length + 1 + 1) * dTot) + 2) ^ E.wExp)))
            (inpDB.baseBound + 1) + 2) ^ 2 := by
          have h2 : x ≤ max (max 15 (max B ((B + (t0 + (rest.length + 1 + 1) * dTot) +
            2) ^ E.wExp)))
              (inpDB.baseBound + 1) + 2 := by omega
          rw [sq]; exact h2.trans (Nat.le_mul_self _)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hmE1_Mbig : mE1 ≤ M_big :=
        hSq_le mE1 (hmE1_exp.trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hmSim1_Mbig : mSim1 ≤ M_big := by
        have h1 : mSim1 ≤
          (max (max 15 (max B ((B + (t0 + (rest.length + 1 + 1) * dTot) + 2) ^ E.wExp)))
            (inpDB.baseBound + 1) + 2) ^ 2 :=
          hmSim1.trans (Nat.pow_le_pow_left (by omega) 2)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hfst_Mbig : fstV ≤ M_big :=
        (hStE1_bd.1 E.outFstReg).trans (max_le (le_max_left _ _) hmE1_Mbig)
      have hsnd_Mbig : sndV ≤ M_big :=
        (hStE1_bd.1 E.outSndReg).trans (max_le (le_max_left _ _) hmE1_Mbig)
      have hhas_Mbig : stE1.regs E.hasItemReg ≤ M_big :=
        (hStE1_bd.1 E.hasItemReg).trans (max_le (le_max_left _ _) hmE1_Mbig)
      have hcnt1_Mbig : cnt + 1 ≤ M_big :=
        (by omega : cnt + 1 ≤ cnt + (rest.length + 1) + 1).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hM1_Mbig : M1 ≤ M_big :=
        max_le (max_le (le_max_left _ _) (max_le hmE1_Mbig hmSim1_Mbig))
          (max_le (max_le hfst_Mbig hsnd_Mbig) (max_le (by omega) (by omega)))
      have hMrec_Mbig : M_rec ≤ M_big := by
        refine max_le hM1_Mbig (max_le ?_ ?_)
        · exact (by omega : cnt + 1 + rest.length + 1 ≤ cnt + (rest.length + 1) + 1).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (Nat.pow_le_pow_left (by omega) 2).trans
            ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨tE, tSim, htHost, htTop.trans hk_step, htReg, htMem,
        fun i hi ↦ let ⟨a1, a2, a3, a4, a5, a6, a7⟩ := htLog i hi
          ⟨a1, a2, a3, a4.trans hMrec_Mbig, a5.trans hMrec_Mbig, a6.trans hMrec_Mbig, a7⟩,
        fun r hr ↦ (htEge r hr).trans (hStE1_ge r hr),
        fun r hr40 hr20 hr21 ↦ by
          rw [htSimReg r hr40 hr20 hr21]
          simp only [stSim2, RAMState.setMem_regs, RAMState.setReg_regs_ne _ hr20]
          exact hfr1 r hr40,
        by omega,
        fun i hi ↦ by
          obtain ⟨p4, p5⟩ := htPrev i (by omega)
          rw [p4, p5]
          simp [stSim2, RAMState.setMem_eq, show i ≠ cnt by omega, hfm1 4 i hPair_ne4,
            hfm1 5 i hPair_ne5],
        fun i hi ↦ ?_,
        fun b a h4 h5 h7 h8 h9 hp ↦ by
          rw [htOther b a h4 h5 h7 h8 h9 hp]; simp [m0', h4, h5],
        fun b a h4 h5 h7 h8 h9 ↦ by
          rw [htReplay b a h4 h5 h7 h8 h9]; simp [m0', h4, h5],
        ?_, ?_⟩
      · cases i with
        | zero =>
          obtain ⟨p4, p5⟩ := htPrev cnt (by omega)
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [p4, p5]; simp [stSim2, RAMState.setMem_eq, fstV, sndV]
        | succ i' =>
          have hi' : i' < rest.length := by simp at hi; omega
          have hidx : cnt + (i' + 1) = (cnt + 1) + i' := by omega
          rw [hidx]; simpa using htItems i' hi'
      · have hmul : (rest.length + 1 + 1) * (45 * dTot + 10) =
            (rest.length + 1) * (45 * dTot + 10) + (45 * dTot + 10) := by ring
        have hleR : (rest.length + 1) * (45 * dRest + 10) ≤
            (rest.length + 1) * (45 * dTot + 10) :=
          Nat.mul_le_mul_left _ (by omega)
        simp; omega
      · have h9 : max 7 (max 8 9) = 9 := rfl
        rw [h9] at hmLog1
        have hmLog1_le : mLog1 ≤ max 9 (max M_big (k + 3 * (rest.length + 1 + 1) * dTot + 1)) := by
          refine hmLog1.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
          · exact (max_le (le_max_left _ _) hmSim1_Mbig).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · exact (by omega : k + sSim1 + 1 ≤ k + 3 * (rest.length + 1 + 1) * dTot + 1).trans
              ((le_max_right _ _).trans (le_max_right _ _))
        have hmWR_le : mWR ≤ max 9 (max M_big (k + 3 * (rest.length + 1 + 1) * dTot + 1)) :=
          hmWR.trans (max_le (le_max_left _ _) (max_le
            (hMrec_Mbig.trans ((le_max_left _ _).trans (le_max_right _ _)))
            ((by omega : k + sSim1 + 3 * (rest.length + 1) * dRest + 1 ≤
                k + 3 * (rest.length + 1 + 1) * dTot + 1).trans
              ((le_max_right _ _).trans (le_max_right _ _)))))
        have htoBig : ∀ x, x ≤ M_big →
            x ≤ max 9 (max M_big (k + 3 * (rest.length + 1 + 1) * dTot + 1)) :=
          fun _ hx ↦ hx.trans ((le_max_left _ _).trans (le_max_right _ _))
        repeat'
          first
          | apply max_le
          | exact hmLog1_le
          | exact hmWR_le
          | exact htoBig _ hhas_Mbig
          | exact htoBig _ hfst_Mbig
          | exact htoBig _ hsnd_Mbig
          | exact htoBig _ hcnt1_Mbig
          | exact htoBig _ (by omega)
          | omega

/-- Specification of `dynEmbedUpdate E tagE a1E a2E a3E`: applies one `DBUpdateOp` to the embedded
dynamic enumerator `E`, preserving `DynHostInv`, all host registers `< 40`, and all host memory
banks outside slice `15`. -/
theorem exec_dynEmbedUpdate (E : RAMDynamicEnumerator) (inpDB inpHost : RAMInput)
    (stE stH : RAMState) (op : DBUpdateOp) (tagE a1E a2E a3E : RAMExpr)
    (hInv : DynHostInv inpDB stE stH)
    (hAvoid1 : a1E.AvoidsRegs (fun r ↦ 40 ≤ r))
    (hAvoid2 : a2E.AvoidsRegs (fun r ↦ 40 ≤ r))
    (hAvoid3 : a3E.AvoidsRegs (fun r ↦ 40 ≤ r))
    (heq : (tagE.eval inpHost stH.regs, a1E.eval inpHost stH.regs,
            a2E.eval inpHost stH.regs, a3E.eval inpHost stH.regs) = op.encode) :
    let (stE', tu, mU) := E.applyUpdateStep inpDB stE op
    let (stH', sH, mH) := (dynEmbedUpdate E tagE a1E a2E a3E).exec inpHost stH
    DynHostInv inpDB stE' stH' ∧
    (∀ r < 40, stH'.regs r = stH.regs r) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair 15 b') → stH'.mem b a = stH.mem b a) ∧
    sH ≤ 3 * tu + tagE.ops + a1E.ops + a2E.ops + a3E.ops + 4 ∧
    mH ≤ max (max (tagE.maxVal inpHost stH.regs)
          (max (a1E.maxVal inpHost stH.regs)
            (max (a2E.maxVal inpHost stH.regs) (a3E.maxVal inpHost stH.regs))))
         ((max (max 15 mU) (inpDB.baseBound + 1) + 2) ^ 2) := by
  rcases hEnc : op.encode with ⟨t, a1, a2, a3⟩
  rw [hEnc] at heq
  rcases Prod.mk.inj heq with ⟨ht, h123⟩
  rcases Prod.mk.inj h123 with ⟨ha1, h23⟩
  rcases Prod.mk.inj h23 with ⟨ha2, ha3⟩
  set stH1 := stH.setReg (40 + E.updTagReg) t
  set stH2 := stH1.setReg (40 + E.updArg1Reg) a1
  set stH3 := stH2.setReg (40 + E.updArg2Reg) a2
  set stH4 := stH3.setReg (40 + E.updArg3Reg) a3
  set stE4 := (((stE.setReg E.updTagReg t).setReg E.updArg1Reg a1).setReg
    E.updArg2Reg a2).setReg E.updArg3Reg a3
  have h1E : a1E.eval inpHost stH1.regs = a1 ∧
    a1E.maxVal inpHost stH1.regs = a1E.maxVal inpHost stH.regs := by
    have h := RAMExpr.eval_congr_avoids hAvoid1 inpHost (r₁ := stH1.regs) (r₂ := stH.regs)
      (fun r hr ↦ by
        dsimp only [stH1]
        exact RAMState.setReg_regs_ne stH (by omega : r ≠ 40 + E.updTagReg) t)
    exact ⟨h.1.trans ha1, h.2⟩
  have h2E : a2E.eval inpHost stH2.regs = a2 ∧
    a2E.maxVal inpHost stH2.regs = a2E.maxVal inpHost stH.regs := by
    have h := RAMExpr.eval_congr_avoids hAvoid2 inpHost (r₁ := stH2.regs) (r₂ := stH.regs)
      (fun r hr ↦ by
        dsimp only [stH2, stH1]
        rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg1Reg),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updTagReg)])
    exact ⟨h.1.trans ha2, h.2⟩
  have h3E : a3E.eval inpHost stH3.regs = a3 ∧
    a3E.maxVal inpHost stH3.regs = a3E.maxVal inpHost stH.regs := by
    have h := RAMExpr.eval_congr_avoids hAvoid3 inpHost (r₁ := stH3.regs) (r₂ := stH.regs)
      (fun r hr ↦ by
        dsimp only [stH3, stH2, stH1]
        rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg2Reg),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg1Reg),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updTagReg)])
    exact ⟨h.1.trans ha3, h.2⟩
  have hfr4 : ∀ r < 40, stH4.regs r = stH.regs r := fun r hr ↦ by
    dsimp only [stH4, stH3, stH2, stH1]
    rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg3Reg),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg2Reg),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg1Reg),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updTagReg)]
  have hInv4 : DynHostInv inpDB stE4 stH4 :=
    ⟨(hfr4 18 (by omega)).trans hInv.1,
     fun b ↦ (hfr4 (dbLenReg b) (dbLenReg_lt40 b)).trans (hInv.2.1 b),
     fun b hb ↦ (hfr4 (14 + b) (by omega)).trans (hInv.2.2.1 b hb),
     (hfr4 29 (by omega)).trans hInv.2.2.2.1,
     fun b a ↦ by rw [hfr4 (dbInBankReg b) (dbInBankReg_lt40 b)]; exact hInv.2.2.2.2.1 b a,
     fun r ↦ by
       by_cases h3 : r = E.updArg3Reg
       · subst h3; simp [stH4, stE4]
       · rw [RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 40 + E.updArg3Reg),
           RAMState.setReg_regs_ne _ h3]
         by_cases h2 : r = E.updArg2Reg
         · subst h2; simp [stH3]
         · rw [RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 40 + E.updArg2Reg),
             RAMState.setReg_regs_ne _ h2]
           by_cases h1 : r = E.updArg1Reg
           · subst h1; simp [stH2]
           · rw [RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 40 + E.updArg1Reg),
               RAMState.setReg_regs_ne _ h1]
             by_cases h0 : r = E.updTagReg
             · subst h0; simp [stH1]
             · rw [RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 40 + E.updTagReg),
                 RAMState.setReg_regs_ne _ h0]
               exact hInv.2.2.2.2.2.1 r,
     hInv.2.2.2.2.2.2⟩
  have hsim := exec_dynEmbedProg E.update inpDB inpHost stE4 stH4 hInv4
  rcases huE : E.update.exec inpDB stE4 with ⟨stE', sU, mU0⟩
  rcases huH : (dynEmbedProg E.update).exec inpHost stH4 with ⟨stH', sUH, mUH⟩
  rw [huE, huH] at hsim; dsimp only at hsim
  rcases hsim with ⟨hInv', hfr', hfm', hsUH, hmUH⟩
  have hstep_app : E.applyUpdateStep inpDB stE op =
      (stE', 1 + sU, max mU0 (max t (max a1 (max a2 a3)))) := by
    dsimp only [RAMDynamicEnumerator.applyUpdateStep_eq]
    rw [hEnc]; dsimp only
    rw [show (((stE.setReg E.updTagReg t).setReg E.updArg1Reg a1).setReg
      E.updArg2Reg a2).setReg E.updArg3Reg a3 = stE4 from rfl, huE]
  have hstep_H : (dynEmbedUpdate E tagE a1E a2E a3E).exec inpHost stH =
      (stH', (1 + tagE.ops) + ((1 + a1E.ops) + ((1 + a2E.ops) + ((1 + a3E.ops) + sUH))),
        max (tagE.maxVal inpHost stH.regs)
          (max (a1E.maxVal inpHost stH.regs)
            (max (a2E.maxVal inpHost stH.regs)
              (max (a3E.maxVal inpHost stH.regs) mUH)))) := by
    dsimp [-ne_eq, dynEmbedUpdate, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [ht, show stH.setReg (40 + E.updTagReg) t = stH1 from rfl,
      h1E.1, h1E.2, show stH1.setReg (40 + E.updArg1Reg) a1 = stH2 from rfl,
      h2E.1, h2E.2, show stH2.setReg (40 + E.updArg2Reg) a2 = stH3 from rfl,
      h3E.1, h3E.2, show stH3.setReg (40 + E.updArg3Reg) a3 = stH4 from rfl, huH]
  rw [hstep_app, hstep_H]; dsimp only
  refine ⟨hInv', fun r hr ↦ (hfr' r hr).trans (hfr4 r hr), hfm', by omega, ?_⟩
  have hmUH' : mUH ≤ (max (max 15 (max mU0 (max t (max a1 (max a2 a3)))))
      (inpDB.baseBound + 1) + 2) ^ 2 :=
    hmUH.trans (Nat.pow_le_pow_left (by omega) 2)
  repeat'
    first
    | apply max_le
    | exact hmUH'.trans (le_max_right _ _)
    | exact (le_max_left _ _).trans (le_max_left _ _)
    | exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    | exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_left _ _)
    | exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_left _ _)

/-- Master specification of `dynEnumUndoCollect E`: runs `E.runEnumFrom inpDB fuel stE` inside
the host RAM with undo logging, writes all emitted pairs into banks `4` and `5` with count in
register `20`, and restores `E`'s persistent state `stE` (registers `≥ 40` and memory slice `15`)
bit-for-bit, while preserving all host registers `< 40` outside `{20..27}` and all host banks
outside `{4, 5, 6, 7, 8, 9}` and slice `15`. -/
theorem exec_dynEnumUndoCollect (E : RAMDynamicEnumerator) (inpDB inpHost : RAMInput)
    (stE stH : RAMState) (B t0 fuel M : ℕ)
    (hInv : DynHostInv inpDB stE stH)
    (hFuel : stH.regs 19 = fuel)
    (hB_inp : inpDB.baseBound ≤ B)
    (hMemH : ∀ b, b ≠ 7 → b ≠ 8 → b ≠ 9 → ∀ a, stH.mem b a ≤ M)
    (hEr : ∀ r, stE.regs r ≤ M)
    (hEm : ∀ b a, stE.mem b a ≤ M)
    (hmi_wb : (E.enumInit.exec inpDB stE).2.2 ≤
      (B + (t0 + (E.enumInit.exec inpDB stE).2.1) + 2) ^ E.wExp)
    (htwb : E.EnumTraceWordBounded inpDB B fuel
      (t0 + (E.enumInit.exec inpDB stE).2.1) (E.enumInit.exec inpDB stE).1)
    (hdone : (E.runEnumFrom inpDB fuel stE).2.2.2 = true) :
    let (items, dMax, _, _) := E.runEnumFrom inpDB fuel stE
    let (stF, sTot, mTot) := (dynEnumUndoCollect E).exec inpHost stH
    let R := dynEnumSaveCount E
    let M_all := max M (max R (max fuel (max (items.length + 1)
      ((max (max 15 (max B ((B + (t0 + (items.length + 2) * dMax) + 2) ^ E.wExp)))
        (inpDB.baseBound + 1) + 2) ^ 2))))
    DynHostInv inpDB stE stF ∧
    (∀ r < 40, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → r ≠ 27 →
      stF.regs r = stH.regs r) ∧
    (∀ b a, b ≠ 4 → b ≠ 5 → b ≠ 6 → b ≠ 7 → b ≠ 8 → b ≠ 9 →
      (∀ b', b ≠ Nat.pair 15 b') → stF.mem b a = stH.mem b a) ∧
    stF.regs 20 = items.length ∧
    (∀ i (hi : i < items.length), (stF.mem 4 i, stF.mem 5 i) = items[i]) ∧
    sTot ≤ 2 * R + 120 * (items.length + 2) * dMax + 30 ∧
    mTot ≤ max 27 (max M_all (3 * (items.length + 2) * dMax + 10)) := by
  set R := dynEnumSaveCount E
  rcases hInitE : E.enumInit.exec inpDB stE with ⟨stE0, si, mi⟩
  rcases hGoE : RAMDynamicEnumerator.runEnumFrom.go E inpDB fuel stE0 with
    ⟨items, dTrace, mTrace, done⟩
  rw [hInitE] at hmi_wb htwb; dsimp only at hmi_wb htwb
  have hRunE : E.runEnumFrom inpDB fuel stE = (items, si + dTrace, max mi mTrace, done) := by
    simp [RAMDynamicEnumerator.runEnumFrom_eq, hInitE, hGoE]
  rw [hRunE] at hdone; dsimp only at hdone
  set dMax := si + dTrace
  -- Step 1: `saveRegs 40 6 R`
  have hSave := RAMProg.exec_saveRegs inpHost stH 40 6 R M (fun i _ ↦ by
    rw [hInv.2.2.2.2.2.1 i]; exact hEr i)
  rcases hpS : (RAMProg.saveRegs 40 6 R).exec inpHost stH with ⟨stS, sS, mS⟩
  rw [hpS] at hSave; dsimp only at hSave
  rcases hSave with ⟨hS_reg, hS_oth, hS_b6, hS_tail, hsS, hmS⟩
  -- Step 2: assign r22:=0, r20:=0, r21:=1
  set stSim0 := (stS.setReg 20 0).setReg 21 1
  set stLog0 := ((stS.setReg 22 0).setReg 20 0).setReg 21 1
  have hS_reg_fn : ∀ r, stS.regs r = stH.regs r := congrFun hS_reg
  have hInv0 : DynHostInv inpDB stE stSim0 :=
    ⟨by simp [stSim0, hS_reg_fn, hInv.1],
     fun b ↦ by
       simp only [stSim0]
       rw [RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg]; split_ifs <;> omega),
         RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg]; split_ifs <;> omega), hS_reg_fn]
       exact hInv.2.1 b,
     fun b hb ↦ by
       simp only [stSim0]
       rw [RAMState.setReg_regs_ne _ (by omega), RAMState.setReg_regs_ne _ (by omega), hS_reg_fn]
       exact hInv.2.2.1 b hb,
     by simp [stSim0, hS_reg_fn, hInv.2.2.2.1],
     fun b a ↦ by
       simp only [stSim0, RAMState.setReg_mem]
       rw [RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg]; split_ifs <;> omega),
         RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg]; split_ifs <;> omega), hS_reg_fn]
       have hne6 : stH.regs (dbInBankReg b) ≠ 6 := by
         dsimp only [dbInBankReg]; split_ifs with hb
         · rw [hInv.2.2.1 b hb]; omega
         · rw [hInv.2.2.2.1]; omega
       rw [hS_oth _ hne6 a]; exact hInv.2.2.2.2.1 b a,
     fun r ↦ by
       simp only [stSim0]
       rw [RAMState.setReg_regs_ne _ (by omega), RAMState.setReg_regs_ne _ (by omega), hS_reg_fn]
       exact hInv.2.2.2.2.2.1 r,
     fun b a ↦ by
       have hne6 : Nat.pair 15 b ≠ 6 := by have := nat_pair_ge_sq_left 15 b; omega
       simp only [stSim0, RAMState.setReg_mem]
       rw [hS_oth _ hne6 a]; exact hInv.2.2.2.2.2.2 b a⟩
  have hUndo0 : UndoInv 22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b) stS.mem 0 M
      stSim0 stLog0 := by
    refine ⟨by simp [stLog0], hInv0.1,
      fun r hr ↦ by
        rcases hr with ⟨b, rfl⟩
        dsimp only [dbInBankReg]; split_ifs with hb
        · rw [hInv0.2.2.1 b hb]; omega
        · rw [hInv0.2.2.2.1]; omega,
      fun r h22 _ _ _ ↦ by
        simp only [stSim0, stLog0]
        by_cases h21 : r = 21
        · subst h21; simp
        · by_cases h20 : r = 20
          · subst h20; simp
          · simp [RAMState.setReg_eq, h21, h20, h22],
      fun _ _ _ _ _ ↦ rfl,
      fun b h7 h8 h9 a ↦ by
        simp only [stSim0, RAMState.setReg_mem]
        by_cases hb6 : b = 6
        · subst hb6
          by_cases haR : a < R
          · rw [hS_b6 a haR, hInv.2.2.2.2.2.1 a]; exact hEr a
          · rw [hS_tail a (by omega)]; exact hMemH 6 h7 h8 h9 a
        · rw [hS_oth b hb6 a]; exact hMemH b h7 h8 h9 a,
      fun _ _ _ _ _ ↦ by simp [stLog0, replayUndo_zero],
      fun i hi ↦ by simp [stLog0] at hi⟩
  -- Step 3: `initLog := (dynEmbedProg E.enumInit).withUndoLog 22 23 24 25 7 8 9`
  let initEmb := dynEmbedProg E.enumInit
  let initLog := initEmb.withUndoLog 22 23 24 25 7 8 9
  have hSimI := exec_dynEmbedProg E.enumInit inpDB inpHost stE stSim0 hInv0
  rcases hpIS : initEmb.exec inpHost stSim0 with ⟨stSim1, sSimI, mSimI⟩
  rw [hInitE, show (dynEmbedProg E.enumInit).exec inpHost stSim0 = (stSim1, sSimI, mSimI) from hpIS]
    at hSimI
  dsimp only at hSimI
  rcases hSimI with ⟨hInv1, hfrI, hfmI, hsSimI, hmSimI⟩
  have hLogI := RAMProg.exec_withUndoLog (dynEmbedProg E.enumInit) inpHost 22 23 24 25 7 8 9 18 15
    (fun r ↦ ∃ b, r = dbInBankReg b) (by omega) (by omega) (by omega)
    (undo_avoids_dynEmbed E.enumInit)
    (RAMProg.accessesOutside_embedSub E.enumInit 40 18 dbLenReg dbInBankReg)
    (undo_preserves_dynEmbed E.enumInit) stS.mem 0 M stSim0 stLog0 hUndo0
  rcases hpIL : initLog.exec inpHost stLog0 with ⟨stLog1, sLogI, mLogI⟩
  rw [show (dynEmbedProg E.enumInit).exec inpHost stSim0 = (stSim1, sSimI, mSimI) from hpIS,
    show ((dynEmbedProg E.enumInit).withUndoLog 22 23 24 25 7 8 9).exec inpHost stLog0 =
      (stLog1, sLogI, mLogI) from hpIL] at hLogI
  dsimp only at hLogI
  rcases hLogI with ⟨hUndo1, hsLogI, hmLogI⟩
  have hStE0_ge : ∀ r, E.enumInit.maxWriteReg ≤ r → stE0.regs r = stE.regs r := fun r hr ↦ by
    have := RAMProg.exec_regs_ge_maxWriteReg E.enumInit inpDB stE hr
    rw [hInitE] at this; exact this
  have hStE0_bd := RAMProg.state_le_max_exec E.enumInit inpDB stE M hEr hEm
  rw [hInitE] at hStE0_bd; dsimp only at hStE0_bd
  -- Step 4: `whileFuel (.reg 19) (.reg 21) body`
  let nextEmb := dynEmbedProg E.enumNext
  let nextLog := nextEmb.withUndoLog 22 23 24 25 7 8 9
  let body := RAMProg.seqList
    [ nextLog
    , .ite (.reg (40 + E.hasItemReg))
        (RAMProg.seqList
          [ .store (.lit 4) (.reg 20) (.reg (40 + E.outFstReg))
          , .store (.lit 5) (.reg 20) (.reg (40 + E.outSndReg))
          , .assign 20 (.binOp .add (.reg 20) (.lit 1)) ])
        (.assign 21 (.lit 0)) ]
  set M_init := max M (max mi mSimI)
  have hUndo1' : UndoInv 22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b) stS.mem
      sSimI M_init stSim1 stLog1 :=
    hUndo1.mono (by omega) (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
  have hSim1_19 : stSim1.regs 19 = fuel := by
    rw [hfrI 19 (by omega)]; simp [stSim0, hS_reg_fn, hFuel]
  have hLog1_19 : stLog1.regs 19 = fuel :=
    (hUndo1.2.2.2.1 19 (by decide) (by decide) (by decide) (by decide)).trans hSim1_19
  have hSim1_20 : stSim1.regs 20 = 0 := (hfrI 20 (by omega)).trans (by simp [stSim0])
  have hSim1_21 : stSim1.regs 21 = 1 := (hfrI 21 (by omega)).trans (by simp [stSim0])
  have hWhile := undo_step_trace_go E inpDB inpHost B hB_inp fuel stS.mem sSimI M_init (t0 + si) 0
    stE0 stSim1 stLog1 items dTrace mTrace done hInv1 hUndo1' hSim1_20 hSim1_21
    (fun b a _ _ _ _ _ hp ↦ (hfmI b a hp).trans rfl)
    (fun r ↦ (hStE0_bd.1 r).trans
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))))
    (fun b a ↦ (hStE0_bd.2 b a).trans
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))))
    htwb hGoE hdone
  rcases hpW : RAMProg.execWhile (.reg 21) inpHost (body.exec inpHost) fuel stLog1 with
    ⟨tLog, sW, mW⟩
  rw [hpW] at hWhile; dsimp only at hWhile
  rcases hWhile with ⟨tE, tSim, htHost, htTop, htReg, htMem, htLog, htEge, htSimReg, ht20,
    _, htItems, htOther, htReplay, hsW, hmW⟩
  -- Word bound hierarchy
  set M_all := max M (max R (max fuel (max (items.length + 1)
    ((max (max 15 (max B ((B + (t0 + (items.length + 2) * dMax) + 2) ^ E.wExp)))
      (inpDB.baseBound + 1) + 2) ^ 2))))
  set B_tot := max 27 (max M_all (3 * (items.length + 2) * dMax + 10))
  have hExp_si : (B + (t0 + si) + 2) ^ E.wExp ≤
    (B + (t0 + (items.length + 2) * dMax) + 2) ^ E.wExp := by
    have h1 : si ≤ (items.length + 2) * dMax := by
      have : 1 * dMax ≤ (items.length + 2) * dMax := Nat.mul_le_mul_right dMax (by omega)
      omega
    exact Nat.pow_le_pow_left (by omega) E.wExp
  have hExp_tr : (B + (t0 + si + (items.length + 1) * dTrace) + 2) ^ E.wExp ≤
      (B + (t0 + (items.length + 2) * dMax) + 2) ^ E.wExp := by
    have h1 : (items.length + 1) * dTrace ≤ (items.length + 1) * dMax :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (items.length + 2) * dMax = (items.length + 1) * dMax + dMax := by ring
    exact Nat.pow_le_pow_left (by omega) E.wExp
  have hmi_exp : mi ≤ (B + (t0 + (items.length + 2) * dMax) + 2) ^ E.wExp := hmi_wb.trans hExp_si
  have hmi_Mall : mi ≤ M_all := by
    have h1 : mi ≤ max (max 15 (max B ((B + (t0 + (items.length + 2) * dMax) + 2) ^ E.wExp)))
        (inpDB.baseBound + 1) + 2 := by omega
    have h2 : mi ≤ (max (max 15 (max B ((B + (t0 + (items.length + 2) * dMax) + 2) ^ E.wExp)))
        (inpDB.baseBound + 1) + 2) ^ 2 := by
      rw [sq]; exact h1.trans (Nat.le_mul_self _)
    exact h2.trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hmSimI_Mall : mSimI ≤ M_all :=
    (hmSimI.trans (Nat.pow_le_pow_left (by omega) 2)).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hMinit_Mall : M_init ≤ M_all := max_le (le_max_left _ _) (max_le hmi_Mall hmSimI_Mall)
  set M_big := max M_init (max (0 + items.length + 1)
    ((max (max 15 (max B ((B + (t0 + si + (items.length + 1) * dTrace) + 2) ^ E.wExp)))
      (inpDB.baseBound + 1) + 2) ^ 2))
  have hMbig_Mall : M_big ≤ M_all := by
    refine max_le hMinit_Mall (max_le ?_ ?_)
    · exact (by omega : 0 + items.length + 1 ≤ items.length + 1).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (Nat.pow_le_pow_left (by omega) 2).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hTop_le : tLog.regs 22 ≤ 3 * (items.length + 2) * dMax := by
    have h1 : 3 * (items.length + 1) * dTrace ≤ 3 * (items.length + 1) * dMax :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 3 * (items.length + 2) * dMax = 3 * (items.length + 1) * dMax + 3 * dMax := by ring
    omega
  -- Step 5: `undoUnwind 22 26 27 23 24 25 7 8 9`
  have hUnw := RAMProg.exec_undoUnwind inpHost tLog 22 26 27 23 24 25 7 8 9 M_big
    (by decide)
    (fun i hi ↦ let ⟨a1, a2, a3, a4, a5, a6, _⟩ := htLog i hi; ⟨a1, a2, a3, a4, a5, a6⟩)
  rcases hpU : (RAMProg.undoUnwind 22 26 27 23 24 25 7 8 9).exec inpHost tLog with ⟨stU, sU, mU⟩
  rw [hpU] at hUnw; dsimp only at hUnw
  rcases hUnw with ⟨hU_reg, hU_mem, hsU, hmU⟩
  have hU_b6 : ∀ i < R, stU.mem 6 i = stE.regs i := fun i hi ↦ by
    rw [hU_mem 6 i (by decide) (by decide) (by decide),
      htReplay 6 i (by decide) (by decide) (by decide) (by decide) (by decide),
      hS_b6 i hi, hInv.2.2.2.2.2.1 i]
  -- Step 6: `restoreRegs 40 6 R`
  have hRest := RAMProg.exec_restoreRegs inpHost stU 40 6 R M (fun i hi ↦ by
    rw [hU_b6 i hi]; exact hEr i)
  rcases hpR : (RAMProg.restoreRegs 40 6 R).exec inpHost stU with ⟨stF, sR, mR⟩
  rw [hpR] at hRest; dsimp only at hRest
  rcases hRest with ⟨hR_mem, hR_lo, hR_oth, hsR, hmR⟩
  -- Assemble full execution of `dynEnumUndoCollect E`
  have hFull : (dynEnumUndoCollect E).exec inpHost stH =
      (stF, sS + 3 + sLogI + (1 + sW) + sU + sR,
        max mS (max 0 (max 0 (max 1 (max mLogI (max (max fuel mW) (max mU mR))))))) := by
    change (RAMProg.seq (RAMProg.saveRegs 40 6 R)
      (RAMProg.seq (.assign 22 (.lit 0))
        (RAMProg.seq (.assign 20 (.lit 0))
          (RAMProg.seq (.assign 21 (.lit 1))
            (RAMProg.seq initLog
              (RAMProg.seq (.whileFuel (.reg 19) (.reg 21) body)
                (RAMProg.seq (RAMProg.undoUnwind 22 26 27 23 24 25 7 8 9)
                  (RAMProg.restoreRegs 40 6 R)))))))).exec inpHost stH = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hpS]; dsimp only
    rw [show ((stS.setReg 22 0).setReg 20 0).setReg 21 1 = stLog0 from rfl, hpIL]; dsimp only
    rw [hLog1_19, hpW]; dsimp only
    rw [hpU]; dsimp only
    rw [hpR]; dsimp only
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  rw [hRunE, hFull]; dsimp only
  -- Helper: registers `< 40` outside `{20..27}` preserved
  have hF_reg_lt40 : ∀ r < 40, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
      r ≠ 26 → r ≠ 27 → stF.regs r = stH.regs r := fun r hr40 h20 h21 h22 h23 h24 h25 h26 h27 ↦ by
    rw [hR_oth r (Or.inl hr40), hU_reg r h26 h27 h23 h24 h25,
      htReg r h22 h23 h24 h25, htSimReg r hr40 h20 h21, hfrI r hr40,
      RAMState.setReg_regs_ne _ h21, RAMState.setReg_regs_ne _ h20, hS_reg_fn]
  have hF_mem_eq : ∀ b a, b ≠ 4 → b ≠ 5 → b ≠ 7 → b ≠ 8 → b ≠ 9 →
      stF.mem b a = stS.mem b a := fun b a h4 h5 h7 h8 h9 ↦ by
    rw [hR_mem, hU_mem b a h7 h8 h9, htReplay b a h4 h5 h7 h8 h9]
  -- Prove `DynHostInv inpDB stE stF`
  have hInvF : DynHostInv inpDB stE stF := by
    refine ⟨(hF_reg_lt40 18 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hInv.1,
      fun b ↦ ?_,
      fun b hb ↦ (hF_reg_lt40 (14 + b) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans (hInv.2.2.1 b hb),
      (hF_reg_lt40 29 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hInv.2.2.2.1,
      fun b a ↦ ?_,
      fun r ↦ ?_,
      fun b a ↦ ?_⟩
    · have hlt : dbLenReg b < 40 := dbLenReg_lt40 b
      have hne : dbLenReg b ≠ 20 ∧ dbLenReg b ≠ 21 ∧ dbLenReg b ≠ 22 ∧ dbLenReg b ≠ 23 ∧
          dbLenReg b ≠ 24 ∧ dbLenReg b ≠ 25 ∧ dbLenReg b ≠ 26 ∧ dbLenReg b ≠ 27 := by
        dsimp only [dbLenReg]; split_ifs <;> omega
      exact (hF_reg_lt40 _ hlt hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1
        hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2).trans (hInv.2.1 b)
    · have hlt : dbInBankReg b < 40 := dbInBankReg_lt40 b
      have hne : dbInBankReg b ≠ 20 ∧ dbInBankReg b ≠ 21 ∧ dbInBankReg b ≠ 22 ∧ dbInBankReg b ≠ 23 ∧
          dbInBankReg b ≠ 24 ∧ dbInBankReg b ≠ 25 ∧ dbInBankReg b ≠ 26 ∧ dbInBankReg b ≠ 27 := by
        dsimp only [dbInBankReg]; split_ifs <;> omega
      rw [hF_reg_lt40 _ hlt hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1
        hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2]
      have hbk_ne : stH.regs (dbInBankReg b) ≠ 4 ∧ stH.regs (dbInBankReg b) ≠ 5 ∧
          stH.regs (dbInBankReg b) ≠ 6 ∧ stH.regs (dbInBankReg b) ≠ 7 ∧
          stH.regs (dbInBankReg b) ≠ 8 ∧ stH.regs (dbInBankReg b) ≠ 9 := by
        dsimp only [dbInBankReg]; split_ifs with hb
        · rw [hInv.2.2.1 b hb]; omega
        · rw [hInv.2.2.2.1]; omega
      rw [hF_mem_eq _ a hbk_ne.1 hbk_ne.2.1 hbk_ne.2.2.2.1 hbk_ne.2.2.2.2.1 hbk_ne.2.2.2.2.2,
        hS_oth _ hbk_ne.2.2.1 a]
      exact hInv.2.2.2.2.1 b a
    · by_cases hrR : r < R
      · rw [hR_lo r hrR, hU_b6 r hrR]
      · rw [hR_oth (40 + r) (Or.inr (by omega)),
          hU_reg (40 + r) (by omega) (by omega) (by omega) (by omega) (by omega),
          htReg (40 + r) (by omega) (by omega) (by omega) (by omega),
          htHost.2.2.2.2.2.1 r,
          htEge r (by dsimp only [R, dynEnumSaveCount] at hrR; omega),
          hStE0_ge r (by dsimp only [R, dynEnumSaveCount] at hrR; omega)]
    · have hge : 15 * 15 ≤ Nat.pair 15 b := nat_pair_ge_sq_left 15 b
      rw [hF_mem_eq _ a (by omega) (by omega) (by omega) (by omega) (by omega),
        hS_oth _ (by omega) a]
      exact hInv.2.2.2.2.2.2 b a
  refine ⟨hInvF, hF_reg_lt40,
    fun b a h4 h5 h6 h7 h8 h9 _ ↦ (hF_mem_eq b a h4 h5 h7 h8 h9).trans (hS_oth b h6 a),
    ?_, ?_, ?_, ?_⟩
  · rw [hR_oth 20 (Or.inl (by omega)),
      hU_reg 20 (by decide) (by decide) (by decide) (by decide) (by decide),
      htReg 20 (by decide) (by decide) (by decide) (by decide), ht20, Nat.zero_add]
  · intro i hi
    have hne4 : ∀ j < tLog.regs 22, tLog.mem 7 j ≠ 4 := fun j hj ↦ by
      have := (htLog j hj).2.2.2.2.2.2; omega
    have hne5 : ∀ j < tLog.regs 22, tLog.mem 7 j ≠ 5 := fun j hj ↦ by
      have := (htLog j hj).2.2.2.2.2.2; omega
    have h4 : stF.mem 4 i = tSim.mem 4 i := by
      rw [hR_mem, hU_mem 4 i (by decide) (by decide) (by decide),
        replayUndo_untouched_bank _ _ hne4, htMem 4 (by decide) (by decide) (by decide) i]
    have h5 : stF.mem 5 i = tSim.mem 5 i := by
      rw [hR_mem, hU_mem 5 i (by decide) (by decide) (by decide),
        replayUndo_untouched_bank _ _ hne5, htMem 5 (by decide) (by decide) (by decide) i]
    rw [h4, h5]
    simpa using htItems i hi
  · -- Step bound
    have h1 : (items.length + 1) * (45 * dTrace + 10) ≤ (items.length + 1) * (45 * dMax + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (items.length + 1) * (45 * dMax + 10) =
        45 * (items.length + 1) * dMax + 10 * (items.length + 1) := by ring
    have h3 : items.length + 1 ≤ (items.length + 2) * dMax := by
      have hd1 : 1 ≤ dMax := by
        cases fuel with
        | zero =>
          simp only [RAMDynamicEnumerator.runEnumFrom_go_zero,
            Prod.mk.injEq] at hGoE
          rw [← hGoE.2.2.2] at hdone; exact absurd hdone Bool.false_ne_true
        | succ f' =>
          simp only [
            RAMDynamicEnumerator.runEnumFrom_go_succ] at hGoE
          split_ifs at hGoE <;>
          · rcases Prod.mk.inj hGoE with ⟨_, hrest⟩
            rcases Prod.mk.inj hrest with ⟨hd, _⟩
            omega
      have := Nat.mul_le_mul_left (items.length + 2) hd1
      omega
    have h6 : 120 * (items.length + 2) * dMax =
        45 * (items.length + 2) * dMax + 10 * (items.length + 2) * dMax +
        36 * (items.length + 2) * dMax + 29 * (items.length + 2) * dMax := by ring
    have h7 : 10 * (items.length + 1) ≤ 10 * (items.length + 2) * dMax := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 h3
    have h8 : 12 * (3 * (items.length + 2) * dMax) = 36 * (items.length + 2) * dMax := by ring
    have hcomb : 45 * si + 45 * (items.length + 1) * dMax ≤ 45 * (items.length + 2) * dMax := by
      have : 45 * (items.length + 2) * dMax = 45 * (items.length + 1) * dMax + 45 * dMax := by ring
      omega
    omega
  · -- Word bound `mTot ≤ B_tot`
    have hmS_B : mS ≤ B_tot := hmS.trans (max_le (by omega) (max_le
      (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))))
    have hmR_B : mR ≤ B_tot := hmR.trans (max_le (by omega) (max_le
      (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))))
    have h9 : max 7 (max 8 9) = 9 := rfl
    rw [h9] at hmLogI hmU
    have hmLogI_B : mLogI ≤ B_tot := hmLogI.trans (max_le (by omega) (max_le
      ((max_le (le_max_left _ _) hmSimI_Mall).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((by
        have h1 : 3 * si ≤ 3 * (items.length + 2) * dMax := by
          have := Nat.mul_le_mul_right dMax (by omega : 3 ≤ 3 * (items.length + 2))
          have : 3 * si ≤ 3 * dMax := Nat.mul_le_mul_left 3 (by omega)
          omega
        omega : 0 + sSimI + 1 ≤ 3 * (items.length + 2) * dMax + 10).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
    have hmW_B : mW ≤ B_tot := hmW.trans (max_le (by omega) (max_le
      (hMbig_Mall.trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((by
        have h1 : 3 * (items.length + 1) * dTrace ≤ 3 * (items.length + 1) * dMax :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 3 * (items.length + 2) * dMax = 3 * (items.length + 1) * dMax + 3 * dMax := by
          ring
        omega : sSimI + 3 * (items.length + 1) * dTrace + 1 ≤
          3 * (items.length + 2) * dMax + 10).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
    have hmU_B : mU ≤ B_tot := hmU.trans (max_le (by omega) (max_le
      (hMbig_Mall.trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((by omega : tLog.regs 22 + 1 ≤ 3 * (items.length + 2) * dMax + 10).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
    have hfuel_B : fuel ≤ B_tot :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    repeat'
      first
      | apply max_le
      | exact hmS_B
      | exact hmLogI_B
      | exact hfuel_B
      | exact hmW_B
      | exact hmU_B
      | exact hmR_B
      | omega

end

end Papers.arxiv_2101_01945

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

public import Papers.arxiv_2101_01945.RAMCompose
public import Papers.arxiv_2101_01945.GraphKernels

import Mathlib.Tactic.Linarith

/-!
# Word-RAM Undo-Log Instrumentation & Register Checkpointing

Provides a generic `O(1)`-overhead memory undo-log compiler (`RAMProg.withUndoLog`,
`RAMProg.undoUnwind`) and constant-size register checkpointing (`RAMProg.saveRegs`,
`RAMProg.restoreRegs`). Used in Section 6.2 (**Theorem 6.3**) and Section 7.2 (**Theorem 7.6**)
so that executing `enumInit` / `enumNext` of any `RAMDynamicEnumerator` during a dynamic reduction
can be rolled back to the exact pre-enumeration state in `O(steps)` time without corrupting
persistent state before subsequent updates.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Strict upper bound on all register indices modified by a `RAMProg`. -/
@[expose] def RAMProg.maxWriteReg : RAMProg → ℕ
  | .skip | .store _ _ _ => 0
  | .assign r _ | .readIn r _ _ | .load r _ _ => r + 1
  | .seq p₁ p₂ | .ite _ p₁ p₂ => max p₁.maxWriteReg p₂.maxWriteReg
  | .forRange rIdx _ body => max (rIdx + 1) body.maxWriteReg
  | .whileFuel _ _ body => body.maxWriteReg

private theorem execFor_regs_ge {rIdx : ℕ} {run : RAMState → RAMState × ℕ × ℕ} {R : ℕ}
    (hr : rIdx < R) (hstep : ∀ st r, R ≤ r → (run st).1.regs r = st.regs r) :
    ∀ rem i st r, R ≤ r → (RAMProg.execFor rIdx run rem i st).1.regs r = st.regs r
  | 0, _, _, _, _ => rfl
  | rem + 1, i, st, r, hRr => by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    rw [execFor_regs_ge hr hstep rem (i + 1) _ r hRr, hstep _ r hRr,
      RAMState.setReg_regs_ne _ (by omega : r ≠ rIdx)]

private theorem execWhile_regs_ge {cond : RAMExpr} {inp : RAMInput}
    {run : RAMState → RAMState × ℕ × ℕ} {R : ℕ}
    (hstep : ∀ st r, R ≤ r → (run st).1.regs r = st.regs r) :
    ∀ f st r, R ≤ r → (RAMProg.execWhile cond inp run f st).1.regs r = st.regs r
  | 0, _, _, _ => rfl
  | f + 1, st, r, hRr => by
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    split_ifs
    · rfl
    · rw [execWhile_regs_ge hstep f _ r hRr, hstep st r hRr]

/-- `p.exec inp st` never modifies any register `r ≥ p.maxWriteReg`. -/
theorem RAMProg.exec_regs_ge_maxWriteReg (p : RAMProg) (inp : RAMInput) (st : RAMState)
    {r : ℕ} (hr : p.maxWriteReg ≤ r) :
    (p.exec inp st).1.regs r = st.regs r := by
  induction p generalizing st r with
  | skip => rfl
  | store _ _ _ => rfl
  | assign r' _ | readIn r' _ _ | load r' _ _ =>
    dsimp only [RAMProg.maxWriteReg] at hr
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact RAMState.setReg_regs_ne _ (by omega : r ≠ r') _
  | seq p₁ p₂ ih₁ ih₂ =>
    dsimp only [RAMProg.maxWriteReg] at hr
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [ih₂ _ (le_trans (le_max_right _ _) hr), ih₁ _ (le_trans (le_max_left _ _) hr)]
  | ite c p₁ p₂ ih₁ ih₂ =>
    dsimp only [RAMProg.maxWriteReg] at hr
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    split_ifs
    · exact ih₁ _ (le_trans (le_max_left _ _) hr)
    · exact ih₂ _ (le_trans (le_max_right _ _) hr)
  | forRange rIdx bound body ih =>
    dsimp only [RAMProg.maxWriteReg] at hr
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact execFor_regs_ge (R := max (rIdx + 1) body.maxWriteReg) (by omega)
      (fun s r' hr' ↦ ih s (le_trans (le_max_right _ _) hr')) _ 0 st r hr
  | whileFuel fuel cond body ih =>
    dsimp only [RAMProg.maxWriteReg] at hr
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact execWhile_regs_ge (R := body.maxWriteReg) (fun s r' hr' ↦ ih s hr') _ st r hr

private theorem maxWriteReg_shiftRegs (rOff : ℕ) (p : RAMProg) :
    (p.shiftRegs rOff).maxWriteReg ≤ rOff + p.maxWriteReg := by
  induction p with
  | skip | store _ _ _ => simp [RAMProg.maxWriteReg]
  | assign r _ | readIn r _ _ | load r _ _ => simp [RAMProg.maxWriteReg]
  | seq _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ =>
    simp only [
      RAMProg.shiftRegs_seq,
      RAMProg.shiftRegs_ite,
      RAMProg.maxWriteReg]; omega
  | forRange _ _ _ ih => simp only [
    RAMProg.shiftRegs_forRange,
    RAMProg.maxWriteReg]; omega
  | whileFuel _ _ _ ih => simpa only [RAMProg.shiftRegs_skip, RAMProg.shiftRegs_assign,
    RAMProg.shiftRegs_readIn, RAMProg.shiftRegs_load,
    RAMProg.shiftRegs_store, RAMProg.shiftRegs_seq,
    RAMProg.shiftRegs_ite, RAMProg.shiftRegs_forRange,
    RAMProg.shiftRegs_whileFuel, RAMProg.maxWriteReg] using ih

private theorem maxWriteReg_sliceMem (sliceExpr : RAMExpr) (p : RAMProg) :
    (p.sliceMem sliceExpr).maxWriteReg = p.maxWriteReg := by
  induction p with
  | skip | store _ _ _ | assign _ _ | readIn _ _ _ | load _ _ _ => rfl
  | seq _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ =>
    simp [RAMProg.maxWriteReg, ih₁, ih₂]
  | forRange _ _ _ ih => simp [RAMProg.maxWriteReg, ih]
  | whileFuel _ _ _ ih => simp [RAMProg.maxWriteReg, ih]

private theorem maxWriteReg_redirectIn (lenReg : ℕ → ℕ) (inBankExpr : ℕ → RAMExpr) (p : RAMProg) :
    (p.redirectIn lenReg inBankExpr).maxWriteReg = p.maxWriteReg := by
  induction p with
  | skip | store _ _ _ | assign _ _ | readIn _ _ _ | load _ _ _ => rfl
  | seq _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ =>
    simp [RAMProg.maxWriteReg, ih₁, ih₂]
  | forRange _ _ _ ih => simp [RAMProg.maxWriteReg, ih]
  | whileFuel _ _ _ ih => simp [RAMProg.maxWriteReg, ih]

theorem RAMProg.maxWriteReg_embedSub (p : RAMProg) (rOff : ℕ) (sliceExpr : RAMExpr)
    (lenReg : ℕ → ℕ) (inBankExpr : ℕ → RAMExpr) :
    (p.embedSub rOff sliceExpr lenReg inBankExpr).maxWriteReg ≤ rOff + p.maxWriteReg := by
  rw [RAMProg.embedSub_eq, maxWriteReg_redirectIn, maxWriteReg_sliceMem]
  exact maxWriteReg_shiftRegs rOff p

/-- Instrument a `RAMProg` so that every `.store bE aE vE` logs `(bank, addr, oldVal)` onto an
undo stack in banks `(bLogBank, bLogAddr, bLogVal)` indexed by register `rTop`, using scratch
registers `rB, rA, rOld`. -/
@[expose] def RAMProg.withUndoLog (rTop rB rA rOld bLogBank bLogAddr bLogVal : ℕ) :
    RAMProg → RAMProg
  | .skip => .skip
  | .assign r e => .assign r e
  | .readIn r b idx => .readIn r b idx
  | .load r b a => .load r b a
  | .store bE aE vE =>
    RAMProg.seqList
      [ .assign rB bE
      , .assign rA aE
      , .load rOld (.reg rB) (.reg rA)
      , .store (.lit bLogBank) (.reg rTop) (.reg rB)
      , .store (.lit bLogAddr) (.reg rTop) (.reg rA)
      , .store (.lit bLogVal) (.reg rTop) (.reg rOld)
      , .assign rTop (.binOp .add (.reg rTop) (.lit 1))
      , .store (.reg rB) (.reg rA) vE ]
  | .seq p₁ p₂ =>
    .seq (p₁.withUndoLog rTop rB rA rOld bLogBank bLogAddr bLogVal)
         (p₂.withUndoLog rTop rB rA rOld bLogBank bLogAddr bLogVal)
  | .ite c p₁ p₂ =>
    .ite c (p₁.withUndoLog rTop rB rA rOld bLogBank bLogAddr bLogVal)
           (p₂.withUndoLog rTop rB rA rOld bLogBank bLogAddr bLogVal)
  | .forRange rIdx bound body =>
    .forRange rIdx bound (body.withUndoLog rTop rB rA rOld bLogBank bLogAddr bLogVal)
  | .whileFuel fuel cond body =>
    .whileFuel fuel cond (body.withUndoLog rTop rB rA rOld bLogBank bLogAddr bLogVal)

@[simp] theorem RAMProg.withUndoLog_skip (rTop rB rA rOld bB bA bV : ℕ) :
    RAMProg.skip.withUndoLog rTop rB rA rOld bB bA bV = .skip := rfl
@[simp] theorem RAMProg.withUndoLog_assign (rTop rB rA rOld bB bA bV r : ℕ) (e : RAMExpr) :
    (RAMProg.assign r e).withUndoLog rTop rB rA rOld bB bA bV = .assign r e := rfl
@[simp] theorem RAMProg.withUndoLog_readIn (rTop rB rA rOld bB bA bV r b : ℕ) (idx : RAMExpr) :
    (RAMProg.readIn r b idx).withUndoLog rTop rB rA rOld bB bA bV = .readIn r b idx := rfl
@[simp] theorem RAMProg.withUndoLog_load (rTop rB rA rOld bB bA bV r : ℕ) (b a : RAMExpr) :
    (RAMProg.load r b a).withUndoLog rTop rB rA rOld bB bA bV = .load r b a := rfl
@[simp] theorem RAMProg.withUndoLog_store (rTop rB rA rOld bB bA bV : ℕ) (bE aE vE : RAMExpr) :
    (RAMProg.store bE aE vE).withUndoLog rTop rB rA rOld bB bA bV =
      RAMProg.seqList
        [ .assign rB bE, .assign rA aE, .load rOld (.reg rB) (.reg rA)
        , .store (.lit bB) (.reg rTop) (.reg rB), .store (.lit bA) (.reg rTop) (.reg rA)
        , .store (.lit bV) (.reg rTop) (.reg rOld)
        , .assign rTop (.binOp .add (.reg rTop) (.lit 1)), .store (.reg rB) (.reg rA) vE ] := rfl
@[simp] theorem RAMProg.withUndoLog_seq (rTop rB rA rOld bB bA bV : ℕ) (p₁ p₂ : RAMProg) :
    (RAMProg.seq p₁ p₂).withUndoLog rTop rB rA rOld bB bA bV =
      .seq (p₁.withUndoLog rTop rB rA rOld bB bA bV)
        (p₂.withUndoLog rTop rB rA rOld bB bA bV) := rfl
@[simp] theorem RAMProg.withUndoLog_ite (rTop rB rA rOld bB bA bV : ℕ) (c : RAMExpr)
    (p₁ p₂ : RAMProg) :
    (RAMProg.ite c p₁ p₂).withUndoLog rTop rB rA rOld bB bA bV =
      .ite c (p₁.withUndoLog rTop rB rA rOld bB bA bV)
        (p₂.withUndoLog rTop rB rA rOld bB bA bV) := rfl
@[simp] theorem RAMProg.withUndoLog_forRange (rTop rB rA rOld bB bA bV rIdx : ℕ)
    (bound : RAMExpr) (body : RAMProg) :
    (RAMProg.forRange rIdx bound body).withUndoLog rTop rB rA rOld bB bA bV =
      .forRange rIdx bound (body.withUndoLog rTop rB rA rOld bB bA bV) := rfl
@[simp] theorem RAMProg.withUndoLog_whileFuel (rTop rB rA rOld bB bA bV : ℕ)
    (fuel cond : RAMExpr) (body : RAMProg) :
    (RAMProg.whileFuel fuel cond body).withUndoLog rTop rB rA rOld bB bA bV =
      .whileFuel fuel cond (body.withUndoLog rTop rB rA rOld bB bA bV) := rfl

/-- Unwind `regs rTop` logged writes in LIFO order from `(bLogBank, bLogAddr, bLogVal)` using loop
register `rIdx` and scratch registers `rPos, rB, rA, rOld`. -/
@[expose] def RAMProg.undoUnwind (rTop rIdx rPos rB rA rOld bLogBank bLogAddr bLogVal : ℕ) :
    RAMProg :=
  .forRange rIdx (.reg rTop)
    (RAMProg.seqList
      [ .assign rPos (.binOp .sub (.binOp .sub (.reg rTop) (.lit 1)) (.reg rIdx))
      , .load rB (.lit bLogBank) (.reg rPos)
      , .load rA (.lit bLogAddr) (.reg rPos)
      , .load rOld (.lit bLogVal) (.reg rPos)
      , .store (.reg rB) (.reg rA) (.reg rOld) ])

/-- Save registers `rOff + 0, ..., rOff + (n - 1)` into bank `bSave` at addresses `0..n-1`. -/
@[expose] def RAMProg.saveRegs (rOff bSave : ℕ) : ℕ → RAMProg
  | 0 => .skip
  | n + 1 => .seq (RAMProg.saveRegs rOff bSave n) (.store (.lit bSave) (.lit n) (.reg (rOff + n)))

/-- Restore registers `rOff + 0, ..., rOff + (n - 1)` from bank `bSave` at addresses `0..n-1`. -/
@[expose] def RAMProg.restoreRegs (rOff bSave : ℕ) : ℕ → RAMProg
  | 0 => .skip
  | n + 1 => .seq (RAMProg.restoreRegs rOff bSave n) (.load (rOff + n) (.lit bSave) (.lit n))

/-- Pure replay of the top `k` undo-log entries `(bLogBank, bLogAddr, bLogVal)` in LIFO order
onto memory `m`. -/
@[expose] def replayUndo (bLogBank bLogAddr bLogVal : ℕ) (logMem : ℕ → ℕ → ℕ) :
    ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ)
  | 0, m => m
  | k + 1, m =>
    let b := logMem bLogBank k
    let a := logMem bLogAddr k
    let v := logMem bLogVal k
    let m1 := fun b' a' ↦ if b' = b ∧ a' = a then v else m b' a'
    replayUndo bLogBank bLogAddr bLogVal logMem k m1

theorem replayUndo_zero (bB bA bV : ℕ) (logMem : ℕ → ℕ → ℕ) (m : ℕ → ℕ → ℕ) :
    replayUndo bB bA bV logMem 0 m = m := rfl

theorem replayUndo_succ (bB bA bV : ℕ) (logMem : ℕ → ℕ → ℕ) (k : ℕ) (m : ℕ → ℕ → ℕ) :
    replayUndo bB bA bV logMem (k + 1) m =
      let b := logMem bB k
      let a := logMem bA k
      let v := logMem bV k
      let m1 := fun b' a' ↦ if b' = b ∧ a' = a then v else m b' a'
      replayUndo bB bA bV logMem k m1 := rfl

theorem replayUndo_congr_log {bB bA bV : ℕ} {log₁ log₂ : ℕ → ℕ → ℕ} (k : ℕ) (m : ℕ → ℕ → ℕ)
    (h : ∀ i < k, log₁ bB i = log₂ bB i ∧ log₁ bA i = log₂ bA i ∧ log₁ bV i = log₂ bV i) :
    replayUndo bB bA bV log₁ k m = replayUndo bB bA bV log₂ k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hB, hA, hV⟩ := h k (Nat.lt_succ_self k)
    dsimp only [replayUndo]
    rw [hB, hA, hV]
    exact ih _ (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))

theorem replayUndo_congr_mem {bB bA bV : ℕ} {log : ℕ → ℕ → ℕ} (k : ℕ)
    {m₁ m₂ : ℕ → ℕ → ℕ} {b a : ℕ} (h : m₁ b a = m₂ b a) :
    replayUndo bB bA bV log k m₁ b a = replayUndo bB bA bV log k m₂ b a := by
  induction k generalizing m₁ m₂ with
  | zero => exact h
  | succ k ih =>
    dsimp only [replayUndo]
    exact ih (by split_ifs <;> simp_all)

/-- Syntactic condition that a `RAMExpr` only reads registers not satisfying `bad`. -/
@[expose] def RAMExpr.AvoidsRegs (bad : ℕ → Prop) : RAMExpr → Prop
  | .lit _ | .inLen _ => True
  | .reg r => ¬ bad r
  | .binOp _ e₁ e₂ => e₁.AvoidsRegs bad ∧ e₂.AvoidsRegs bad

@[simp] theorem RAMExpr.AvoidsRegs_lit (bad : ℕ → Prop) (n : ℕ) :
    (RAMExpr.lit n).AvoidsRegs bad = True := rfl
@[simp] theorem RAMExpr.AvoidsRegs_inLen (bad : ℕ → Prop) (b : ℕ) :
    (RAMExpr.inLen b).AvoidsRegs bad = True := rfl
@[simp] theorem RAMExpr.AvoidsRegs_reg (bad : ℕ → Prop) (r : ℕ) :
    (RAMExpr.reg r).AvoidsRegs bad = ¬ bad r := rfl
@[simp] theorem RAMExpr.AvoidsRegs_binOp (bad : ℕ → Prop) (op : RAMBinOp) (e₁ e₂ : RAMExpr) :
    (RAMExpr.binOp op e₁ e₂).AvoidsRegs bad = (e₁.AvoidsRegs bad ∧ e₂.AvoidsRegs bad) := rfl

/-- Syntactic condition that a `RAMProg` never reads or writes registers satisfying `bad`. -/
@[expose] def RAMProg.AvoidsRegs (bad : ℕ → Prop) : RAMProg → Prop
  | .skip => True
  | .assign r e => ¬ bad r ∧ e.AvoidsRegs bad
  | .readIn r _ idx => ¬ bad r ∧ idx.AvoidsRegs bad
  | .load r b a => ¬ bad r ∧ b.AvoidsRegs bad ∧ a.AvoidsRegs bad
  | .store b a v => b.AvoidsRegs bad ∧ a.AvoidsRegs bad ∧ v.AvoidsRegs bad
  | .seq p₁ p₂ => p₁.AvoidsRegs bad ∧ p₂.AvoidsRegs bad
  | .ite c p₁ p₂ => c.AvoidsRegs bad ∧ p₁.AvoidsRegs bad ∧ p₂.AvoidsRegs bad
  | .forRange rIdx bound body => ¬ bad rIdx ∧ bound.AvoidsRegs bad ∧ body.AvoidsRegs bad
  | .whileFuel fuel cond body => fuel.AvoidsRegs bad ∧ cond.AvoidsRegs bad ∧ body.AvoidsRegs bad

@[simp] theorem RAMProg.AvoidsRegs_skip (bad : ℕ → Prop) :
    RAMProg.skip.AvoidsRegs bad = True := rfl
@[simp] theorem RAMProg.AvoidsRegs_assign (bad : ℕ → Prop) (r : ℕ) (e : RAMExpr) :
    (RAMProg.assign r e).AvoidsRegs bad = (¬ bad r ∧ e.AvoidsRegs bad) := rfl
@[simp] theorem RAMProg.AvoidsRegs_readIn (bad : ℕ → Prop) (r b : ℕ) (idx : RAMExpr) :
    (RAMProg.readIn r b idx).AvoidsRegs bad = (¬ bad r ∧ idx.AvoidsRegs bad) := rfl
@[simp] theorem RAMProg.AvoidsRegs_load (bad : ℕ → Prop) (r : ℕ) (b a : RAMExpr) :
    (RAMProg.load r b a).AvoidsRegs bad =
      (¬ bad r ∧ b.AvoidsRegs bad ∧ a.AvoidsRegs bad) := rfl
@[simp] theorem RAMProg.AvoidsRegs_store (bad : ℕ → Prop) (b a v : RAMExpr) :
    (RAMProg.store b a v).AvoidsRegs bad =
      (b.AvoidsRegs bad ∧ a.AvoidsRegs bad ∧ v.AvoidsRegs bad) := rfl
@[simp] theorem RAMProg.AvoidsRegs_seq (bad : ℕ → Prop) (p₁ p₂ : RAMProg) :
    (RAMProg.seq p₁ p₂).AvoidsRegs bad = (p₁.AvoidsRegs bad ∧ p₂.AvoidsRegs bad) := rfl
@[simp] theorem RAMProg.AvoidsRegs_ite (bad : ℕ → Prop) (c : RAMExpr) (p₁ p₂ : RAMProg) :
    (RAMProg.ite c p₁ p₂).AvoidsRegs bad =
      (c.AvoidsRegs bad ∧ p₁.AvoidsRegs bad ∧ p₂.AvoidsRegs bad) := rfl
@[simp] theorem RAMProg.AvoidsRegs_forRange (bad : ℕ → Prop) (rIdx : ℕ) (bound : RAMExpr)
    (body : RAMProg) :
    (RAMProg.forRange rIdx bound body).AvoidsRegs bad =
      (¬ bad rIdx ∧ bound.AvoidsRegs bad ∧ body.AvoidsRegs bad) := rfl
@[simp] theorem RAMProg.AvoidsRegs_whileFuel (bad : ℕ → Prop) (fuel cond : RAMExpr)
    (body : RAMProg) :
    (RAMProg.whileFuel fuel cond body).AvoidsRegs bad =
      (fuel.AvoidsRegs bad ∧ cond.AvoidsRegs bad ∧ body.AvoidsRegs bad) := rfl

theorem RAMExpr.avoidsRegs_shiftRegs {e : RAMExpr} {rOff : ℕ} {bad : ℕ → Prop}
    (hbad : ∀ r, bad r → r < rOff) : (e.shiftRegs rOff).AvoidsRegs bad := by
  induction e with
  | lit _ | inLen _ => trivial
  | reg r => intro h; have := hbad _ h; omega
  | binOp _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

theorem RAMExpr.avoidsRegs_redirectIn {e : RAMExpr} {lenReg : ℕ → ℕ} {bad : ℕ → Prop}
    (he : e.AvoidsRegs bad) (hlen : ∀ b, ¬ bad (lenReg b)) :
    (e.redirectIn lenReg).AvoidsRegs bad := by
  induction e with
  | lit _ => trivial
  | reg _ => exact he
  | inLen b => exact hlen b
  | binOp _ _ _ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩

theorem RAMProg.avoidsRegs_embedSub (p : RAMProg) (rOff rSlice : ℕ) (lenReg inBankReg : ℕ → ℕ)
    {bad : ℕ → Prop} (hbad : ∀ r, bad r → r < rOff) (hSlice : ¬ bad rSlice)
    (hlen : ∀ b, ¬ bad (lenReg b)) (hin : ∀ b, ¬ bad (inBankReg b)) :
    (p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).AvoidsRegs bad := by
  induction p with
  | skip => trivial
  | assign r e =>
    exact ⟨fun h ↦ by have := hbad _ h; omega,
      RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen⟩
  | readIn r b idx =>
    exact ⟨fun h ↦ by have := hbad _ h; omega, hin b,
      RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen⟩
  | load r b a =>
    exact ⟨fun h ↦ by have := hbad _ h; omega,
      ⟨hSlice, RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen⟩,
      RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen⟩
  | store b a v =>
    exact ⟨⟨hSlice, RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen⟩,
      RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen,
      RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite c _ _ ih₁ ih₂ =>
    exact ⟨RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen, ih₁, ih₂⟩
  | forRange rIdx bound _ ih =>
    exact ⟨fun h ↦ by have := hbad _ h; omega,
      RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen, ih⟩
  | whileFuel fuel cond _ ih =>
    exact ⟨RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen,
      RAMExpr.avoidsRegs_redirectIn (RAMExpr.avoidsRegs_shiftRegs hbad) hlen, ih⟩

theorem RAMExpr.eval_congr_avoids {e : RAMExpr} {bad : ℕ → Prop} (he : e.AvoidsRegs bad)
    (inp : RAMInput) {r₁ r₂ : ℕ → ℕ} (h : ∀ r, ¬ bad r → r₁ r = r₂ r) :
    e.eval inp r₁ = e.eval inp r₂ ∧ e.maxVal inp r₁ = e.maxVal inp r₂ := by
  induction e with
  | lit _ | inLen _ => exact ⟨rfl, rfl⟩
  | reg r => simp [h r he]
  | binOp op _ _ ih₁ ih₂ =>
    obtain ⟨h1, hm1⟩ := ih₁ he.1
    obtain ⟨h2, hm2⟩ := ih₂ he.2
    simp [h1, h2, hm1, hm2]

/-- Syntactic condition that every `.store` in `p` writes to bank `Nat.pair (reg rSlice) _` and
every `.load` reads from a bank `Nat.pair (reg rSlice) _` or `reg inBank` (wait: we only need
`StoresInSlice` for `.store` AND `LoadsInSlice` for `.load` so `p` never reads `{bB, bA, bV}`!). -/
@[expose] def RAMProg.AccessesOutside (rSlice : ℕ) (inBanks : ℕ → Prop) : RAMProg → Prop
  | .skip | .assign _ _ | .readIn _ _ _ => True
  | .load _ (.binOp .pair (.reg r) _) _ => r = rSlice
  | .load _ (.reg r) _ => inBanks r
  | .load _ _ _ => False
  | .store (.binOp .pair (.reg r) _) _ _ => r = rSlice
  | .store _ _ _ => False
  | .seq p₁ p₂ | .ite _ p₁ p₂ =>
    p₁.AccessesOutside rSlice inBanks ∧ p₂.AccessesOutside rSlice inBanks
  | .forRange _ _ body | .whileFuel _ _ body => body.AccessesOutside rSlice inBanks

theorem RAMProg.accessesOutside_embedSub (p : RAMProg) (rOff rSlice : ℕ)
    (lenReg inBankReg : ℕ → ℕ) :
    (p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).AccessesOutside
      rSlice (fun r ↦ ∃ b, r = inBankReg b) := by
  induction p with
  | skip | assign _ _ => trivial
  | readIn _ b _ =>
    exact ⟨b, rfl⟩
  | load _ _ _ => rfl
  | store _ _ _ => rfl
  | seq _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | forRange _ _ _ ih | whileFuel _ _ _ ih => exact ih

/-- Syntactic condition that a `RAMProg` never writes to registers satisfying `pres`. -/
@[expose] def RAMProg.PreservesRegs (pres : ℕ → Prop) : RAMProg → Prop
  | .skip | .store _ _ _ => True
  | .assign r _ | .readIn r _ _ | .load r _ _ => ¬ pres r
  | .seq p₁ p₂ | .ite _ p₁ p₂ => p₁.PreservesRegs pres ∧ p₂.PreservesRegs pres
  | .forRange rIdx _ body => ¬ pres rIdx ∧ body.PreservesRegs pres
  | .whileFuel _ _ body => body.PreservesRegs pres

theorem RAMProg.preservesRegs_embedSub (p : RAMProg) (rOff : ℕ) (sliceExpr : RAMExpr)
    (lenReg : ℕ → ℕ) (inBankExpr : ℕ → RAMExpr) {pres : ℕ → Prop}
    (hpres : ∀ r, pres r → r < rOff) :
    (p.embedSub rOff sliceExpr lenReg inBankExpr).PreservesRegs pres := by
  induction p with
  | skip | store _ _ _ => trivial
  | assign r _ | readIn r _ _ | load r _ _ =>
    intro h; have := hpres _ h; omega
  | seq _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | forRange rIdx _ _ ih => exact ⟨fun h ↦ by have := hpres _ h; omega, ih⟩
  | whileFuel _ _ _ ih => exact ih

private theorem execFor_withUndo_aux {rIdx : ℕ}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (Inv : ℕ → ℕ → RAMState → RAMState → Prop) (B0 : ℕ)
    (hmono : ∀ k₁ k₂ M₁ M₂ st₁ st₂, k₁ ≤ k₂ → M₁ ≤ M₂ → Inv k₁ M₁ st₁ st₂ → Inv k₂ M₂ st₁ st₂)
    (hstep : ∀ i k M st₁ st₂, Inv k M st₁ st₂ →
      let (t₁, s₁, m₁) := run₁ (st₁.setReg rIdx i)
      let (t₂, s₂, m₂) := run₂ (st₂.setReg rIdx i)
      Inv (k + s₁) (max M m₁) t₁ t₂ ∧ s₂ ≤ 15 * s₁ ∧
        m₂ ≤ max B0 (max (max M m₁) (k + s₁ + 1))) :
    ∀ rem i k M st₁ st₂, Inv k M st₁ st₂ →
      let (t₁, s₁, m₁) := RAMProg.execFor rIdx run₁ rem i st₁
      let (t₂, s₂, m₂) := RAMProg.execFor rIdx run₂ rem i st₂
      Inv (k + s₁) (max M m₁) t₁ t₂ ∧ s₂ ≤ 15 * s₁ ∧
        m₂ ≤ max B0 (max (max M m₁) (k + s₁ + 1))
  | 0, _, k, M, st₁, st₂, hinv =>
    ⟨hmono k k M (max M 0) _ _ le_rfl (le_max_left _ _) (by simpa using hinv),
      by omega, Nat.zero_le _⟩
  | rem + 1, i, k, M, st₁, st₂, hinv => by
    have h1 := hstep i k M st₁ st₂ hinv
    rcases hr1 : run₁ (st₁.setReg rIdx i) with ⟨t1, s1, m1⟩
    rcases hr2 : run₂ (st₂.setReg rIdx i) with ⟨t2, s2, m2⟩
    rw [hr1, hr2] at h1; dsimp only at h1
    rcases h1 with ⟨hinv1, hs1, hm1⟩
    have h2 := execFor_withUndo_aux Inv B0 hmono hstep rem (i + 1)
      (k + s1) (max M m1) t1 t2 hinv1
    rcases hq1 : RAMProg.execFor rIdx run₁ rem (i + 1) t1 with ⟨u1, su1, mu1⟩
    rcases hq2 : RAMProg.execFor rIdx run₂ rem (i + 1) t2 with ⟨u2, su2, mu2⟩
    rw [hq1, hq2] at h2; dsimp only at h2
    rcases h2 with ⟨hinv2, hs2, hm2⟩
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    rw [hr1, hr2]; dsimp only
    rw [hq1, hq2]; dsimp only
    refine ⟨hmono _ _ _ _ _ _ (by omega) (by omega) hinv2, by omega, ?_⟩
    have hi_le : i ≤ max i (max m1 mu1) := le_max_left _ _
    have hm1_le : m1 ≤ max i (max m1 mu1) := (le_max_left _ _).trans (le_max_right _ _)
    have hq1_le : mu1 ≤ max i (max m1 mu1) := (le_max_right _ _).trans (le_max_right _ _)
    have hM_le : M ≤ max M (max i (max m1 mu1)) := le_max_left _ _
    apply max_le
    · exact (hi_le.trans (le_max_right M _)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · apply max_le
      · refine hm1.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
        · exact (max_le hM_le (hm1_le.trans (le_max_right M _))).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (by omega : k + s1 + 1 ≤ k + (1 + s1 + su1) + 1).trans
            ((le_max_right _ _).trans (le_max_right _ _))
      · refine hm2.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
        · exact (max_le (max_le hM_le (hm1_le.trans (le_max_right M _)))
            (hq1_le.trans (le_max_right M _))).trans ((le_max_left _ _).trans (le_max_right _ _))
        · exact (by omega : k + s1 + su1 + 1 ≤ k + (1 + s1 + su1) + 1).trans
            ((le_max_right _ _).trans (le_max_right _ _))

private theorem execWhile_withUndo_aux {cond : RAMExpr} {inp : RAMInput}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (Inv : ℕ → ℕ → RAMState → RAMState → Prop) (B0 : ℕ)
    (hmono : ∀ k₁ k₂ M₁ M₂ st₁ st₂, k₁ ≤ k₂ → M₁ ≤ M₂ → Inv k₁ M₁ st₁ st₂ → Inv k₂ M₂ st₁ st₂)
    (hcond : ∀ k M st₁ st₂, Inv k M st₁ st₂ →
      cond.eval inp st₂.regs = cond.eval inp st₁.regs ∧
      cond.maxVal inp st₂.regs = cond.maxVal inp st₁.regs)
    (hstep : ∀ k M st₁ st₂, Inv k M st₁ st₂ →
      let (t₁, s₁, m₁) := run₁ st₁
      let (t₂, s₂, m₂) := run₂ st₂
      Inv (k + s₁) (max M m₁) t₁ t₂ ∧ s₂ ≤ 15 * s₁ ∧
        m₂ ≤ max B0 (max (max M m₁) (k + s₁ + 1))) :
    ∀ f k M st₁ st₂, Inv k M st₁ st₂ →
      let (t₁, s₁, m₁) := RAMProg.execWhile cond inp run₁ f st₁
      let (t₂, s₂, m₂) := RAMProg.execWhile cond inp run₂ f st₂
      Inv (k + s₁) (max M m₁) t₁ t₂ ∧ s₂ ≤ 15 * s₁ ∧
        m₂ ≤ max B0 (max (max M m₁) (k + s₁ + 1))
  | 0, k, M, st₁, st₂, hinv =>
    ⟨hmono k k M (max M 0) _ _ le_rfl (le_max_left _ _) (by simpa using hinv),
      by omega, Nat.zero_le _⟩
  | f + 1, k, M, st₁, st₂, hinv => by
    obtain ⟨hcE, hcM⟩ := hcond k M st₁ st₂ hinv
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    rw [hcE, hcM]
    split_ifs with h0
    · refine ⟨hmono _ _ _ _ _ _ (by omega) (le_max_left _ _) hinv, by omega, ?_⟩
      exact ((le_max_right M _).trans (le_max_left _ _)).trans (le_max_right _ _)
    · have h1 := hstep k M st₁ st₂ hinv
      rcases hr1 : run₁ st₁ with ⟨t1, s1, m1⟩
      rcases hr2 : run₂ st₂ with ⟨t2, s2, m2⟩
      rw [hr1, hr2] at h1; dsimp only at h1
      rcases h1 with ⟨hinv1, hs1, hm1⟩
      have h2 := execWhile_withUndo_aux Inv B0 hmono hcond hstep f
        (k + s1) (max M m1) t1 t2 hinv1
      rcases hq1 : RAMProg.execWhile cond inp run₁ f t1 with ⟨u1, su1, mu1⟩
      rcases hq2 : RAMProg.execWhile cond inp run₂ f t2 with ⟨u2, su2, mu2⟩
      rw [hq1, hq2] at h2; dsimp only at h2
      rcases h2 with ⟨hinv2, hs2, hm2⟩
      dsimp only
      refine ⟨hmono _ _ _ _ _ _ (by omega) (by omega) hinv2, by omega, ?_⟩
      set cm := cond.maxVal inp st₁.regs
      have hcm_le : cm ≤ max cm (max m1 mu1) := le_max_left _ _
      have hr1_le : m1 ≤ max cm (max m1 mu1) := (le_max_left _ _).trans (le_max_right _ _)
      have hq1_le : mu1 ≤ max cm (max m1 mu1) := (le_max_right _ _).trans (le_max_right _ _)
      have hM_le : M ≤ max M (max cm (max m1 mu1)) := le_max_left _ _
      apply max_le
      · exact (hcm_le.trans (le_max_right M _)).trans ((le_max_left _ _).trans (le_max_right _ _))
      · apply max_le
        · refine hm1.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
          · exact (max_le hM_le (hr1_le.trans (le_max_right M _))).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · exact (by omega : k + s1 + 1 ≤ k + (1 + cond.ops + s1 + su1) + 1).trans
              ((le_max_right _ _).trans (le_max_right _ _))
        · refine hm2.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
          · exact (max_le (max_le hM_le (hr1_le.trans (le_max_right M _)))
              (hq1_le.trans (le_max_right M _))).trans ((le_max_left _ _).trans (le_max_right _ _))
          · exact (by omega : k + s1 + su1 + 1 ≤ k + (1 + cond.ops + s1 + su1) + 1).trans
              ((le_max_right _ _).trans (le_max_right _ _))

/-- Undo-log invariant connecting an uninstrumented execution state `st₁` and the instrumented
state `st₂` relative to an initial memory snapshot `m₀` and slice/input-bank parameters. -/
@[expose] def UndoInv (rTop rB rA rOld bB bA bV rSlice sliceVal : ℕ)
    (inBanks : ℕ → Prop) (m₀ : ℕ → ℕ → ℕ) (k M : ℕ) (st₁ st₂ : RAMState) : Prop :=
  st₂.regs rTop ≤ k ∧
  st₁.regs rSlice = sliceVal ∧
  (∀ r, inBanks r → st₁.regs r ≠ bB ∧ st₁.regs r ≠ bA ∧ st₁.regs r ≠ bV) ∧
  (∀ r, r ≠ rTop → r ≠ rB → r ≠ rA → r ≠ rOld → st₂.regs r = st₁.regs r) ∧
  (∀ b, b ≠ bB → b ≠ bA → b ≠ bV → ∀ a, st₂.mem b a = st₁.mem b a) ∧
  (∀ b, b ≠ bB → b ≠ bA → b ≠ bV → ∀ a, st₁.mem b a ≤ M) ∧
  (∀ b, b ≠ bB → b ≠ bA → b ≠ bV → ∀ a,
    replayUndo bB bA bV st₂.mem (st₂.regs rTop) st₂.mem b a = m₀ b a) ∧
  (∀ i < st₂.regs rTop,
    st₂.mem bB i ≠ bB ∧ st₂.mem bB i ≠ bA ∧ st₂.mem bB i ≠ bV ∧
    st₂.mem bB i ≤ M ∧ st₂.mem bA i ≤ M ∧ st₂.mem bV i ≤ M ∧
    sliceVal * sliceVal ≤ st₂.mem bB i)

theorem UndoInv.mono {rTop rB rA rOld bB bA bV rSlice sliceVal : ℕ}
    {inBanks : ℕ → Prop} {m₀ : ℕ → ℕ → ℕ} {k₁ k₂ M₁ M₂ : ℕ} {st₁ st₂ : RAMState}
    (hk : k₁ ≤ k₂) (hM : M₁ ≤ M₂)
    (h : UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀ k₁ M₁ st₁ st₂) :
    UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀ k₂ M₂ st₁ st₂ := by
  rcases h with ⟨htop, hsl, hin, hreg, hmem, hbd, hrep, hlog⟩
  exact ⟨htop.trans hk, hsl, hin, hreg, hmem,
    fun b hb1 hb2 hb3 a ↦ (hbd b hb1 hb2 hb3 a).trans hM, hrep,
    fun i hi ↦ let ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hlog i hi
      ⟨a1, a2, a3, a4.trans hM, a5.trans hM, a6.trans hM, a7⟩⟩

/-- Exact simulation & rollback-invariant theorem for `RAMProg.withUndoLog`. -/
theorem RAMProg.exec_withUndoLog (p : RAMProg) (inp : RAMInput)
    (rTop rB rA rOld bB bA bV rSlice sliceVal : ℕ) (inBanks : ℕ → Prop)
    (hdisj : rTop ≠ rB ∧ rTop ≠ rA ∧ rTop ≠ rOld ∧ rB ≠ rA ∧ rB ≠ rOld ∧ rA ≠ rOld)
    (hbdisj : bB ≠ bA ∧ bB ≠ bV ∧ bA ≠ bV)
    (hslice_gt : bB < sliceVal * sliceVal ∧ bA < sliceVal * sliceVal ∧ bV < sliceVal * sliceVal)
    (hAvoid : p.AvoidsRegs (fun r ↦ r = rTop ∨ r = rB ∨ r = rA ∨ r = rOld))
    (hAcc : p.AccessesOutside rSlice inBanks)
    (hPres : p.PreservesRegs (fun r ↦ r = rSlice ∨ inBanks r))
    (m₀ : ℕ → ℕ → ℕ) (k M : ℕ) (st₁ st₂ : RAMState)
    (hinv : UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀ k M st₁ st₂) :
    let r₁ := p.exec inp st₁
    let r₂ := (p.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂
    UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀
      (k + r₁.2.1) (max M r₁.2.2) r₁.1 r₂.1 ∧
    r₂.2.1 ≤ 15 * r₁.2.1 ∧
    r₂.2.2 ≤ max (max bB (max bA bV)) (max (max M r₁.2.2) (k + r₁.2.1 + 1)) := by
  set B0 := max bB (max bA bV)
  have hbB_B0 : bB ≤ B0 := le_max_left _ _
  have hbA_B0 : bA ≤ B0 := (le_max_left _ _).trans (le_max_right _ _)
  have hbV_B0 : bV ≤ B0 := (le_max_right _ _).trans (le_max_right _ _)
  induction p generalizing k M st₁ st₂ with
  | skip =>
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact ⟨hinv.mono (by omega) (le_max_left _ _), by omega, Nat.zero_le _⟩
  | assign r e =>
    rcases hAvoid with ⟨hr_av, he_av⟩
    have hnot : r ≠ rTop ∧ r ≠ rB ∧ r ≠ rA ∧ r ≠ rOld := by tauto
    rcases hinv with ⟨htop, hsl, hin, hreg, hmem, hbd, hrep, hlog⟩
    obtain ⟨heE, heM⟩ := RAMExpr.eval_congr_avoids he_av inp
      (fun r' hr' ↦ hreg r' (fun h ↦ hr' (Or.inl h)) (fun h ↦ hr' (Or.inr (Or.inl h)))
        (fun h ↦ hr' (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr' (Or.inr (Or.inr (Or.inr h)))))
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [heE, heM]
    have hr_ne_sl : r ≠ rSlice := fun h ↦ hPres (Or.inl h)
    have hr_ne_in : ∀ r', inBanks r' → r ≠ r' := fun r' hr' h ↦ hPres (Or.inr (h ▸ hr'))
    refine ⟨⟨by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; omega,
      by rw [RAMState.setReg_regs_ne _ hr_ne_sl.symm]; exact hsl,
      fun r' hr' ↦ by rw [RAMState.setReg_regs_ne _ (hr_ne_in r' hr').symm]; exact hin r' hr',
      fun r' h1 h2 h3 h4 ↦ by
        by_cases hrr' : r' = r
        · subst hrr'; simp [RAMState.setReg_eq]
        · simp [RAMState.setReg_eq, hrr', hreg r' h1 h2 h3 h4],
      hmem,
      fun b hb1 hb2 hb3 a ↦ (hbd b hb1 hb2 hb3 a).trans (le_max_left _ _),
      by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; exact hrep,
      fun i hi ↦ by
        rw [RAMState.setReg_regs_ne _ hnot.1.symm] at hi
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hlog i hi
        exact ⟨a1, a2, a3, a4.trans (le_max_left _ _), a5.trans (le_max_left _ _),
          a6.trans (le_max_left _ _), a7⟩⟩,
      by omega,
      ((le_max_right M _).trans (le_max_left _ _)).trans (le_max_right _ _)⟩
  | readIn r b idx =>
    rcases hAvoid with ⟨hr_av, hidx_av⟩
    have hnot : r ≠ rTop ∧ r ≠ rB ∧ r ≠ rA ∧ r ≠ rOld := by tauto
    rcases hinv with ⟨htop, hsl, hin, hreg, hmem, hbd, hrep, hlog⟩
    obtain ⟨hiE, hiM⟩ := RAMExpr.eval_congr_avoids hidx_av inp
      (fun r' hr' ↦ hreg r' (fun h ↦ hr' (Or.inl h)) (fun h ↦ hr' (Or.inr (Or.inl h)))
        (fun h ↦ hr' (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr' (Or.inr (Or.inr (Or.inr h)))))
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hiE, hiM]
    have hr_ne_sl : r ≠ rSlice := fun h ↦ hPres (Or.inl h)
    have hr_ne_in : ∀ r', inBanks r' → r ≠ r' := fun r' hr' h ↦ hPres (Or.inr (h ▸ hr'))
    refine ⟨⟨by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; omega,
      by rw [RAMState.setReg_regs_ne _ hr_ne_sl.symm]; exact hsl,
      fun r' hr' ↦ by rw [RAMState.setReg_regs_ne _ (hr_ne_in r' hr').symm]; exact hin r' hr',
      fun r' h1 h2 h3 h4 ↦ by
        by_cases hrr' : r' = r
        · subst hrr'; simp [RAMState.setReg_eq]
        · simp [RAMState.setReg_eq, hrr', hreg r' h1 h2 h3 h4],
      hmem,
      fun b hb1 hb2 hb3 a ↦ (hbd b hb1 hb2 hb3 a).trans (le_max_left _ _),
      by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; exact hrep,
      fun i hi ↦ by
        rw [RAMState.setReg_regs_ne _ hnot.1.symm] at hi
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hlog i hi
        exact ⟨a1, a2, a3, a4.trans (le_max_left _ _), a5.trans (le_max_left _ _),
          a6.trans (le_max_left _ _), a7⟩⟩,
      by omega,
      ((le_max_right M _).trans (le_max_left _ _)).trans (le_max_right _ _)⟩
  | load r bE aE =>
    rcases hAvoid with ⟨hr_av, hb_av, ha_av⟩
    have hnot : r ≠ rTop ∧ r ≠ rB ∧ r ≠ rA ∧ r ≠ rOld := by tauto
    rcases hinv with ⟨htop, hsl, hin, hreg, hmem, hbd, hrep, hlog⟩
    obtain ⟨hbE, hbM⟩ := RAMExpr.eval_congr_avoids hb_av inp
      (fun r' hr' ↦ hreg r' (fun h ↦ hr' (Or.inl h)) (fun h ↦ hr' (Or.inr (Or.inl h)))
        (fun h ↦ hr' (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr' (Or.inr (Or.inr (Or.inr h)))))
    obtain ⟨haE, haM⟩ := RAMExpr.eval_congr_avoids ha_av inp
      (fun r' hr' ↦ hreg r' (fun h ↦ hr' (Or.inl h)) (fun h ↦ hr' (Or.inr (Or.inl h)))
        (fun h ↦ hr' (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr' (Or.inr (Or.inr (Or.inr h)))))
    have hbk_out : bE.eval inp st₁.regs ≠ bB ∧ bE.eval inp st₁.regs ≠ bA ∧
        bE.eval inp st₁.regs ≠ bV := by
      cases bE with
      | reg r' =>
        dsimp only [RAMProg.AccessesOutside] at hAcc
        exact hin r' hAcc
      | binOp op e₁ e₂ =>
        cases op <;> try exact False.elim hAcc
        cases e₁ <;> try exact False.elim hAcc
        rename_i r'
        dsimp only [RAMProg.AccessesOutside] at hAcc
        subst hAcc
        dsimp
        rw [hsl]
        have hge := nat_pair_ge_sq_left sliceVal (e₂.eval inp st₁.regs)
        omega
      | lit _ | inLen _ => exact False.elim hAcc
    have hval_eq : st₂.mem (bE.eval inp st₁.regs) (aE.eval inp st₁.regs) =
        st₁.mem (bE.eval inp st₁.regs) (aE.eval inp st₁.regs) :=
      hmem _ hbk_out.1 hbk_out.2.1 hbk_out.2.2 _
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hbE, hbM, haE, haM, hval_eq]
    have hr_ne_sl : r ≠ rSlice := fun h ↦ hPres (Or.inl h)
    have hr_ne_in : ∀ r', inBanks r' → r ≠ r' := fun r' hr' h ↦ hPres (Or.inr (h ▸ hr'))
    refine ⟨⟨by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; omega,
      by rw [RAMState.setReg_regs_ne _ hr_ne_sl.symm]; exact hsl,
      fun r' hr' ↦ by rw [RAMState.setReg_regs_ne _ (hr_ne_in r' hr').symm]; exact hin r' hr',
      fun r' h1 h2 h3 h4 ↦ by
        by_cases hrr' : r' = r
        · subst hrr'; simp [RAMState.setReg_eq]
        · simp [RAMState.setReg_eq, hrr', hreg r' h1 h2 h3 h4],
      hmem,
      fun b hb1 hb2 hb3 a ↦ (hbd b hb1 hb2 hb3 a).trans (le_max_left _ _),
      by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; exact hrep,
      fun i hi ↦ by
        rw [RAMState.setReg_regs_ne _ hnot.1.symm] at hi
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hlog i hi
        exact ⟨a1, a2, a3, a4.trans (le_max_left _ _), a5.trans (le_max_left _ _),
          a6.trans (le_max_left _ _), a7⟩⟩,
      by omega,
      ((le_max_right M _).trans (le_max_left _ _)).trans (le_max_right _ _)⟩
  | store bE aE vE =>
    rcases hAvoid with ⟨hb_av, ha_av, hv_av⟩
    rcases hinv with ⟨htop, hsl, hin, hreg, hmem, hbd, hrep, hlog⟩
    have hbk_ge : sliceVal * sliceVal ≤ bE.eval inp st₁.regs := by
      cases bE with
      | binOp op e₁ e₂ =>
        cases op <;> try exact False.elim hAcc
        cases e₁ <;> try exact False.elim hAcc
        rename_i r'
        dsimp only [RAMProg.AccessesOutside] at hAcc
        subst hAcc
        dsimp
        rw [hsl]
        exact nat_pair_ge_sq_left sliceVal (e₂.eval inp st₁.regs)
      | lit _ | reg _ | inLen _ => exact False.elim hAcc
    have hbk_out : bE.eval inp st₁.regs ≠ bB ∧ bE.eval inp st₁.regs ≠ bA ∧
        bE.eval inp st₁.regs ≠ bV := by omega
    set bVal := bE.eval inp st₁.regs
    set aVal := aE.eval inp st₁.regs
    set vVal := vE.eval inp st₁.regs
    set top := st₂.regs rTop
    set oldVal := st₁.mem bVal aVal
    have hreg_av : ∀ r, ¬ (r = rTop ∨ r = rB ∨ r = rA ∨ r = rOld) → st₂.regs r = st₁.regs r :=
      fun r hr ↦ hreg r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
        (fun h ↦ hr (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨hbE, hbM⟩ := RAMExpr.eval_congr_avoids hb_av inp hreg_av
    have hreg_a : ∀ r, ¬ (r = rTop ∨ r = rB ∨ r = rA ∨ r = rOld) →
        (st₂.setReg rB bVal).regs r = st₁.regs r := fun r hr ↦ by
      rw [RAMState.setReg_regs_ne _ (fun h ↦ hr (Or.inr (Or.inl h)))]; exact hreg_av r hr
    obtain ⟨haE, haM⟩ := RAMExpr.eval_congr_avoids ha_av inp hreg_a
    set st₂_pre := ((((((st₂.setReg rB bVal).setReg rA aVal).setReg rOld oldVal).setMem
      bB top bVal).setMem bA top aVal).setMem bV top oldVal).setReg rTop (top + 1)
    have hreg_v : ∀ r, ¬ (r = rTop ∨ r = rB ∨ r = rA ∨ r = rOld) →
        st₂_pre.regs r = st₁.regs r := fun r hr ↦ by
      dsimp only [st₂_pre]
      rw [RAMState.setReg_regs_ne _ (fun h ↦ hr (Or.inl h)),
        RAMState.setMem_regs, RAMState.setMem_regs, RAMState.setMem_regs,
        RAMState.setReg_regs_ne _ (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))),
        RAMState.setReg_regs_ne _ (fun h ↦ hr (Or.inr (Or.inr (Or.inl h)))),
        RAMState.setReg_regs_ne _ (fun h ↦ hr (Or.inr (Or.inl h)))]
      exact hreg_av r hr
    obtain ⟨hvE, hvM⟩ := RAMExpr.eval_congr_avoids hv_av inp hreg_v
    have hbVal_le : bVal ≤ bE.maxVal inp st₁.regs := RAMExpr.eval_le_maxVal bE inp st₁.regs
    have haVal_le : aVal ≤ aE.maxVal inp st₁.regs := RAMExpr.eval_le_maxVal aE inp st₁.regs
    have hvVal_le : vVal ≤ vE.maxVal inp st₁.regs := RAMExpr.eval_le_maxVal vE inp st₁.regs
    have hold_le : oldVal ≤ M := hbd bVal hbk_out.1 hbk_out.2.1 hbk_out.2.2 aVal
    have hold_eq : st₂.mem bVal aVal = oldVal := hmem bVal hbk_out.1 hbk_out.2.1 hbk_out.2.2 aVal
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ hdisj.1, RAMState.setReg_regs_ne _ hdisj.2.1,
      RAMState.setReg_regs_ne _ hdisj.2.2.1, RAMState.setReg_regs_ne _ hdisj.2.2.2.1,
      RAMState.setReg_regs_ne _ hdisj.2.2.2.2.1, RAMState.setReg_regs_ne _ hdisj.2.2.2.2.2,
      RAMState.setReg_regs_ne _ hdisj.1.symm, RAMState.setReg_regs_ne _ hdisj.2.1.symm]
    rw [hbE, hbM, show aE.eval inp (st₂.setReg rB bVal).regs = aVal from haE,
      show aE.maxVal inp (st₂.setReg rB bVal).regs = aE.maxVal inp st₁.regs from haM,
      hold_eq, show vE.eval inp st₂_pre.regs = vVal from hvE,
      show vE.maxVal inp st₂_pre.regs = vE.maxVal inp st₁.regs from hvM]
    set m1 := (((st₂.mem) |> fun m b' a' ↦ if b' = bB ∧ a' = top then bVal else m b' a')
      |> fun m b' a' ↦ if b' = bA ∧ a' = top then aVal else m b' a')
      |> fun m b' a' ↦ if b' = bV ∧ a' = top then oldVal else m b' a'
    set m2 := fun b' a' ↦ if b' = bVal ∧ a' = aVal then vVal else m1 b' a'
    have hm2_eq :
        (((((((((st₂.setReg rB bVal).setReg rA aVal).setReg rOld oldVal).setMem bB top bVal).setMem
          bA top aVal).setMem bV top oldVal).setReg rTop (top + 1)).setMem bVal aVal vVal).mem) =
        m2 := rfl
    set mExec :=
      max (bE.maxVal inp st₁.regs) (max (aE.maxVal inp st₁.regs) (vE.maxVal inp st₁.regs))
    have hbE_le : bE.maxVal inp st₁.regs ≤ max M mExec :=
      (le_max_left _ _).trans (le_max_right M _)
    have haE_le : aE.maxVal inp st₁.regs ≤ max M mExec :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right M _)
    have hvE_le : vE.maxVal inp st₁.regs ≤ max M mExec :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right M _)
    refine ⟨⟨?_, hsl, hin, ?_, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
    · simp only [RAMState.setMem_regs, RAMState.setReg_regs_self]; omega
    · intro r' h1 h2 h3 h4
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
        RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h4]
      exact hreg r' h1 h2 h3 h4
    · intro b hb1 hb2 hb3 a
      simp only [RAMState.setMem_eq, RAMState.setReg_mem, hb1, hb2, hb3, false_and, ↓reduceIte]
      split_ifs
      · rfl
      · exact hmem b hb1 hb2 hb3 a
    · intro b hb1 hb2 hb3 a
      dsimp only [RAMState.setMem_eq]
      split_ifs
      · exact hvVal_le.trans hvE_le
      · exact (hbd b hb1 hb2 hb3 a).trans (le_max_left _ _)
    · intro b hb1 hb2 hb3 a
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_self]
      rw [hm2_eq]
      dsimp only [replayUndo]
      have hlogB : m2 bB top = bVal := by
        simp [m2, m1, hbk_out.1.symm, hbdisj.1, hbdisj.2.1]
      have hlogA : m2 bA top = aVal := by
        simp [m2, m1, hbk_out.2.1.symm, hbdisj.2.2]
      have hlogV : m2 bV top = oldVal := by
        simp [m2, m1, hbk_out.2.2.symm]
      rw [hlogB, hlogA, hlogV]
      have hcongr_log :
          replayUndo bB bA bV m2 top
            (fun b' a' ↦ if b' = bVal ∧ a' = aVal then oldVal else m2 b' a') b a =
          replayUndo bB bA bV st₂.mem top
            (fun b' a' ↦ if b' = bVal ∧ a' = aVal then oldVal else m2 b' a') b a :=
        congrFun (congrFun (replayUndo_congr_log top _ (fun i hi ↦ by
          have hne : i ≠ top := by omega
          simp [m2, m1, hbk_out.1.symm, hbk_out.2.1.symm, hbk_out.2.2.symm, hne])) b) a
      rw [hcongr_log]
      have hm_point : (if b = bVal ∧ a = aVal then oldVal else m2 b a) = st₂.mem b a := by
        by_cases hba : b = bVal ∧ a = aVal
        · rcases hba with ⟨rfl, rfl⟩; simp [hold_eq]
        · simp [m2, m1, hba, hb1, hb2, hb3]
      rw [replayUndo_congr_mem top hm_point]
      exact hrep b hb1 hb2 hb3 a
    · intro i hi
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_self] at hi
      rw [hm2_eq]
      by_cases hit : i = top
      · subst hit
        have hlogB : m2 bB top = bVal := by simp [m2, m1, hbk_out.1.symm, hbdisj.1, hbdisj.2.1]
        have hlogA : m2 bA top = aVal := by simp [m2, m1, hbk_out.2.1.symm, hbdisj.2.2]
        have hlogV : m2 bV top = oldVal := by simp [m2, m1, hbk_out.2.2.symm]
        rw [hlogB, hlogA, hlogV]
        exact ⟨hbk_out.1, hbk_out.2.1, hbk_out.2.2, hbVal_le.trans hbE_le, haVal_le.trans haE_le,
          hold_le.trans (le_max_left _ _), hbk_ge⟩
      · have hlt : i < top := by omega
        have hB : m2 bB i = st₂.mem bB i := by simp [m2, m1, hbk_out.1.symm, hit]
        have hA : m2 bA i = st₂.mem bA i := by simp [m2, m1, hbk_out.2.1.symm, hit]
        have hV : m2 bV i = st₂.mem bV i := by simp [m2, m1, hbk_out.2.2.symm, hit]
        rw [hB, hA, hV]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hlog i hlt
        exact ⟨a1, a2, a3, a4.trans (le_max_left _ _), a5.trans (le_max_left _ _),
          a6.trans (le_max_left _ _), a7⟩
    · have hM_le : M ≤ max B0 (max (max M mExec) (k + (1 + bE.ops + aE.ops + vE.ops) + 1)) :=
        (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have htop1 : top + 1 ≤ max B0 (max (max M mExec) (k + (1 + bE.ops + aE.ops + vE.ops) + 1)) :=
        (by omega : top + 1 ≤ k + (1 + bE.ops + aE.ops + vE.ops) + 1).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      repeat'
        first
        | apply max_le
        | exact hbB_B0.trans (le_max_left _ _)
        | exact hbA_B0.trans (le_max_left _ _)
        | exact hbV_B0.trans (le_max_left _ _)
        | exact hbE_le.trans ((le_max_left _ _).trans (le_max_right _ _))
        | exact haE_le.trans ((le_max_left _ _).trans (le_max_right _ _))
        | exact hvE_le.trans ((le_max_left _ _).trans (le_max_right _ _))
        | exact (hbVal_le.trans hbE_le).trans ((le_max_left _ _).trans (le_max_right _ _))
        | exact (haVal_le.trans haE_le).trans ((le_max_left _ _).trans (le_max_right _ _))
        | exact hold_le.trans hM_le
        | exact htop1
        | exact (by omega : top ≤ top + 1).trans htop1
        | exact (by omega : 1 ≤ top + 1).trans htop1
  | seq p₁ p₂ ih₁ ih₂ =>
    have h1 := ih₁ hAvoid.1 hAcc.1 hPres.1 k M st₁ st₂ hinv
    rcases hr1 : p₁.exec inp st₁ with ⟨t1, s1, m1⟩
    rcases hu1 : (p₁.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂ with ⟨u1, su1, mu1⟩
    rw [hr1, hu1] at h1; dsimp only at h1
    rcases h1 with ⟨hinv1, hs1, hm1⟩
    have h2 := ih₂ hAvoid.2 hAcc.2 hPres.2 (k + s1) (max M m1) t1 u1 hinv1
    rcases hr2 : p₂.exec inp t1 with ⟨t2, s2, m2⟩
    rcases hu2 : (p₂.withUndoLog rTop rB rA rOld bB bA bV).exec inp u1 with ⟨u2, su2, mu2⟩
    rw [hr2, hu2] at h2; dsimp only at h2
    rcases h2 with ⟨hinv2, hs2, hm2⟩
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hr1, hu1]; dsimp only
    rw [hr2, hu2]; dsimp only
    refine ⟨hinv2.mono (by omega) (by omega), by omega, max_le ?_ ?_⟩
    · refine hm1.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
      · exact (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right M _))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (by omega : k + s1 + 1 ≤ k + (s1 + s2) + 1).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    · refine hm2.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
      · exact (max_le (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right M _)))
          ((le_max_right _ _).trans (le_max_right M _))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (by omega : k + s1 + s2 + 1 ≤ k + (s1 + s2) + 1).trans
          ((le_max_right _ _).trans (le_max_right _ _))
  | ite c p₁ p₂ ih₁ ih₂ =>
    obtain ⟨hcE, hcM⟩ := RAMExpr.eval_congr_avoids hAvoid.1 inp (fun r hr ↦
      hinv.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
        (fun h ↦ hr (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))))
    dsimp [-ne_eq, RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    rw [hcE, hcM]
    split_ifs with hc
    · have h1 := ih₁ hAvoid.2.1 hAcc.1 hPres.1 k M st₁ st₂ hinv
      rcases hr1 : p₁.exec inp st₁ with ⟨t1, s1, m1⟩
      rcases hu1 : (p₁.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂ with ⟨u1, su1, mu1⟩
      rw [hr1, hu1] at h1; dsimp only at h1 ⊢
      rcases h1 with ⟨hinv1, hs1, hm1⟩
      refine ⟨hinv1.mono (by omega) (by omega), by omega, max_le ?_ ?_⟩
      · exact ((le_max_left _ _).trans (le_max_right M _)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · refine hm1.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
        · exact (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right M _))).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (by omega : k + s1 + 1 ≤ k + (1 + c.ops + s1) + 1).trans
            ((le_max_right _ _).trans (le_max_right _ _))
    · have h2 := ih₂ hAvoid.2.2 hAcc.2 hPres.2 k M st₁ st₂ hinv
      rcases hr2 : p₂.exec inp st₁ with ⟨t2, s2, m2⟩
      rcases hu2 : (p₂.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂ with ⟨u2, su2, mu2⟩
      rw [hr2, hu2] at h2; dsimp only at h2 ⊢
      rcases h2 with ⟨hinv2, hs2, hm2⟩
      refine ⟨hinv2.mono (by omega) (by omega), by omega, max_le ?_ ?_⟩
      · exact ((le_max_left _ _).trans (le_max_right M _)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · refine hm2.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
        · exact (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right M _))).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (by omega : k + s2 + 1 ≤ k + (1 + c.ops + s2) + 1).trans
            ((le_max_right _ _).trans (le_max_right _ _))
  | forRange rIdx bound body ih =>
    rcases hAvoid with ⟨hr_av, hb_av, hbody_av⟩
    have hnot : rIdx ≠ rTop ∧ rIdx ≠ rB ∧ rIdx ≠ rA ∧ rIdx ≠ rOld := by tauto
    obtain ⟨hbE, hbM⟩ := RAMExpr.eval_congr_avoids hb_av inp (fun r hr ↦
      hinv.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
        (fun h ↦ hr (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))))
    have hFor := execFor_withUndo_aux (rIdx := rIdx)
      (run₁ := body.exec inp) (run₂ := (body.withUndoLog rTop rB rA rOld bB bA bV).exec inp)
      (UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀) B0
      (fun _ _ _ _ _ _ hk hM h ↦ h.mono hk hM)
      (fun i k' M' s₁ s₂ hI ↦ by
        rcases hI with ⟨htop', hsl', hin', hreg', hmem', hbd', hrep', hlog'⟩
        have hr_ne_sl : rIdx ≠ rSlice := fun h ↦ hPres.1 (Or.inl h)
        have hr_ne_in : ∀ r', inBanks r' → rIdx ≠ r' := fun r' hr' h ↦ hPres.1 (Or.inr (h ▸ hr'))
        have hI' : UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀ k' M'
            (s₁.setReg rIdx i) (s₂.setReg rIdx i) :=
          ⟨by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; exact htop',
           by rw [RAMState.setReg_regs_ne _ hr_ne_sl.symm]; exact hsl',
           fun r' hr' ↦ by rw [RAMState.setReg_regs_ne _ (hr_ne_in r' hr').symm]; exact hin' r' hr',
           fun r' h1 h2 h3 h4 ↦ by
             by_cases hrr' : r' = rIdx
             · subst hrr'; simp [RAMState.setReg_eq]
             · simp [RAMState.setReg_eq, hrr', hreg' r' h1 h2 h3 h4],
           hmem', hbd',
           by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; exact hrep',
           by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; exact hlog'⟩
        exact ih hbody_av hAcc hPres.2 k' M' _ _ hI')
      (bound.eval inp st₁.regs) 0 k M st₁ st₂ hinv
    rcases hrf1 : RAMProg.execFor rIdx (body.exec inp) (bound.eval inp st₁.regs) 0 st₁ with
      ⟨tf1, sf1, mf1⟩
    rcases hrf2 : RAMProg.execFor rIdx ((body.withUndoLog rTop rB rA rOld bB bA bV).exec inp)
        (bound.eval inp st₁.regs) 0 st₂ with ⟨tf2, sf2, mf2⟩
    rw [hrf1, hrf2] at hFor; dsimp only at hFor
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hbE, hbM, hrf1, hrf2]; dsimp only
    refine ⟨hFor.1.mono (by omega) (by omega), by omega, max_le ?_ ?_⟩
    · exact ((le_max_left _ _).trans (le_max_right M _)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · refine hFor.2.2.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
      · exact (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right M _))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (by omega : k + sf1 + 1 ≤ k + (1 + bound.ops + sf1) + 1).trans
          ((le_max_right _ _).trans (le_max_right _ _))
  | whileFuel fuel cond body ih =>
    rcases hAvoid with ⟨hf_av, hc_av, hbody_av⟩
    obtain ⟨hfE, hfM⟩ := RAMExpr.eval_congr_avoids hf_av inp (fun r hr ↦
      hinv.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
        (fun h ↦ hr (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))))
    have hWhile := execWhile_withUndo_aux (cond := cond) (inp := inp)
      (run₁ := body.exec inp) (run₂ := (body.withUndoLog rTop rB rA rOld bB bA bV).exec inp)
      (UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀) B0
      (fun _ _ _ _ _ _ hk hM h ↦ h.mono hk hM)
      (fun k' M' s₁ s₂ hI ↦
        RAMExpr.eval_congr_avoids hc_av inp (fun r hr ↦
          hI.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
            (fun h ↦ hr (Or.inr (Or.inr (Or.inl h))))
            (fun h ↦ hr (Or.inr (Or.inr (Or.inr h))))))
      (fun k' M' s₁ s₂ hI ↦ ih hbody_av hAcc hPres k' M' s₁ s₂ hI)
      (fuel.eval inp st₁.regs) k M st₁ st₂ hinv
    rcases hrw1 : RAMProg.execWhile cond inp (body.exec inp) (fuel.eval inp st₁.regs) st₁ with
      ⟨tw1, sw1, mw1⟩
    rcases hrw2 : RAMProg.execWhile cond inp
        ((body.withUndoLog rTop rB rA rOld bB bA bV).exec inp) (fuel.eval inp st₁.regs) st₂ with
      ⟨tw2, sw2, mw2⟩
    rw [hrw1, hrw2] at hWhile; dsimp only at hWhile
    dsimp [RAMProg.withUndoLog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hfE, hfM, hrw1, hrw2]; dsimp only
    refine ⟨hWhile.1.mono (by omega) (by omega), by omega, max_le ?_ ?_⟩
    · exact ((le_max_left _ _).trans (le_max_right M _)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · refine hWhile.2.2.trans (max_le (le_max_left _ _) (max_le ?_ ?_))
      · exact (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right M _))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (by omega : k + sw1 + 1 ≤ k + (1 + fuel.ops + sw1) + 1).trans
          ((le_max_right _ _).trans (le_max_right _ _))

/-- Exact specification of `RAMProg.undoUnwind`: unwinds `st.regs rTop` logged writes in LIFO order,
replaying `replayUndo bB bA bV st.mem (st.regs rTop) st.mem` on all banks `∉ {bB, bA, bV}`,
preserving all registers `∉ {rIdx, rPos, rB, rA, rOld}` and running in `O(st.regs rTop)` steps. -/
theorem RAMProg.exec_undoUnwind (inp : RAMInput) (st : RAMState)
    (rTop rIdx rPos rB rA rOld bB bA bV M : ℕ)
    (hdisj : rTop ≠ rIdx ∧ rTop ≠ rPos ∧ rTop ≠ rB ∧ rTop ≠ rA ∧ rTop ≠ rOld ∧
      rIdx ≠ rPos ∧ rIdx ≠ rB ∧ rIdx ≠ rA ∧ rIdx ≠ rOld ∧
      rPos ≠ rB ∧ rPos ≠ rA ∧ rPos ≠ rOld ∧ rB ≠ rA ∧ rB ≠ rOld ∧ rA ≠ rOld)
    (hlog : ∀ i < st.regs rTop,
      st.mem bB i ≠ bB ∧ st.mem bB i ≠ bA ∧ st.mem bB i ≠ bV ∧
      st.mem bB i ≤ M ∧ st.mem bA i ≤ M ∧ st.mem bV i ≤ M) :
    let top := st.regs rTop
    let res := (RAMProg.undoUnwind rTop rIdx rPos rB rA rOld bB bA bV).exec inp st
    (∀ r, r ≠ rIdx → r ≠ rPos → r ≠ rB → r ≠ rA → r ≠ rOld → res.1.regs r = st.regs r) ∧
    (∀ b a, b ≠ bB → b ≠ bA → b ≠ bV →
      res.1.mem b a = replayUndo bB bA bV st.mem top st.mem b a) ∧
    res.2.1 ≤ 12 * top + 2 ∧
    res.2.2 ≤ max (max bB (max bA bV)) (max M (top + 1)) := by
  set top := st.regs rTop
  set B := max (max bB (max bA bV)) (max M (top + 1))
  have hbB_B : bB ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hbA_B : bA ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hbV_B : bV ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM_B : M ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have htop_B : top + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let body : RAMProg := RAMProg.seqList
    [ .assign rPos (.binOp .sub (.binOp .sub (.reg rTop) (.lit 1)) (.reg rIdx))
    , .load rB (.lit bB) (.reg rPos)
    , .load rA (.lit bA) (.reg rPos)
    , .load rOld (.lit bV) (.reg rPos)
    , .store (.reg rB) (.reg rA) (.reg rOld) ]
  let Inv : ℕ → RAMState → Prop := fun j s ↦
    (∀ r, r ≠ rIdx → r ≠ rPos → r ≠ rB → r ≠ rA → r ≠ rOld → s.regs r = st.regs r) ∧
    (∀ i < top, s.mem bB i = st.mem bB i ∧ s.mem bA i = st.mem bA i ∧ s.mem bV i = st.mem bV i) ∧
    (∀ b a, b ≠ bB → b ≠ bA → b ≠ bV →
      replayUndo bB bA bV st.mem (top - j) s.mem b a =
        replayUndo bB bA bV st.mem top st.mem b a)
  have hFor := RAMProg.execFor_inv rIdx (body.exec inp) top Inv (fun _ ↦ 11) B
    (fun j hj s ⟨hreg, hlog_eq, hrep⟩ ↦ by
      set pos := top - 1 - j
      have hpos_lt : pos < top := by omega
      have hpos_eq : top - j = pos + 1 := by omega
      have hpos_next : top - (j + 1) = pos := by omega
      have hrTop_s : s.regs rTop = top :=
        hreg rTop hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1
      obtain ⟨hlB, hlA, hlV⟩ := hlog_eq pos hpos_lt
      obtain ⟨hnbB, hnbA, hnbV, hlbB, hlbA, hlbV⟩ := hlog pos hpos_lt
      dsimp [body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ hdisj.1,
        RAMState.setReg_regs_ne _ hdisj.2.2.2.2.2.2.2.2.2.1,
        RAMState.setReg_regs_ne _ hdisj.2.2.2.2.2.2.2.2.2.2.1,
        RAMState.setReg_regs_ne _ hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1,
        RAMState.setReg_regs_ne _ hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        RAMState.setReg_regs_ne _ hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hrTop_s, show top - 1 - j = pos from rfl, hlB, hlA, hlV]
      refine ⟨⟨fun r h1 h2 h3 h4 h5 ↦ by
        simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
          RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h5]
        exact hreg r h1 h2 h3 h4 h5,
        fun i hi ↦ by
          obtain ⟨eB, eA, eV⟩ := hlog_eq i hi
          simp [RAMState.setMem_eq, hnbB.symm, hnbA.symm, hnbV.symm, eB, eA, eV],
        fun b a hb1 hb2 hb3 ↦ by
          rw [hpos_next]
          have hprev := hrep b a hb1 hb2 hb3
          rw [hpos_eq] at hprev
          simpa only [replayUndo, RAMState.setMem_eq, RAMState.setReg_mem] using hprev⟩,
        by omega, ?_⟩
      repeat'
        first
        | apply max_le
        | exact hbB_B
        | exact hbA_B
        | exact hbV_B
        | exact hlbB.trans hM_B
        | exact hlbA.trans hM_B
        | exact hlbV.trans hM_B
        | omega)
    st ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, by simp⟩
  rcases hp : RAMProg.execFor rIdx (body.exec inp) top 0 st with ⟨sF, sS, mS⟩
  rw [hp] at hFor; dsimp only at hFor
  rcases hFor with ⟨⟨hreg, _, hrep⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  dsimp only [RAMProg.undoUnwind, RAMProg.exec_forRange, RAMExpr.eval_reg, RAMExpr.ops_reg,
    RAMExpr.maxVal_reg]
  change (let res := RAMProg.execFor rIdx (body.exec inp) top 0 st; _)
  rw [hp]; dsimp only
  refine ⟨hreg, fun b a hb1 hb2 hb3 ↦ ?_, by omega,
    max_le (by omega) (hmS.trans (max_le (by omega) le_rfl))⟩
  have := hrep b a hb1 hb2 hb3
  simpa [Nat.sub_self, replayUndo] using this

/-- Exact specification of `RAMProg.saveRegs rOff bSave n`. -/
theorem RAMProg.exec_saveRegs (inp : RAMInput) (st : RAMState) (rOff bSave n M : ℕ)
    (hM : ∀ i < n, st.regs (rOff + i) ≤ M) :
    let res := (RAMProg.saveRegs rOff bSave n).exec inp st
    res.1.regs = st.regs ∧
    (∀ b, b ≠ bSave → ∀ a, res.1.mem b a = st.mem b a) ∧
    (∀ i < n, res.1.mem bSave i = st.regs (rOff + i)) ∧
    (∀ a, n ≤ a → res.1.mem bSave a = st.mem bSave a) ∧
    res.2.1 ≤ n ∧
    res.2.2 ≤ max bSave (max n M) := by
  induction n with
  | zero =>
    dsimp [RAMProg.saveRegs, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact ⟨rfl, fun _ _ _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ ↦ rfl, by omega, Nat.zero_le _⟩
  | succ n ih =>
    have h0 := ih (fun i hi ↦ hM i (Nat.lt_succ_of_lt hi))
    rcases hp0 : (RAMProg.saveRegs rOff bSave n).exec inp st with ⟨s0, t0, m0⟩
    rw [hp0] at h0; dsimp only at h0
    obtain ⟨hreg, hoth, hsave, htail, hsteps, hmax⟩ := h0
    dsimp [RAMProg.saveRegs, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hp0]; dsimp only
    have hrn : s0.regs (rOff + n) = st.regs (rOff + n) := congrFun hreg (rOff + n)
    rw [hrn]
    refine ⟨hreg, fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a],
      fun i hi ↦ by
        by_cases hin : i = n
        · subst hin; simp [RAMState.setMem_eq]
        · simp [RAMState.setMem_eq, hin, hsave i (by omega)],
      fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ n by omega, htail a (by omega)],
      by omega, ?_⟩
    have hMn : st.regs (rOff + n) ≤ M := hM n (Nat.lt_succ_self n)
    have hmax' : m0 ≤ max bSave (max (n + 1) M) :=
      hmax.trans (max_le (le_max_left _ _) (max_le ((by omega : n ≤ n + 1).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
        ((le_max_right _ _).trans (le_max_right _ _))))
    repeat'
      first
      | apply max_le
      | exact hmax'
      | exact le_max_left _ _
      | exact hMn.trans ((le_max_right _ _).trans (le_max_right _ _))
      | omega

/-- Exact specification of `RAMProg.restoreRegs rOff bSave n`. -/
theorem RAMProg.exec_restoreRegs (inp : RAMInput) (st : RAMState) (rOff bSave n M : ℕ)
    (hM : ∀ i < n, st.mem bSave i ≤ M) :
    let res := (RAMProg.restoreRegs rOff bSave n).exec inp st
    res.1.mem = st.mem ∧
    (∀ i < n, res.1.regs (rOff + i) = st.mem bSave i) ∧
    (∀ r, r < rOff ∨ rOff + n ≤ r → res.1.regs r = st.regs r) ∧
    res.2.1 ≤ n ∧
    res.2.2 ≤ max bSave (max n M) := by
  induction n with
  | zero =>
    dsimp [RAMProg.restoreRegs, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl, by omega, Nat.zero_le _⟩
  | succ n ih =>
    have h0 := ih (fun i hi ↦ hM i (Nat.lt_succ_of_lt hi))
    rcases hp0 : (RAMProg.restoreRegs rOff bSave n).exec inp st with ⟨s0, t0, m0⟩
    rw [hp0] at h0; dsimp only at h0
    obtain ⟨hmem, hrest, hoth, hsteps, hmax⟩ := h0
    dsimp [RAMProg.restoreRegs, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hp0]; dsimp only
    have hm_eq : s0.mem bSave n = st.mem bSave n := by rw [hmem]
    rw [hm_eq]
    refine ⟨hmem,
      fun i hi ↦ by
        by_cases hin : i = n
        · subst hin; simp [RAMState.setReg_eq]
        · rw [RAMState.setReg_regs_ne _ (by omega : rOff + i ≠ rOff + n)]
          exact hrest i (by omega),
      fun r hr ↦ by
        rw [RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + n)]
        exact hoth r (by omega),
      by omega, ?_⟩
    have hMn : st.mem bSave n ≤ M := hM n (Nat.lt_succ_self n)
    have hmax' : m0 ≤ max bSave (max (n + 1) M) :=
      hmax.trans (max_le (le_max_left _ _) (max_le ((by omega : n ≤ n + 1).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
        ((le_max_right _ _).trans (le_max_right _ _))))
    repeat'
      first
      | apply max_le
      | exact hmax'
      | exact le_max_left _ _
      | exact hMn.trans ((le_max_right _ _).trans (le_max_right _ _))
      | omega

end

end Papers.arxiv_2101_01945

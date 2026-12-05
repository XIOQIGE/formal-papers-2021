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

public import Papers.arxiv_2101_01945.DynEnumHarness
public import Papers.arxiv_2101_01945.FineGrained
public import Papers.arxiv_2101_01945.NonEnumEvalLowerPrep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 & 7.2 (Dynamic Enumeration & Approximation `OMv` Lower Bound — Thms 6.3(1) & 7.6(1))

Reduces `OMv` to dynamic `RPQ-Approx-Enum` (and hence dynamic `RPQ-Enum`) over unary alphabet
`Fin 1` with the constant query `q = a · a` (`qTwoA`):

- `omvOfDynEnum E : RAMOnlineOMv` initializes `E.prep` on the fixed empty database
  `(emptyAdjDB, qTwoA)` in constant time (independent of `n`), inserts `2n + 1` vertices
  `{0, …, 2n}` and `≤ n²` edges `(i, 0, n + j)` for `M[i, j] = 1` in `prep`, and in each online
  round `t` flips `≤ n` edges `(n + j, 0, 2n)` against bank `10` (`prevV`), runs
  `dynEnumUndoCollect E` with fuel `n + 1` (restoring `E`'s persistent state bit-for-bit), and
  marks `outBank = 11` from bank `4`.
- Because every pair in `qTwoA(D_{M, v})` has second coordinate `2n`, any `qTwoA(D_{M, v})`-
  approximation `A` already determines the exact Boolean matrix-vector product `M · v`.
- Yields **Theorem 7.6(1)** (`approxOMvLowerBound`) and **Theorem 6.3(1)** (`enumOMvLowerBound`).
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Generic Update-Sequence & Step-Lower-Bound Helpers -/

theorem validUpdateSeq_append_singleton {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {D : DynGraphDB Sym} {ops : List DBUpdateOp} {op : DBUpdateOp} :
    ValidUpdateSeq D (ops ++ [op]) ↔
      ValidUpdateSeq D ops ∧ op.Valid (applyUpdateSeq D ops) := by
  induction ops generalizing D with
  | nil => simp
  | cons o os ih =>
    simp only [List.cons_append, ValidUpdateSeq_cons,
      applyUpdateSeq_cons, ih, and_assoc]

theorem applyUpdateSeq_append_singleton {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (ops : List DBUpdateOp) (op : DBUpdateOp) :
    applyUpdateSeq D (ops ++ [op]) = op.apply (applyUpdateSeq D ops) := by
  induction ops generalizing D with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append, applyUpdateSeq_cons, ih]

theorem opsMaxArg_append_singleton (ops : List DBUpdateOp) (op : DBUpdateOp) :
    opsMaxArg (ops ++ [op]) = max (opsMaxArg ops) op.maxArg := by
  induction ops with
  | nil => simp
  | cons o os ih => simp [ih, max_assoc]

theorem RAMDynamicEnumerator.applyUpdates_append_singleton (E : RAMDynamicEnumerator)
    (inp : RAMInput) (ops : List DBUpdateOp) (op : DBUpdateOp) (st : RAMState) :
    let r1 := E.applyUpdates inp ops st
    let r2 := E.applyUpdateStep inp r1.1 op
    E.applyUpdates inp (ops ++ [op]) st = (r2.1, max r1.2.1 r2.2.1, max r1.2.2 r2.2.2) := by
  induction ops generalizing st with
  | nil =>
    dsimp only [List.nil_append, RAMDynamicEnumerator.applyUpdates_nil,
      RAMDynamicEnumerator.applyUpdates_cons]
    rcases E.applyUpdateStep inp st op with ⟨s1, t1, m1⟩
    simp
  | cons o os ih =>
    dsimp only [List.cons_append, RAMDynamicEnumerator.applyUpdates_nil,
      RAMDynamicEnumerator.applyUpdates_cons]
    rcases E.applyUpdateStep inp st o with ⟨s1, t1, m1⟩
    dsimp only
    rw [ih s1]
    rcases E.applyUpdates inp os s1 with ⟨s2, t2, m2⟩
    rcases E.applyUpdateStep inp s2 op with ⟨s3, t3, m3⟩
    dsimp only
    simp only [max_assoc]

theorem RAMDynamicEnumerator.updatesTotalTime_append_singleton (E : RAMDynamicEnumerator)
    (inp : RAMInput) (ops : List DBUpdateOp) (op : DBUpdateOp) (st : RAMState) :
    E.updatesTotalTime inp (ops ++ [op]) st =
      E.updatesTotalTime inp ops st +
        (E.applyUpdateStep inp (E.applyUpdates inp ops st).1 op).2.1 := by
  induction ops generalizing st with
  | nil =>
    simp [RAMDynamicEnumerator.updatesTotalTime_nil, RAMDynamicEnumerator.updatesTotalTime_cons,
      RAMDynamicEnumerator.applyUpdates_nil]
  | cons o os ih =>
    simp only [List.cons_append,
      RAMDynamicEnumerator.updatesTotalTime_cons,
      RAMDynamicEnumerator.applyUpdates_cons]
    rw [ih]
    omega

theorem RAMDynamicEnumerator.updatesWordBounded_last (E : RAMDynamicEnumerator) (inp : RAMInput)
    (B t0 : ℕ) (ops : List DBUpdateOp) (op : DBUpdateOp) (st : RAMState)
    (h : E.UpdatesWordBounded inp B t0 (ops ++ [op]) st) :
    let stU := (E.applyUpdates inp ops st).1
    let tU := t0 + E.updatesTotalTime inp ops st
    let r := E.applyUpdateStep inp stU op
    r.2.2 ≤ (max B (opsMaxArg (ops ++ [op])) + (tU + r.2.1) + 2) ^ E.wExp := by
  induction ops generalizing B t0 st with
  | nil =>
    simp only [List.nil_append, RAMDynamicEnumerator.UpdatesWordBounded_nil,
      RAMDynamicEnumerator.UpdatesWordBounded_cons] at h
    simpa only [List.nil_append, RAMDynamicEnumerator.applyUpdates_nil,
      RAMDynamicEnumerator.applyUpdates_cons, RAMDynamicEnumerator.updatesTotalTime_nil,
      RAMDynamicEnumerator.updatesTotalTime_cons, opsMaxArg_nil, opsMaxArg_cons, Nat.max_zero,
      Nat.add_zero] using h.1
  | cons o os ih =>
    simp only [List.cons_append,
      RAMDynamicEnumerator.UpdatesWordBounded_cons] at h
    have hrec := ih (max B o.maxArg) (t0 + (E.applyUpdateStep inp st o).2.1)
      (E.applyUpdateStep inp st o).1 h.2
    simpa only [List.cons_append, RAMDynamicEnumerator.applyUpdates_nil,
      RAMDynamicEnumerator.applyUpdates_cons, RAMDynamicEnumerator.updatesTotalTime_nil,
      RAMDynamicEnumerator.updatesTotalTime_cons, opsMaxArg_nil, opsMaxArg_cons, max_assoc,
      Nat.add_assoc] using hrec

theorem exec_dynEmbedProg_steps_ge (p : RAMProg) (inpDB inpHost : RAMInput) (stE stH : RAMState)
    (hInv : DynHostInv inpDB stE stH) :
    (p.exec inpDB stE).2.1 ≤ ((dynEmbedProg p).exec inpHost stH).2.1 := by
  have h := RAMProg.embedSub_steps_ge p 40 18 (by omega) dbLenReg dbLenReg_lt40
    dbInBankReg dbInBankReg_lt40 inpDB inpHost stE stH
    hInv.2.2.2.2.2.1
    (by simpa [hInv.1] using hInv.2.2.2.2.2.2)
    hInv.2.1
    hInv.2.2.2.2.1
    (fun b b' ↦ hInv.inBank_ne_slice b b')
    (fun b ↦ by rw [hInv.1]; have := hInv.inBankReg_lt15 b; omega)
  simpa [dynEmbedProg_eq] using h

theorem exec_dynEmbedUpdate_steps_ge (E : RAMDynamicEnumerator) (inpDB inpHost : RAMInput)
    (stE stH : RAMState) (op : DBUpdateOp) (tagE a1E a2E a3E : RAMExpr)
    (hInv : DynHostInv inpDB stE stH)
    (hAvoid1 : a1E.AvoidsRegs (fun r ↦ 40 ≤ r))
    (hAvoid2 : a2E.AvoidsRegs (fun r ↦ 40 ≤ r))
    (hAvoid3 : a3E.AvoidsRegs (fun r ↦ 40 ≤ r))
    (heq : (tagE.eval inpHost stH.regs, a1E.eval inpHost stH.regs,
            a2E.eval inpHost stH.regs, a3E.eval inpHost stH.regs) = op.encode) :
    (E.applyUpdateStep inpDB stE op).2.1 ≤
      ((dynEmbedUpdate E tagE a1E a2E a3E).exec inpHost stH).2.1 := by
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
  have h1E : a1E.eval inpHost stH1.regs = a1 :=
    ((RAMExpr.eval_congr_avoids hAvoid1 inpHost (r₁ := stH1.regs) (r₂ := stH.regs)
      (fun r hr ↦ RAMState.setReg_regs_ne stH (by omega : r ≠ 40 + E.updTagReg) t)).1).trans ha1
  have h2E : a2E.eval inpHost stH2.regs = a2 :=
    ((RAMExpr.eval_congr_avoids hAvoid2 inpHost (r₁ := stH2.regs) (r₂ := stH.regs)
      (fun r hr ↦ by
        dsimp only [stH2, stH1]
        rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg1Reg),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updTagReg)])).1).trans ha2
  have h3E : a3E.eval inpHost stH3.regs = a3 :=
    ((RAMExpr.eval_congr_avoids hAvoid3 inpHost (r₁ := stH3.regs) (r₂ := stH.regs)
      (fun r hr ↦ by
        dsimp only [stH3, stH2, stH1]
        rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg2Reg),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updArg1Reg),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 40 + E.updTagReg)])).1).trans ha3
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
  have hge := exec_dynEmbedProg_steps_ge E.update inpDB inpHost stE4 stH4 hInv4
  have hstep_app : (E.applyUpdateStep inpDB stE op).2.1 = 1 + (E.update.exec inpDB stE4).2.1 := by
    dsimp only [RAMDynamicEnumerator.applyUpdateStep_eq]
    rw [hEnc]
  have hstep_H : ((dynEmbedUpdate E tagE a1E a2E a3E).exec inpHost stH).2.1 =
      (1 + tagE.ops) + ((1 + a1E.ops) + ((1 + a2E.ops) + ((1 + a3E.ops) +
        ((dynEmbedProg E.update).exec inpHost stH4).2.1))) := by
    dsimp [-ne_eq, dynEmbedUpdate_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    rw [ht, show stH.setReg (40 + E.updTagReg) t = stH1 from rfl,
      h1E, show stH1.setReg (40 + E.updArg1Reg) a1 = stH2 from rfl,
      h2E, show stH2.setReg (40 + E.updArg2Reg) a2 = stH3 from rfl,
      h3E, show stH3.setReg (40 + E.updArg3Reg) a3 = stH4 from rfl]
  rw [hstep_app, hstep_H]; omega

private theorem execFor_withUndo_steps_ge {rIdx : ℕ}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    {Inv : ℕ → ℕ → RAMState → RAMState → Prop}
    (hstep : ∀ k M a₁ a₂, Inv k M a₁ a₂ →
      Inv (k + (run₁ a₁).2.1) (max M (run₁ a₁).2.2) (run₁ a₁).1 (run₂ a₂).1 ∧
      (run₁ a₁).2.1 ≤ (run₂ a₂).2.1)
    (hset : ∀ k M a₁ a₂ v, Inv k M a₁ a₂ →
      Inv k (max M v) (a₁.setReg rIdx v) (a₂.setReg rIdx v)) :
    ∀ rem i k M a₁ a₂, Inv k M a₁ a₂ →
      (RAMProg.execFor rIdx run₁ rem i a₁).2.1 ≤ (RAMProg.execFor rIdx run₂ rem i a₂).2.1
  | 0, _, _, _, _, _, _ => le_rfl
  | rem + 1, i, k, M, a₁, a₂, hinv => by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    have h1 := hstep k (max M i) (a₁.setReg rIdx i) (a₂.setReg rIdx i) (hset k M a₁ a₂ i hinv)
    have hrec := execFor_withUndo_steps_ge hstep hset rem (i + 1) _ _ _ _ h1.1
    rcases hr₁ : run₁ (a₁.setReg rIdx i) with ⟨s1, t1, m1⟩
    rcases hr₂ : run₂ (a₂.setReg rIdx i) with ⟨s2, t2, m2⟩
    rw [hr₁, hr₂] at h1 hrec; dsimp only at h1 hrec ⊢
    rcases hf₁ : RAMProg.execFor rIdx run₁ rem (i + 1) s1 with ⟨s1', t1', m1'⟩
    rcases hf₂ : RAMProg.execFor rIdx run₂ rem (i + 1) s2 with ⟨s2', t2', m2'⟩
    rw [hf₁, hf₂] at hrec; dsimp only at h1 hrec ⊢
    omega

private theorem execWhile_withUndo_steps_ge {cond : RAMExpr} {inp : RAMInput}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    {Inv : ℕ → ℕ → RAMState → RAMState → Prop}
    (hcond : ∀ k M a₁ a₂, Inv k M a₁ a₂ → cond.eval inp a₂.regs = cond.eval inp a₁.regs)
    (hstep : ∀ k M a₁ a₂, Inv k M a₁ a₂ →
      Inv (k + (run₁ a₁).2.1) (max M (run₁ a₁).2.2) (run₁ a₁).1 (run₂ a₂).1 ∧
      (run₁ a₁).2.1 ≤ (run₂ a₂).2.1) :
    ∀ f k M a₁ a₂, Inv k M a₁ a₂ →
      (RAMProg.execWhile cond inp run₁ f a₁).2.1 ≤ (RAMProg.execWhile cond inp run₂ f a₂).2.1
  | 0, _, _, _, _, _ => le_rfl
  | f + 1, k, M, a₁, a₂, hinv => by
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    rw [hcond k M a₁ a₂ hinv]
    split_ifs with hc
    · exact le_rfl
    · have h1 := hstep k M a₁ a₂ hinv
      have hrec := execWhile_withUndo_steps_ge hcond hstep f _ _ _ _ h1.1
      rcases hr₁ : run₁ a₁ with ⟨s1, t1, m1⟩
      rcases hr₂ : run₂ a₂ with ⟨s2, t2, m2⟩
      rw [hr₁, hr₂] at h1 hrec; dsimp only at h1 hrec ⊢
      rcases hw₁ : RAMProg.execWhile cond inp run₁ f s1 with ⟨s1', t1', m1'⟩
      rcases hw₂ : RAMProg.execWhile cond inp run₂ f s2 with ⟨s2', t2', m2'⟩
      rw [hw₁, hw₂] at hrec; dsimp only at h1 hrec ⊢
      omega

theorem RAMProg.exec_withUndoLog_steps_ge (p : RAMProg) (inp : RAMInput)
    (rTop rB rA rOld bB bA bV rSlice sliceVal : ℕ) (inBanks : ℕ → Prop)
    (hdisj : rTop ≠ rB ∧ rTop ≠ rA ∧ rTop ≠ rOld ∧ rB ≠ rA ∧ rB ≠ rOld ∧ rA ≠ rOld)
    (hbdisj : bB ≠ bA ∧ bB ≠ bV ∧ bA ≠ bV)
    (hslice_gt : bB < sliceVal * sliceVal ∧ bA < sliceVal * sliceVal ∧ bV < sliceVal * sliceVal)
    (hAvoid : p.AvoidsRegs (fun r ↦ r = rTop ∨ r = rB ∨ r = rA ∨ r = rOld))
    (hAcc : p.AccessesOutside rSlice inBanks)
    (hPres : p.PreservesRegs (fun r ↦ r = rSlice ∨ inBanks r))
    (m₀ : ℕ → ℕ → ℕ) (k M : ℕ) (st₁ st₂ : RAMState)
    (hinv : UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀ k M st₁ st₂) :
    (p.exec inp st₁).2.1 ≤ ((p.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂).2.1 := by
  induction p generalizing k M st₁ st₂ with
  | skip => simp
  | assign r e => simp
  | readIn r b idx => simp
  | load r bank addr => simp
  | store bank addr val =>
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    omega
  | seq p₁ p₂ ih₁ ih₂ =>
    have hsim₁ := RAMProg.exec_withUndoLog p₁ inp rTop rB rA rOld bB bA bV rSlice sliceVal
      inBanks hdisj hbdisj hslice_gt hAvoid.1 hAcc.1 hPres.1 m₀ k M st₁ st₂ hinv
    have hs₁ := ih₁ hAvoid.1 hAcc.1 hPres.1 k M st₁ st₂ hinv
    have hs₂ := ih₂ hAvoid.2 hAcc.2 hPres.2 _ _ _ _ hsim₁.1
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rcases hr₁ : p₁.exec inp st₁ with ⟨s1, t1, m1⟩
    rcases hr₂ : (p₁.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂ with ⟨s2, t2, m2⟩
    rw [hr₁, hr₂] at hs₁ hs₂; dsimp only at hs₁ hs₂ ⊢
    rcases hp₁ : p₂.exec inp s1 with ⟨s1', t1', m1'⟩
    rcases hp₂ : (p₂.withUndoLog rTop rB rA rOld bB bA bV).exec inp s2 with ⟨s2', t2', m2'⟩
    rw [hp₁, hp₂] at hs₂; dsimp only at hs₁ hs₂ ⊢
    omega
  | ite cond p₁ p₂ ih₁ ih₂ =>
    have hce : cond.eval inp st₂.regs = cond.eval inp st₁.regs :=
      (RAMExpr.eval_congr_avoids hAvoid.1 inp
        (fun r hr ↦ hinv.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
          (fun h ↦ hr (Or.inr (Or.inr (Or.inl h))))
          (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))))).1
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hce]
    split_ifs with hc
    · have hs := ih₁ hAvoid.2.1 hAcc.1 hPres.1 k M st₁ st₂ hinv
      rcases hr₁ : p₁.exec inp st₁ with ⟨s1, t1, m1⟩
      rcases hr₂ : (p₁.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂ with ⟨s2, t2, m2⟩
      rw [hr₁, hr₂] at hs; dsimp only at hs ⊢; omega
    · have hs := ih₂ hAvoid.2.2 hAcc.2 hPres.2 k M st₁ st₂ hinv
      rcases hr₁ : p₂.exec inp st₁ with ⟨s1, t1, m1⟩
      rcases hr₂ : (p₂.withUndoLog rTop rB rA rOld bB bA bV).exec inp st₂ with ⟨s2, t2, m2⟩
      rw [hr₁, hr₂] at hs; dsimp only at hs ⊢; omega
  | forRange rIdx bound body ih =>
    have hbe : bound.eval inp st₂.regs = bound.eval inp st₁.regs :=
      (RAMExpr.eval_congr_avoids hAvoid.2.1 inp
        (fun r hr ↦ hinv.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
          (fun h ↦ hr (Or.inr (Or.inr (Or.inl h))))
          (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))))).1
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hbe]
    have hfor := execFor_withUndo_steps_ge
      (Inv := UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀)
      (fun k' M' a₁ a₂ hi ↦
        ⟨(RAMProg.exec_withUndoLog body inp rTop rB rA rOld bB bA bV rSlice sliceVal inBanks
            hdisj hbdisj hslice_gt hAvoid.2.2 hAcc hPres.2 m₀ k' M' a₁ a₂ hi).1,
         ih hAvoid.2.2 hAcc hPres.2 k' M' a₁ a₂ hi⟩)
      (fun k' M' a₁ a₂ v hi ↦ by
        rcases hi with ⟨htop, hsl, hin, hreg, hmem, hbd, hrep, hlog⟩
        have hnot : rIdx ≠ rTop ∧ rIdx ≠ rB ∧ rIdx ≠ rA ∧ rIdx ≠ rOld := by
          have := hAvoid.1; tauto
        have hnsl : rIdx ≠ rSlice := fun h ↦ hPres.1 (Or.inl h)
        have hnin : ∀ r', inBanks r' → rIdx ≠ r' := fun r' hr' h ↦ hPres.1 (Or.inr (h ▸ hr'))
        refine ⟨by rw [RAMState.setReg_regs_ne _ hnot.1.symm]; exact htop,
          by rw [RAMState.setReg_regs_ne _ hnsl.symm]; exact hsl,
          fun r' hr' ↦ by rw [RAMState.setReg_regs_ne _ (hnin r' hr').symm]; exact hin r' hr',
          fun r' h1 h2 h3 h4 ↦ by
            by_cases hr' : r' = rIdx
            · subst hr'; simp
            · rw [RAMState.setReg_regs_ne _ hr', RAMState.setReg_regs_ne _ hr']
              exact hreg r' h1 h2 h3 h4,
          hmem, fun b h1 h2 h3 a ↦ (hbd b h1 h2 h3 a).trans (le_max_left _ _),
          fun b h1 h2 h3 a ↦ by
            simp only [RAMState.setReg_mem, RAMState.setReg_regs_ne _ hnot.1.symm]
            exact hrep b h1 h2 h3 a,
          fun i hi ↦ by
            have hhi : i < a₂.regs rTop := by rwa [RAMState.setReg_regs_ne _ hnot.1.symm] at hi
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hlog i hhi
            exact ⟨h1, h2, h3, h4.trans (le_max_left _ _), h5.trans (le_max_left _ _),
              h6.trans (le_max_left _ _), h7⟩⟩)
      (bound.eval inp st₁.regs) 0 k M st₁ st₂ hinv
    rcases hf₁ : RAMProg.execFor rIdx (body.exec inp) (bound.eval inp st₁.regs) 0 st₁
      with ⟨s1, t1, m1⟩
    rcases hf₂ : RAMProg.execFor rIdx
      ((body.withUndoLog rTop rB rA rOld bB bA bV).exec inp) (bound.eval inp st₁.regs) 0 st₂
      with ⟨s2, t2, m2⟩
    rw [hf₁, hf₂] at hfor; dsimp only at hfor ⊢
    omega
  | whileFuel fuel cond body ih =>
    have hfe : fuel.eval inp st₂.regs = fuel.eval inp st₁.regs :=
      (RAMExpr.eval_congr_avoids hAvoid.1 inp
        (fun r hr ↦ hinv.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
          (fun h ↦ hr (Or.inr (Or.inr (Or.inl h))))
          (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))))).1
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hfe]
    have hwh := execWhile_withUndo_steps_ge
      (Inv := UndoInv rTop rB rA rOld bB bA bV rSlice sliceVal inBanks m₀)
      (fun k' M' a₁ a₂ hi ↦
        (RAMExpr.eval_congr_avoids hAvoid.2.1 inp
          (fun r hr ↦ hi.2.2.2.1 r (fun h ↦ hr (Or.inl h)) (fun h ↦ hr (Or.inr (Or.inl h)))
            (fun h ↦ hr (Or.inr (Or.inr (Or.inl h))))
            (fun h ↦ hr (Or.inr (Or.inr (Or.inr h)))))).1)
      (fun k' M' a₁ a₂ hi ↦
        ⟨(RAMProg.exec_withUndoLog body inp rTop rB rA rOld bB bA bV rSlice sliceVal inBanks
            hdisj hbdisj hslice_gt hAvoid.2.2 hAcc hPres m₀ k' M' a₁ a₂ hi).1,
         ih hAvoid.2.2 hAcc hPres k' M' a₁ a₂ hi⟩)
      (fuel.eval inp st₁.regs) k M st₁ st₂ hinv
    rcases hw₁ : RAMProg.execWhile cond inp (body.exec inp) (fuel.eval inp st₁.regs) st₁
      with ⟨s1, t1, m1⟩
    rcases hw₂ : RAMProg.execWhile cond inp
      ((body.withUndoLog rTop rB rA rOld bB bA bV).exec inp) (fuel.eval inp st₁.regs) st₂
      with ⟨s2, t2, m2⟩
    rw [hw₁, hw₂] at hwh; dsimp only at hwh ⊢
    omega

theorem saveRegs_steps_eq (inp : RAMInput) (st : RAMState) (rOff bSave : ℕ) :
    ∀ n, ((RAMProg.saveRegs rOff bSave n).exec inp st).2.1 = n
  | 0 => rfl
  | n + 1 => by
    dsimp [-ne_eq, RAMProg.saveRegs, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    rw [saveRegs_steps_eq inp st rOff bSave n]

private theorem dynEmbed_undo_props (p : RAMProg) :
    (dynEmbedProg p).AvoidsRegs (fun r ↦ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25) ∧
    (dynEmbedProg p).AccessesOutside 18 (fun r ↦ ∃ b, r = dbInBankReg b) ∧
    (dynEmbedProg p).PreservesRegs (fun r ↦ r = 18 ∨ ∃ b, r = dbInBankReg b) := by
  refine ⟨RAMProg.avoidsRegs_embedSub p 40 18 dbLenReg dbInBankReg
      (fun r hr ↦ by rcases hr with rfl | rfl | rfl | rfl <;> omega)
      (by intro h; rcases h with h | h | h | h <;> omega)
      (fun b h ↦ by
        dsimp only [dbLenReg_eq] at h; split_ifs at h <;> rcases h with h | h | h | h <;> omega)
      (fun b h ↦ by
        dsimp only [dbInBankReg_eq] at h; split_ifs at h <;> rcases h with h | h | h | h <;> omega),
    RAMProg.accessesOutside_embedSub p 40 18 dbLenReg dbInBankReg,
    RAMProg.preservesRegs_embedSub p 40 (.reg 18) dbLenReg (fun b ↦ .reg (dbInBankReg b))
      (fun r hr ↦ by
        rcases hr with rfl | ⟨b, rfl⟩
        · omega
        · exact dbInBankReg_lt40 b)⟩

private theorem exec_while_undo_steps_ge (E : RAMDynamicEnumerator) (inpDB inpHost : RAMInput) :
    ∀ (fuel : ℕ) (k M : ℕ) (m₀ : ℕ → ℕ → ℕ) (stE stSim stLog : RAMState),
      DynHostInv inpDB stE stSim →
      stSim.regs 21 = 1 →
      UndoInv 22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b) m₀ k M stSim stLog →
      (RAMDynamicEnumerator.runEnumFrom.go E inpDB fuel stE).2.1 ≤
        (RAMProg.execWhile (.reg 21) inpHost
          ((RAMProg.seqList
            [ (dynEmbedProg E.enumNext).withUndoLog 22 23 24 25 7 8 9
            , .ite (.reg (40 + E.hasItemReg))
                (RAMProg.seqList
                  [ .store (.lit 4) (.reg 20) (.reg (40 + E.outFstReg))
                  , .store (.lit 5) (.reg 20) (.reg (40 + E.outSndReg))
                  , .assign 20 (.binOp .add (.reg 20) (.lit 1)) ])
                (.assign 21 (.lit 0)) ]).exec inpHost) fuel stLog).2.1
  | 0, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | fuel + 1, k, M, m₀, stE, stSim, stLog, hHost, hflag, hUndo => by
    set body := RAMProg.seqList
      [ (dynEmbedProg E.enumNext).withUndoLog 22 23 24 25 7 8 9
      , .ite (.reg (40 + E.hasItemReg))
          (RAMProg.seqList
            [ .store (.lit 4) (.reg 20) (.reg (40 + E.outFstReg))
            , .store (.lit 5) (.reg 20) (.reg (40 + E.outSndReg))
            , .assign 20 (.binOp .add (.reg 20) (.lit 1)) ])
          (.assign 21 (.lit 0)) ]
    have h21_eq : stLog.regs 21 = 1 :=
      (hUndo.2.2.2.1 21 (by decide) (by decide) (by decide) (by decide)).trans hflag
    simp only [RAMDynamicEnumerator.runEnumFrom_go_succ,
      RAMProg.execWhile_succ, RAMExpr.eval_reg,
      h21_eq, one_ne_zero, ↓reduceIte]
    have hsimE := exec_dynEmbedProg E.enumNext inpDB inpHost stE stSim hHost
    have hgeE := exec_dynEmbedProg_steps_ge E.enumNext inpDB inpHost stE stSim hHost
    rcases hnxE : E.enumNext.exec inpDB stE with ⟨stE1, sE1, mE1⟩
    rcases hnxS : (dynEmbedProg E.enumNext).exec inpHost stSim with ⟨stSim1, sSim1, mSim1⟩
    rw [hnxE, hnxS] at hsimE hgeE; dsimp only at hsimE hgeE
    rcases hsimE with ⟨hHost1, hfrS1, hfmS1, _, _⟩
    obtain ⟨hAv, hAc, hPr⟩ := dynEmbed_undo_props E.enumNext
    have hsimU := RAMProg.exec_withUndoLog (dynEmbedProg E.enumNext) inpHost
      22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b)
      (by decide) (by decide) (by decide) hAv hAc hPr m₀ k M stSim stLog hUndo
    have hgeU := RAMProg.exec_withUndoLog_steps_ge (dynEmbedProg E.enumNext) inpHost
      22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b)
      (by decide) (by decide) (by decide) hAv hAc hPr m₀ k M stSim stLog hUndo
    rcases hnxL : ((dynEmbedProg E.enumNext).withUndoLog 22 23 24 25 7 8 9).exec inpHost stLog
      with ⟨stLog1, sLog1, mLog1⟩
    rw [hnxS, hnxL] at hsimU hgeU; dsimp only at hsimU hgeU
    have hhasL : stLog1.regs (40 + E.hasItemReg) = stE1.regs E.hasItemReg := by
      rw [hsimU.1.2.2.2.1 (40 + E.hasItemReg) (by omega) (by omega) (by omega) (by omega),
        hHost1.2.2.2.2.2.1 E.hasItemReg]
    have hcntL : stLog1.regs 20 = stSim1.regs 20 :=
      hsimU.1.2.2.2.1 20 (by decide) (by decide) (by decide) (by decide)
    have hfstL : stLog1.regs (40 + E.outFstReg) = stSim1.regs (40 + E.outFstReg) :=
      hsimU.1.2.2.2.1 (40 + E.outFstReg) (by omega) (by omega) (by omega) (by omega)
    have hsndL : stLog1.regs (40 + E.outSndReg) = stSim1.regs (40 + E.outSndReg) :=
      hsimU.1.2.2.2.1 (40 + E.outSndReg) (by omega) (by omega) (by omega) (by omega)
    by_cases h0 : stE1.regs E.hasItemReg = 0
    · simp only [h0, ↓reduceIte]
      have hbody_s : (body.exec inpHost stLog).2.1 = sLog1 + 2 := by
        dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [hnxL]; dsimp only
        simp [hhasL, h0]
      rw [hbody_s]; omega
    · simp only [h0, ↓reduceIte]
      set cnt := stSim1.regs 20
      set fstV := stSim1.regs (40 + E.outFstReg)
      set sndV := stSim1.regs (40 + E.outSndReg)
      set stSim2 := ((stSim1.setMem 4 cnt fstV).setMem 5 cnt sndV).setReg 20 (cnt + 1)
      set stLog2 := ((stLog1.setMem 4 cnt fstV).setMem 5 cnt sndV).setReg 20 (cnt + 1)
      have hbody_eq : body.exec inpHost stLog =
          (stLog2, sLog1 + 5,
            max mLog1 (max (stE1.regs E.hasItemReg)
              (max (max 4 (max cnt fstV)) (max (max 5 (max cnt sndV))
                (max (cnt + 1) (max cnt 1)))))) := by
        dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [hnxL]; dsimp only
        simp only [hhasL, h0, ne_eq, not_false_eq_true, ↓reduceIte,
          hcntL, hfstL, hsndL]
        exact Prod.ext rfl (Prod.ext rfl rfl)
      have hHost2 : DynHostInv inpDB stE1 stSim2 := by
        refine ⟨by simp [stSim2, hHost1.1],
          fun b ↦ by
            dsimp only [stSim2]
            rw [RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg_eq]; split_ifs <;> omega)]
            exact hHost1.2.1 b,
          fun b hb ↦ by
            dsimp only [stSim2]
            rw [RAMState.setReg_regs_ne _ (by omega)]
            exact hHost1.2.2.1 b hb,
          by simp [stSim2, hHost1.2.2.2.1],
          fun b a ↦ by
            have hne : dbInBankReg b ≠ 20 := by dsimp only [dbInBankReg_eq]; split_ifs <;> omega
            have hne45 : stSim1.regs (dbInBankReg b) ≠ 4 ∧ stSim1.regs (dbInBankReg b) ≠ 5 := by
              dsimp only [dbInBankReg_eq]; split_ifs with hb
              · rw [hHost1.2.2.1 b hb]; omega
              · rw [hHost1.2.2.2.1]; omega
            simp [stSim2, RAMState.setReg_regs_ne _ hne, RAMState.setMem_eq, hne45.1, hne45.2,
              hHost1.2.2.2.2.1 b a],
          fun r ↦ by
            simp [stSim2, show (40 + r : ℕ) ≠ 20 by omega, hHost1.2.2.2.2.2.1 r],
          fun b a ↦ by
            have hge : 15 * 15 ≤ Nat.pair 15 b := nat_pair_ge_sq_left 15 b
            simp [stSim2, RAMState.setMem_eq, show Nat.pair 15 b ≠ 4 by omega,
              show Nat.pair 15 b ≠ 5 by omega, hHost1.2.2.2.2.2.2 b a]⟩
      have hflag2 : stSim2.regs 21 = 1 := by
        simp [stSim2, hfrS1 21 (by omega), hflag]
      set m0' := fun b a ↦
        if b = 5 ∧ a = cnt then sndV else if b = 4 ∧ a = cnt then fstV else m₀ b a
      have hUndo2 : UndoInv 22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b) m0'
          (k + sSim1) (max (max M mSim1) (max fstV sndV)) stSim2 stLog2 := by
        rcases hsimU.1 with ⟨htop, hsl, hin, hreg, hmem, hbd, hrep, hlog⟩
        refine ⟨by simp [stLog2, htop], by simp [stSim2, hsl],
          fun r ⟨b, hb⟩ ↦ by
            subst hb
            have hne : dbInBankReg b ≠ 20 := by dsimp only [dbInBankReg_eq]; split_ifs <;> omega
            rw [show stSim2.regs (dbInBankReg b) = stSim1.regs (dbInBankReg b) from by
              simp [stSim2, RAMState.setReg_regs_ne _ hne]]
            exact hin _ ⟨b, rfl⟩,
          fun r h1 h2 h3 h4 ↦ by
            by_cases h20 : r = 20
            · subst h20; simp [stSim2, stLog2]
            · simp [stSim2, stLog2, RAMState.setReg_regs_ne _ h20, hreg r h1 h2 h3 h4],
          fun b h7 h8 h9 a ↦ by
            simp only [stSim2, stLog2, RAMState.setReg_mem, RAMState.setMem_eq]
            split_ifs
            · rfl
            · rfl
            · exact hmem b h7 h8 h9 a,
          fun b h7 h8 h9 a ↦ by
            simp only [stSim2, RAMState.setReg_mem, RAMState.setMem_eq]
            split_ifs
            · exact (le_max_right _ _).trans (le_max_right _ _)
            · exact (le_max_left _ _).trans (le_max_right _ _)
            · exact (hbd b h7 h8 h9 a).trans (le_max_left _ _),
          fun b h7 h8 h9 a ↦ by
            have hnt : ∀ j < stLog1.regs 22, stLog1.mem 7 j ≠ 4 ∧ stLog1.mem 7 j ≠ 5 :=
              fun j hj ↦ by have := (hlog j hj).2.2.2.2.2.2; omega
            have hlog_same : ∀ i < stLog1.regs 22,
                stLog2.mem 7 i = stLog1.mem 7 i ∧ stLog2.mem 8 i = stLog1.mem 8 i ∧
                stLog2.mem 9 i = stLog1.mem 9 i := fun i _ ↦ by
              simp [stLog2, RAMState.setMem_eq]
            rw [show stLog2.regs 22 = stLog1.regs 22 by simp [stLog2]]
            rw [replayUndo_congr_log (stLog1.regs 22) stLog2.mem hlog_same]
            by_cases h5 : b = 5 ∧ a = cnt
            · rcases h5 with ⟨rfl, rfl⟩
              rw [replayUndo_untouched_bank _ _ (fun j hj ↦ (hnt j hj).2)]
              simp [stLog2, RAMState.setMem_eq, m0']
            · by_cases h4 : b = 4 ∧ a = cnt
              · rcases h4 with ⟨rfl, rfl⟩
                rw [replayUndo_untouched_bank _ _ (fun j hj ↦ (hnt j hj).1)]
                simp [stLog2, RAMState.setMem_eq, m0']
              · have hmem_eq : stLog2.mem b a = stLog1.mem b a := by
                  simp [stLog2, RAMState.setMem_eq, h5, h4]
                rw [replayUndo_congr_mem (stLog1.regs 22) hmem_eq, hrep b h7 h8 h9 a]
                simp [m0', h5, h4],
          fun i hi ↦ by
            have hhi : i < stLog1.regs 22 := by simpa [stLog2] using hi
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hlog i hhi
            have hl7 : stLog2.mem 7 i = stLog1.mem 7 i := by simp [stLog2, RAMState.setMem_eq]
            have hl8 : stLog2.mem 8 i = stLog1.mem 8 i := by simp [stLog2, RAMState.setMem_eq]
            have hl9 : stLog2.mem 9 i = stLog1.mem 9 i := by simp [stLog2, RAMState.setMem_eq]
            rw [hl7, hl8, hl9]
            exact ⟨h1, h2, h3, h4.trans (le_max_left _ _), h5.trans (le_max_left _ _),
              h6.trans (le_max_left _ _), h7⟩⟩
      rw [hbody_eq]; dsimp only
      have hrec := exec_while_undo_steps_ge E inpDB inpHost fuel (k + sSim1)
        (max (max M mSim1) (max fstV sndV)) m0' stE1 stSim2 stLog2 hHost2 hflag2 hUndo2
      have hrec' : (RAMDynamicEnumerator.runEnumFrom.go E inpDB fuel stE1).2.1 ≤
          (RAMProg.execWhile (.reg 21) inpHost (body.exec inpHost) fuel stLog2).2.1 := hrec
      rcases hgo1 : RAMDynamicEnumerator.runEnumFrom.go E inpDB fuel stE1 with ⟨it1, d1, m1, dn1⟩
      rcases hwh1 : RAMProg.execWhile (.reg 21) inpHost (body.exec inpHost) fuel stLog2
        with ⟨stw1, sw1, mw1⟩
      rw [hgo1, hwh1] at hrec'; dsimp only at hrec' ⊢
      omega

theorem dynEnumUndoCollect_steps_ge (E : RAMDynamicEnumerator) (inpDB inpHost : RAMInput)
    (stE stH : RAMState) (fuel M : ℕ)
    (hInv : DynHostInv inpDB stE stH)
    (hFuel : stH.regs 19 = fuel)
    (hMemH : ∀ b, b ≠ 7 → b ≠ 8 → b ≠ 9 → ∀ a, stH.mem b a ≤ M)
    (hEr : ∀ r, stE.regs r ≤ M) :
    let (_, dMax, _, _) := E.runEnumFrom inpDB fuel stE
    let sTot := ((dynEnumUndoCollect E).exec inpHost stH).2.1
    dynEnumSaveCount E + dMax ≤ sTot := by
  set R := dynEnumSaveCount E
  rcases hInitE : E.enumInit.exec inpDB stE with ⟨stE0, si, mi⟩
  rcases hGoE : RAMDynamicEnumerator.runEnumFrom.go E inpDB fuel stE0 with
    ⟨items, dTrace, mTrace, done⟩
  have hRunE : E.runEnumFrom inpDB fuel stE = (items, si + dTrace, max mi mTrace, done) := by
    simp [RAMDynamicEnumerator.runEnumFrom_eq, hInitE, hGoE]
  rw [hRunE]; dsimp only
  have hSave := RAMProg.exec_saveRegs inpHost stH 40 6 R M (fun i _ ↦ by
    rw [hInv.2.2.2.2.2.1 i]; exact hEr i)
  have hsS_eq : ((RAMProg.saveRegs 40 6 R).exec inpHost stH).2.1 = R :=
    saveRegs_steps_eq inpHost stH 40 6 R
  rcases hpS : (RAMProg.saveRegs 40 6 R).exec inpHost stH with ⟨stS, sS, mS⟩
  rw [hpS] at hSave hsS_eq; dsimp only at hSave hsS_eq
  rcases hSave with ⟨hS_reg, hS_oth, hS_b6, hS_tail, _, _⟩
  set stB := ((stS.setReg 22 0).setReg 20 0).setReg 21 1
  have hInvB : DynHostInv inpDB stE stB := by
    refine ⟨by simp [stB, hS_reg, hInv.1],
      fun b ↦ by
        have hne : dbLenReg b ≠ 21 ∧ dbLenReg b ≠ 20 ∧ dbLenReg b ≠ 22 := by
          dsimp only [dbLenReg_eq]; split_ifs <;> omega
        simp [stB, hne.1, hne.2.1, hne.2.2, hS_reg, hInv.2.1 b],
      fun b hb ↦ by
        simp [stB, show (14 + b : ℕ) ≠ 21 by omega, show (14 + b : ℕ) ≠ 20 by omega,
          show (14 + b : ℕ) ≠ 22 by omega, hS_reg, hInv.2.2.1 b hb],
      by simp [stB, hS_reg, hInv.2.2.2.1],
      fun b a ↦ by
        have hne : dbInBankReg b ≠ 21 ∧ dbInBankReg b ≠ 20 ∧ dbInBankReg b ≠ 22 := by
          dsimp only [dbInBankReg_eq]; split_ifs <;> omega
        have hne6 : stH.regs (dbInBankReg b) ≠ 6 := by
          dsimp only [dbInBankReg_eq]; split_ifs with hb
          · rw [hInv.2.2.1 b hb]; omega
          · rw [hInv.2.2.2.1]; omega
        simp [stB, hne.1, hne.2.1, hne.2.2, hS_reg, hS_oth _ hne6, hInv.2.2.2.2.1 b a],
      fun r ↦ by
        simp [stB, show (40 + r : ℕ) ≠ 21 by omega, show (40 + r : ℕ) ≠ 20 by omega,
          show (40 + r : ℕ) ≠ 22 by omega, hS_reg, hInv.2.2.2.2.2.1 r],
      fun b a ↦ by
        have hge : 15 * 15 ≤ Nat.pair 15 b := nat_pair_ge_sq_left 15 b
        have hne6 : Nat.pair 15 b ≠ 6 := by omega
        simp [stB, hS_oth _ hne6, hInv.2.2.2.2.2.2 b a]⟩
  have hUndoB : UndoInv 22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b)
      stS.mem 0 M stB stB := by
    refine ⟨by simp [stB], by simp [stB, hS_reg, hInv.1],
      fun r ⟨b, hb⟩ ↦ by
        subst hb
        have hne : dbInBankReg b ≠ 21 ∧ dbInBankReg b ≠ 20 ∧ dbInBankReg b ≠ 22 := by
          dsimp only [dbInBankReg_eq]; split_ifs <;> omega
        rw [show stB.regs (dbInBankReg b) = stH.regs (dbInBankReg b) from by
          simp [stB, hne.1, hne.2.1, hne.2.2, hS_reg]]
        dsimp only [dbInBankReg_eq]; split_ifs with hb'
        · rw [hInv.2.2.1 b hb']; omega
        · rw [hInv.2.2.2.1]; omega,
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
      fun b h7 h8 h9 a ↦ by
        by_cases h6 : b = 6
        · subst h6
          by_cases ha : a < R
          · rw [show stB.mem 6 a = stS.mem 6 a from rfl, hS_b6 a ha, hInv.2.2.2.2.2.1 a]
            exact hEr a
          · rw [show stB.mem 6 a = stS.mem 6 a from rfl, hS_tail a (by omega)]
            exact hMemH 6 (by decide) (by decide) (by decide) a
        · rw [show stB.mem b a = stS.mem b a from rfl, hS_oth b h6 a]
          exact hMemH b h7 h8 h9 a,
      fun _ _ _ _ _ ↦ rfl, fun i hi ↦ by simp [stB] at hi⟩
  have hsimI := exec_dynEmbedProg E.enumInit inpDB inpHost stE stB hInvB
  have hgeI := exec_dynEmbedProg_steps_ge E.enumInit inpDB inpHost stE stB hInvB
  rcases hpIS : (dynEmbedProg E.enumInit).exec inpHost stB with ⟨stSimI, sSimI, mSimI⟩
  rw [hInitE, hpIS] at hsimI hgeI; dsimp only at hsimI hgeI
  obtain ⟨hAvI, hAcI, hPrI⟩ := dynEmbed_undo_props E.enumInit
  have hsimUI := RAMProg.exec_withUndoLog (dynEmbedProg E.enumInit) inpHost
    22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b)
    (by decide) (by decide) (by decide) hAvI hAcI hPrI stS.mem 0 M stB stB hUndoB
  have hgeUI := RAMProg.exec_withUndoLog_steps_ge (dynEmbedProg E.enumInit) inpHost
    22 23 24 25 7 8 9 18 15 (fun r ↦ ∃ b, r = dbInBankReg b)
    (by decide) (by decide) (by decide) hAvI hAcI hPrI stS.mem 0 M stB stB hUndoB
  rcases hpIL : ((dynEmbedProg E.enumInit).withUndoLog 22 23 24 25 7 8 9).exec inpHost stB
    with ⟨stLogI, sLogI, mLogI⟩
  rw [hpIS, hpIL] at hsimUI hgeUI; dsimp only at hsimUI hgeUI
  have hflagI : stSimI.regs 21 = 1 := by
    rw [hsimI.2.1 21 (by omega)]; simp [stB]
  have hfuelI : stLogI.regs 19 = fuel := by
    rw [hsimUI.1.2.2.2.1 19 (by decide) (by decide) (by decide) (by decide),
      hsimI.2.1 19 (by omega)]
    simp [stB, hS_reg, hFuel]
  have hwh_ge := exec_while_undo_steps_ge E inpDB inpHost fuel (0 + sSimI) (max M mSimI) stS.mem
    stE0 stSimI stLogI hsimI.1 hflagI hsimUI.1
  rw [hGoE] at hwh_ge; dsimp only at hwh_ge
  set wBody := RAMProg.seqList
    [ (dynEmbedProg E.enumNext).withUndoLog 22 23 24 25 7 8 9
    , .ite (.reg (40 + E.hasItemReg))
        (RAMProg.seqList
          [ .store (.lit 4) (.reg 20) (.reg (40 + E.outFstReg))
          , .store (.lit 5) (.reg 20) (.reg (40 + E.outSndReg))
          , .assign 20 (.binOp .add (.reg 20) (.lit 1)) ])
        (.assign 21 (.lit 0)) ]
  have hseq : ∀ p q s, (RAMProg.seq p q).exec inpHost s =
      let r1 := p.exec inpHost s; let r2 := q.exec inpHost r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hpeel : ((dynEnumUndoCollect E).exec inpHost stH).2.1 =
      sS + (1 + (1 + (1 + (sLogI + (1 +
        (RAMProg.execWhile (.reg 21) inpHost (wBody.exec inpHost) fuel stLogI).2.1 +
        (((RAMProg.undoUnwind 22 26 27 23 24 25 7 8 9).exec inpHost
          (RAMProg.execWhile (.reg 21) inpHost (wBody.exec inpHost) fuel stLogI).1).2.1 +
         ((RAMProg.restoreRegs 40 6 R).exec inpHost
          ((RAMProg.undoUnwind 22 26 27 23 24 25 7 8 9).exec inpHost
            (RAMProg.execWhile (.reg 21) inpHost (wBody.exec inpHost) fuel
              stLogI).1).1).2.1)))))) := by
    change ((RAMProg.seq (RAMProg.saveRegs 40 6 R)
      (RAMProg.seq (.assign 22 (.lit 0))
      (RAMProg.seq (.assign 20 (.lit 0))
      (RAMProg.seq (.assign 21 (.lit 1))
      (RAMProg.seq ((dynEmbedProg E.enumInit).withUndoLog 22 23 24 25 7 8 9)
      (RAMProg.seq (.whileFuel (.reg 19) (.reg 21) wBody)
        ((RAMProg.undoUnwind 22 26 27 23 24 25 7 8 9).seq
          (RAMProg.restoreRegs 40 6 R)))))))).exec inpHost stH).2.1 = _
    rw [hseq, hpS]; dsimp only
    rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show ((stS.setReg 22 0).setReg 20 0).setReg 21 1 = stB from rfl, hpIL]; dsimp only
    rw [hfuelI]
  rw [hpeel]
  have hwh_ge' : dTrace ≤
      (RAMProg.execWhile (.reg 21) inpHost (wBody.exec inpHost) fuel stLogI).2.1 := hwh_ge
  omega

/-! ### 2. Empty Initial Database & `IsOMvGraphDB` Semantics -/

/-- The 0-vertex empty graph database over unary alphabet `Fin 1`. -/
@[expose] def emptyAdjDB : AdjGraphDB (Fin 1) where
  numVerts := 0
  adj := fun v _ ↦ Fin.elim0 v
  adj_nodup := fun v _ ↦ Fin.elim0 v
  adj_none_empty := fun v ↦ Fin.elim0 v

theorem emptyAdjDB_toDynGraphDB :
    emptyAdjDB.toDynGraphDB.vList = [] ∧ emptyAdjDB.toDynGraphDB.edges = ∅ := by
  refine ⟨rfl, ?_⟩
  ext ⟨u, a, v⟩
  simp [AdjGraphDB.toDynGraphDB_edges, emptyAdjDB]

theorem encodeDBQuery_empty_qTwoA_spec :
    let inp := encodeDBQuery (emptyAdjDB, qTwoA)
    inp.bankLen 0 = 3 ∧ inp.bankLen 1 = 1 ∧ inp.bankLen 2 = 0 ∧ inp.bankLen 3 = 3 ∧
    (∀ b ≥ 4, inp.bankLen b = 0) ∧
    (∀ a, inp.read 0 a = if a = 1 then 2 else 0) ∧
    (∀ a, inp.read 1 a = 0) ∧
    (∀ a, inp.read 2 a = 0) ∧
    (∀ a, inp.read 3 a = if a = 0 then 3 else if a = 1 then 1 else if a = 2 then 1 else 0) ∧
    (∀ b ≥ 4, ∀ a, inp.read b a = 0) ∧
    inp.baseBound ≤ 12 := by
  set inp := encodeDBQuery (emptyAdjDB, qTwoA)
  have hspec := encodeAdjGraph_spec emptyAdjDB.toAdjSigmaGraph
  have hE0 : emptyAdjDB.toAdjSigmaGraph.toSigmaGraph.edges.card = 0 := by
    rw [AdjSigmaGraph.card_toSigmaGraph_edges]
    simp [emptyAdjDB]
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  have hlt3 : ∀ b < 3, ∀ a, inp.read b a = (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).read b a :=
    fun b hb a ↦ by
      dsimp only [RAMInput.read_eq]
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  have hbl0 : inp.bankLen 0 = 3 := by
    simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
  have hbl1 : inp.bankLen 1 = 1 := by
    have h1 : (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).bankLen 1 = 1 := by
      simpa [AdjGraphDB.toAdjSigmaGraph, emptyAdjDB, hK] using hspec.2.1
    simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq] using h1
  have hbl2 : inp.bankLen 2 = 0 := by
    have h2 : (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).bankLen 2 = 0 := by
      rw [← hE0]; exact hspec.2.2.1
    simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq] using h2
  have hbl3 : inp.bankLen 3 = 3 := by
    simp [inp, encodeDBQuery_eq, qTwoA_toPrefixTokens]
  have hbl4 : ∀ b ≥ 4, inp.bankLen b = 0 := fun b hb ↦ by
    simp [inp, RAMInput.bankLen_eq, encodeDBQuery_eq, show ¬ b < 4 by omega]
  have hr0 : ∀ a, inp.read 0 a = if a = 1 then 2 else 0 := fun a ↦ by
    rw [hlt3 0 (by omega) a]
    by_cases h0 : a = 0
    · subst h0; simpa [AdjGraphDB.toAdjSigmaGraph, emptyAdjDB] using hspec.2.2.2.1
    · by_cases h1 : a = 1
      · subst h1; simpa [hK] using hspec.2.2.2.2.1
      · by_cases h2 : a = 2
        · subst h2; simpa [hE0] using hspec.2.2.2.2.2.1
        · have hge : ¬ a < (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).len 0 := by
            simp [encodeAdjGraph_eq]; omega
          simp [RAMInput.read_eq, h1, hge]
  have hr1 : ∀ a, inp.read 1 a = 0 := fun a ↦ by
    rw [hlt3 1 (by omega) a]
    by_cases h0 : a = 0
    · subst h0; exact hspec.2.2.2.2.2.2.1
    · have hge : ¬ a < (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).len 1 := by
        have : (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).len 1 = 1 := by
          simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using
            (show (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).bankLen 1 = 1 by
              simpa [AdjGraphDB.toAdjSigmaGraph, emptyAdjDB, hK] using hspec.2.1)
        omega
      simp [RAMInput.read_eq, hge]
  have hr2 : ∀ a, inp.read 2 a = 0 := fun a ↦ by
    rw [hlt3 2 (by omega) a]
    have hge : ¬ a < (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).len 2 := by
      have : (encodeAdjGraph emptyAdjDB.toAdjSigmaGraph).len 2 = 0 := by
        have h2 := hspec.2.2.1
        rw [hE0] at h2
        simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using h2
      omega
    simp [RAMInput.read_eq, hge]
  have hr3 : ∀ a, inp.read 3 a =
      if a = 0 then 3 else if a = 1 then 1 else if a = 2 then 1 else 0 := fun a ↦ by
    dsimp only [RAMInput.read_eq]
    simp only [inp, encodeDBQuery_eq, show (3 : ℕ) < 4 by omega, show ¬ (3 : ℕ) < 3 by omega,
      ↓reduceIte, qTwoA_toPrefixTokens, List.length_cons, List.length_nil]
    rcases a with _ | _ | _ | a'
    · rfl
    · rfl
    · rfl
    · simp
  have hr4 : ∀ b ≥ 4, ∀ a, inp.read b a = 0 := fun b hb a ↦ by
    simp [inp, RAMInput.read_eq, encodeDBQuery_eq, show ¬ b < 4 by omega]
  have hbb : inp.baseBound ≤ 12 := by
    have h := encodeDBQuery_qTwoA_baseBound_le emptyAdjDB
    have hE' : emptyAdjDB.toGraphDB.edges.card = 0 := hE0
    rw [hE'] at h
    exact h
  exact ⟨hbl0, hbl1, hbl2, hbl3, hbl4, hr0, hr1, hr2, hr3, hr4, hbb⟩

/-- Structural characterization of the `OMv` graph database `D_{M, v}` over unary alphabet `Fin 1`:
vertices `{0, …, 2n}` (`0..n-1` = `u_i`, `n..2n-1` = `v_j`, `2n` = `w`), with edges
`(i, 0, n + j)` for `M i j = true` and `(n + j, 0, 2n)` for `v j = true`. -/
@[expose] def IsOMvGraphDB (n : ℕ) (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
    (D : DynGraphDB (Fin 1)) : Prop :=
  D.vList = List.range (2 * n + 1) ∧
  ∀ e : ℕ × Fin 1 × ℕ, e ∈ D.edges ↔
    (∃ (i j : Fin n), e = (i.val, 0, n + j.val) ∧ M i j = true) ∨
    (∃ (j : Fin n), e = (n + j.val, 0, 2 * n) ∧ v j = true)

theorem IsOMvGraphDB.vList_length {n : ℕ} {M : Fin n → Fin n → Bool} {v : Fin n → Bool}
    {D : DynGraphDB (Fin 1)} (h : IsOMvGraphDB n M v D) :
    D.vList.length = 2 * n + 1 := by
  rw [h.1, List.length_range]

theorem IsOMvGraphDB.mem_rpqEval {n : ℕ} {M : Fin n → Fin n → Bool} {v : Fin n → Bool}
    {D : DynGraphDB (Fin 1)} (h : IsOMvGraphDB n M v D) (u w : ℕ) :
    (u, w) ∈ rpqEval D.toGraphDB qTwoA ↔
      ∃ i : Fin n, u = i.val ∧ w = 2 * n ∧ ∃ j : Fin n, M i j = true ∧ v j = true := by
  have hedge : ∀ (x y : ℕ) (a : Option (Fin 1)),
      (x, a, y) ∈ D.toGraphDB.graph.edges ↔
        a = some 0 ∧
        ((∃ (i j : Fin n), x = i.val ∧ y = n + j.val ∧ M i j = true) ∨
         (∃ (j : Fin n), x = n + j.val ∧ y = 2 * n ∧ v j = true)) := by
    intro x y a
    simp only [
      DynGraphDB.toGraphDB_graph_edges, Finset.mem_image, h.2]
    constructor
    · rintro ⟨⟨x', c, y'⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      refine ⟨rfl, ?_⟩
      rcases hmem with ⟨i, j, he, hM⟩ | ⟨j, he, hv⟩
      · simp only [Prod.mk.injEq] at he
        exact Or.inl ⟨i, j, he.1, he.2.2, hM⟩
      · simp only [Prod.mk.injEq] at he
        exact Or.inr ⟨j, he.1, he.2.2, hv⟩
    · rintro ⟨rfl, hcases⟩
      refine ⟨(x, 0, y), ?_, rfl⟩
      rcases hcases with ⟨i, j, rfl, rfl, hM⟩ | ⟨j, rfl, rfl, hv⟩
      · exact Or.inl ⟨i, j, rfl, hM⟩
      · exact Or.inr ⟨j, rfl, hv⟩
  constructor
  · rintro ⟨_, _, p, hp⟩
    rw [mem_qTwoA_lang] at hp
    cases p with
    | nil _ => simp at hp
    | cons he1 p1 =>
      rename_i m1 x1
      rcases (hedge u m1 x1).mp he1 with ⟨rfl, hd1⟩
      cases p1 with
      | nil _ => simp at hp
      | cons he2 p2 =>
        rename_i m2 x2
        rcases (hedge m1 m2 x2).mp he2 with ⟨rfl, hd2⟩
        cases p2 with
        | nil _ =>
          rcases hd1 with ⟨i, j, rfl, rfl, hM⟩ | ⟨j, rfl, rfl, _⟩
          · rcases hd2 with ⟨i', _, hlt, _⟩ | ⟨j', hjj, rfl, hv⟩
            · omega
            · have hjeq : j = j' := Fin.ext (by omega)
              subst hjeq
              exact ⟨i, rfl, rfl, j, hM, hv⟩
          · rcases hd2 with ⟨i', _, hlt, _⟩ | ⟨j', hlt, _⟩ <;> omega
        | cons he3 p3 =>
          rename_i m3 x3
          rcases (hedge m2 m3 x3).mp he3 with ⟨rfl, _⟩
          simp at hp
  · rintro ⟨i, rfl, rfl, j, hM, hv⟩
    have huV : i.val ∈ D.toGraphDB.graph.verts := by
      simp [
        DynGraphDB.toGraphDB_graph_verts, h.1]; omega
    have hwV : 2 * n ∈ D.toGraphDB.graph.verts := by
      simp [
        DynGraphDB.toGraphDB_graph_verts, h.1]
    have he1 : (i.val, some (0 : Fin 1), n + j.val) ∈ D.toGraphDB.graph.edges :=
      (hedge _ _ _).mpr ⟨rfl, Or.inl ⟨i, j, rfl, rfl, hM⟩⟩
    have he2 : (n + j.val, some (0 : Fin 1), 2 * n) ∈ D.toGraphDB.graph.edges :=
      (hedge _ _ _).mpr ⟨rfl, Or.inr ⟨j, rfl, rfl, hv⟩⟩
    refine ⟨huV, hwV, .cons he1 (.cons he2 (.nil hwV)), ?_⟩
    rw [mem_qTwoA_lang]; rfl

theorem IsOMvGraphDB.card_rpqEvalFinset_le {n : ℕ} {M : Fin n → Fin n → Bool} {v : Fin n → Bool}
    {D : DynGraphDB (Fin 1)} (h : IsOMvGraphDB n M v D) :
    (rpqEvalFinset D.toGraphDB qTwoA).card ≤ n := by
  have hsub : rpqEvalFinset D.toGraphDB qTwoA ⊆
      (Finset.range n).image (fun i ↦ (i, 2 * n)) := by
    intro ⟨u, w⟩ hmem
    rw [mem_rpqEvalFinset_iff, h.mem_rpqEval] at hmem
    rcases hmem with ⟨i, rfl, rfl, _⟩
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem IsOMvGraphDB.approx_iff {n : ℕ} {M : Fin n → Fin n → Bool} {v : Fin n → Bool}
    {D : DynGraphDB (Fin 1)} (h : IsOMvGraphDB n M v D) {A : Finset (ℕ × ℕ)}
    (hA : IsRPQApprox D.toGraphDB qTwoA A) (i : Fin n) :
    (∃ w, (i.val, w) ∈ A) ↔ ∃ j : Fin n, M i j = true ∧ v j = true := by
  constructor
  · rintro ⟨w, hw⟩
    have hev := hA.1 (i.val, w) hw
    rw [h.mem_rpqEval] at hev
    rcases hev with ⟨i', hi', _, j, hM, hv⟩
    have : i = i' := Fin.ext hi'
    subst this
    exact ⟨j, hM, hv⟩
  · rintro ⟨j, hM, hv⟩
    have hev : (i.val, 2 * n) ∈ rpqEval D.toGraphDB qTwoA :=
      (h.mem_rpqEval i.val (2 * n)).mpr ⟨i, rfl, rfl, j, hM, hv⟩
    exact (hA.2 i.val (2 * n) hev).1

/-! ### 3. `OMv` Online Word-RAM Reduction `omvOfDynEnum` -/

/-- Online Word-RAM `OMv` solver built from any dynamic (approximate) RPQ enumerator `E`.
- `prep` initializes `E.prep` on `(emptyAdjDB, qTwoA)` in constant time, inserts vertices
  `0 .. 2n`, and inserts edges `(i, 0, n + j)` for all `M[i, j] = 1` (with `prevV` in bank `10`
  initially all `0`).
- `query` flips `≤ n` edges `(n + j, 0, 2n)` against bank `10`, runs `dynEnumUndoCollect E` with
  fuel `n + 1` (restoring `E`'s persistent state), clears `outBank = 11`, and sets
  `mem 11 u := 1` for every emitted pair `(u, w)` in banks `4, 5`. -/
@[expose] def omvOfDynEnum (E : RAMDynamicEnumerator) : RAMOnlineOMv where
  wExp := 6 * E.wExp + 4
  hwExp := by omega
  outBank := 11
  prep := RAMProg.seqList
    [ .assign 10 (.lit 3)
    , .assign 11 (.lit 1)
    , .assign 12 (.lit 0)
    , .assign 13 (.lit 3)
    , .assign 14 (.lit 0)
    , .assign 15 (.lit 1)
    , .assign 16 (.lit 2)
    , .assign 17 (.lit 3)
    , .assign 18 (.lit 15)
    , .assign 28 (.lit 0)
    , .assign 29 (.lit 14)
    , .store (.lit 0) (.lit 1) (.lit 2)
    , .store (.lit 3) (.lit 0) (.lit 3)
    , .store (.lit 3) (.lit 1) (.lit 1)
    , .store (.lit 3) (.lit 2) (.lit 1)
    , dynEmbedProg E.prep
    , .readIn 0 0 (.lit 0)
    , .forRange 1 (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 1))
        (dynEmbedUpdate E (.lit 2) (.reg 1) (.lit 0) (.lit 0))
    , .forRange 1 (.reg 0)
        (.forRange 2 (.reg 0)
          (RAMProg.seqList
            [ .readIn 3 1 (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 2))
            , .ite (.reg 3)
                (dynEmbedUpdate E (.lit 0) (.reg 1) (.lit 0) (.binOp .add (.reg 0) (.reg 2)))
                .skip ])) ]
  query := RAMProg.seqList
    [ .forRange 1 (.reg 0)
        (RAMProg.seqList
          [ .readIn 2 0 (.reg 1)
          , .load 3 (.lit 10) (.reg 1)
          , .ite (.reg 2)
              (.ite (.reg 3) .skip
                (RAMProg.seqList
                  [ dynEmbedUpdate E (.lit 0) (.binOp .add (.reg 0) (.reg 1)) (.lit 0)
                      (.binOp .mul (.lit 2) (.reg 0))
                  , .store (.lit 10) (.reg 1) (.lit 1) ]))
              (.ite (.reg 3)
                (RAMProg.seqList
                  [ dynEmbedUpdate E (.lit 1) (.binOp .add (.reg 0) (.reg 1)) (.lit 0)
                      (.binOp .mul (.lit 2) (.reg 0))
                  , .store (.lit 10) (.reg 1) (.lit 0) ])
                .skip) ])
    , .assign 19 (.binOp .add (.reg 0) (.lit 1))
    , dynEnumUndoCollect E
    , .forRange 1 (.reg 0) (.store (.lit 11) (.reg 1) (.lit 0))
    , .forRange 1 (.reg 20)
        (RAMProg.seqList
          [ .load 2 (.lit 4) (.reg 1)
          , .store (.lit 11) (.reg 2) (.lit 1) ]) ]

theorem omv_baseBound_ge_n (I : OMvInst) : I.n ≤ (encodeOMvMatrix I.n I.M).baseBound := by
  have h0 : (encodeOMvMatrix I.n I.M).read 0 0 = I.n := by
    simp [encodeOMvMatrix_eq]
  have hle := (encodeOMvMatrix I.n I.M).read_le_baseBound 0 0
  rw [h0] at hle
  exact hle

theorem omv_wordBound_helper (wE B_in T_tot itemsLen dMax B_ops t0 : ℕ)
    (hwE : 1 ≤ wE) (h15 : 15 ≤ T_tot)
    (hB : B_ops ≤ 2 * B_in + 12) (ht0 : t0 ≤ T_tot)
    (hi : itemsLen ≤ B_in) (hd : dMax ≤ T_tot) :
    (max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE))) 13 + 2) ^ 2 ≤
      (B_in + T_tot + 2) ^ (6 * wE + 4) := by
  set Z := B_in + T_tot + 2 with hZ_eq
  have hZ17 : 17 ≤ Z := by omega
  have hmul : (itemsLen + 2) * dMax ≤ Z * Z :=
    Nat.mul_le_mul (by omega) (by omega)
  have hinner : B_ops + (t0 + (itemsLen + 2) * dMax) + 2 ≤ Z ^ 3 := by
    have hB_le : B_ops + t0 + 2 ≤ 3 * Z := by omega
    have hZ2 : 3 * Z ≤ Z * Z := by nlinarith
    have hZ3 : Z * Z * 2 ≤ Z ^ 3 := by
      have : Z ^ 3 = Z * Z * Z := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hpow : (B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE ≤ Z ^ (3 * wE) := by
    calc (B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE
        ≤ (Z ^ 3) ^ wE := Nat.pow_le_pow_left hinner wE
      _ = Z ^ (3 * wE) := by rw [← Nat.pow_mul]
  have hZ1_pow : Z ≤ Z ^ (3 * wE) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (3 * wE) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB_pow : B_ops ≤ Z ^ (3 * wE) := by
    have hB2 : B_ops ≤ Z * Z := by
      have : B_ops ≤ 3 * Z := by omega
      nlinarith
    have hZ2_pow : Z ^ 2 ≤ Z ^ (3 * wE) := Nat.pow_le_pow_right (by omega) (by omega)
    exact hB2.trans (by simpa [sq] using hZ2_pow)
  have hmax_le : max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE))) 13 + 2 ≤
      Z ^ (3 * wE + 1) := by
    have h15_p : 15 ≤ Z ^ (3 * wE) := (by omega : 15 ≤ Z).trans hZ1_pow
    have h13_p : 13 ≤ Z ^ (3 * wE) := (by omega : 13 ≤ Z).trans hZ1_pow
    have hm : max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE))) 13 ≤
        Z ^ (3 * wE) := max_le (max_le h15_p (max_le hB_pow hpow)) h13_p
    have hstep : Z ^ (3 * wE) + 2 ≤ Z ^ (3 * wE) * Z := by
      have hpos : 1 ≤ Z ^ (3 * wE) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have : Z ^ (3 * wE + 1) = Z ^ (3 * wE) * Z := Nat.pow_succ _ _
    omega
  calc (max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE))) 13 + 2) ^ 2
      ≤ (Z ^ (3 * wE + 1)) ^ 2 := Nat.pow_le_pow_left hmax_le 2
    _ = Z ^ (6 * wE + 2) := by rw [← Nat.pow_mul]; congr 1; omega
    _ ≤ Z ^ (6 * wE + 4) := Nat.pow_le_pow_right (by omega) (by omega)

end

end Papers.arxiv_2101_01945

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

public import Papers.arxiv_2101_01945.EnumLowerDynamicOMvBase

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 / Section 7.2 (Preprocessing Phase Specification for `omvOfDynEnum`)

Verifies the preprocessing program `(omvOfDynEnum E).prep` on `encodeOMvMatrix I.n I.M`,
showing it builds the initial `OMv` graph database with `v = 0` via `2n + 1` vertex insertions
and `≤ n²` edge insertions, maintaining `DynHostInv`, step bounds, and word-size bounds.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Peel off the final iteration of `RAMProg.execFor`. -/
theorem RAMProg.execFor_succ_right (rIdx : ℕ) (run : RAMState → RAMState × ℕ × ℕ)
    (k start : ℕ) (st : RAMState) :
    RAMProg.execFor rIdx run (k + 1) start st =
      let (st₁, s₁, m₁) := RAMProg.execFor rIdx run k start st
      let (st₂, s₂, m₂) := run (st₁.setReg rIdx (start + k))
      (st₂, s₁ + (1 + s₂), max m₁ (max (start + k) m₂)) := by
  have h := RAMProg.execFor_add rIdx run k 1 start st
  rcases h1 : RAMProg.execFor rIdx run k start st with ⟨st₁, s₁, m₁⟩
  rw [h1] at h; dsimp only at h
  have hstep1 : RAMProg.execFor rIdx run 1 (start + k) st₁ =
      let (st₂, s₂, m₂) := run (st₁.setReg rIdx (start + k))
      (st₂, 1 + s₂, max (start + k) m₂) := by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    rcases run (st₁.setReg rIdx (start + k)) with ⟨st₂, s₂, m₂⟩
    simp
  rw [hstep1] at h; dsimp only at h
  rcases h2 : run (st₁.setReg rIdx (start + k)) with ⟨st₂, s₂, m₂⟩
  rw [h2] at h; dsimp only at h
  dsimp only; rw [h2]; exact h

private def omvSetupProg : RAMProg := RAMProg.seqList
  [ .assign 10 (.lit 3), .assign 11 (.lit 1), .assign 12 (.lit 0), .assign 13 (.lit 3)
  , .assign 14 (.lit 0), .assign 15 (.lit 1), .assign 16 (.lit 2), .assign 17 (.lit 3)
  , .assign 18 (.lit 15), .assign 28 (.lit 0), .assign 29 (.lit 14)
  , .store (.lit 0) (.lit 1) (.lit 2), .store (.lit 3) (.lit 0) (.lit 3)
  , .store (.lit 3) (.lit 1) (.lit 1), .store (.lit 3) (.lit 2) (.lit 1) ]

private def omvSetupState : RAMState :=
  ((((((((((((((RAMState.init.setReg 10 3).setReg 11 1).setReg 12 0).setReg 13 3).setReg
    14 0).setReg 15 1).setReg 16 2).setReg 17 3).setReg 18 15).setReg 28 0).setReg
    29 14).setMem 0 1 2).setMem 3 0 3).setMem 3 1 1).setMem 3 2 1

private theorem omvSetup_inv :
    DynHostInv (encodeDBQuery (emptyAdjDB, qTwoA)) .init omvSetupState := by
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  obtain ⟨hbl0, hbl1, hbl2, hbl3, hbl4, hr0, hr1, hr2, hr3, hr4, _⟩ :=
    encodeDBQuery_empty_qTwoA_spec
  refine ⟨by simp [omvSetupState, RAMState.setReg_eq], fun b ↦ ?_, fun b hb ↦ ?_,
    by simp [omvSetupState, RAMState.setReg_eq], fun b a ↦ ?_, fun r ↦ ?_, fun b a ↦ ?_⟩
  · dsimp only [dbLenReg_eq]
    rcases b with _ | _ | _ | _ | b'
    · simp [omvSetupState, RAMState.setReg_eq, inp0, hbl0]
    · simp [omvSetupState, RAMState.setReg_eq, inp0, hbl1]
    · simp [omvSetupState, RAMState.setReg_eq, inp0, hbl2]
    · simp [omvSetupState, RAMState.setReg_eq, inp0, hbl3]
    · simp [omvSetupState, RAMState.setReg_eq, inp0, hbl4 (b' + 4) (by omega),
        show ¬ (b' + 1 + 1 + 1 + 1 < 4) by omega]
  · interval_cases b <;> simp [omvSetupState, RAMState.setReg_eq]
  · dsimp only [dbInBankReg_eq]
    rcases b with _ | _ | _ | _ | b'
    · simp [omvSetupState, RAMState.setReg_eq, RAMState.setMem_eq, inp0, hr0]
    · simp [omvSetupState, RAMState.setReg_eq, RAMState.setMem_eq, inp0, hr1]
    · simp [omvSetupState, RAMState.setReg_eq, RAMState.setMem_eq, inp0, hr2]
    · simp [omvSetupState, RAMState.setReg_eq, RAMState.setMem_eq, inp0, hr3]
      split_ifs <;> omega
    · simp [omvSetupState, RAMState.setReg_eq, RAMState.setMem_eq, inp0, hr4 (b' + 4) (by omega),
        show ¬ (b' + 1 + 1 + 1 + 1 < 4) by omega]
  · simp [omvSetupState, RAMState.setReg_eq, show (40 + r : ℕ) ≠ 29 by omega,
      show (40 + r : ℕ) ≠ 28 by omega, show (40 + r : ℕ) ≠ 18 by omega,
      show (40 + r : ℕ) ≠ 17 by omega, show (40 + r : ℕ) ≠ 16 by omega,
      show (40 + r : ℕ) ≠ 15 by omega, show (40 + r : ℕ) ≠ 14 by omega,
      show (40 + r : ℕ) ≠ 13 by omega, show (40 + r : ℕ) ≠ 12 by omega,
      show (40 + r : ℕ) ≠ 11 by omega, show (40 + r : ℕ) ≠ 10 by omega, RAMState.init_eq]
  · have hge : 15 * 15 ≤ Nat.pair 15 b := nat_pair_ge_sq_left 15 b
    simp [omvSetupState, RAMState.setMem_eq, show Nat.pair 15 b ≠ 3 by omega,
      show Nat.pair 15 b ≠ 0 by omega, RAMState.init_eq]

private theorem dynHostInv_setReg_low {inp0 : RAMInput} {stE stH : RAMState}
    (hInv : DynHostInv inp0 stE stH) (r v : ℕ) (hr10 : r < 10) :
    DynHostInv inp0 stE (stH.setReg r v) := by
  refine ⟨by rw [RAMState.setReg_regs_ne _ (by omega : (18 : ℕ) ≠ r)]; exact hInv.1,
    fun b ↦ by
      rw [RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg_eq]; split_ifs <;> omega)]
      exact hInv.2.1 b,
    fun b hb ↦ by
      rw [RAMState.setReg_regs_ne _ (by omega)]
      exact hInv.2.2.1 b hb,
    by rw [RAMState.setReg_regs_ne _ (by omega : (29 : ℕ) ≠ r)]; exact hInv.2.2.2.1,
    fun b a ↦ by
      rw [RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg_eq]; split_ifs <;> omega)]
      exact hInv.2.2.2.2.1 b a,
    fun r' ↦ by
      rw [RAMState.setReg_regs_ne _ (by omega : 40 + r' ≠ r)]
      exact hInv.2.2.2.2.2.1 r',
    hInv.2.2.2.2.2.2⟩

private theorem omvVertPhase_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (I : OMvInst) (Umax sp0 : ℕ) (stE0 stAfterN : RAMState)
    (hPrepE : E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init =
      (stE0, sp0, (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).2.2))
    (hU : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      (E.applyUpdateStep (encodeDBQuery (emptyAdjDB, qTwoA))
        (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops stE0).1 op).2.1 ≤ Umax)
    (hInvN : DynHostInv (encodeDBQuery (emptyAdjDB, qTwoA)) stE0 stAfterN)
    (hr0N : stAfterN.regs 0 = I.n) (hm10N : ∀ a, stAfterN.mem 10 a = 0) :
    let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
    let inpM := encodeOMvMatrix I.n I.M
    let vertProg := dynEmbedUpdate E (.lit 2) (.reg 1) (.lit 0) (.lit 0)
    ∀ k ≤ 2 * I.n + 1,
      ∃ (ops : List DBUpdateOp),
        ValidUpdateSeq emptyAdjDB.toDynGraphDB ops ∧
        (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList = List.range k ∧
        (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).edges = ∅ ∧
        opsMaxArg ops ≤ 2 * I.n ∧
        let (stV, sV, mV) := RAMProg.execFor 1 (vertProg.exec inpM) k 0 stAfterN
        DynHostInv inp0 (E.applyUpdates inp0 ops stE0).1 stV ∧
        stV.regs 0 = I.n ∧ (∀ a, stV.mem 10 a = 0) ∧
        E.updatesTotalTime inp0 ops stE0 ≤ sV ∧ sV ≤ k * (3 * Umax + 6) ∧
        mV ≤ max (2 * I.n + 1) ((max (max 15
          ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + sV) + 2) ^ E.wExp))
          (inp0.baseBound + 1) + 2) ^ 2) := by
  dsimp only
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  set inpM := encodeOMvMatrix I.n I.M
  set vertProg := dynEmbedUpdate E (.lit 2) (.reg 1) (.lit 0) (.lit 0)
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], trivial, emptyAdjDB_toDynGraphDB.1, emptyAdjDB_toDynGraphDB.2,
      Nat.zero_le _, hInvN, hr0N, hm10N, le_rfl, Nat.zero_le _, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨ops, hval, hvL, hvE, hmaxA, hRest⟩ := ih (by omega)
    rw [RAMProg.execFor_succ_right, Nat.zero_add]
    rcases hpV : RAMProg.execFor 1 (vertProg.exec inpM) k 0 stAfterN with ⟨stV, sV, mV⟩
    rw [hpV] at hRest; dsimp only at hRest
    obtain ⟨hInvV, hr0V, hm10V, huttV, hsV, hmV⟩ := hRest
    set stVk := stV.setReg 1 k
    have hInvVk := dynHostInv_setReg_low hInvV 1 k (by omega : (1 : ℕ) < 10)
    set op := DBUpdateOp.addVert k
    have hop_val : op.Valid (applyUpdateSeq emptyAdjDB.toDynGraphDB ops) := by
      simp [op, hvL]
    have hval' : ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) :=
      validUpdateSeq_append_singleton.mpr ⟨hval, hop_val⟩
    have hstep := exec_dynEmbedUpdate E inp0 inpM (E.applyUpdates inp0 ops stE0).1 stVk op
      (.lit 2) (.reg 1) (.lit 0) (.lit 0) hInvVk
      (by intro h; omega) trivial trivial (by simp [op, stVk])
    have hstep_ge := exec_dynEmbedUpdate_steps_ge E inp0 inpM (E.applyUpdates inp0 ops stE0).1 stVk
      op (.lit 2) (.reg 1) (.lit 0) (.lit 0) hInvVk
      (by intro h; omega) trivial trivial (by simp [op, stVk])
    rcases hpU : vertProg.exec inpM stVk with ⟨stV', sU, mU⟩
    rcases hAppE : E.applyUpdateStep inp0 (E.applyUpdates inp0 ops stE0).1 op with ⟨stE', tuE, mUE⟩
    rw [hpU, hAppE] at hstep hstep_ge; dsimp only at hstep hstep_ge
    obtain ⟨hInvV', hfrV', hfmV', hsU_le, hmU_le⟩ := hstep
    have htuE_le : tuE ≤ Umax := by
      have := hU ops op hval' (by rw [hvL, List.length_range]; omega)
      rwa [hAppE] at this
    have hAppU_eq : (E.applyUpdates inp0 (ops ++ [op]) stE0).1 = stE' := by
      rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only; rw [hAppE]
    have hMaxA' : opsMaxArg (ops ++ [op]) ≤ 2 * I.n := by
      rw [opsMaxArg_append_singleton]
      exact max_le hmaxA (by dsimp [op]; omega)
    have hWB_all := (hApprox emptyAdjDB qTwoA (ops ++ [op]) hval').2.2.2.2.1
    rw [hPrepE] at hWB_all; dsimp only at hWB_all
    have hmUE_wb := E.updatesWordBounded_last inp0 inp0.baseBound (1 + sp0) ops op stE0 hWB_all
    dsimp only at hmUE_wb; rw [hAppE] at hmUE_wb; dsimp only at hmUE_wb
    dsimp only; rw [show stV.setReg 1 k = stVk from rfl, hpU]; dsimp only
    have hUtt' : E.updatesTotalTime inp0 (ops ++ [op]) stE0 ≤ sV + (1 + sU) := by
      rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton, hAppE]; dsimp only; omega
    refine ⟨ops ++ [op], hval', ?_, ?_, hMaxA', ?_, ?_, ?_, hUtt', ?_, ?_⟩
    · simp [applyUpdateSeq_append_singleton, DBUpdateOp.apply_addVert, op, hvL, List.range_succ]
    · simp [applyUpdateSeq_append_singleton, DBUpdateOp.apply_addVert, op, hvL, hvE]
    · rwa [hAppU_eq]
    · rw [hfrV' 0 (by omega)]; simp [stVk, hr0V]
    · intro a; rw [hfmV' 10 a (fun b' ↦ by have := nat_pair_ge_sq_left 15 b'; omega)]; exact hm10V a
    · have : (k + 1) * (3 * Umax + 6) = k * (3 * Umax + 6) + (3 * Umax + 6) := by ring
      simp only [RAMExpr.ops_lit, RAMExpr.ops_reg] at hsU_le; omega
    · have hmUE_le2 : mUE ≤
          (max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + (1 + sU))) + 2) ^ E.wExp :=
        hmUE_wb.trans (Nat.pow_le_pow_left
          (by have := max_le_max_left inp0.baseBound hMaxA'; omega) _)
      have hmV_mono : mV ≤ max (2 * I.n + 1) ((max (max 15
          ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + (1 + sU))) + 2) ^ E.wExp))
          (inp0.baseBound + 1) + 2) ^ 2) :=
        hmV.trans (max_le_max_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
          (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left (by omega) E.wExp))) 2) 2))
      have h2_le_R : 2 ≤ (max (max 15
          ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + (1 + sU))) + 2) ^ E.wExp))
          (inp0.baseBound + 1) + 2) ^ 2 := by
        have : 2 ≤ max (max 15
            ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + (1 + sU))) + 2) ^ E.wExp))
            (inp0.baseBound + 1) + 2 := by omega
        nlinarith
      have hmU_le2 : mU ≤ max (2 * I.n + 1) ((max (max 15
          ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + (1 + sU))) + 2) ^ E.wExp))
          (inp0.baseBound + 1) + 2) ^ 2) := by
        simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, stVk,
          RAMState.setReg_regs_self] at hmU_le
        exact hmU_le.trans (max_le
          (max_le (h2_le_R.trans (le_max_right _ _))
            (max_le ((by omega : k ≤ 2 * I.n + 1).trans (le_max_left _ _))
              (max_le (Nat.zero_le _) (Nat.zero_le _))))
          ((Nat.pow_le_pow_left (Nat.add_le_add_right
            (max_le_max_right _ (max_le_max_left _ hmUE_le2)) 2) 2).trans (le_max_right _ _)))
      exact max_le hmV_mono (max_le ((by omega : k ≤ 2 * I.n + 1).trans (le_max_left _ _)) hmU_le2)

private def omvEdgeBody (E : RAMDynamicEnumerator) : RAMProg := RAMProg.seqList
  [ .readIn 3 1 (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 2))
  , .ite (.reg 3)
      (dynEmbedUpdate E (.lit 0) (.reg 1) (.lit 0) (.binOp .add (.reg 0) (.reg 2)))
      .skip ]

private theorem omvEdgeRow_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (I : OMvInst) (Umax sp0 : ℕ) (stE0 : RAMState)
    (hPrepE : E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init =
      (stE0, sp0, (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).2.2))
    (hU : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      (E.applyUpdateStep (encodeDBQuery (emptyAdjDB, qTwoA))
        (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops stE0).1 op).2.1 ≤ Umax)
    (i : ℕ) (hi : i < I.n) (opsIn : List DBUpdateOp) (stIn : RAMState)
    (hvalIn : ValidUpdateSeq emptyAdjDB.toDynGraphDB opsIn)
    (hvLIn : (applyUpdateSeq emptyAdjDB.toDynGraphDB opsIn).vList = List.range (2 * I.n + 1))
    (hvEIn : ∀ e, e ∈ (applyUpdateSeq emptyAdjDB.toDynGraphDB opsIn).edges ↔
      ∃ (i' j' : Fin I.n), i'.val < i ∧ e = (i'.val, 0, I.n + j'.val) ∧ I.M i' j' = true)
    (hmaxIn : opsMaxArg opsIn ≤ 2 * I.n)
    (hInvIn : DynHostInv (encodeDBQuery (emptyAdjDB, qTwoA))
      (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) opsIn stE0).1 stIn)
    (hr0In : stIn.regs 0 = I.n) (hr1In : stIn.regs 1 = i) (hm10In : ∀ a, stIn.mem 10 a = 0) :
    let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
    let inpM := encodeOMvMatrix I.n I.M
    ∀ j ≤ I.n,
      ∃ (ops : List DBUpdateOp),
        ValidUpdateSeq emptyAdjDB.toDynGraphDB ops ∧
        (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList = List.range (2 * I.n + 1) ∧
        (∀ e, e ∈ (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).edges ↔
          (∃ (i' j' : Fin I.n), i'.val < i ∧ e = (i'.val, 0, I.n + j'.val) ∧ I.M i' j' = true) ∨
          (∃ (j' : Fin I.n), j'.val < j ∧ e = (i, 0, I.n + j'.val) ∧ I.M ⟨i, hi⟩ j' = true)) ∧
        opsMaxArg ops ≤ 2 * I.n ∧
        let (stJ, sJ, mJ) := RAMProg.execFor 2 ((omvEdgeBody E).exec inpM) j 0 stIn
        DynHostInv inp0 (E.applyUpdates inp0 ops stE0).1 stJ ∧
        stJ.regs 0 = I.n ∧ stJ.regs 1 = i ∧ (∀ a, stJ.mem 10 a = 0) ∧
        E.updatesTotalTime inp0 ops stE0 ≤ E.updatesTotalTime inp0 opsIn stE0 + sJ ∧
        sJ ≤ j * (3 * Umax + 15) ∧
        mJ ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
          ((max inp0.baseBound (2 * I.n) +
            ((1 + sp0) + (E.updatesTotalTime inp0 opsIn stE0 + sJ)) + 2) ^ E.wExp))
          (inp0.baseBound + 1) + 2) ^ 2) := by
  dsimp only
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  set inpM := encodeOMvMatrix I.n I.M
  intro j hj
  induction j with
  | zero =>
    refine ⟨opsIn, hvalIn, hvLIn, fun e ↦ by simp [hvEIn], hmaxIn, hInvIn, hr0In, hr1In,
      hm10In, by omega, Nat.zero_le _, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨ops, hval, hvL, hvE, hmaxA, hRest⟩ := ih (by omega)
    rw [RAMProg.execFor_succ_right, Nat.zero_add]
    rcases hpJ : RAMProg.execFor 2 ((omvEdgeBody E).exec inpM) j 0 stIn with ⟨stJ, sJ, mJ⟩
    rw [hpJ] at hRest; dsimp only at hRest
    obtain ⟨hInvJ, hr0J, hr1J, hm10J, huttJ, hsJ, hmJ⟩ := hRest
    set stJj := stJ.setReg 2 j
    have hlt : i * I.n + j < I.n * I.n := by
      have : (i + 1) * I.n ≤ I.n * I.n := Nat.mul_le_mul_right I.n (by omega)
      nlinarith
    have hrd : inpM.read 1 (i * I.n + j) = if I.M ⟨i, hi⟩ ⟨j, hj⟩ = true then 1 else 0 := by
      have hdiv : (i * I.n + j) / I.n = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        omega
      have hmod : (i * I.n + j) % I.n = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hn : I.n ≠ 0 := by omega
      simp only [inpM, encodeOMvMatrix_eq, RAMInput.read_eq, show (1 : ℕ) < 2 by decide,
        show ((1 : ℕ) = 0) = False by decide, ↓reduceIte, hlt, and_self,
        show (I.n ≠ 0 ∧ True) = True by simp [hn], ↓reduceDIte]
      have hf1 : (⟨(i * I.n + j) / I.n, by omega⟩ : Fin I.n) = ⟨i, hi⟩ := Fin.ext hdiv
      have hf2 : (⟨(i * I.n + j) % I.n, by omega⟩ : Fin I.n) = ⟨j, hj⟩ := Fin.ext hmod
      rw [hf1, hf2]
    set stRead := stJj.setReg 3 (inpM.read 1 (i * I.n + j))
    have hInvRead := dynHostInv_setReg_low
      (dynHostInv_setReg_low hInvJ 2 j (by omega : 2 < 10))
      3 (inpM.read 1 (i * I.n + j)) (by omega : 3 < 10)
    have hread_mval : i * I.n + j ≤ I.n * I.n + 2 * I.n + 2 := by omega
    cases hMij : I.M ⟨i, hi⟩ ⟨j, hj⟩
    · have hbody_eq : ∃ mB, (omvEdgeBody E).exec inpM stJj = (stRead, 4, mB) ∧
          mB ≤ I.n * I.n + 2 * I.n + 2 := by
        dsimp [-ne_eq, omvEdgeBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [stJj, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2), hr0J, hr1J, hrd, hMij,
          Bool.false_eq_true, ↓reduceIte, show (¬(0 : ℕ) = 0) = False by decide]
        rw [show (stJ.setReg 2 j).setReg 3 0 = stRead by simp [stRead, stJj, hrd, hMij]]
        refine ⟨_, Prod.ext rfl (Prod.ext rfl rfl), ?_⟩
        repeat' first | apply max_le | omega
      rcases hbody_eq with ⟨mB, hbody_eq, hmB_le⟩
      dsimp only; rw [show stJ.setReg 2 j = stJj from rfl, hbody_eq]; dsimp only
      refine ⟨ops, hval, hvL, fun e ↦ ?_, hmaxA, hInvRead,
        by simp [stRead, stJj, hr0J], by simp [stRead, stJj, hr1J], hm10J, by omega, ?_, ?_⟩
      · rw [hvE]; constructor
        · rintro (h1 | ⟨j', hj', he, hM'⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨j', by omega, he, hM'⟩
        · rintro (h1 | ⟨j', hj', he, hM'⟩)
          · exact Or.inl h1
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt' | heq
            · exact Or.inr ⟨j', hlt', he, hM'⟩
            · have : j' = ⟨j, hj⟩ := Fin.ext heq
              subst this; rw [hMij] at hM'; exact absurd hM' Bool.false_ne_true
      · have : (j + 1) * (3 * Umax + 15) = j * (3 * Umax + 15) + (3 * Umax + 15) := by ring
        omega
      · have hmJ_mono : mJ ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
            ((max inp0.baseBound (2 * I.n) +
              ((1 + sp0) + (E.updatesTotalTime inp0 opsIn stE0 + (sJ + 5))) + 2) ^ E.wExp))
            (inp0.baseBound + 1) + 2) ^ 2) :=
          hmJ.trans (max_le_max_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
            (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left (by omega) E.wExp))) 2) 2))
        exact max_le hmJ_mono (max_le ((by omega : j ≤ I.n * I.n + 2 * I.n + 2).trans
          (le_max_left _ _)) (hmB_le.trans (le_max_left _ _)))
    · set op := DBUpdateOp.addEdge i 0 (I.n + j)
      have hsym0 : (Fintype.equivFin (Fin 1)).symm ⟨0, by decide⟩ = (0 : Fin 1) :=
        Subsingleton.elim _ _
      have hop_val : op.Valid (applyUpdateSeq emptyAdjDB.toDynGraphDB ops) := by
        refine ⟨by rw [hvL]; simp; omega, by rw [hvL]; simp; omega, by decide, ?_⟩
        rw [hsym0, hvE]
        rintro (⟨i', _, hi', he, _⟩ | ⟨j', hj', he, _⟩)
        · simp only [Prod.mk.injEq] at he; omega
        · simp only [Prod.mk.injEq] at he; omega
      have hval' : ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) :=
        validUpdateSeq_append_singleton.mpr ⟨hval, hop_val⟩
      have hstep := exec_dynEmbedUpdate E inp0 inpM (E.applyUpdates inp0 ops stE0).1 stRead op
        (.lit 0) (.reg 1) (.lit 0) (.binOp .add (.reg 0) (.reg 2)) hInvRead
        (by intro h; omega) trivial ⟨by intro h; omega, by intro h; omega⟩
        (by simp [op, stRead, stJj, hr0J, hr1J])
      have hstep_ge := exec_dynEmbedUpdate_steps_ge E inp0 inpM (E.applyUpdates inp0 ops stE0).1
        stRead op (.lit 0) (.reg 1) (.lit 0) (.binOp .add (.reg 0) (.reg 2)) hInvRead
        (by intro h; omega) trivial ⟨by intro h; omega, by intro h; omega⟩
        (by simp [op, stRead, stJj, hr0J, hr1J])
      rcases hpU : (dynEmbedUpdate E (.lit 0) (.reg 1) (.lit 0)
        (.binOp .add (.reg 0) (.reg 2))).exec inpM stRead with ⟨stJ', sU, mU⟩
      rcases hAppE : E.applyUpdateStep inp0 (E.applyUpdates inp0 ops stE0).1 op with
        ⟨stE', tuE, mUE⟩
      rw [hpU, hAppE] at hstep hstep_ge; dsimp only at hstep hstep_ge
      obtain ⟨hInvJ', hfrJ', hfmJ', hsU_le, hmU_le⟩ := hstep
      have htuE_le : tuE ≤ Umax := by
        have := hU ops op hval' (by rw [hvL, List.length_range])
        rwa [hAppE] at this
      have hAppU_eq : (E.applyUpdates inp0 (ops ++ [op]) stE0).1 = stE' := by
        rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only; rw [hAppE]
      have hMaxA' : opsMaxArg (ops ++ [op]) ≤ 2 * I.n := by
        rw [opsMaxArg_append_singleton]; exact max_le hmaxA (by dsimp [op]; omega)
      have hWB_all := (hApprox emptyAdjDB qTwoA (ops ++ [op]) hval').2.2.2.2.1
      rw [hPrepE] at hWB_all; dsimp only at hWB_all
      have hmUE_wb := E.updatesWordBounded_last inp0 inp0.baseBound (1 + sp0) ops op stE0 hWB_all
      dsimp only at hmUE_wb; rw [hAppE] at hmUE_wb; dsimp only at hmUE_wb
      have hbody_eq : ∃ mB, (omvEdgeBody E).exec inpM stJj = (stJ', 4 + sU, mB) ∧
          mB ≤ max (I.n * I.n + 2 * I.n + 2) mU := by
        set updP := dynEmbedUpdate E (.lit 0) (.reg 1) (.lit 0) (.binOp .add (.reg 0) (.reg 2))
        have hseqM : ∀ (p q : RAMProg) (s : RAMState),
            (p.seq q).exec inpM s =
              let r₁ := p.exec inpM s; let r₂ := q.exec inpM r₁.1
              (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := fun _ _ _ ↦ rfl
        have hrd1 : inpM.read 1 (i * I.n + j) = 1 := by rw [hrd, hMij]; rfl
        change ∃ mB, (RAMProg.seq
          (.readIn 3 1 (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 2)))
          (.ite (.reg 3) updP .skip)).exec inpM stJj = (stJ', 4 + sU, mB) ∧ _
        rw [hseqM]
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [stJj, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2), hr0J, hr1J, hrd1,
          show (¬(1 : ℕ) = 0) = True by decide, ↓reduceIte]
        rw [show ((stJ.setReg 2 j).setReg 3 1) = stRead by simp [stRead, stJj, hrd1]]
        rw [show updP.exec inpM stRead = (stJ', sU, mU) from hpU]
        refine ⟨_, Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl), ?_⟩
        refine max_le (max_le ((by repeat first | apply max_le | omega : _ ≤
          I.n * I.n + 2 * I.n + 2).trans (le_max_left _ _))
          ((by omega : 1 ≤ I.n * I.n + 2 * I.n + 2).trans (le_max_left _ _)))
          (max_le ((by omega : 1 ≤ I.n * I.n + 2 * I.n + 2).trans (le_max_left _ _))
            (le_max_right _ _))
      rcases hbody_eq with ⟨mB, hbody_eq, hmB_le⟩
      dsimp only; rw [show stJ.setReg 2 j = stJj from rfl, hbody_eq]; dsimp only
      have hUtt' : E.updatesTotalTime inp0 (ops ++ [op]) stE0 ≤
          E.updatesTotalTime inp0 opsIn stE0 + (sJ + (1 + (4 + sU))) := by
        rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton, hAppE]; dsimp only; omega
      refine ⟨ops ++ [op], hval', ?_, ?_, hMaxA', ?_, ?_, ?_, ?_, hUtt', ?_, ?_⟩
      · rw [applyUpdateSeq_append_singleton, DBUpdateOp.apply_addEdge,
          dite_eq_left_of_eq_true (eq_true ⟨hop_val.1, hop_val.2.1, hop_val.2.2.1⟩), hvL]
      · intro e
        rw [applyUpdateSeq_append_singleton, DBUpdateOp.apply_addEdge,
          dite_eq_left_of_eq_true (eq_true ⟨hop_val.1, hop_val.2.1, hop_val.2.2.1⟩)]
        simp only [Finset.mem_insert, hsym0, hvE]
        constructor
        · rintro (rfl | h1 | ⟨j', hj', he, hM'⟩)
          · exact Or.inr ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl, hMij⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j', by omega, he, hM'⟩
        · rintro (h1 | ⟨j', hj', he, hM'⟩)
          · exact Or.inr (Or.inl h1)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt' | heq
            · exact Or.inr (Or.inr ⟨j', hlt', he, hM'⟩)
            · subst he; exact Or.inl (by simp [heq])
      · rwa [hAppU_eq]
      · rw [hfrJ' 0 (by omega)]; simp [stRead, stJj, hr0J]
      · rw [hfrJ' 1 (by omega)]; simp [stRead, stJj, hr1J]
      · intro a
        rw [hfmJ' 10 a (fun b' ↦ by have := nat_pair_ge_sq_left 15 b'; omega)]
        exact hm10J a
      · have : (j + 1) * (3 * Umax + 15) = j * (3 * Umax + 15) + (3 * Umax + 15) := by ring
        simp only [RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp] at hsU_le; omega
      · have hmUE_le2 : mUE ≤ (max inp0.baseBound (2 * I.n) +
            ((1 + sp0) + (E.updatesTotalTime inp0 opsIn stE0 + (sJ + (1 + (4 + sU))))) + 2) ^
            E.wExp :=
          hmUE_wb.trans (Nat.pow_le_pow_left
            (by have := max_le_max_left inp0.baseBound hMaxA'; omega) _)
        have hmJ_mono : mJ ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
            ((max inp0.baseBound (2 * I.n) +
              ((1 + sp0) + (E.updatesTotalTime inp0 opsIn stE0 + (sJ + (1 + (4 + sU))))) + 2) ^
              E.wExp)) (inp0.baseBound + 1) + 2) ^ 2) :=
          hmJ.trans (max_le_max_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
            (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left (by omega) E.wExp))) 2) 2))
        have hmU_le2 : mU ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
            ((max inp0.baseBound (2 * I.n) +
              ((1 + sp0) + (E.updatesTotalTime inp0 opsIn stE0 + (sJ + (1 + (4 + sU))))) + 2) ^
              E.wExp)) (inp0.baseBound + 1) + 2) ^ 2) := by
          simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
            RAMExpr.eval_reg, RAMBinOp.eval_def, stRead, stJj, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3), hr0J, hr1J] at hmU_le
          exact hmU_le.trans (max_le
            ((by repeat first | apply max_le | omega :
              _ ≤ I.n * I.n + 2 * I.n + 2).trans (le_max_left _ _))
            ((Nat.pow_le_pow_left (Nat.add_le_add_right
              (max_le_max_right _ (max_le_max_left _ hmUE_le2)) 2) 2).trans (le_max_right _ _)))
        exact max_le hmJ_mono (max_le ((by omega : j ≤ I.n * I.n + 2 * I.n + 2).trans
          (le_max_left _ _)) (hmB_le.trans (max_le (le_max_left _ _) hmU_le2)))

private theorem omvEdgeOuter_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (I : OMvInst) (Umax sp0 sV : ℕ) (stE0 stV : RAMState) (opsV : List DBUpdateOp)
    (hPrepE : E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init =
      (stE0, sp0, (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).2.2))
    (hU : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      (E.applyUpdateStep (encodeDBQuery (emptyAdjDB, qTwoA))
        (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops stE0).1 op).2.1 ≤ Umax)
    (hvalV : ValidUpdateSeq emptyAdjDB.toDynGraphDB opsV)
    (hvL_V : (applyUpdateSeq emptyAdjDB.toDynGraphDB opsV).vList = List.range (2 * I.n + 1))
    (hvE_V : (applyUpdateSeq emptyAdjDB.toDynGraphDB opsV).edges = ∅)
    (hmaxA_V : opsMaxArg opsV ≤ 2 * I.n)
    (hInvV : DynHostInv (encodeDBQuery (emptyAdjDB, qTwoA))
      (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) opsV stE0).1 stV)
    (hr0V : stV.regs 0 = I.n) (hm10V : ∀ a, stV.mem 10 a = 0)
    (huttV : E.updatesTotalTime (encodeDBQuery (emptyAdjDB, qTwoA)) opsV stE0 ≤ sV) :
    let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
    let inpM := encodeOMvMatrix I.n I.M
    let edgeRow := RAMProg.forRange 2 (.reg 0) (omvEdgeBody E)
    ∀ i ≤ I.n,
      ∃ (ops : List DBUpdateOp),
        ValidUpdateSeq emptyAdjDB.toDynGraphDB ops ∧
        (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList = List.range (2 * I.n + 1) ∧
        (∀ e, e ∈ (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).edges ↔
          ∃ (i' j' : Fin I.n), i'.val < i ∧ e = (i'.val, 0, I.n + j'.val) ∧ I.M i' j' = true) ∧
        opsMaxArg ops ≤ 2 * I.n ∧
        let (stE', sE', mE') := RAMProg.execFor 1 (edgeRow.exec inpM) i 0 stV
        DynHostInv inp0 (E.applyUpdates inp0 ops stE0).1 stE' ∧
        stE'.regs 0 = I.n ∧ (∀ a, stE'.mem 10 a = 0) ∧
        E.updatesTotalTime inp0 ops stE0 ≤ sV + sE' ∧
        sE' ≤ i * (I.n * (3 * Umax + 15) + 2) ∧
        mE' ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
          ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + sE')) + 2) ^ E.wExp))
          (inp0.baseBound + 1) + 2) ^ 2) := by
  dsimp only
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  set inpM := encodeOMvMatrix I.n I.M
  set edgeRow := RAMProg.forRange 2 (.reg 0) (omvEdgeBody E)
  intro i hi
  induction i with
  | zero =>
    refine ⟨opsV, hvalV, hvL_V, fun e ↦ by simp [hvE_V], hmaxA_V, hInvV, hr0V, hm10V,
      by omega, Nat.zero_le _, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨ops, hval, hvL, hvE, hmaxA, hRest⟩ := ih (by omega)
    rw [RAMProg.execFor_succ_right, Nat.zero_add]
    rcases hpO : RAMProg.execFor 1 (edgeRow.exec inpM) i 0 stV with ⟨stO, sO, mO⟩
    rw [hpO] at hRest; dsimp only at hRest
    obtain ⟨hInvO, hr0O, hm10O, huttO, hsO, hmO⟩ := hRest
    set stOi := stO.setReg 1 i
    have hInvOi := dynHostInv_setReg_low hInvO 1 i (by omega : (1 : ℕ) < 10)
    obtain ⟨ops', hval', hvL', hvE', hmaxA', hRow⟩ :=
      omvEdgeRow_spec E hApprox I Umax sp0 stE0 hPrepE hU i hi ops stOi hval hvL hvE hmaxA hInvOi
        (by simp [stOi, hr0O]) (by simp [stOi]) hm10O I.n le_rfl
    have hRow_exec : edgeRow.exec inpM stOi =
        let r := RAMProg.execFor 2 ((omvEdgeBody E).exec inpM) I.n 0 stOi
        (r.1, 1 + r.2.1, max I.n r.2.2) := by
      dsimp [-ne_eq, edgeRow, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp [stOi, hr0O]
    rcases hpR : RAMProg.execFor 2 ((omvEdgeBody E).exec inpM) I.n 0 stOi with ⟨stR, sR, mR⟩
    rw [hpR] at hRow hRow_exec; dsimp only at hRow hRow_exec
    obtain ⟨hInvR, hr0R, _, hm10R, huttR, hsR, hmR⟩ := hRow
    have huttR' : E.updatesTotalTime inp0 ops' stE0 ≤ E.updatesTotalTime inp0 ops stE0 + sR :=
      huttR
    have hmR' : mR ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
        ((max inp0.baseBound (2 * I.n) +
          ((1 + sp0) + (E.updatesTotalTime inp0 ops stE0 + sR)) + 2) ^ E.wExp))
        (inp0.baseBound + 1) + 2) ^ 2) := hmR
    dsimp only; rw [show stO.setReg 1 i = stOi from rfl, hRow_exec]; dsimp only
    refine ⟨ops', hval', hvL', fun e ↦ ?_, hmaxA', hInvR, hr0R, hm10R, by omega, ?_, ?_⟩
    · rw [hvE']; constructor
      · rintro (⟨i', j', hi', he, hM'⟩ | ⟨j', _, he, hM'⟩)
        · exact ⟨i', j', by omega, he, hM'⟩
        · exact ⟨⟨i, hi⟩, j', Nat.lt_succ_self i, he, hM'⟩
      · rintro ⟨i', j', hi', he, hM'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · exact Or.inl ⟨i', j', hlt, he, hM'⟩
        · have : i' = ⟨i, hi⟩ := Fin.ext heq; subst this; exact Or.inr ⟨j', j'.isLt, he, hM'⟩
    · have : (i + 1) * (I.n * (3 * Umax + 15) + 2) =
          i * (I.n * (3 * Umax + 15) + 2) + (I.n * (3 * Umax + 15) + 2) := by ring
      omega
    · have hmO_mono : mO ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
          ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + (sO + (1 + (1 + sR))))) + 2) ^
            E.wExp)) (inp0.baseBound + 1) + 2) ^ 2) :=
        hmO.trans (max_le_max_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
          (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left (by omega) E.wExp))) 2) 2))
      have hmR_mono : mR ≤ max (I.n * I.n + 2 * I.n + 2) ((max (max 15
          ((max inp0.baseBound (2 * I.n) + ((1 + sp0) + (sV + (sO + (1 + (1 + sR))))) + 2) ^
            E.wExp)) (inp0.baseBound + 1) + 2) ^ 2) :=
        hmR'.trans (max_le_max_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
          (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left (by omega) E.wExp))) 2) 2))
      exact max_le hmO_mono (max_le ((by omega : i ≤ I.n * I.n + 2 * I.n + 2).trans
        (le_max_left _ _))
        (max_le ((by omega : I.n ≤ I.n * I.n + 2 * I.n + 2).trans (le_max_left _ _)) hmR_mono))

private theorem omvSeqList_append (inp : RAMInput) (ps qs : List RAMProg) (s : RAMState) :
    (RAMProg.seqList (ps ++ qs)).exec inp s =
      let r₁ := (RAMProg.seqList ps).exec inp s
      let r₂ := (RAMProg.seqList qs).exec inp r₁.1
      (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases qs with
      | nil => simp
      | cons q qs' => rfl
    | cons p2 ps' =>
      have h1 : RAMProg.seqList ((p :: p2 :: ps') ++ qs) =
          RAMProg.seq p (RAMProg.seqList ((p2 :: ps') ++ qs)) := rfl
      have h2 : RAMProg.seqList (p :: p2 :: ps') =
          RAMProg.seq p (RAMProg.seqList (p2 :: ps')) := rfl
      rw [h1, h2]; dsimp only [RAMProg.exec_seq]; rw [ih (p.exec inp s).1]; dsimp only
      exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))

private theorem omvInitExec_spec (inp : RAMInput) :
    ∃ sI mI, omvSetupProg.exec inp .init = (omvSetupState, sI, mI) ∧
      15 ≤ sI ∧ sI ≤ 25 ∧ mI ≤ 15 := by
  dsimp [-ne_eq, omvSetupProg, omvSetupState, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  refine ⟨_, _, rfl, by omega, by omega, ?_⟩
  repeat' first | apply max_le | omega

private theorem omvPrepExec_combine (E : RAMDynamicEnumerator) (n : ℕ) (M : Fin n → Fin n → Bool)
    (stAfterEP stV stP : RAMState) (sEP mEP sV mV sO mO : ℕ)
    (hpEP : (dynEmbedProg E.prep).exec (encodeOMvMatrix n M) omvSetupState =
      (stAfterEP, sEP, mEP))
    (hpV : RAMProg.execFor 1
      ((dynEmbedUpdate E (.lit 2) (.reg 1) (.lit 0) (.lit 0)).exec (encodeOMvMatrix n M))
      (2 * n + 1) 0 (stAfterEP.setReg 0 n) = (stV, sV, mV))
    (hr0V : stV.regs 0 = n)
    (hpO : RAMProg.execFor 1 ((RAMProg.forRange 2 (.reg 0) (omvEdgeBody E)).exec
      (encodeOMvMatrix n M)) n 0 stV = (stP, sO, mO)) :
    ∃ sI mTot, (omvOfDynEnum E).prep.exec (encodeOMvMatrix n M) .init =
      (stP, sI + (sEP + (1 + ((3 + sV) + (1 + sO)))), mTot) ∧
      15 ≤ sI ∧ sI ≤ 25 ∧
      mTot ≤ max (max 15 (2 * n + 2)) (max mEP (max mV mO)) := by
  set inpM := encodeOMvMatrix n M
  set pInit : List RAMProg :=
    [ .assign 10 (.lit 3), .assign 11 (.lit 1), .assign 12 (.lit 0), .assign 13 (.lit 3)
    , .assign 14 (.lit 0), .assign 15 (.lit 1), .assign 16 (.lit 2), .assign 17 (.lit 3)
    , .assign 18 (.lit 15), .assign 28 (.lit 0), .assign 29 (.lit 14)
    , .store (.lit 0) (.lit 1) (.lit 2), .store (.lit 3) (.lit 0) (.lit 3)
    , .store (.lit 3) (.lit 1) (.lit 1), .store (.lit 3) (.lit 2) (.lit 1) ]
  set pRest : List RAMProg :=
    [ dynEmbedProg E.prep, .readIn 0 0 (.lit 0)
    , .forRange 1 (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 1))
        (dynEmbedUpdate E (.lit 2) (.reg 1) (.lit 0) (.lit 0))
    , .forRange 1 (.reg 0) (RAMProg.forRange 2 (.reg 0) (omvEdgeBody E)) ]
  have hsplit : (omvOfDynEnum E).prep = RAMProg.seqList (pInit ++ pRest) := rfl
  have hInit : ∃ sI mI, (RAMProg.seqList pInit).exec inpM .init = (omvSetupState, sI, mI) ∧
      15 ≤ sI ∧ sI ≤ 25 ∧ mI ≤ 15 := omvInitExec_spec inpM
  have hRestExec : ∃ mR, (RAMProg.seqList pRest).exec inpM omvSetupState =
      (stP, sEP + (1 + ((3 + sV) + (1 + sO))), mR) ∧
      mR ≤ max (2 * n + 2) (max mEP (max mV mO)) := by
    have hseq : ∀ (p q : RAMProg) (s : RAMState),
        (p.seq q).exec inpM s =
          let r₁ := p.exec inpM s; let r₂ := q.exec inpM r₁.1
          (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := fun _ _ _ ↦ rfl
    change ∃ mR, (RAMProg.seq (dynEmbedProg E.prep)
      (RAMProg.seq (.readIn 0 0 (.lit 0))
      (RAMProg.seq (.forRange 1 (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 1))
          (dynEmbedUpdate E (.lit 2) (.reg 1) (.lit 0) (.lit 0)))
        (.forRange 1 (.reg 0) (RAMProg.forRange 2 (.reg 0) (omvEdgeBody E)))))).exec
          inpM omvSetupState = _ ∧ _
    rw [hseq, hpEP]; dsimp only
    rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show inpM.read 0 0 = n by simp [inpM, encodeOMvMatrix_eq],
      show (stAfterEP.setReg 0 n).regs 0 = n by simp, hpV]; dsimp only
    rw [hr0V, hpO]; dsimp only
    refine ⟨_, Prod.ext rfl (Prod.ext rfl rfl), ?_⟩
    repeat' first | apply max_le | omega
  rcases hInit with ⟨sI, mI, hIe, hsI_ge, hsI_le, hmI⟩
  rcases hRestExec with ⟨mR, hRe, hmR⟩
  rw [hsplit, omvSeqList_append, hIe]; dsimp only; rw [hRe]; dsimp only
  exact ⟨sI, max mI mR, rfl, hsI_ge, hsI_le,
    max_le (hmI.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (hmR.trans (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)))⟩

theorem omvOfDynEnum_prep_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (I : OMvInst) (Umax : ℕ)
    (hU₀ : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
      let st0 := (E.prep.exec inp0 .init).1
      (E.applyUpdateStep inp0 (E.applyUpdates inp0 ops st0).1 op).2.1 ≤ Umax) :
    let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
    let stE0 := (E.prep.exec inp0 .init).1
    let sp0 := (E.prep.exec inp0 .init).2.1
    let r := (omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init
    ∃ (ops0 : List DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB ops0 ∧
      IsOMvGraphDB I.n I.M (fun _ ↦ false) (applyUpdateSeq emptyAdjDB.toDynGraphDB ops0) ∧
      opsMaxArg ops0 ≤ 2 * I.n ∧
      DynHostInv inp0 (E.applyUpdates inp0 ops0 stE0).1 r.1 ∧
      r.1.regs 0 = I.n ∧
      (∀ a, r.1.mem 10 a = 0) ∧
      (1 + sp0) + E.updatesTotalTime inp0 ops0 stE0 ≤ r.2.1 ∧
      15 + sp0 ≤ r.2.1 ∧
      r.2.1 ≤ 3 * sp0 + (2 * I.n + 1) * (3 * Umax + 6) +
        I.n * (I.n * (3 * Umax + 15) + 2) + 35 ∧
      r.2.2 ≤ ((encodeOMvMatrix I.n I.M).baseBound + r.2.1 + 2) ^ (6 * E.wExp + 4) := by
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbb0⟩ := encodeDBQuery_empty_qTwoA_spec
  have hbb0' : inp0.baseBound ≤ 12 := hbb0
  rcases hPrepE : E.prep.exec inp0 .init with ⟨stE0, sp0, mp0⟩
  have hmp0_wb : mp0 ≤ (inp0.baseBound + (1 + sp0) + 2) ^ E.wExp := by
    have h := hApprox emptyAdjDB qTwoA [] trivial
    dsimp only at h; rw [show encodeDBQuery (emptyAdjDB, qTwoA) = inp0 from rfl, hPrepE] at h
    exact h.2.2.2.1
  have hU : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      (E.applyUpdateStep inp0 (E.applyUpdates inp0 ops stE0).1 op).2.1 ≤ Umax :=
        fun ops op hv hl ↦ by
    have := hU₀ ops op hv hl; dsimp only at this; rw [hPrepE] at this; exact this
  set inpM := encodeOMvMatrix I.n I.M
  set B_in := inpM.baseBound
  have hn_le_B : I.n ≤ B_in := omv_baseBound_ge_n I
  have hInvSetup := omvSetup_inv
  have hEmbPrep := exec_dynEmbedProg E.prep inp0 inpM .init omvSetupState hInvSetup
  have hEmbPrep_ge := exec_dynEmbedProg_steps_ge E.prep inp0 inpM .init omvSetupState hInvSetup
  rcases hpEP : (dynEmbedProg E.prep).exec inpM omvSetupState with ⟨stAfterEP, sEP, mEP⟩
  rw [hPrepE, hpEP] at hEmbPrep hEmbPrep_ge; dsimp only at hEmbPrep hEmbPrep_ge
  rcases hEmbPrep with ⟨hInvEP, _, hfmEP, hsEP_le, hmEP_le⟩
  set stAfterN := stAfterEP.setReg 0 I.n
  have hInvAfterN := dynHostInv_setReg_low hInvEP 0 I.n (by omega : (0 : ℕ) < 10)
  have hmem10_0 : ∀ a, stAfterN.mem 10 a = 0 := fun a ↦ by
    have hne : ∀ b', (10 : ℕ) ≠ Nat.pair 15 b' := fun b' ↦ by
      have := nat_pair_ge_sq_left 15 b'; omega
    rw [show stAfterN.mem 10 a = stAfterEP.mem 10 a from rfl, hfmEP 10 a hne]
    simp [omvSetupState, RAMState.setMem_eq, RAMState.init_eq]
  set vertProg := dynEmbedUpdate E (.lit 2) (.reg 1) (.lit 0) (.lit 0)
  have hPrepE' : E.prep.exec inp0 .init = (stE0, sp0, (E.prep.exec inp0 .init).2.2) := by
    rw [hPrepE]
  obtain ⟨opsV, hvalV, hvL_V, hvE_V, hmaxA_V, hV_rest⟩ :=
    omvVertPhase_spec E hApprox I Umax sp0 stE0 stAfterN hPrepE' hU hInvAfterN
      (by simp [stAfterN]) hmem10_0 (2 * I.n + 1) le_rfl
  rcases hpV_all : RAMProg.execFor 1 (vertProg.exec inpM) (2 * I.n + 1) 0 stAfterN with
    ⟨stV, sV, mV⟩
  rw [hpV_all] at hV_rest; dsimp only at hV_rest
  obtain ⟨hInvV, hr0V, hm10V, huttV, hsV_le, hmV_le⟩ := hV_rest
  set edgeRow := RAMProg.forRange 2 (.reg 0) (omvEdgeBody E)
  obtain ⟨ops0, hval0, hvL0, hvE0, hmaxA0, hO_rest⟩ :=
    omvEdgeOuter_spec E hApprox I Umax sp0 sV stE0 stV opsV hPrepE' hU
      hvalV hvL_V hvE_V hmaxA_V hInvV hr0V hm10V huttV I.n le_rfl
  rcases hpO_all : RAMProg.execFor 1 (edgeRow.exec inpM) I.n 0 stV with ⟨stP, sO, mO⟩
  rw [hpO_all] at hO_rest; dsimp only at hO_rest
  obtain ⟨hInvP, hr0P, hm10P, huttP, hsO_le, hmO_le⟩ := hO_rest
  have huttP' : E.updatesTotalTime inp0 ops0 stE0 ≤ sV + sO := huttP
  obtain ⟨sI, mTot, hPrepEq, hsI_ge, hsI_le, hmTot_le⟩ :=
    omvPrepExec_combine E I.n I.M stAfterEP stV stP sEP mEP sV mV sO mO
      hpEP hpV_all hr0V hpO_all
  have hIsOMv0 : IsOMvGraphDB I.n I.M (fun _ ↦ false)
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops0) :=
    ⟨hvL0, fun e ↦ by
      rw [hvE0]; constructor
      · rintro ⟨i, j, _, he, hM⟩; exact Or.inl ⟨i, j, he, hM⟩
      · rintro (⟨i, j, he, hM⟩ | ⟨_, _, hf⟩)
        · exact ⟨i, j, i.isLt, he, hM⟩
        · exact absurd hf Bool.false_ne_true⟩
  rw [hPrepEq]; dsimp only
  set sTot := sI + (sEP + (1 + ((3 + sV) + (1 + sO))))
  set Wp := (B_in + sTot + 2) ^ (6 * E.wExp + 4)
  have h15_s : 15 ≤ sTot := by omega
  have hsp0_s : sp0 ≤ sTot := by omega
  have hZ_ge : 1 ≤ B_in + sTot + 2 := by omega
  have hmEP_W : mEP ≤ Wp := by
    have h1 := hmEP_le.trans (Nat.pow_le_pow_left (Nat.add_le_add_right
      (max_le_max_right _ (max_le_max_left _ hmp0_wb)) 2) 2)
    have h2 := omv_wordBound_helper E.wExp B_in sTot 0 0 inp0.baseBound (1 + sp0) E.hwExp
      h15_s (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)
    exact h1.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right (max_le
      ((max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans
        (le_max_left _ _))
      ((by omega : inp0.baseBound + 1 ≤ 13).trans (le_max_right _ _))) 2) 2).trans h2)
  have hZ2_W : I.n * I.n + 2 * I.n + 2 ≤ Wp := by
    have : I.n * I.n + 2 * I.n + 2 ≤ (B_in + sTot + 2) ^ 2 := by nlinarith
    exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hmV_W : mV ≤ Wp := by
    refine hmV_le.trans (max_le ((by omega : 2 * I.n + 1 ≤ I.n * I.n + 2 * I.n + 2).trans
      hZ2_W) ?_)
    have h2 := omv_wordBound_helper E.wExp B_in sTot 0 0 (max inp0.baseBound (2 * I.n))
      ((1 + sp0) + sV) E.hwExp h15_s (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right (max_le
      ((max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans
        (le_max_left _ _))
      ((by omega : inp0.baseBound + 1 ≤ 13).trans (le_max_right _ _))) 2) 2).trans h2
  have hmO_W : mO ≤ Wp := by
    refine hmO_le.trans (max_le hZ2_W ?_)
    have h2 := omv_wordBound_helper E.wExp B_in sTot 0 0 (max inp0.baseBound (2 * I.n))
      ((1 + sp0) + (sV + sO)) E.hwExp h15_s (by omega) (by omega) (Nat.zero_le _)
      (Nat.zero_le _)
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right (max_le
      ((max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans
        (le_max_left _ _))
      ((by omega : inp0.baseBound + 1 ≤ 13).trans (le_max_right _ _))) 2) 2).trans h2
  rw [hPrepE]; dsimp only
  refine ⟨ops0, hval0, hIsOMv0, hmaxA0, hInvP, hr0P, hm10P, by omega,
    by dsimp only [sTot]; omega, by dsimp only [sTot]; omega, ?_⟩
  refine hmTot_le.trans ?_
  have h15_W : 15 ≤ Wp := (by omega : 15 ≤ B_in + sTot + 2).trans
    (by simpa using Nat.pow_le_pow_right hZ_ge (show 1 ≤ 6 * E.wExp + 4 by omega))
  exact max_le (max_le h15_W ((by omega : 2 * I.n + 2 ≤ I.n * I.n + 2 * I.n + 2).trans hZ2_W))
    (max_le hmEP_W (max_le hmV_W hmO_W))

end

end Papers.arxiv_2101_01945

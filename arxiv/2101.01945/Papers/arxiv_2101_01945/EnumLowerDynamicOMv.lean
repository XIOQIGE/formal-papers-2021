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

public import Papers.arxiv_2101_01945.EnumLowerDynamicOMvPrep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 & Section 7.2 (`OMv` Lower Bounds for Dynamic (Approximate) Enumeration)

Combines `omvOfDynEnum_prep_spec` with the `n`-round online query induction to prove:
- `omvOfDynEnum_spec`: correctness, word-boundedness, and step complexity of `omvOfDynEnum E`.
- `approxOMvLowerBound` (**Theorem 7.6, Point 1**): under `OMvHypothesis`, no dynamic
  approximate RPQ enumerator has arbitrary preprocessing, `O(|V_D|^{1-ε} f(|q|))` updates,
  and `O(|V_D|^{1-ε} f(|q|))` delay for any `ε > 0`.
- `enumOMvLowerBound` (**Theorem 6.3, Point 1**): immediate corollary via
  `RAMDynamicEnumerator.EnumeratesDynamic.toApprox`.
-/

namespace Papers.arxiv_2101_01945

public section

private def omvFlipBody (E : RAMDynamicEnumerator) : RAMProg := RAMProg.seqList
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
        .skip) ]

private def omvMarkBody : RAMProg := RAMProg.seqList
  [ .load 2 (.lit 4) (.reg 1)
  , .store (.lit 11) (.reg 2) (.lit 1) ]

private theorem omvDynHostInv_setReg123 {inp0 : RAMInput} {stE stF : RAMState}
    (hInv : DynHostInv inp0 stE stF) (v1 v2 v3 : ℕ) :
    DynHostInv inp0 stE (((stF.setReg 1 v1).setReg 2 v2).setReg 3 v3) := by
  refine ⟨by simp [hInv.1],
    fun b ↦ by
      rw [RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg_eq]; split_ifs <;> omega),
        RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg_eq]; split_ifs <;> omega),
        RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg_eq]; split_ifs <;> omega)]
      exact hInv.2.1 b,
    fun b hb ↦ by
      rw [RAMState.setReg_regs_ne _ (by omega), RAMState.setReg_regs_ne _ (by omega),
        RAMState.setReg_regs_ne _ (by omega)]
      exact hInv.2.2.1 b hb,
    by simp [hInv.2.2.2.1],
    fun b a ↦ by
      rw [RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg_eq]; split_ifs <;> omega),
        RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg_eq]; split_ifs <;> omega),
        RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg_eq]; split_ifs <;> omega)]
      exact hInv.2.2.2.2.1 b a,
    fun r ↦ by
      simp [show (40 + r : ℕ) ≠ 3 by omega, show (40 + r : ℕ) ≠ 2 by omega,
        show (40 + r : ℕ) ≠ 1 by omega, hInv.2.2.2.2.2.1 r],
    hInv.2.2.2.2.2.2⟩

private theorem omvDynHostInv_setMem10 {inp0 : RAMInput} {stE stF : RAMState}
    (hInv : DynHostInv inp0 stE stF) (a v : ℕ) :
    DynHostInv inp0 stE (stF.setMem 10 a v) := by
  refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1,
    fun b addr ↦ by
      have hne10 : stF.regs (dbInBankReg b) ≠ 10 := by
        dsimp only [dbInBankReg_eq]; split_ifs with hb
        · rw [hInv.2.2.1 b hb]; omega
        · rw [hInv.2.2.2.1]; omega
      simp [RAMState.setMem_eq, hne10, hInv.2.2.2.2.1 b addr],
    hInv.2.2.2.2.2.1,
    fun b addr ↦ by
      have hge := nat_pair_ge_sq_left 15 b
      simp [RAMState.setMem_eq, show Nat.pair 15 b ≠ 10 by omega, hInv.2.2.2.2.2.2 b addr]⟩

private theorem omvFlipLoop_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (I : OMvInst) (UmaxN sp0 : ℕ) (stE0 : RAMState)
    (hPrepE : E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init =
      (stE0, sp0, (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).2.2))
    (hUn : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      (E.applyUpdateStep (encodeDBQuery (emptyAdjDB, qTwoA))
        (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops stE0).1 op).2.1 ≤ UmaxN)
    (prevV curV : Fin I.n → Bool)
    (opsK : List DBUpdateOp) (stK : RAMState) (sK : ℕ)
    (hvalK : ValidUpdateSeq emptyAdjDB.toDynGraphDB opsK)
    (hOMvK : IsOMvGraphDB I.n I.M prevV (applyUpdateSeq emptyAdjDB.toDynGraphDB opsK))
    (hmaxAK : opsMaxArg opsK ≤ 2 * I.n)
    (hInvK : DynHostInv (encodeDBQuery (emptyAdjDB, qTwoA))
      (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) opsK stE0).1 stK)
    (hr0K : stK.regs 0 = I.n)
    (hm10K : ∀ j : Fin I.n, stK.mem 10 j.val = if prevV j = true then 1 else 0)
    (huttK : (1 + sp0) + E.updatesTotalTime (encodeDBQuery (emptyAdjDB, qTwoA)) opsK stE0 ≤ sK) :
    let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
    let inpV := encodeOMvVec I.n curV
    ∀ j ≤ I.n,
      let vJ : Fin I.n → Bool := fun j' ↦ if j'.val < j then curV j' else prevV j'
      ∃ (ops : List DBUpdateOp),
        ValidUpdateSeq emptyAdjDB.toDynGraphDB ops ∧
        IsOMvGraphDB I.n I.M vJ (applyUpdateSeq emptyAdjDB.toDynGraphDB ops) ∧
        opsMaxArg ops ≤ 2 * I.n ∧
        let (stF, sF, mF) := RAMProg.execFor 1 ((omvFlipBody E).exec inpV) j 0 stK
        DynHostInv inp0 (E.applyUpdates inp0 ops stE0).1 stF ∧
        stF.regs 0 = I.n ∧
        (∀ j' : Fin I.n, stF.mem 10 j'.val = if vJ j' = true then 1 else 0) ∧
        (1 + sp0) + E.updatesTotalTime inp0 ops stE0 ≤ sK + sF ∧
        sF ≤ j * (3 * UmaxN + 20) ∧
        mF ≤ max (2 * I.n + 10) ((max (max 15
          ((max inp0.baseBound (2 * I.n) + (sK + sF) + 2) ^ E.wExp))
          (inp0.baseBound + 1) + 2) ^ 2) := by
  dsimp only
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  set inpV := encodeOMvVec I.n curV
  intro j hj
  induction j with
  | zero =>
    refine ⟨opsK, hvalK, by simpa using hOMvK, hmaxAK, hInvK, hr0K,
      fun j' ↦ by dsimp only [RAMProg.execFor_zero]; simpa using hm10K j',
      by omega, Nat.zero_le _, Nat.zero_le _⟩
  | succ j ihJ =>
    obtain ⟨ops, hval, hOMv, hmaxA, hRest⟩ := ihJ (by omega)
    rw [RAMProg.execFor_succ_right, Nat.zero_add]
    rcases hpF : RAMProg.execFor 1 ((omvFlipBody E).exec inpV) j 0 stK with ⟨stF, sF, mF⟩
    rw [hpF] at hRest; dsimp only at hRest
    dsimp only [Prod.fst, Prod.snd]
    obtain ⟨hInvF, hr0F, hm10F, huttF, hsF, hmF⟩ := hRest
    set stFj := stF.setReg 1 j
    have hrdV : inpV.read 0 j = if curV ⟨j, hj⟩ = true then 1 else 0 := by
      simp [inpV, encodeOMvVec_eq, show j < I.n by omega]
    have hldP : stF.mem 10 j = if prevV ⟨j, hj⟩ = true then 1 else 0 := by
      simpa [Nat.lt_irrefl] using hm10F ⟨j, hj⟩
    set stR23 := (stFj.setReg 2 (inpV.read 0 j)).setReg 3 (stF.mem 10 j)
    have hInvR23 := omvDynHostInv_setReg123 hInvF j (inpV.read 0 j) (stF.mem 10 j)
    have hsym0 : (Fintype.equivFin (Fin 1)).symm ⟨0, by decide⟩ = (0 : Fin 1) :=
      Subsingleton.elim _ _
    cases hC : curV ⟨j, hj⟩ <;> cases hP : prevV ⟨j, hj⟩
    · have hbe : ∃ mB, (omvFlipBody E).exec inpV stFj = (stR23, 4, mB) ∧ mB ≤ max 10 j := by
        dsimp [-ne_eq, omvFlipBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [stFj, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3), hrdV, hldP, hC, hP,
          Bool.false_eq_true, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
        refine ⟨_, Prod.ext (by simp [stR23, stFj, hrdV, hldP, hC, hP]) (Prod.ext rfl rfl), ?_⟩
        repeat' first | apply max_le | omega
      rcases hbe with ⟨mB, hbe_eq, hmB_le⟩
      rw [hbe_eq]; dsimp only
      refine ⟨ops, hval, ⟨hOMv.1, fun e ↦ ?_⟩, hmaxA, hInvR23,
        by simp [stR23, stFj, hr0F], fun j' ↦ ?_, by omega, ?_, ?_⟩
      · rw [hOMv.2]; constructor <;>
        · rintro (h1 | ⟨j', he, hv⟩)
          · exact Or.inl h1
          · refine Or.inr ⟨j', he, ?_⟩
            by_cases hjj : j'.val = j
            · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [hC, hP] at hv ⊢
            · simpa [show (j'.val < j + 1) ↔ (j'.val < j) by omega] using hv
      · simp only [stR23, stFj, RAMState.setReg_mem, hm10F j']
        by_cases hjj : j'.val = j
        · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [hC, hP]
        · simp [show (j'.val < j + 1) ↔ (j'.val < j) by omega]
      · have : (j + 1) * (3 * UmaxN + 20) = j * (3 * UmaxN + 20) + (3 * UmaxN + 20) := by ring
        omega
      · have hmF_m :=
          hmF.trans (max_le_max_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
            (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left
              (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.le_add_right sF (1 + 4)) sK) _) 2) E.wExp))) 2) 2))
        exact max_le hmF_m (max_le ((by omega : j ≤ 2 * I.n + 10).trans (le_max_left _ _))
          ((hmB_le.trans (by omega : max 10 j ≤ 2 * I.n + 10)).trans (le_max_left _ _)))
    · set op := DBUpdateOp.delEdge (I.n + j) 0 (2 * I.n)
      have hop_val : op.Valid (applyUpdateSeq emptyAdjDB.toDynGraphDB ops) := by
        refine ⟨by decide, ?_⟩
        rw [hsym0, hOMv.2]
        exact Or.inr ⟨⟨j, hj⟩, rfl, by simp [hP]⟩
      have hval' : ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) :=
        validUpdateSeq_append_singleton.mpr ⟨hval, hop_val⟩
      have hstep := exec_dynEmbedUpdate E inp0 inpV (E.applyUpdates inp0 ops stE0).1 stR23 op
        (.lit 1) (.binOp .add (.reg 0) (.reg 1)) (.lit 0) (.binOp .mul (.lit 2) (.reg 0))
        hInvR23 ⟨by intro h; omega, by intro h; omega⟩ trivial ⟨trivial, by intro h; omega⟩
        (by simp [op, stR23, stFj, hr0F])
      have hstep_ge := exec_dynEmbedUpdate_steps_ge E inp0 inpV
        (E.applyUpdates inp0 ops stE0).1 stR23 op
        (.lit 1) (.binOp .add (.reg 0) (.reg 1)) (.lit 0) (.binOp .mul (.lit 2) (.reg 0))
        hInvR23 ⟨by intro h; omega, by intro h; omega⟩ trivial ⟨trivial, by intro h; omega⟩
        (by simp [op, stR23, stFj, hr0F])
      rcases hpU : (dynEmbedUpdate E (.lit 1) (.binOp .add (.reg 0) (.reg 1)) (.lit 0)
        (.binOp .mul (.lit 2) (.reg 0))).exec inpV stR23 with ⟨stF1, sU, mU⟩
      rcases hAppE : E.applyUpdateStep inp0 (E.applyUpdates inp0 ops stE0).1 op
        with ⟨stE', tuE, mUE⟩
      rw [hpU, hAppE] at hstep hstep_ge; dsimp only at hstep hstep_ge
      obtain ⟨hInvF1, hfrF1, hfmF1, hsU_le, hmU_le⟩ := hstep
      have htuE_le : tuE ≤ UmaxN := by
        have := hUn ops op hval' (by rw [hOMv.vList_length])
        rwa [hAppE] at this
      have hAppU_eq : (E.applyUpdates inp0 (ops ++ [op]) stE0).1 = stE' := by
        rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only; rw [hAppE]
      have hMaxA' : opsMaxArg (ops ++ [op]) ≤ 2 * I.n := by
        rw [opsMaxArg_append_singleton]
        exact max_le hmaxA (by dsimp [op]; omega)
      have hWB_all := (hApprox emptyAdjDB qTwoA (ops ++ [op]) hval').2.2.2.2.1
      rw [hPrepE] at hWB_all; dsimp only at hWB_all
      have hmUE_wb :=
        E.updatesWordBounded_last inp0 inp0.baseBound (1 + sp0) ops op stE0 hWB_all
      dsimp only at hmUE_wb; rw [hAppE] at hmUE_wb; dsimp only at hmUE_wb
      set stF2 := stF1.setMem 10 j 0
      have hbe : (omvFlipBody E).exec inpV stFj =
          (stF2, 5 + sU, max (max j 0) (max (max (max 10 j) 1)
            (max 0 (max 1 (max mU (max 10 (max j 0))))))) := by
        dsimp [-ne_eq, omvFlipBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [stFj, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3), hrdV, hldP, hC, hP,
          Bool.false_eq_true, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide,
          show ((1 : ℕ) ≠ 0) = True by decide]
        rw [show ((stF.setReg 1 j).setReg 2 0).setReg 3 1 = stR23 by
          simp [stR23, stFj, hrdV, hldP, hC, hP], hpU]
        dsimp only
        rw [hfrF1 1 (by omega)]; simp only [stR23, stFj, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2)]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      rw [hbe]; dsimp only
      have hInvF2 : DynHostInv inp0 stE' stF2 := omvDynHostInv_setMem10 hInvF1 j 0
      refine ⟨ops ++ [op], hval', ⟨?_, ?_⟩, hMaxA', by rwa [hAppU_eq],
        by rw [show stF2.regs 0 = stF1.regs 0 from rfl, hfrF1 0 (by omega)]
           simp [stR23, stFj, hr0F],
        fun j' ↦ ?_, ?_, ?_, ?_⟩
      · rw [applyUpdateSeq_append_singleton, DBUpdateOp.apply_delEdge,
          dite_eq_left_of_eq_true (eq_true hop_val.1), hOMv.1]
      · intro e
        rw [applyUpdateSeq_append_singleton, DBUpdateOp.apply_delEdge,
          dite_eq_left_of_eq_true (eq_true hop_val.1)]
        simp only [Finset.mem_erase, hsym0, hOMv.2]
        constructor
        · rintro ⟨hne, h1 | ⟨j', he, hv⟩⟩
          · exact Or.inl h1
          · refine Or.inr ⟨j', he, ?_⟩
            by_cases hjj : j'.val = j
            · exfalso; exact hne (by rw [he, hjj])
            · simpa [show (j'.val < j + 1) ↔ (j'.val < j) by omega] using hv
        · rintro (h1 | ⟨j', he, hv⟩)
          · refine ⟨?_, Or.inl h1⟩
            rcases h1 with ⟨i', _, rfl, _⟩; intro heq; simp only [Prod.mk.injEq] at heq; omega
          · by_cases hjj : j'.val = j
            · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [hC] at hv
            · have hiff : (j'.val < j + 1) ↔ (j'.val < j) := by omega
              refine ⟨by rw [he]; intro heq; simp only [Prod.mk.injEq] at heq; omega,
                Or.inr ⟨j', he, by simpa [hiff] using hv⟩⟩
      · by_cases hjj : j'.val = j
        · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [stF2, RAMState.setMem_eq, hC]
        · simp only [stF2, RAMState.setMem_eq, hjj, and_false, ↓reduceIte]
          rw [hfmF1 10 j'.val (fun b' ↦ by have := nat_pair_ge_sq_left 15 b'; omega)]
          simpa [stR23, stFj, show (j'.val < j + 1) ↔ (j'.val < j) by omega] using hm10F j'
      · rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton, hAppE]; dsimp only; omega
      · have : (j + 1) * (3 * UmaxN + 20) = j * (3 * UmaxN + 20) + (3 * UmaxN + 20) := by ring
        simp only [RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp] at hsU_le; omega
      · have hmUE_le2 : mUE ≤
            (max inp0.baseBound (2 * I.n) + (sK + (sF + (1 + (5 + sU)))) + 2) ^ E.wExp :=
          hmUE_wb.trans (Nat.pow_le_pow_left (by
            have := max_le_max_left inp0.baseBound hMaxA'; omega) E.wExp)
        have hmF_m := hmF.trans (max_le_max_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right
          (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.le_add_right sF (1 + (5 + sU))) sK) _) 2) E.wExp))) 2) 2))
        have hmU_m : mU ≤ max (2 * I.n + 10) ((max (max 15
            ((max inp0.baseBound (2 * I.n) + (sK + (sF + (1 + (5 + sU)))) + 2) ^ E.wExp))
            (inp0.baseBound + 1) + 2) ^ 2) := by
          simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
            RAMExpr.eval_lit, RAMExpr.eval_reg, RAMBinOp.eval_def, stR23, stFj,
            RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1), hr0F] at hmU_le
          exact hmU_le.trans (max_le
            ((by repeat first | apply max_le | omega : _ ≤ 2 * I.n + 10).trans (le_max_left _ _))
            ((Nat.pow_le_pow_left (Nat.add_le_add_right
              (max_le_max_right _ (max_le_max_left _ hmUE_le2)) 2) 2).trans (le_max_right _ _)))
        have hS : ∀ x ≤ 2 * I.n + 10, x ≤ max (2 * I.n + 10) ((max (max 15
            ((max inp0.baseBound (2 * I.n) + (sK + (sF + (1 + (5 + sU)))) + 2) ^ E.wExp))
            (inp0.baseBound + 1) + 2) ^ 2) := fun x hx ↦ hx.trans (le_max_left _ _)
        exact max_le hmF_m (max_le (hS _ (by omega)) (max_le (max_le (hS j (by omega))
          (hS 0 (by omega))) (max_le (max_le (max_le (hS 10 (by omega)) (hS j (by omega)))
          (hS 1 (by omega))) (max_le (hS 0 (by omega)) (max_le (hS 1 (by omega))
          (max_le hmU_m (max_le (hS 10 (by omega)) (max_le (hS j (by omega))
          (hS 0 (by omega))))))))))
    · set op := DBUpdateOp.addEdge (I.n + j) 0 (2 * I.n)
      have hop_val : op.Valid (applyUpdateSeq emptyAdjDB.toDynGraphDB ops) := by
        refine ⟨by rw [hOMv.1]; simp; omega, by rw [hOMv.1]; simp, by decide, ?_⟩
        rw [hsym0, hOMv.2]
        rintro (⟨i', _, he, _⟩ | ⟨j', he, hv⟩)
        · simp only [Prod.mk.injEq] at he; omega
        · simp only [Prod.mk.injEq] at he
          have hjj : j' = ⟨j, hj⟩ := Fin.ext (by have := he.1; dsimp only; omega)
          subst hjj; simp [hP] at hv
      have hval' : ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) :=
        validUpdateSeq_append_singleton.mpr ⟨hval, hop_val⟩
      have hstep := exec_dynEmbedUpdate E inp0 inpV (E.applyUpdates inp0 ops stE0).1 stR23 op
        (.lit 0) (.binOp .add (.reg 0) (.reg 1)) (.lit 0) (.binOp .mul (.lit 2) (.reg 0))
        hInvR23 ⟨by intro h; omega, by intro h; omega⟩ trivial ⟨trivial, by intro h; omega⟩
        (by simp [op, stR23, stFj, hr0F])
      have hstep_ge := exec_dynEmbedUpdate_steps_ge E inp0 inpV
        (E.applyUpdates inp0 ops stE0).1 stR23 op
        (.lit 0) (.binOp .add (.reg 0) (.reg 1)) (.lit 0) (.binOp .mul (.lit 2) (.reg 0))
        hInvR23 ⟨by intro h; omega, by intro h; omega⟩ trivial ⟨trivial, by intro h; omega⟩
        (by simp [op, stR23, stFj, hr0F])
      rcases hpU : (dynEmbedUpdate E (.lit 0) (.binOp .add (.reg 0) (.reg 1)) (.lit 0)
        (.binOp .mul (.lit 2) (.reg 0))).exec inpV stR23 with ⟨stF1, sU, mU⟩
      rcases hAppE : E.applyUpdateStep inp0 (E.applyUpdates inp0 ops stE0).1 op
        with ⟨stE', tuE, mUE⟩
      rw [hpU, hAppE] at hstep hstep_ge; dsimp only at hstep hstep_ge
      obtain ⟨hInvF1, hfrF1, hfmF1, hsU_le, hmU_le⟩ := hstep
      have htuE_le : tuE ≤ UmaxN := by
        have := hUn ops op hval' (by rw [hOMv.vList_length])
        rwa [hAppE] at this
      have hAppU_eq : (E.applyUpdates inp0 (ops ++ [op]) stE0).1 = stE' := by
        rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only; rw [hAppE]
      have hMaxA' : opsMaxArg (ops ++ [op]) ≤ 2 * I.n := by
        rw [opsMaxArg_append_singleton]
        exact max_le hmaxA (by dsimp [op]; omega)
      have hWB_all := (hApprox emptyAdjDB qTwoA (ops ++ [op]) hval').2.2.2.2.1
      rw [hPrepE] at hWB_all; dsimp only at hWB_all
      have hmUE_wb :=
        E.updatesWordBounded_last inp0 inp0.baseBound (1 + sp0) ops op stE0 hWB_all
      dsimp only at hmUE_wb; rw [hAppE] at hmUE_wb; dsimp only at hmUE_wb
      set stF2 := stF1.setMem 10 j 1
      have hbe : (omvFlipBody E).exec inpV stFj =
          (stF2, 5 + sU, max (max j 1) (max (max (max 10 j) 0)
            (max 1 (max 0 (max mU (max 10 (max j 1))))))) := by
        dsimp [-ne_eq, omvFlipBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [stFj, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3), hrdV, hldP, hC, hP,
          Bool.false_eq_true, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide,
          show ((1 : ℕ) ≠ 0) = True by decide]
        rw [show ((stF.setReg 1 j).setReg 2 1).setReg 3 0 = stR23 by
          simp [stR23, stFj, hrdV, hldP, hC, hP], hpU]
        dsimp only
        rw [hfrF1 1 (by omega)]; simp only [stR23, stFj, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2)]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      rw [hbe]; dsimp only
      have hInvF2 : DynHostInv inp0 stE' stF2 := omvDynHostInv_setMem10 hInvF1 j 1
      refine ⟨ops ++ [op], hval', ⟨?_, ?_⟩, hMaxA', by rwa [hAppU_eq],
        by rw [show stF2.regs 0 = stF1.regs 0 from rfl, hfrF1 0 (by omega)]
           simp [stR23, stFj, hr0F],
        fun j' ↦ ?_, ?_, ?_, ?_⟩
      · rw [applyUpdateSeq_append_singleton, DBUpdateOp.apply_addEdge,
          dite_eq_left_of_eq_true (eq_true ⟨hop_val.1, hop_val.2.1, hop_val.2.2.1⟩), hOMv.1]
      · intro e
        rw [applyUpdateSeq_append_singleton, DBUpdateOp.apply_addEdge,
          dite_eq_left_of_eq_true (eq_true ⟨hop_val.1, hop_val.2.1, hop_val.2.2.1⟩)]
        simp only [Finset.mem_insert, hsym0, hOMv.2]
        constructor
        · rintro (rfl | h1 | ⟨j', he, hv⟩)
          · exact Or.inr ⟨⟨j, hj⟩, rfl, by simp [hC]⟩
          · exact Or.inl h1
          · refine Or.inr ⟨j', he, ?_⟩
            by_cases hjj : j'.val = j
            · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [hC]
            · simpa [show (j'.val < j + 1) ↔ (j'.val < j) by omega] using hv
        · rintro (h1 | ⟨j', he, hv⟩)
          · exact Or.inr (Or.inl h1)
          · by_cases hjj : j'.val = j
            · exact Or.inl (by rw [he, hjj])
            · exact Or.inr (Or.inr ⟨j', he,
                by simpa [show (j'.val < j + 1) ↔ (j'.val < j) by omega] using hv⟩)
      · by_cases hjj : j'.val = j
        · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [stF2, RAMState.setMem_eq, hC]
        · simp only [stF2, RAMState.setMem_eq, hjj, and_false, ↓reduceIte]
          rw [hfmF1 10 j'.val (fun b' ↦ by have := nat_pair_ge_sq_left 15 b'; omega)]
          simpa [stR23, stFj, show (j'.val < j + 1) ↔ (j'.val < j) by omega] using hm10F j'
      · rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton, hAppE]; dsimp only; omega
      · have : (j + 1) * (3 * UmaxN + 20) = j * (3 * UmaxN + 20) + (3 * UmaxN + 20) := by ring
        simp only [RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp] at hsU_le; omega
      · have hmUE_le2 : mUE ≤
            (max inp0.baseBound (2 * I.n) + (sK + (sF + (1 + (5 + sU)))) + 2) ^ E.wExp :=
          hmUE_wb.trans (Nat.pow_le_pow_left (by
            have := max_le_max_left inp0.baseBound hMaxA'; omega) E.wExp)
        have hmF_m := hmF.trans (max_le_max_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right
          (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.le_add_right sF (1 + (5 + sU))) sK) _) 2) E.wExp))) 2) 2))
        have hmU_m : mU ≤ max (2 * I.n + 10) ((max (max 15
            ((max inp0.baseBound (2 * I.n) + (sK + (sF + (1 + (5 + sU)))) + 2) ^ E.wExp))
            (inp0.baseBound + 1) + 2) ^ 2) := by
          simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
            RAMExpr.eval_lit, RAMExpr.eval_reg, RAMBinOp.eval_def, stR23, stFj,
            RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1), hr0F] at hmU_le
          exact hmU_le.trans (max_le
            ((by repeat first | apply max_le | omega : _ ≤ 2 * I.n + 10).trans (le_max_left _ _))
            ((Nat.pow_le_pow_left (Nat.add_le_add_right
              (max_le_max_right _ (max_le_max_left _ hmUE_le2)) 2) 2).trans (le_max_right _ _)))
        have hS : ∀ x ≤ 2 * I.n + 10, x ≤ max (2 * I.n + 10) ((max (max 15
            ((max inp0.baseBound (2 * I.n) + (sK + (sF + (1 + (5 + sU)))) + 2) ^ E.wExp))
            (inp0.baseBound + 1) + 2) ^ 2) := fun x hx ↦ hx.trans (le_max_left _ _)
        exact max_le hmF_m (max_le (hS _ (by omega)) (max_le (max_le (hS j (by omega))
          (hS 1 (by omega))) (max_le (max_le (max_le (hS 10 (by omega)) (hS j (by omega)))
          (hS 0 (by omega))) (max_le (hS 1 (by omega)) (max_le (hS 0 (by omega))
          (max_le hmU_m (max_le (hS 10 (by omega)) (max_le (hS j (by omega))
          (hS 1 (by omega))))))))))
    · have hbe : ∃ mB, (omvFlipBody E).exec inpV stFj = (stR23, 4, mB) ∧ mB ≤ max 10 j := by
        dsimp [-ne_eq, omvFlipBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [stFj, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3), hrdV, hldP, hC, hP,
          ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
        exact ⟨_, Prod.ext (by simp [stR23, stFj, hrdV, hldP, hC, hP])
          (Prod.ext rfl rfl), by repeat' first | apply max_le | omega⟩
      rcases hbe with ⟨mB, hbe_eq, hmB_le⟩
      rw [hbe_eq]; dsimp only
      refine ⟨ops, hval, ⟨hOMv.1, fun e ↦ ?_⟩, hmaxA, hInvR23,
        by simp [stR23, stFj, hr0F], fun j' ↦ ?_, by omega, ?_, ?_⟩
      · rw [hOMv.2]; constructor <;>
        · rintro (h1 | ⟨j', he, hv⟩)
          · exact Or.inl h1
          · refine Or.inr ⟨j', he, ?_⟩
            by_cases hjj : j'.val = j
            · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [hC, hP] at hv ⊢
            · simpa [show (j'.val < j + 1) ↔ (j'.val < j) by omega] using hv
      · simp only [stR23, stFj, RAMState.setReg_mem, hm10F j']
        by_cases hjj : j'.val = j
        · have : j' = ⟨j, hj⟩ := Fin.ext hjj; subst this; simp [hC, hP]
        · simp [show (j'.val < j + 1) ↔ (j'.val < j) by omega]
      · have : (j + 1) * (3 * UmaxN + 20) = j * (3 * UmaxN + 20) + (3 * UmaxN + 20) := by ring
        omega
      · have hmF_m :=
          hmF.trans (max_le_max_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
            (max_le_max_right _ (max_le_max_left _ (Nat.pow_le_pow_left
              (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.le_add_right sF (1 + 4)) sK) _) 2) E.wExp))) 2) 2))
        exact max_le hmF_m (max_le ((by omega : j ≤ 2 * I.n + 10).trans (le_max_left _ _))
          ((hmB_le.trans (by omega : max 10 j ≤ 2 * I.n + 10)).trans (le_max_left _ _)))

private theorem omvClearBank11_spec (inpV : RAMInput) (stUC : RAMState) (n : ℕ) :
    ∀ c ≤ n,
      let (stC, sC, mC) := RAMProg.execFor 1
        ((RAMProg.store (.lit 11) (.reg 1) (.lit 0)).exec inpV) c 0 stUC
      (∀ r, r ≠ 1 → stC.regs r = stUC.regs r) ∧
      (∀ b a, b ≠ 11 → stC.mem b a = stUC.mem b a) ∧
      (∀ a < c, stC.mem 11 a = 0) ∧
      sC = 2 * c ∧ mC ≤ max 11 n := by
  intro c hc
  induction c with
  | zero =>
    exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), rfl,
      Nat.zero_le _⟩
  | succ c ihC =>
    obtain ⟨hregC, hmemC, hzC, hsC, hmC⟩ := ihC (by omega)
    rw [RAMProg.execFor_succ_right, Nat.zero_add]
    rcases hpC : RAMProg.execFor 1 ((RAMProg.store (.lit 11) (.reg 1) (.lit 0)).exec inpV)
      c 0 stUC with ⟨stC, sC, mC⟩
    rw [hpC] at hregC hmemC hzC hsC hmC; dsimp only at hregC hmemC hzC hsC hmC
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self]
    refine ⟨fun r hr ↦ by simp [RAMState.setReg_regs_ne _ hr, hregC r hr],
      fun b a hb ↦ by simp [RAMState.setMem_eq, hb, hmemC b a hb],
      fun a ha ↦ by
        by_cases hac : a = c
        · subst hac; simp [RAMState.setMem_eq]
        · simp [RAMState.setMem_eq, hac, hzC a (by omega)],
      by omega,
      max_le hmC (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))⟩

private theorem omvMarkBank11_spec {n : ℕ} {M : Fin n → Fin n → Bool} {curV : Fin n → Bool}
    {DF : DynGraphDB (Fin 1)} (hOMvF : IsOMvGraphDB n M curV DF)
    (items : List (ℕ × ℕ)) (hlen : items.length ≤ n)
    (hIsAp : IsRPQApprox DF.toGraphDB qTwoA items.toFinset)
    (inpV : RAMInput) (stUC stC : RAMState)
    (hregC : ∀ r, r ≠ 1 → stC.regs r = stUC.regs r)
    (hmemC : ∀ b a, b ≠ 11 → stC.mem b a = stUC.mem b a)
    (hzC : ∀ a < n, stC.mem 11 a = 0)
    (hItemsUC : ∀ idx (hidx : idx < items.length),
      (stUC.mem 4 idx, stUC.mem 5 idx) = items[idx]'hidx) :
    ∀ (c : ℕ) (hc : c ≤ items.length),
      let (stM, sM, mM) := RAMProg.execFor 1 (omvMarkBody.exec inpV) c 0 stC
      (∀ r, r ≠ 1 → r ≠ 2 → stM.regs r = stUC.regs r) ∧
      (∀ b a, b ≠ 11 → stM.mem b a = stUC.mem b a) ∧
      (∀ i : Fin n, stM.mem 11 i.val ≠ 0 ↔
        ∃ (idx : ℕ) (hidx : idx < c), (items[idx]'(by omega)).1 = i.val) ∧
      sM = 3 * c ∧ mM ≤ max 11 n := by
  intro c hc
  induction c with
  | zero =>
    refine ⟨fun r hr1 _ ↦ hregC r hr1, hmemC, fun i ↦ by simp [hzC i.val i.isLt],
      rfl, Nat.zero_le _⟩
  | succ c ihM =>
    obtain ⟨hregM, hmemM, h11M, hsM, hmM⟩ := ihM (by omega)
    rw [RAMProg.execFor_succ_right, Nat.zero_add]
    rcases hpM : RAMProg.execFor 1 (omvMarkBody.exec inpV) c 0 stC with ⟨stM, sM, mM⟩
    rw [hpM] at hregM hmemM h11M hsM hmM; dsimp only at hregM hmemM h11M hsM hmM
    dsimp only [Prod.fst, Prod.snd]
    have h4c : stM.mem 4 c = (items[c]'hc).1 := by
      rw [hmemM 4 c (by decide)]
      exact congrArg Prod.fst (hItemsUC c hc)
    have hfst_lt : (items[c]'hc).1 < n := by
      have hmemI : items[c]'hc ∈ items.toFinset := List.mem_toFinset.mpr (List.getElem_mem hc)
      have hev := hIsAp.1 _ hmemI
      rw [hOMvF.mem_rpqEval] at hev
      rcases hev with ⟨i', hi', _⟩; omega
    dsimp [-ne_eq, omvMarkBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, h4c]
    refine ⟨fun r hr1 hr2 ↦ by
        simp only [RAMState.setReg_regs_ne _ hr2, RAMState.setReg_regs_ne _ hr1]
        exact hregM r hr1 hr2,
      fun b a hb ↦ by simp [RAMState.setMem_eq, hb, hmemM b a hb],
      fun i ↦ ?_, by omega,
      max_le hmM (max_le (by omega) (max_le (max_le (max_le (by omega) (by omega))
        (by omega)) (max_le (by omega) (max_le (by omega) (by omega)))))⟩
    simp only [RAMState.setMem_eq, RAMState.setReg_mem, true_and]
    split_ifs with heq
    · exact ⟨fun _ ↦ ⟨c, Nat.lt_succ_self c, heq.symm⟩, fun _ ↦ by decide⟩
    · rw [h11M i]
      constructor
      · rintro ⟨idx, hidx, hfeq⟩; exact ⟨idx, by omega, hfeq⟩
      · rintro ⟨idx, hidx, hfeq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · exact ⟨idx, hlt, hfeq⟩
        · exact absurd hfeq.symm heq

private theorem omvQueryExec_combine (E : RAMDynamicEnumerator) (n : ℕ)
    (inpV : RAMInput) (stK stF stUC stC stM : RAMState)
    (sFlip mFlip sUC mUC sC mC sM mM itemsLen : ℕ)
    (hr0K : stK.regs 0 = n)
    (hpFlip : RAMProg.execFor 1 ((omvFlipBody E).exec inpV) n 0 stK = (stF, sFlip, mFlip))
    (hr0F : stF.regs 0 = n)
    (hpUC : (dynEnumUndoCollect E).exec inpV (stF.setReg 19 (n + 1)) = (stUC, sUC, mUC))
    (hr0UC : stUC.regs 0 = n)
    (hpClear : RAMProg.execFor 1 ((RAMProg.store (.lit 11) (.reg 1) (.lit 0)).exec inpV) n 0 stUC =
      (stC, sC, mC))
    (hr20C : stC.regs 20 = itemsLen)
    (hpMark : RAMProg.execFor 1 (omvMarkBody.exec inpV) itemsLen 0 stC = (stM, sM, mM)) :
    (omvOfDynEnum E).query.exec inpV stK =
      (stM, (1 + sFlip) + (2 + (sUC + ((1 + sC) + (1 + sM)))),
        max (max n mFlip) (max (max (n + 1) (max n 1))
          (max mUC (max (max n mC) (max itemsLen mM))))) := by
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inpV s =
      let r1 := a.exec inpV s; let r2 := b.exec inpV r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hfor : ∀ r e b s, (RAMProg.forRange r e b).exec inpV s =
      let res := RAMProg.execFor r (b.exec inpV) (e.eval inpV s.regs) 0 s
      (res.1, 1 + e.ops + res.2.1, max (e.maxVal inpV s.regs) res.2.2) := fun _ _ _ _ ↦ rfl
  have hassign : ∀ r e s, (RAMProg.assign r e).exec inpV s =
      (s.setReg r (e.eval inpV s.regs), 1 + e.ops, e.maxVal inpV s.regs) := fun _ _ _ ↦ rfl
  have hqdef : (omvOfDynEnum E).query =
      RAMProg.seq (.forRange 1 (.reg 0) (omvFlipBody E))
        (RAMProg.seq (.assign 19 (.binOp .add (.reg 0) (.lit 1)))
          (RAMProg.seq (dynEnumUndoCollect E)
            (RAMProg.seq (.forRange 1 (.reg 0) (.store (.lit 11) (.reg 1) (.lit 0)))
              (.forRange 1 (.reg 20) omvMarkBody)))) := rfl
  rw [hqdef, hseq, hfor]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hr0K, hpFlip]; dsimp only
  rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hr0F, hseq, hpUC]; dsimp only
  rw [hseq, hfor]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hr0UC, hpClear]; dsimp only
  rw [hfor]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hr20C, hpMark]

private theorem omvRunPrefix_state_le (E : RAMDynamicEnumerator) (I : OMvInst) :
    ∀ m, let r := (omvOfDynEnum E).runPrefix I m
      (∀ reg, r.1.regs reg ≤ r.2.2) ∧ (∀ b a, r.1.mem b a ≤ r.2.2) := by
  intro m
  induction m with
  | zero =>
    have h := RAMProg.state_le_max_exec (omvOfDynEnum E).prep (encodeOMvMatrix I.n I.M) .init 0
      (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    simpa [RAMOnlineOMv.runPrefix_zero, RAMOnlineOMv.runPrefix_succ] using h
  | succ m ihM =>
    dsimp only [RAMOnlineOMv.runPrefix_zero, RAMOnlineOMv.runPrefix_succ]
    split_ifs with hlt
    · exact RAMProg.state_le_max_exec (omvOfDynEnum E).query
        (encodeOMvVec I.n (I.vs ⟨m, hlt⟩)) ((omvOfDynEnum E).runPrefix I m).1
        ((omvOfDynEnum E).runPrefix I m).2.2 ihM.1 ihM.2
    · exact ihM

private theorem omvRound_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (I : OMvInst) (UmaxN DmaxN : ℕ) (stE0 : RAMState) (sp0 : ℕ)
    (hPrepE : E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init =
      (stE0, sp0, (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).2.2))
    (hUn : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      (E.applyUpdateStep (encodeDBQuery (emptyAdjDB, qTwoA))
        (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops stE0).1 op).2.1 ≤ UmaxN)
    (hDn : ∀ (ops : List DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB ops →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
      let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
      let D' := applyUpdateSeq emptyAdjDB.toDynGraphDB ops
      (E.runEnumFrom inp0 ((rpqEvalFinset D'.toGraphDB qTwoA).card + 1)
        (E.applyUpdates inp0 ops stE0).1).2.1 ≤ DmaxN)
    (hPrefix_steps_mono : ∀ k ≤ I.n, ((omvOfDynEnum E).runPrefix I k).2.1 ≤
      (omvOfDynEnum E).totalTime I)
    (ops0 : List DBUpdateOp) (hval0 : ValidUpdateSeq emptyAdjDB.toDynGraphDB ops0)
    (hIsOMv0 : IsOMvGraphDB I.n I.M (fun _ ↦ false)
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops0))
    (hmaxA0 : opsMaxArg ops0 ≤ 2 * I.n)
    (hInvP : DynHostInv (encodeDBQuery (emptyAdjDB, qTwoA))
      (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops0 stE0).1
      ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).1)
    (hr0P : ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).1.regs 0 = I.n)
    (hm10P : ∀ a, ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).1.mem 10 a = 0)
    (huttP : (1 + sp0) + E.updatesTotalTime (encodeDBQuery (emptyAdjDB, qTwoA)) ops0 stE0 ≤
      ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).2.1)
    (h15P : 15 + sp0 ≤ ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).2.1)
    (hmP_le : ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).2.2 ≤
      ((encodeOMvMatrix I.n I.M).baseBound +
        ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).2.1 + 2) ^
        (6 * E.wExp + 4)) :
    let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
    let T_tot := (omvOfDynEnum E).totalTime I
    let sP := ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).2.1
    let W := ((encodeOMvMatrix I.n I.M).baseBound + T_tot + 2) ^ (6 * E.wExp + 4)
    ∀ (k : ℕ) (hk : k ≤ I.n),
      let r := (omvOfDynEnum E).runPrefix I k
      let prevV : Fin I.n → Bool := fun j ↦ if h0 : k = 0 then false else I.vs ⟨k - 1, by omega⟩ j
      ∃ (ops : List DBUpdateOp),
        ValidUpdateSeq emptyAdjDB.toDynGraphDB ops ∧
        IsOMvGraphDB I.n I.M prevV (applyUpdateSeq emptyAdjDB.toDynGraphDB ops) ∧
        opsMaxArg ops ≤ 2 * I.n ∧
        DynHostInv inp0 (E.applyUpdates inp0 ops stE0).1 r.1 ∧
        r.1.regs 0 = I.n ∧
        (∀ j : Fin I.n, r.1.mem 10 j.val = if prevV j = true then 1 else 0) ∧
        (1 + sp0) + E.updatesTotalTime inp0 ops stE0 ≤ r.2.1 ∧
        r.2.1 ≤ sP +
          k * (I.n * (3 * UmaxN + 20) + 2 * dynEnumSaveCount E + 120 * (I.n + 2) * DmaxN +
            12 * I.n + 50) ∧
        r.2.2 ≤ W ∧
        (∀ (t : Fin I.n), t.val < k → ∀ i : Fin I.n,
          (((omvOfDynEnum E).runPrefix I (t.val + 1)).1.mem 11 i.val ≠ 0) ↔
            ∃ j : Fin I.n, I.M i j = true ∧ I.vs t j = true) := by
  dsimp only
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  set inpM := encodeOMvMatrix I.n I.M
  set B_in := inpM.baseBound
  set T_tot := (omvOfDynEnum E).totalTime I
  set sP := ((omvOfDynEnum E).prep.exec inpM .init).2.1
  set W := (B_in + T_tot + 2) ^ (6 * E.wExp + 4)
  have hn_le_B : I.n ≤ B_in := omv_baseBound_ge_n I
  have hbb0 : inp0.baseBound ≤ 12 := encodeDBQuery_empty_qTwoA_spec.2.2.2.2.2.2.2.2.2.2
  have h0_T : sP ≤ T_tot := hPrefix_steps_mono 0 (Nat.zero_le _)
  have h15_T : 15 ≤ T_tot := by omega
  have hsp0_T : sp0 ≤ T_tot := by omega
  have hSmall_W : ∀ x ≤ 3 * (I.n + 2) * T_tot + 27, x ≤ W := fun x hx ↦ by
    have hsq : 3 * (I.n + 2) * T_tot + 27 ≤ (B_in + T_tot + 2) ^ 3 := by
      have hZ2 : 3 * (B_in + T_tot + 2) ≤ (B_in + T_tot + 2) * (B_in + T_tot + 2) := by
        nlinarith only [h15_T]
      have h1 : (I.n + 2) * T_tot ≤ (B_in + T_tot + 2) * (B_in + T_tot + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : (B_in + T_tot + 2) ^ 3 =
          (B_in + T_tot + 2) * (B_in + T_tot + 2) * (B_in + T_tot + 2) := by ring
      nlinarith only [hZ2, h1, h3, h15_T]
    exact (hx.trans hsq).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3nT : I.n + T_tot ≤ 3 * (I.n + 2) * T_tot := by nlinarith only [h15_T]
  intro k hk
  induction k with
  | zero =>
    simp only [RAMOnlineOMv.runPrefix_zero, RAMOnlineOMv.runPrefix_succ]
    refine ⟨ops0, hval0, hIsOMv0, hmaxA0, hInvP, hr0P,
      fun j ↦ by simp [show ((omvOfDynEnum E).prep.exec (encodeOMvMatrix I.n I.M) .init).1.mem
        10 j.val = 0 from hm10P j.val],
      huttP, by simp only [zero_mul, add_zero]; exact le_rfl,
      hmP_le.trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add_left h0_T B_in) 2) _),
      fun t ht ↦ by omega⟩
  | succ k ih =>
    obtain ⟨opsK, hvalK, hOMvK, hmaxAK, hInvK, hr0K, hm10K, huttK, hsK_le, hmK_le, hPrevAns⟩ :=
      ih (by omega)
    set prevV : Fin I.n → Bool := fun j ↦ if hk0 : k = 0 then false else I.vs ⟨k - 1, by omega⟩ j
    set curV : Fin I.n → Bool := I.vs ⟨k, hk⟩
    set inpV := encodeOMvVec I.n curV
    rcases hPrefK : (omvOfDynEnum E).runPrefix I k with ⟨stK, sK, mK⟩
    rw [hPrefK] at hInvK hr0K hm10K huttK hsK_le hmK_le
    dsimp only at hInvK hr0K hm10K huttK hsK_le hmK_le
    obtain ⟨opsF, hvalF, hOMvF, hmaxAF, hFlipRest⟩ :=
      omvFlipLoop_spec E hApprox I UmaxN sp0 stE0 hPrepE hUn prevV curV opsK stK sK
        hvalK hOMvK hmaxAK hInvK hr0K hm10K huttK I.n le_rfl
    rcases hpFlip : RAMProg.execFor 1 ((omvFlipBody E).exec inpV) I.n 0 stK with
      ⟨stF, sFlip, mFlip⟩
    rw [hpFlip] at hFlipRest; dsimp only at hFlipRest
    obtain ⟨hInvF, hr0F, hm10F, huttF, hsFlip_le, hmFlip_le⟩ := hFlipRest
    have hInvF' : DynHostInv inp0 (E.applyUpdates inp0 opsF stE0).1 stF := hInvF
    have huttF' : (1 + sp0) + E.updatesTotalTime inp0 opsF stE0 ≤ sK + sFlip := huttF
    have hmFlip_le' : mFlip ≤ max (2 * I.n + 10) ((max (max 15
        ((max inp0.baseBound (2 * I.n) + (sK + sFlip) + 2) ^ E.wExp))
        (inp0.baseBound + 1) + 2) ^ 2) := hmFlip_le
    set stFuel := stF.setReg 19 (I.n + 1)
    have hInvFuel : DynHostInv inp0 (E.applyUpdates inp0 opsF stE0).1 stFuel := by
      refine ⟨by simp [stFuel, hInvF'.1],
        fun b ↦ by
          dsimp only [stFuel]
          rw [RAMState.setReg_regs_ne _ (by dsimp only [dbLenReg_eq]; split_ifs <;> omega)]
          exact hInvF'.2.1 b,
        fun b hb ↦ by
          dsimp only [stFuel]
          rw [RAMState.setReg_regs_ne _ (by omega)]
          exact hInvF'.2.2.1 b hb,
        by simp [stFuel, hInvF'.2.2.2.1],
        fun b a ↦ by
          dsimp only [stFuel]
          rw [RAMState.setReg_regs_ne _ (by dsimp only [dbInBankReg_eq]; split_ifs <;> omega)]
          exact hInvF'.2.2.2.2.1 b a,
        fun r ↦ by simp [stFuel, show (40 + r : ℕ) ≠ 19 by omega, hInvF'.2.2.2.2.2.1 r],
        hInvF'.2.2.2.2.2.2⟩
    have hstK_bd : (∀ r, stK.regs r ≤ mK) ∧ (∀ b a, stK.mem b a ≤ mK) := by
      simpa [hPrefK] using omvRunPrefix_state_le E I k
    have hstF_bd : (∀ r, stF.regs r ≤ max mK (max I.n mFlip)) ∧
        (∀ b a, stF.mem b a ≤ max mK (max I.n mFlip)) := by
      have h := RAMProg.state_le_max_exec (.forRange 1 (.reg 0) (omvFlipBody E)) inpV stK mK
        hstK_bd.1 hstK_bd.2
      have hex : (RAMProg.forRange 1 (.reg 0) (omvFlipBody E)).exec inpV stK =
          (stF, 1 + sFlip, max I.n mFlip) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [hr0K, hpFlip]
      rw [hex] at h; exact h
    set DF := applyUpdateSeq emptyAdjDB.toDynGraphDB opsF
    set stEF := (E.applyUpdates inp0 opsF stE0).1
    set cardF := (rpqEvalFinset DF.toGraphDB qTwoA).card
    have hcardF_le : cardF ≤ I.n := hOMvF.card_rpqEvalFinset_le
    have hAp := hApprox emptyAdjDB qTwoA opsF hvalF
    dsimp only at hAp
    rw [show encodeDBQuery (emptyAdjDB, qTwoA) = inp0 from rfl, hPrepE] at hAp
    dsimp only at hAp
    rw [show (E.applyUpdates inp0 opsF stE0).1 = stEF from rfl,
      show (rpqEvalFinset (applyUpdateSeq emptyAdjDB.toDynGraphDB opsF).toGraphDB qTwoA).card =
        cardF from rfl] at hAp
    rcases hRunF : E.runEnumFrom inp0 (cardF + 1) stEF with ⟨items, dMax, mTrace, done⟩
    rw [hRunF] at hAp; dsimp only at hAp
    obtain ⟨hdone, hnd, hIsAp, _, _, hmi_wb, htwb⟩ := hAp
    have hRunEq : E.runEnumFrom inp0 (I.n + 1) stEF = (items, dMax, mTrace, true) := by
      rcases hIE : E.enumInit.exec inp0 stEF with ⟨stI, si, mi⟩
      rcases hGE : RAMDynamicEnumerator.runEnumFrom.go E inp0 (cardF + 1) stI with
        ⟨it', dt', mt', dn'⟩
      dsimp only [RAMDynamicEnumerator.runEnumFrom_eq] at hRunF ⊢
      rw [hIE] at hRunF ⊢; dsimp only at hRunF ⊢
      rw [hGE] at hRunF; dsimp only at hRunF
      rcases Prod.mk.inj hRunF with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
      rw [runEnumFrom_go_eq_of_le E inp0 (by omega : cardF + 1 ≤ I.n + 1)
        (by rw [hGE]; exact hdone), hGE, hdone]
    have htwb_n : E.EnumTraceWordBounded inp0 (max inp0.baseBound (opsMaxArg opsF)) (I.n + 1)
        (((1 + sp0) + E.updatesTotalTime inp0 opsF stE0) + (E.enumInit.exec inp0 stEF).2.1)
        (E.enumInit.exec inp0 stEF).1 := by
      rcases hIE : E.enumInit.exec inp0 stEF with ⟨stI, si, mi⟩
      rw [hIE] at htwb; dsimp only at htwb ⊢
      have hdn' : (RAMDynamicEnumerator.runEnumFrom.go E inp0 (cardF + 1) stI).2.2.2 =
        true := by
        dsimp only [RAMDynamicEnumerator.runEnumFrom_eq] at hRunF
        rw [hIE] at hRunF; dsimp only at hRunF
        rcases hGE : RAMDynamicEnumerator.runEnumFrom.go E inp0 (cardF + 1) stI with
          ⟨_, _, _, dn⟩
        rw [hGE] at hRunF
        exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hRunF).2).2).2.trans hdone
      exact enumTraceWordBounded_of_le E inp0 _ (by omega : cardF + 1 ≤ I.n + 1) hdn' htwb
    have hUC := exec_dynEnumUndoCollect E inp0 inpV stEF stFuel
      (max inp0.baseBound (opsMaxArg opsF))
      ((1 + sp0) + E.updatesTotalTime inp0 opsF stE0)
      (I.n + 1) (max mK (max I.n mFlip))
      hInvFuel (by simp [stFuel]) (le_max_left _ _)
      (fun b _ _ _ a ↦ hstF_bd.2 b a)
      (fun r ↦ by rw [← hInvF'.2.2.2.2.2.1 r]; exact hstF_bd.1 (40 + r))
      (fun b a ↦ by rw [← hInvF'.2.2.2.2.2.2 b a]; exact hstF_bd.2 (Nat.pair 15 b) a)
      hmi_wb htwb_n (by rw [hRunEq])
    have hUC_ge := dynEnumUndoCollect_steps_ge E inp0 inpV stEF stFuel (I.n + 1)
      (max mK (max I.n mFlip)) hInvFuel (by simp [stFuel])
      (fun b _ _ _ a ↦ hstF_bd.2 b a)
      (fun r ↦ by rw [← hInvF'.2.2.2.2.2.1 r]; exact hstF_bd.1 (40 + r))
    rcases hpUC : (dynEnumUndoCollect E).exec inpV stFuel with ⟨stUC, sUC, mUC⟩
    rw [hRunEq, hpUC] at hUC hUC_ge; dsimp only at hUC hUC_ge
    obtain ⟨hInvUC, hfrUC, hfmUC, hr20UC, hItemsUC, hsUC_le, hmUC_le⟩ := hUC
    have hdMax_le : dMax ≤ DmaxN := by
      have h := hDn opsF hvalF (by rw [hOMvF.vList_length])
      dsimp only at h
      rw [show (E.applyUpdates inp0 opsF stE0).1 = stEF from rfl,
        show (rpqEvalFinset
          (applyUpdateSeq emptyAdjDB.toDynGraphDB opsF).toGraphDB qTwoA).card =
          cardF from rfl, hRunF] at h
      exact h
    have hlen_items : items.length ≤ I.n := by
      have hsub : items.toFinset ⊆ rpqEvalFinset DF.toGraphDB qTwoA := by
        intro x hx; rw [mem_rpqEvalFinset_iff]; exact hIsAp.1 x hx
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at hcard
      exact hcard.trans hcardF_le
    have hC_n := omvClearBank11_spec inpV stUC I.n I.n le_rfl
    rcases hpClear : RAMProg.execFor 1
      ((RAMProg.store (.lit 11) (.reg 1) (.lit 0)).exec inpV) I.n 0 stUC with ⟨stC, sC, mC⟩
    rw [hpClear] at hC_n; dsimp only at hC_n
    obtain ⟨hregC, hmemC, hzC, hsC, hmC⟩ := hC_n
    have hM_all := omvMarkBank11_spec hOMvF items hlen_items hIsAp inpV stUC stC hregC hmemC hzC
      hItemsUC items.length le_rfl
    rcases hpMark : RAMProg.execFor 1 (omvMarkBody.exec inpV) items.length 0 stC with
      ⟨stM, sM, mM⟩
    rw [hpMark] at hM_all; dsimp only at hM_all
    obtain ⟨hregM, hmemM, h11M, hsM, hmM⟩ := hM_all
    have hr0UC : stUC.regs 0 = I.n := by
      rw [hfrUC 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
      simp [stFuel, hr0F]
    have hr20C : stC.regs 20 = items.length := (hregC 20 (by decide)).trans hr20UC
    have hQueryExec := omvQueryExec_combine E I.n inpV stK stF stUC stC stM
      sFlip mFlip sUC mUC sC mC sM mM items.length hr0K hpFlip hr0F hpUC hr0UC hpClear hr20C hpMark
    have hPrefSucc : (omvOfDynEnum E).runPrefix I (k + 1) =
        (stM, sK + ((1 + sFlip) + (2 + (sUC + ((1 + sC) + (1 + sM))))),
          max mK (max (max I.n mFlip) (max (max (I.n + 1) (max I.n 1))
            (max mUC (max (max I.n mC) (max items.length mM)))))) := by
      rw [RAMOnlineOMv.runPrefix_succ]
      have hkn : k < I.n := hk
      simp only [hkn, ↓reduceDIte, hPrefK]
      change _ = _
      rw [show (omvOfDynEnum E).query.exec (encodeOMvVec I.n (I.vs ⟨k, hkn⟩)) stK =
        (omvOfDynEnum E).query.exec inpV stK from rfl, hQueryExec]
    have hSucc_T : sK + ((1 + sFlip) + (2 + (sUC + ((1 + sC) + (1 + sM))))) ≤ T_tot := by
      have := hPrefix_steps_mono (k + 1) hk
      rw [hPrefSucc] at this; exact this
    have hInvM : DynHostInv inp0 stEF stM := by
      refine ⟨(hregM 18 (by decide) (by decide)).trans hInvUC.1,
        fun b ↦ (hregM (dbLenReg b)
          (by dsimp only [dbLenReg_eq]; split_ifs <;> omega)
          (by dsimp only [dbLenReg_eq]; split_ifs <;> omega)).trans (hInvUC.2.1 b),
        fun b hb ↦ (hregM (14 + b) (by omega) (by omega)).trans (hInvUC.2.2.1 b hb),
        (hregM 29 (by decide) (by decide)).trans hInvUC.2.2.2.1,
        fun b a ↦ by
          rw [hregM (dbInBankReg b)
            (by dsimp only [dbInBankReg_eq]; split_ifs <;> omega)
            (by dsimp only [dbInBankReg_eq]; split_ifs <;> omega)]
          have hne11 : stUC.regs (dbInBankReg b) ≠ 11 := by
            dsimp only [dbInBankReg_eq]; split_ifs with hb
            · rw [hInvUC.2.2.1 b hb]; omega
            · rw [hInvUC.2.2.2.1]; omega
          rw [hmemM _ a hne11]; exact hInvUC.2.2.2.2.1 b a,
        fun r ↦ (hregM (40 + r) (by omega) (by omega)).trans (hInvUC.2.2.2.2.2.1 r),
        fun b a ↦ by
          have hge := nat_pair_ge_sq_left 15 b
          rw [hmemM _ a (by omega)]; exact hInvUC.2.2.2.2.2.2 b a⟩
    have hm10M : ∀ j' : Fin I.n, stM.mem 10 j'.val = if curV j' = true then 1 else 0 :=
      fun j' ↦ by
      rw [hmemM 10 j'.val (by decide),
        hfmUC 10 j'.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun b' ↦ by have := nat_pair_ge_sq_left 15 b'; omega)]
      simpa [stFuel, j'.isLt] using hm10F j'
    have hmFlip_W : mFlip ≤ W := by
      have h2n10 : 2 * I.n + 10 ≤ W := by
        have : 2 * I.n + 10 ≤ (B_in + T_tot + 2) ^ 2 := by nlinarith only [hn_le_B, h15_T]
        exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine hmFlip_le'.trans (max_le h2n10 ?_)
      have h2 := omv_wordBound_helper E.wExp B_in T_tot 0 0 (max inp0.baseBound (2 * I.n))
        (sK + sFlip) E.hwExp h15_T (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (max_le
        ((max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans
          (le_max_left _ _))
        ((by omega : inp0.baseBound + 1 ≤ 13).trans (le_max_right _ _))) 2) 2).trans h2
    have hmUC_W : mUC ≤ W := by
      have hBops_le : max inp0.baseBound (opsMaxArg opsF) ≤ 2 * B_in + 12 := by omega
      have hd_T : dMax ≤ T_tot := by omega
      have hR_T : dynEnumSaveCount E ≤ T_tot := by omega
      have hbig := omv_wordBound_helper E.wExp B_in T_tot items.length dMax
        (max inp0.baseBound (opsMaxArg opsF))
        ((1 + sp0) + E.updatesTotalTime inp0 opsF stE0)
        E.hwExp h15_T hBops_le (by omega) (by omega) hd_T
      refine hmUC_le.trans (max_le (hSmall_W 27 (by omega)) (max_le ?_ ?_))
      · refine max_le (max_le hmK_le (max_le (hSmall_W I.n (by omega)) hmFlip_W))
          (max_le (hSmall_W (dynEnumSaveCount E) (by omega))
            (max_le (hSmall_W (I.n + 1) (by omega))
              (max_le (hSmall_W (items.length + 1) (by omega)) ?_)))
        exact (Nat.pow_le_pow_left (Nat.add_le_add_right (max_le
          (le_max_left _ _) ((by omega : inp0.baseBound + 1 ≤
            13).trans (le_max_right _ _))) 2) 2).trans hbig
      · exact hSmall_W _ (by
          have : 3 * (items.length + 2) * dMax ≤ 3 * (I.n + 2) * T_tot :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) hd_T
          omega)
    have hOMvF' : IsOMvGraphDB I.n I.M curV DF := by
      convert hOMvF using 1; funext j'; simp [j'.isLt]
    have hCurAns : ∀ i : Fin I.n,
        (stM.mem 11 i.val ≠ 0) ↔ ∃ j : Fin I.n, I.M i j = true ∧ curV j = true := fun i ↦ by
      rw [h11M i, ← hOMvF'.approx_iff hIsAp i]
      constructor
      · rintro ⟨idx, hidx, hfeq⟩
        refine ⟨(items[idx]'hidx).2, List.mem_toFinset.mpr ?_⟩
        rw [← hfeq]; exact List.getElem_mem hidx
      · rintro ⟨w, hw⟩
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
        exact ⟨idx, hidx, congrArg Prod.fst heq⟩
    rw [hPrefSucc]; dsimp only
    refine ⟨opsF, hvalF, hOMvF', hmaxAF, hInvM,
      (hregM 0 (by decide) (by decide)).trans hr0UC,
      fun j' ↦ by simpa using hm10M j', by omega, ?_, ?_, ?_⟩
    · have hstep_k : (k + 1) * (I.n * (3 * UmaxN + 20) + 2 * dynEnumSaveCount E +
          120 * (I.n + 2) * DmaxN + 12 * I.n + 50) =
          k * (I.n * (3 * UmaxN + 20) + 2 * dynEnumSaveCount E +
            120 * (I.n + 2) * DmaxN + 12 * I.n + 50) +
          (I.n * (3 * UmaxN + 20) + 2 * dynEnumSaveCount E +
            120 * (I.n + 2) * DmaxN + 12 * I.n + 50) := by ring
      have h120 : 120 * (items.length + 2) * dMax ≤ 120 * (I.n + 2) * DmaxN :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 120 (by omega)) hdMax_le
      omega
    · exact max_le hmK_le (max_le (max_le (hSmall_W I.n (by omega)) hmFlip_W)
        (max_le (max_le (hSmall_W (I.n + 1) (by omega))
          (max_le (hSmall_W I.n (by omega)) (hSmall_W 1 (by omega))))
          (max_le hmUC_W (max_le (max_le (hSmall_W I.n (by omega))
            (hmC.trans (hSmall_W (max 11 I.n) (by omega))))
            (max_le (hSmall_W items.length (by omega))
              (hmM.trans (hSmall_W (max 11 I.n) (by omega))))))))
    · intro t ht i
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · exact hPrevAns t hlt i
      · have hteq : t = ⟨k, hk⟩ := Fin.ext heq
        subst hteq
        rw [hPrefSucc]; dsimp only
        exact hCurAns i

/-- Specification of `omvOfDynEnum`: given any dynamic approximate RPQ enumerator `E` with
per-size update and delay bounds `Umax, Dmax : ℕ → ℕ` on databases with `≤ 2n + 1` vertices:
1. `(omvOfDynEnum E).Solves`, and
2. For every `I : OMvInst`, `(omvOfDynEnum E).totalTime I` is bounded by
   `3 * sp₀ + 6 * (n² + 3n + 1) * Umax n + 120 * n * (n + 2) * Dmax n + 2 * n * R + 60n² + 150n +
     100`. -/
theorem omvOfDynEnum_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (Umax Dmax : ℕ → ℕ)
    (hU : ∀ (n : ℕ) (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * n + 1 →
      let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
      let st0 := (E.prep.exec inp0 .init).1
      (E.applyUpdateStep inp0 (E.applyUpdates inp0 ops st0).1 op).2.1 ≤ Umax n)
    (hD : ∀ (n : ℕ) (ops : List DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB ops →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * n + 1 →
      let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
      let st0 := (E.prep.exec inp0 .init).1
      let D' := applyUpdateSeq emptyAdjDB.toDynGraphDB ops
      (E.runEnumFrom inp0 ((rpqEvalFinset D'.toGraphDB qTwoA).card + 1)
        (E.applyUpdates inp0 ops st0).1).2.1 ≤ Dmax n) :
    (omvOfDynEnum E).Solves ∧
    ∀ I : OMvInst,
      let sp0 := (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).2.1
      let R := dynEnumSaveCount E
      (omvOfDynEnum E).totalTime I ≤
        3 * sp0 + 6 * (I.n * I.n + 3 * I.n + 1) * Umax I.n +
          120 * I.n * (I.n + 2) * Dmax I.n + 2 * I.n * R +
          60 * I.n * I.n + 150 * I.n + 100 := by
  set inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
  rcases hPrepE : E.prep.exec inp0 .init with ⟨stE0, sp0, mp0⟩
  have hMain : ∀ I : OMvInst,
      ((omvOfDynEnum E).runPrefix I I.n).2.2 ≤
        ((encodeOMvMatrix I.n I.M).baseBound + (omvOfDynEnum E).totalTime I + 2) ^
          (omvOfDynEnum E).wExp ∧
      (∀ t : Fin I.n, ∀ i : Fin I.n,
        (((omvOfDynEnum E).runPrefix I (t.val + 1)).1.mem 11 i.val ≠ 0) ↔
          ∃ j : Fin I.n, I.M i j = true ∧ I.vs t j = true) ∧
      (omvOfDynEnum E).totalTime I ≤
        3 * sp0 + 6 * (I.n * I.n + 3 * I.n + 1) * Umax I.n +
          120 * I.n * (I.n + 2) * Dmax I.n + 2 * I.n * dynEnumSaveCount E +
          60 * I.n * I.n + 150 * I.n + 100 := by
    intro I
    have hUn : ∀ (ops : List DBUpdateOp) (op : DBUpdateOp),
        ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
        (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
        (E.applyUpdateStep inp0 (E.applyUpdates inp0 ops stE0).1 op).2.1 ≤ Umax I.n :=
      fun ops op hv hl ↦ by
        have := hU I.n ops op hv hl; dsimp only at this; rw [hPrepE] at this; exact this
    have hDn : ∀ (ops : List DBUpdateOp),
        ValidUpdateSeq emptyAdjDB.toDynGraphDB ops →
        (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * I.n + 1 →
        let D' := applyUpdateSeq emptyAdjDB.toDynGraphDB ops
        (E.runEnumFrom inp0 ((rpqEvalFinset D'.toGraphDB qTwoA).card + 1)
          (E.applyUpdates inp0 ops stE0).1).2.1 ≤ Dmax I.n :=
      fun ops hv hl ↦ by
        have := hD I.n ops hv hl; dsimp only at this; rw [hPrepE] at this; exact this
    have hPrepE' : E.prep.exec inp0 .init = (stE0, sp0, (E.prep.exec inp0 .init).2.2) := by
      rw [hPrepE]
    have hPrepSpec := omvOfDynEnum_prep_spec E hApprox I (Umax I.n) (hU I.n)
    dsimp only at hPrepSpec; rw [hPrepE] at hPrepSpec; dsimp only at hPrepSpec
    obtain ⟨ops0, hval0, hIsOMv0, hmaxA0, hInvP, hr0P, hm10P, huttP, h15P, hsP_le, hmP_le⟩ :=
      hPrepSpec
    have hPrefix_steps_mono : ∀ k ≤ I.n,
        ((omvOfDynEnum E).runPrefix I k).2.1 ≤ (omvOfDynEnum E).totalTime I := by
      have hmono : ∀ a b, a ≤ b →
          ((omvOfDynEnum E).runPrefix I a).2.1 ≤ ((omvOfDynEnum E).runPrefix I b).2.1 := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih =>
          dsimp only [RAMOnlineOMv.runPrefix_zero, RAMOnlineOMv.runPrefix_succ]
          split_ifs
          · exact ih.trans (Nat.le_add_right _ _)
          · exact ih
      intro k hk
      exact (hmono k I.n hk).trans (by dsimp only [RAMOnlineOMv.totalTime_eq]; omega)
    have hRound := omvRound_spec E hApprox I (Umax I.n) (Dmax I.n) stE0 sp0 hPrepE' hUn hDn
      hPrefix_steps_mono ops0 hval0 hIsOMv0 hmaxA0 hInvP hr0P hm10P huttP h15P hmP_le I.n le_rfl
    dsimp only at hRound
    obtain ⟨_, _, _, _, _, _, _, _, hsN_le, hmN_le, hAnsAll⟩ := hRound
    refine ⟨hmN_le, fun t i ↦ hAnsAll t t.isLt i, ?_⟩
    have hmul_expand :
        (2 * I.n + 1) * (3 * Umax I.n + 6) + I.n * (I.n * (3 * Umax I.n + 15) + 2) +
          I.n * (I.n * (3 * Umax I.n + 20) + 2 * dynEnumSaveCount E +
            120 * (I.n + 2) * Dmax I.n + 12 * I.n + 50) =
        (6 * I.n * I.n + 6 * I.n + 3) * Umax I.n + 120 * I.n * (I.n + 2) * Dmax I.n +
          2 * I.n * dynEnumSaveCount E + 47 * I.n * I.n + 64 * I.n + 6 := by ring
    have h6U : (6 * I.n * I.n + 6 * I.n + 3) * Umax I.n ≤
        6 * (I.n * I.n + 3 * I.n + 1) * Umax I.n := by
      have : 6 * I.n * I.n + 6 * I.n + 3 ≤ 6 * (I.n * I.n + 3 * I.n + 1) := by nlinarith
      exact Nat.mul_le_mul_right (Umax I.n) this
    have h47 : 47 * I.n * I.n ≤ 60 * I.n * I.n := by nlinarith
    have hT_eq : (omvOfDynEnum E).totalTime I = 1 + ((omvOfDynEnum E).runPrefix I I.n).2.1 := rfl
    rw [hT_eq]
    omega
  refine ⟨fun I ↦ ⟨(hMain I).1, (hMain I).2.1⟩, fun I ↦ ?_⟩
  have := (hMain I).2.2
  simpa [hPrepE] using this

end

end Papers.arxiv_2101_01945

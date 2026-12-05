module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08537.MatMulModel

import Mathlib.Data.Set.Insert

/-!
# Augmented Matrix Multiplication MPI Process `𝒫_Π^{aug}` and Bisimulation (Section 5.2)

This module formalizes the augmented distributed process `𝒫_Π^{aug}` with auxiliary variables
`α, β, γ` from Section 5.2 (diagrams (10)–(11)) of Andrew M. Mironov, *"Verification of MPI
programs"* (`arXiv:2110.08537`), and proves its exact lockstep bisimulation (`AuxExtension`)
with the unaugmented model `matMulDP` of Section 5.1.

## Main definitions

- `managerAugSP`, `workerAugSP`, `matMulAugDP`: augmented manager `P_0` (diagram (10)) and
  augmented workers `P_1, ..., P_n` (diagram (11)) with `α, β, γ`.
- `MatMulAugStep`: explicit 11-case transition characterization for `matMulAugDP`.

## Main results

- `matMulAugDP_isInitial_iff`, `matMulAugDP_isTerminal_iff`, `matMulAugDP_unlabelledTr_iff`.
- `matMul_auxExtension`: lockstep auxiliary-variable bisimulation between `matMulDP` and
  `matMulAugDP` (Section 4.4).
-/

public section

namespace Papers.arxiv_2110_08537

universe u

section AugDef

variable (R : Type u) [Semiring R] (L M n : ℕ)

/-- Augmented manager edge `0 → 0` (diagram (10)). -/
def edgeM00Aug : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨0⟩
  dst := ⟨0⟩
  action := {
    elems := [
      .guard (mmLe R L M n (.var .varI) (mmMin R L M n (.var .varn) (.var .varN))),
      .send (mmChan R L M n (.var .varI))
        (mmMsgW R L M n (mmRowA R L M n (.var .varI)) (mmNat R L M n 0) (.var .varI)),
      .assign (.var .varAlpha) (mmInsert R L M n (.var .varAlpha) (.var .varI)),
      .assign (.var .varI) (mmSucc R L M n (.var .varI))
    ]
    comm_le_one := by simp
  }

/-- Augmented manager edge `1 → 2` (diagram (10)). -/
def edgeM12Aug : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨1⟩
  dst := ⟨2⟩
  action := {
    elems := [
      .guard (mmLt R L M n (.var .varK) (.var .varN)),
      .recv (mmChan R L M n (mmNat R L M n 0)) (patRecvC R L M n),
      .assign (.var .varGamma) (mmInsert R L M n (.var .varGamma) (.var .varJ)),
      .assign (.var .varK) (mmSucc R L M n (.var .varK))
    ]
    comm_le_one := by simp
  }

/-- Augmented manager edge `2 → 1` when `i ≤ N` (diagram (10)). -/
def edgeM21LeAug : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨2⟩
  dst := ⟨1⟩
  action := {
    elems := [
      .guard (mmLe R L M n (.var .varI) (.var .varN)),
      .send (mmChan R L M n (.var .varP))
        (mmMsgW R L M n (mmRowA R L M n (.var .varI)) (mmNat R L M n 0) (.var .varI)),
      .assign (.var .varAlpha) (mmInsert R L M n (.var .varAlpha) (.var .varP)),
      .assign (.var .varI) (mmSucc R L M n (.var .varI))
    ]
    comm_le_one := by simp
  }

/-- Augmented worker `r` edge `0 → 1` (diagram (11)). -/
def edgeW01Aug (r : Fin n) : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 3)) where
  src := ⟨0⟩
  dst := ⟨1⟩
  action := {
    elems := [
      .recv (mmChan R L M n (mmNat R L M n (r.val + 1))) (patRecvW R L M n r),
      .assign (.var .varBeta) (mmInsert R L M n (.var .varBeta) (.var (.varJW r))),
      .assign (.var .varAlpha) (mmErase R L M n (.var .varAlpha) (mmNat R L M n (r.val + 1)))
    ]
    comm_le_one := by simp
  }

/-- Augmented worker `r` edge `1 → 0` (diagram (11)). -/
def edgeW10Aug (r : Fin n) : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 3)) where
  src := ⟨1⟩
  dst := ⟨0⟩
  action := {
    elems := [
      .guard (mmNe R L M n (.var (.varJW r)) (mmNat R L M n 0)),
      .send (mmChan R L M n (mmNat R L M n 0))
        (mmMsgM R L M n (mmVecMul R L M n (.var (.varY r)))
          (mmNat R L M n (r.val + 1)) (.var (.varJW r))),
      .assign (.var .varBeta) (mmErase R L M n (.var .varBeta) (.var (.varJW r)))
    ]
    comm_le_one := by simp
  }

/-- Augmented manager sequential process `P_0` (Section 5.2, diagram (10)). -/
def managerAugSP : SeqProcess (matMulSig R L M n) where
  nodeTy := .node0
  initNode := ⟨0⟩
  atVar := .varAt0
  edges := {edgeM00Aug R L M n, edgeM01 R L M n, edgeM12Aug R L M n, edgeM21Gt R L M n,
            edgeM21LeAug R L M n, edgeM13 R L M n, edgeM33 R L M n, edgeM34 R L M n}
  inputVars := managerInputVars R L M n
  privVars := managerPrivVars R L M n
  atVar_mem_priv := (mem_managerPrivVars_iff R L M n _).mpr (by simp)
  disjoint_input_priv := disjoint_managerInput_managerPriv R L M n
  initCond := managerInitCond R L M n

/-- Augmented worker sequential process `P_{r+1}` (Section 5.2, diagram (11)). -/
def workerAugSP (r : Fin n) : SeqProcess (matMulSig R L M n) where
  nodeTy := .nodeW
  initNode := ⟨0⟩
  atVar := .varAtW r
  edges := {edgeW01Aug R L M n r, edgeW10Aug R L M n r, edgeW12 R L M n r}
  inputVars := workerInputVars R L M n
  privVars := workerPrivVars R L M n r
  atVar_mem_priv := (mem_workerPrivVars_iff R L M n r _).mpr (by simp)
  disjoint_input_priv := disjoint_workerInput_workerPriv R L M n r
  initCond := .val ⟨true⟩

private def augProc : Fin (n + 1) → SeqProcess (matMulSig R L M n)
  | ⟨0, _⟩ => managerAugSP R L M n
  | ⟨r + 1, hr⟩ => workerAugSP R L M n ⟨r, Nat.lt_of_succ_lt_succ hr⟩

/-- The augmented matrix multiplication distributed process `𝒫_Π^{aug}` with auxiliary variables
`α, β, γ` (Section 5.2, diagrams (10)–(11)). -/
def matMulAugDP : DistProcess (matMulSig R L M n) (Fin (n + 1)) where
  proc := augProc R L M n
  pairwise_disjoint_priv := by
    intro i j hij
    rcases i with ⟨_ | r₁, h₁⟩ <;> rcases j with ⟨_ | r₂, h₂⟩
    · exact absurd rfl hij
    · exact disjoint_managerPriv_workerPriv R L M n ⟨r₂, Nat.lt_of_succ_lt_succ h₂⟩
    · exact (disjoint_managerPriv_workerPriv R L M n ⟨r₁, Nat.lt_of_succ_lt_succ h₁⟩).symm
    · exact disjoint_workerPriv_workerPriv R L M n (fun h ↦ hij (Fin.ext (by
        have hval := congrArg Fin.val h; exact congrArg Nat.succ hval)))
  disjoint_input_priv := by
    intro i j
    rcases i with ⟨_ | r₁, h₁⟩ <;> rcases j with ⟨_ | r₂, h₂⟩
    · exact disjoint_managerInput_managerPriv R L M n
    · exact disjoint_managerInput_workerPriv R L M n ⟨r₂, Nat.lt_of_succ_lt_succ h₂⟩
    · exact disjoint_workerInput_managerPriv R L M n
    · exact disjoint_workerInput_workerPriv R L M n ⟨r₂, Nat.lt_of_succ_lt_succ h₂⟩
  auxVars := matMulAuxVars R L M n
  disjoint_input_aux := by
    intro i
    rcases i with ⟨_ | r, hr⟩
    · exact disjoint_managerInput_aux R L M n
    · exact disjoint_workerInput_aux R L M n
  disjoint_priv_aux := by
    intro i
    rcases i with ⟨_ | r, hr⟩
    · exact disjoint_managerPriv_aux R L M n
    · exact disjoint_workerPriv_aux R L M n ⟨r, Nat.lt_of_succ_lt_succ hr⟩
  auxInitCond := auxInitCond R L M n

end AugDef

/-- The auxiliary variable set of `matMulAugDP` is `matMulAuxVars`. -/
@[simp]
theorem matMulAugDP_auxVars (R : Type u) [Semiring R] (L M n : ℕ) :
    (matMulAugDP R L M n).auxVars = matMulAuxVars R L M n := by rfl

section AugLemmas

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Explicit characterization of initial states of `matMulAugDP`. -/
theorem matMulAugDP_isInitial_iff (s : MMState R L M n) :
    (matMulAugDP R L M n).IsInitial s ↔
      (∀ c, s.chan c = []) ∧
      1 ≤ nRows s ∧ iVal s = 1 ∧ kVal s = 0 ∧ lVal s = 1 ∧ nWorkersVar s = n ∧
      at0 s = 0 ∧ (∀ r : Fin n, atW s r = 0) ∧
      alpha s = ∅ ∧ beta s = ∅ ∧ gamma s = ∅ := by
  rw [DistProcess.isInitial_iff]
  constructor
  · rintro ⟨hproc, haux⟩
    have h0 := (SeqProcess.isInitial_iff _ _).mp (hproc ⟨0, Nat.zero_lt_succ n⟩)
    rcases h0 with ⟨hchan, hcond, hat0⟩
    have hcond' := (evalBool_managerInitCond_iff s.val).mp hcond
    have haux' := (evalBool_auxInitCond_iff s.val).mp haux
    refine ⟨hchan, hcond'.1, hcond'.2.1, hcond'.2.2.1, hcond'.2.2.2.1, hcond'.2.2.2.2,
      congrArg ULift.down hat0, fun r ↦ ?_, haux'.1, haux'.2.1, haux'.2.2⟩
    exact congrArg ULift.down ((SeqProcess.isInitial_iff _ _).mp
      (hproc ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)).2.2
  · rintro ⟨hchan, hN, hi, hk, hl, hn, hat0, hatW, hα, hβ, hγ⟩
    refine ⟨fun idx ↦ ?_, (evalBool_auxInitCond_iff s.val).mpr ⟨hα, hβ, hγ⟩⟩
    rw [SeqProcess.isInitial_iff]
    rcases idx with ⟨_ | r, hr⟩
    · refine ⟨hchan, (evalBool_managerInitCond_iff s.val).mpr ⟨hN, hi, hk, hl, hn⟩,
        ULift.ext hat0⟩
    · refine ⟨hchan, by simp [matMulAugDP, augProc, workerAugSP],
        ULift.ext (hatW ⟨r, Nat.lt_of_succ_lt_succ hr⟩)⟩

/-- A state of `matMulAugDP` is terminal iff `at_{P_0} = 4` and `at_{P_r} = 2` for every worker. -/
theorem matMulAugDP_isTerminal_iff (s : MMState R L M n) :
    (matMulAugDP R L M n).IsTerminal s ↔ at0 s = 4 ∧ ∀ r : Fin n, atW s r = 2 := by
  rw [DistProcess.isTerminal_iff]
  constructor
  · intro hterm
    have h0 := (SeqProcess.isTerminal_iff _ _).mp (hterm ⟨0, Nat.zero_lt_succ n⟩)
    have hat0 : at0 s = 4 := by
      have hne0 : (⟨0⟩ : ULift.{u} (Fin 5)) ≠ s.val.get .varAt0 :=
        h0 (edgeM01 R L M n) (Or.inr (Or.inl rfl))
      have hne1 : (⟨1⟩ : ULift.{u} (Fin 5)) ≠ s.val.get .varAt0 :=
        h0 (edgeM13 R L M n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hne2 : (⟨2⟩ : ULift.{u} (Fin 5)) ≠ s.val.get .varAt0 :=
        h0 (edgeM21Gt R L M n) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hne3 : (⟨3⟩ : ULift.{u} (Fin 5)) ≠ s.val.get .varAt0 :=
        h0 (edgeM34 R L M n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      rcases h : at0 s with ⟨v, hv⟩
      match v with
      | 0 => exact absurd (ULift.ext h.symm) hne0
      | 1 => exact absurd (ULift.ext h.symm) hne1
      | 2 => exact absurd (ULift.ext h.symm) hne2
      | 3 => exact absurd (ULift.ext h.symm) hne3
      | 4 => rfl
    refine ⟨hat0, fun r ↦ ?_⟩
    have hr := (SeqProcess.isTerminal_iff _ _).mp (hterm ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
    have hne0 : (⟨0⟩ : ULift.{u} (Fin 3)) ≠ s.val.get (.varAtW r) :=
      hr (edgeW01Aug R L M n r) (Or.inl rfl)
    have hne1 : (⟨1⟩ : ULift.{u} (Fin 3)) ≠ s.val.get (.varAtW r) :=
      hr (edgeW12 R L M n r) (Or.inr (Or.inr rfl))
    rcases h : atW s r with ⟨v, hv⟩
    match v with
    | 0 => exact absurd (ULift.ext h.symm) hne0
    | 1 => exact absurd (ULift.ext h.symm) hne1
    | 2 => rfl
  · rintro ⟨hat0, hatW⟩ idx
    rw [SeqProcess.isTerminal_iff]
    intro e he
    rcases idx with ⟨_ | r, hr⟩
    · intro heq
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd ((congrArg ULift.down heq).trans hat0)
          (by simp [edgeM00Aug, edgeM12Aug, edgeM21LeAug])
    · intro heq
      rcases he with rfl | rfl | rfl <;>
        exact absurd ((congrArg ULift.down heq).trans (hatW ⟨r, Nat.lt_of_succ_lt_succ hr⟩))
          (by simp [edgeW01Aug, edgeW10Aug])

/-- Explicit case classification of every transition in `matMulAugDP` (diagrams (10) and (11)). -/
inductive MatMulAugStep (s s' : MMState R L M n) : Prop where
  | m00 (hat : at0 s = 0) (hguard : iVal s ≤ min (nWorkersVar s) (nRows s))
      (hs' : s' = ((s.updateChan (.indexed (iVal s))
        (s.chan (.indexed (iVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
        |>.updateVal .varAlpha ⟨insert (iVal s) (alpha s)⟩
        |>.updateVal .varI ⟨iVal s + 1⟩
        |>.updateVal .varAt0 ⟨0⟩)) : MatMulAugStep s s'
  | m01 (hat : at0 s = 0) (hguard : iVal s > min (nWorkersVar s) (nRows s))
      (hs' : s' = s.updateVal .varAt0 ⟨1⟩) : MatMulAugStep s s'
  | m12 (hat : at0 s = 1) (hguard : kVal s < nRows s)
      (row : Fin M → R) (pNew jNew : ℕ) (rest : Queue (matMulSig R L M n))
      (hchan : s.chan (.indexed 0) = mkManagerMsg row pNew jNew :: rest)
      (hs' : s' = {
        val := (((((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
          (Function.update (rowC s) jNew row)).update .varGamma ⟨insert jNew (gamma s)⟩).update
          .varK ⟨kVal s + 1⟩).update .varAt0 ⟨2⟩
        chan := Function.update s.chan (.indexed 0) rest
      }) : MatMulAugStep s s'
  | m21Gt (hat : at0 s = 2) (hguard : iVal s > nRows s)
      (hs' : s' = s.updateVal .varAt0 ⟨1⟩) : MatMulAugStep s s'
  | m21Le (hat : at0 s = 2) (hguard : iVal s ≤ nRows s)
      (hs' : s' = ((s.updateChan (.indexed (pVal s))
        (s.chan (.indexed (pVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
        |>.updateVal .varAlpha ⟨insert (pVal s) (alpha s)⟩
        |>.updateVal .varI ⟨iVal s + 1⟩
        |>.updateVal .varAt0 ⟨1⟩)) : MatMulAugStep s s'
  | m13 (hat : at0 s = 1) (hguard : kVal s ≥ nRows s)
      (hs' : s' = s.updateVal .varAt0 ⟨3⟩) : MatMulAugStep s s'
  | m33 (hat : at0 s = 3) (hguard : lVal s ≤ nWorkersVar s)
      (hs' : s' = ((s.updateChan (.indexed (lVal s))
        (s.chan (.indexed (lVal s)) ++ [mkWorkerMsg none 0 0]))
        |>.updateVal .varL ⟨lVal s + 1⟩
        |>.updateVal .varAt0 ⟨3⟩)) : MatMulAugStep s s'
  | m34 (hat : at0 s = 3) (hguard : lVal s > nWorkersVar s)
      (hs' : s' = s.updateVal .varAt0 ⟨4⟩) : MatMulAugStep s s'
  | w01 (r : Fin n) (hat : atW s r = 0)
      (yNew : Option (Fin L → R)) (jNew : ℕ) (rest : Queue (matMulSig R L M n))
      (hchan : s.chan (.indexed (r.val + 1)) = mkWorkerMsg yNew 0 jNew :: rest)
      (hs' : s' = {
        val := ((((s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩).update
          .varBeta ⟨insert jNew (beta s)⟩).update
          .varAlpha ⟨(alpha s).erase (r.val + 1)⟩).update (.varAtW r) ⟨1⟩
        chan := Function.update s.chan (.indexed (r.val + 1)) rest
      }) : MatMulAugStep s s'
  | w10 (r : Fin n) (hat : atW s r = 1) (hguard : jW s r ≠ 0)
      (hs' : s' = ((s.updateChan (.indexed 0)
        (s.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW s r) (matB s)) (r.val + 1) (jW s r)]))
        |>.updateVal .varBeta ⟨(beta s).erase (jW s r)⟩
        |>.updateVal (.varAtW r) ⟨0⟩)) : MatMulAugStep s s'
  | w12 (r : Fin n) (hat : atW s r = 1) (hguard : jW s r = 0)
      (hs' : s' = s.updateVal (.varAtW r) ⟨2⟩) : MatMulAugStep s s'

private theorem val_update_varAlpha_ne_varI (ρ : Valuation (matMulSig R L M n))
    (v : ULift.{u} (Finset ℕ)) :
    (ρ.update .varAlpha v).get .varI = ρ.get .varI := by
  rw [Valuation.update_of_ne _ _ (by simp)]

/-- Every transition `dp.lts.Tr s μ s'` of `matMulAugDP` corresponds 1-to-1 with
`MatMulAugStep s s'`. -/
theorem matMulAugDP_unlabelledTr_iff (s s' : MMState R L M n) :
    (matMulAugDP R L M n).lts.UnlabelledTr s s' ↔ MatMulAugStep s s' := by
  have hMmut : ∀ x ∈ managerPrivVars R L M n ∪ matMulAuxVars R L M n,
      x ∈ (matMulAugDP R L M n).mutVars ⟨0, Nat.zero_lt_succ n⟩ :=
    fun x h ↦ (DistProcess.mem_mutVars_iff _ _ _).mpr h
  constructor
  · rintro ⟨⟨idx, e⟩, htr⟩
    rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff] at htr
    rcases htr with ⟨he, hat, sMid, hstep, rfl⟩
    rcases idx with ⟨_ | r, hr⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Action.step_iff, edgeM00Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmLe, eval_mmMin, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, s3, ⟨⟨_, hα⟩, hch3⟩,
          s4, ⟨⟨_, hi⟩, hch4⟩, rfl⟩
        subst s1; subst s2
        apply MatMulAugStep.m00 (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hi, hα, ProcessState.updateChan_val,
            eval_mmInsert, eval_mmSucc, Term.eval_var, val_update_varAlpha_ne_varI]; rfl
        · simp only [ProcessState.updateVal_chan, hch4, hch3, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgW, eval_mmRowA, eval_mmNat, Term.eval_var]; rfl
      · simp only [Action.step_iff, edgeM01_action_elems, Action.StepList.cons_iff,
          Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGt, eval_mmMin,
          Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulAugStep.m01 (congrArg ULift.down hat) hg rfl
      · simp only [Action.step_iff, edgeM12Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_recv_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmLt, evalChan_mmChan, eval_mmNat, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, ⟨⟨row, ⟨pNew⟩, ⟨jNew⟩⟩, rest, hch, hupd, hch2⟩,
          s3, ⟨⟨_, hγ⟩, hch3⟩, s4, ⟨⟨_, hk⟩, hch4⟩, rfl⟩
        subst s1
        have hupd' := (patRecvC_updates_iff
          (hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))))
          (hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))))
          (hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))))
          s.val s2.val (row, ⟨pNew⟩, ⟨jNew⟩)).mp hupd
        have hγ2 : s2.val.get .varGamma = ⟨gamma s⟩ := by
          rw [hupd', Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
            Valuation.update_of_ne _ _ (by simp)]; rfl
        have hj2 : s2.val.get .varJ = ⟨jNew⟩ := by
          rw [hupd', Valuation.update_of_ne _ _ (by simp), Valuation.update_self]
        have hs3val : s3.val = (((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
            (Function.update (rowC s) jNew row)).update .varGamma ⟨insert jNew (gamma s)⟩ := by
          rw [hγ, eval_mmInsert, Term.eval_var, Term.eval_var, hγ2, hj2, hupd']; rfl
        have hk3 : s3.val.get .varK = ⟨kVal s⟩ := by
          rw [hs3val, Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
            Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp)]; rfl
        have hs4val : s4.val = ((((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
            (Function.update (rowC s) jNew row)).update .varGamma ⟨insert jNew (gamma s)⟩).update
            .varK ⟨kVal s + 1⟩ := by
          rw [hk, eval_mmSucc, Term.eval_var, hk3, hs3val]
        apply MatMulAugStep.m12 (congrArg ULift.down hat) hg row pNew jNew rest hch
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hs4val]; rfl
        · simp only [ProcessState.updateVal_chan, hch4, hch3, hch2]
      · simp only [Action.step_iff, edgeM21Gt_action_elems, Action.StepList.cons_iff,
          Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulAugStep.m21Gt (congrArg ULift.down hat) hg rfl
      · simp only [Action.step_iff, edgeM21LeAug, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmLe, Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, s3, ⟨⟨_, hα⟩, hch3⟩,
          s4, ⟨⟨_, hi⟩, hch4⟩, rfl⟩
        subst s1; subst s2
        apply MatMulAugStep.m21Le (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hi, hα, ProcessState.updateChan_val,
            eval_mmInsert, eval_mmSucc, Term.eval_var, val_update_varAlpha_ne_varI]; rfl
        · simp only [ProcessState.updateVal_chan, hch4, hch3, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgW, eval_mmRowA, eval_mmNat, Term.eval_var]; rfl
      · simp only [Action.step_iff, edgeM13_action_elems, Action.StepList.cons_iff,
          Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGe, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulAugStep.m13 (congrArg ULift.down hat) hg rfl
      · simp only [Action.step_iff, edgeM33_action_elems, Action.StepList.cons_iff,
          Action.StepList.nil_iff, ElemAction.step_guard_iff, ElemAction.step_send_iff,
          ElemAction.step_assign_iff, Pattern.updates_var_iff, evalBool_mmLe, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, s3, ⟨⟨_, hl⟩, hch3⟩, rfl⟩
        subst s1; subst s2
        apply MatMulAugStep.m33 (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hl, ProcessState.updateChan_val,
            eval_mmSucc, Term.eval_var]; rfl
        · simp only [ProcessState.updateVal_chan, hch3, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgW, eval_mmNat, Term.eval_var, Term.eval_val]; rfl
      · simp only [Action.step_iff, edgeM34_action_elems, Action.StepList.cons_iff,
          Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulAugStep.m34 (congrArg ULift.down hat) hg rfl
    · let rf : Fin n := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      have hWmut : ∀ x ∈ workerPrivVars R L M n rf ∪ matMulAuxVars R L M n,
          x ∈ (matMulAugDP R L M n).mutVars ⟨r + 1, hr⟩ :=
        fun x h ↦ (DistProcess.mem_mutVars_iff _ _ _).mpr h
      rcases he with rfl | rfl | rfl
      · simp only [Action.step_iff, edgeW01Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_recv_iff, ElemAction.step_assign_iff, Pattern.updates_var_iff,
          evalChan_mmChan, eval_mmNat] at hstep
        rcases hstep with ⟨s1, ⟨⟨yNew, ⟨zNew⟩, ⟨jNew⟩⟩, rest, hch, hupd, hch1⟩,
          s2, ⟨⟨_, hβ⟩, hch2⟩, s3, ⟨⟨_, hα⟩, hch3⟩, rfl⟩
        obtain ⟨rfl, hupd'⟩ := (patRecvW_updates_iff rf
          (hWmut _ (Or.inl ((mem_workerPrivVars_iff R L M n rf _).mpr (by simp))))
          (hWmut _ (Or.inl ((mem_workerPrivVars_iff R L M n rf _).mpr (by simp))))
          s.val s1.val (yNew, ⟨zNew⟩, ⟨jNew⟩)).mp hupd
        have hβ1 : s1.val.get .varBeta = ⟨beta s⟩ := by
          rw [hupd', Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp)]
          rfl
        have hj1 : s1.val.get (.varJW rf) = ⟨jNew⟩ := by
          rw [hupd', Valuation.update_self]
        have hs2val : s2.val = ((s.val.update (.varY rf) yNew).update (.varJW rf) ⟨jNew⟩).update
            .varBeta ⟨insert jNew (beta s)⟩ := by
          rw [hβ, eval_mmInsert, Term.eval_var, Term.eval_var, hβ1, hj1, hupd']
        have hα2 : s2.val.get .varAlpha = ⟨alpha s⟩ := by
          rw [hs2val, Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
            Valuation.update_of_ne _ _ (by simp)]; rfl
        have hs3val : s3.val = (((s.val.update (.varY rf) yNew).update (.varJW rf) ⟨jNew⟩).update
            .varBeta ⟨insert jNew (beta s)⟩).update .varAlpha ⟨(alpha s).erase (rf.val + 1)⟩ := by
          rw [hα, eval_mmErase, Term.eval_var, eval_mmNat, hα2, hs2val]
        apply MatMulAugStep.w01 rf (congrArg ULift.down hat) yNew jNew rest hch
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hs3val]; rfl
        · simp only [ProcessState.updateVal_chan, hch3, hch2, hch1]; rfl
      · simp only [Action.step_iff, edgeW10Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmNe, eval_mmNat, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, s3, ⟨⟨_, hβ⟩, hch3⟩, rfl⟩
        subst s1; subst s2
        apply MatMulAugStep.w10 rf (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hβ, ProcessState.updateChan_val,
            eval_mmErase, Term.eval_var]; rfl
        · simp only [ProcessState.updateVal_chan, hch3, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgM, eval_mmVecMul, eval_mmNat, Term.eval_var]; rfl
      · simp only [Action.step_iff, edgeW12_action_elems, Action.StepList.cons_iff,
          Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmEq, eval_mmNat,
          Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulAugStep.w12 rf (congrArg ULift.down hat) hg rfl
  · intro hcase
    cases hcase with
    | m00 hat hg hs' =>
      let s2 := s.updateChan (.indexed (iVal s))
        (s.chan (.indexed (iVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)])
      let s3 := s2.updateVal .varAlpha ⟨insert (iVal s) (alpha s)⟩
      let s4 := s3.updateVal .varI ⟨iVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM00Aug R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inl rfl, ULift.ext hat, s4, ?_, hs'⟩
      simp only [Action.step_iff, edgeM00Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmLe, eval_mmMin, evalChan_mmChan, eval_mmMsgW,
        eval_mmRowA, eval_mmNat, eval_mmInsert, eval_mmSucc, Term.eval_var, decide_eq_true_eq]
      refine ⟨s, ⟨hg, rfl⟩, s2, rfl,
        s3, ⟨⟨hMmut _ (Or.inr ((mem_matMulAuxVars_iff R L M n _).mpr (by simp))), rfl⟩, rfl⟩,
        s4, ⟨⟨hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))), ?_⟩, rfl⟩, rfl⟩
      simp only [s4, s3, s2, ProcessState.updateVal_val, ProcessState.updateChan_val,
        val_update_varAlpha_ne_varI]; rfl
    | m01 hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM01 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inl rfl), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM01_action_elems, Action.StepList.cons_iff,
        Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGt, eval_mmMin,
        Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | m12 hat hg row pNew jNew rest hch hs' =>
      let s2 : MMState R L M n := {
        val := ((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
          (Function.update (rowC s) jNew row)
        chan := Function.update s.chan (.indexed 0) rest
      }
      let s3 : MMState R L M n := s2.updateVal .varGamma ⟨insert jNew (gamma s)⟩
      let s4 : MMState R L M n := s3.updateVal .varK ⟨kVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM12Aug R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        ULift.ext hat, s4, ?_, by rw [hs']; apply ProcessState.ext <;> rfl⟩
      simp only [Action.step_iff, edgeM12Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_recv_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmLt, evalChan_mmChan, eval_mmNat, eval_mmInsert,
        eval_mmSucc, Term.eval_var, decide_eq_true_eq]
      have hγ2 : s2.val.get .varGamma = ⟨gamma s⟩ := by
        simp only [s2]
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
          Valuation.update_of_ne _ _ (by simp)]; rfl
      have hj2 : s2.val.get .varJ = ⟨jNew⟩ := by
        simp only [s2]
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_self]
      have hk3 : s3.val.get .varK = ⟨kVal s⟩ := by
        simp only [s3, s2, ProcessState.updateVal_val]
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
          Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp)]; rfl
      refine ⟨s, ⟨hg, rfl⟩, s2, ⟨(row, ⟨pNew⟩, ⟨jNew⟩), rest, hch, ?_, rfl⟩,
        s3, ⟨⟨hMmut _ (Or.inr ((mem_matMulAuxVars_iff R L M n _).mpr (by simp))), ?_⟩, rfl⟩,
        s4, ⟨⟨hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))), ?_⟩, rfl⟩, rfl⟩
      · exact (patRecvC_updates_iff
          (hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))))
          (hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))))
          (hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))))
          s.val s2.val (row, ⟨pNew⟩, ⟨jNew⟩)).mpr rfl
      · simp only [s3, ProcessState.updateVal_val, hγ2, hj2]
      · simp only [s4, ProcessState.updateVal_val, hk3]
    | m21Gt hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM21Gt R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM21Gt_action_elems, Action.StepList.cons_iff,
        Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var,
        decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | m21Le hat hg hs' =>
      let s2 := s.updateChan (.indexed (pVal s))
        (s.chan (.indexed (pVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)])
      let s3 := s2.updateVal .varAlpha ⟨insert (pVal s) (alpha s)⟩
      let s4 := s3.updateVal .varI ⟨iVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM21LeAug R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ULift.ext hat, s4, ?_, hs'⟩
      simp only [Action.step_iff, edgeM21LeAug, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmLe, evalChan_mmChan, eval_mmMsgW, eval_mmRowA,
        eval_mmNat, eval_mmInsert, eval_mmSucc, Term.eval_var, decide_eq_true_eq]
      refine ⟨s, ⟨hg, rfl⟩, s2, rfl,
        s3, ⟨⟨hMmut _ (Or.inr ((mem_matMulAuxVars_iff R L M n _).mpr (by simp))), rfl⟩, rfl⟩,
        s4, ⟨⟨hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))), ?_⟩, rfl⟩, rfl⟩
      simp only [s4, s3, s2, ProcessState.updateVal_val, ProcessState.updateChan_val,
        val_update_varAlpha_ne_varI]; rfl
    | m13 hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM13 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM13_action_elems, Action.StepList.cons_iff,
        Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGe, Term.eval_var,
        decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | m33 hat hg hs' =>
      let s2 := s.updateChan (.indexed (lVal s))
        (s.chan (.indexed (lVal s)) ++ [mkWorkerMsg none 0 0])
      let s3 := s2.updateVal .varL ⟨lVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM33 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        ULift.ext hat, s3, ?_, hs'⟩
      simp only [Action.step_iff, edgeM33_action_elems, Action.StepList.cons_iff,
        Action.StepList.nil_iff, ElemAction.step_guard_iff, ElemAction.step_send_iff,
        ElemAction.step_assign_iff, Pattern.updates_var_iff, evalBool_mmLe, evalChan_mmChan,
        eval_mmMsgW, eval_mmNat, eval_mmSucc, Term.eval_var, Term.eval_val, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, s2, rfl,
        s3, ⟨⟨hMmut _ (Or.inl ((mem_managerPrivVars_iff R L M n _).mpr (by simp))), rfl⟩, rfl⟩, rfl⟩
    | m34 hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM34 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
        ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM34_action_elems, Action.StepList.cons_iff,
        Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var,
        decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | w01 r hat yNew jNew rest hch hs' =>
      have hWmut : ∀ x ∈ workerPrivVars R L M n r ∪ matMulAuxVars R L M n,
          x ∈ (matMulAugDP R L M n).mutVars ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
        fun x h ↦ (DistProcess.mem_mutVars_iff _ _ _).mpr h
      let s1 : MMState R L M n := {
        val := (s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩
        chan := Function.update s.chan (.indexed (r.val + 1)) rest
      }
      let s2 : MMState R L M n := s1.updateVal .varBeta ⟨insert jNew (beta s)⟩
      let s3 : MMState R L M n := s2.updateVal .varAlpha ⟨(alpha s).erase (r.val + 1)⟩
      refine ⟨⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, edgeW01Aug R L M n r⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inl rfl, ULift.ext hat, s3, ?_, by rw [hs']; apply ProcessState.ext <;> rfl⟩
      simp only [Action.step_iff, edgeW01Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_recv_iff, ElemAction.step_assign_iff, Pattern.updates_var_iff,
        evalChan_mmChan, eval_mmNat, eval_mmInsert, eval_mmErase, Term.eval_var]
      have hβ1 : s1.val.get .varBeta = ⟨beta s⟩ := by
        simp only [s1]
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp)]; rfl
      have hj1 : s1.val.get (.varJW r) = ⟨jNew⟩ := by
        simp only [s1, Valuation.update_self]
      have hα2 : s2.val.get .varAlpha = ⟨alpha s⟩ := by
        simp only [s2, s1, ProcessState.updateVal_val]
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
          Valuation.update_of_ne _ _ (by simp)]; rfl
      refine ⟨s1, ⟨(yNew, ⟨0⟩, ⟨jNew⟩), rest, hch, ?_, rfl⟩,
        s2, ⟨⟨hWmut _ (Or.inr ((mem_matMulAuxVars_iff R L M n _).mpr (by simp))), ?_⟩, rfl⟩,
        s3, ⟨⟨hWmut _ (Or.inr ((mem_matMulAuxVars_iff R L M n _).mpr (by simp))), ?_⟩, rfl⟩, rfl⟩
      · exact (patRecvW_updates_iff r
          (hWmut _ (Or.inl ((mem_workerPrivVars_iff R L M n r _).mpr (by simp))))
          (hWmut _ (Or.inl ((mem_workerPrivVars_iff R L M n r _).mpr (by simp))))
          s.val s1.val (yNew, ⟨0⟩, ⟨jNew⟩)).mpr ⟨rfl, rfl⟩
      · simp only [s2, ProcessState.updateVal_val, hβ1, hj1]
      · simp only [s3, ProcessState.updateVal_val, hα2]
    | w10 r hat hg hs' =>
      have hWmut : ∀ x ∈ workerPrivVars R L M n r ∪ matMulAuxVars R L M n,
          x ∈ (matMulAugDP R L M n).mutVars ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
        fun x h ↦ (DistProcess.mem_mutVars_iff _ _ _).mpr h
      let s2 := s.updateChan (.indexed 0)
        (s.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW s r) (matB s)) (r.val + 1) (jW s r)])
      let s3 := s2.updateVal .varBeta ⟨(beta s).erase (jW s r)⟩
      refine ⟨⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, edgeW10Aug R L M n r⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inl rfl), ULift.ext hat, s3, ?_, hs'⟩
      simp only [Action.step_iff, edgeW10Aug, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmNe, evalChan_mmChan, eval_mmMsgM, eval_mmVecMul,
        eval_mmNat, eval_mmErase, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, s2, rfl,
        s3, ⟨⟨hWmut _ (Or.inr ((mem_matMulAuxVars_iff R L M n _).mpr (by simp))), rfl⟩, rfl⟩, rfl⟩
    | w12 r hat hg hs' =>
      refine ⟨⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, edgeW12 R L M n r⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr rfl), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeW12_action_elems, Action.StepList.cons_iff,
        Action.StepList.nil_iff, ElemAction.step_guard_iff, evalBool_mmEq, eval_mmNat,
        Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩

private theorem auxAgree_updateVal_nonaux {s t : MMState R L M n}
    (hag : DistProcess.AuxAgree (matMulAuxVars R L M n) s t)
    {τ₀ : MatMulTy} (x₀ : MatMulVar n τ₀) (v : MatMulVal R L M τ₀) :
    DistProcess.AuxAgree (matMulAuxVars R L M n) (s.updateVal x₀ v) (t.updateVal x₀ v) := by
  rw [DistProcess.auxAgree_iff] at hag ⊢
  refine ⟨fun {τ} x hx ↦ ?_, hag.2⟩
  by_cases h : (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) = ⟨τ₀, x₀⟩
  · cases h; simp
  · rw [ProcessState.updateVal_val, ProcessState.updateVal_val,
      Valuation.update_of_ne _ _ h, Valuation.update_of_ne _ _ h]
    exact hag.1 x hx

private theorem auxAgree_updateVal_aux_right {s t : MMState R L M n}
    (hag : DistProcess.AuxAgree (matMulAuxVars R L M n) s t)
    {τ₀ : MatMulTy} (x₀ : MatMulVar n τ₀) (hx₀ : ⟨τ₀, x₀⟩ ∈ matMulAuxVars R L M n)
    (v : MatMulVal R L M τ₀) :
    DistProcess.AuxAgree (matMulAuxVars R L M n) s (t.updateVal x₀ v) := by
  rw [DistProcess.auxAgree_iff] at hag ⊢
  refine ⟨fun {τ} x hx ↦ ?_, hag.2⟩
  have hne : (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ₀, x₀⟩ := fun heq ↦ hx (heq ▸ hx₀)
  rw [ProcessState.updateVal_val, Valuation.update_of_ne _ _ hne]
  exact hag.1 x hx

private theorem auxAgree_updateChan {s t : MMState R L M n}
    (hag : DistProcess.AuxAgree (matMulAuxVars R L M n) s t)
    (c : Channel) (q : Queue (matMulSig R L M n)) :
    DistProcess.AuxAgree (matMulAuxVars R L M n) (s.updateChan c q) (t.updateChan c q) := by
  rw [DistProcess.auxAgree_iff] at hag ⊢
  exact ⟨hag.1, by simp [hag.2]⟩

/-- Agreement outside `matMulAuxVars` implies equality of all non-auxiliary state accessors. -/
theorem auxAgree_nonaux_eq {s t : MMState R L M n}
    (hag : DistProcess.AuxAgree (matMulAuxVars R L M n) s t) :
    rowA s = rowA t ∧ matB s = matB t ∧ nRows s = nRows t ∧ nWorkersVar s = nWorkersVar t ∧
    rowC s = rowC t ∧ iVal s = iVal t ∧ kVal s = kVal t ∧ lVal s = lVal t ∧ pVal s = pVal t ∧
    at0 s = at0 t ∧ (∀ r, yW s r = yW t r) ∧ (∀ r, jW s r = jW t r) ∧
    (∀ r, atW s r = atW t r) := by
  rw [DistProcess.auxAgree_iff] at hag
  have hnot : ∀ {τ} (x : MatMulVar n τ), ⟨τ, x⟩ ∉ matMulAuxVars R L M n →
      s.val.get x = t.val.get x := fun x hx ↦ hag.1 x hx
  have hnotAux : ∀ {τ} (x : MatMulVar n τ),
      ((⟨τ, x⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨.finset, .varAlpha⟩ ∧
       (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨.finset, .varBeta⟩ ∧
       (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨.finset, .varGamma⟩) →
      s.val.get x = t.val.get x := by
    intro τ x ⟨h1, h2, h3⟩
    apply hnot x
    rw [mem_matMulAuxVars_iff]
    tauto
  refine ⟨hnotAux .varA (by simp), hnotAux .varB (by simp),
    congrArg ULift.down (hnotAux .varN (by simp)),
    congrArg ULift.down (hnotAux .varn (by simp)),
    hnotAux .varC (by simp),
    congrArg ULift.down (hnotAux .varI (by simp)),
    congrArg ULift.down (hnotAux .varK (by simp)),
    congrArg ULift.down (hnotAux .varL (by simp)),
    congrArg ULift.down (hnotAux .varP (by simp)),
    congrArg ULift.down (hnotAux .varAt0 (by simp)),
    fun r ↦ hnotAux (.varY r) (by simp),
    fun r ↦ congrArg ULift.down (hnotAux (.varJW r) (by simp)),
    fun r ↦ congrArg ULift.down (hnotAux (.varAtW r) (by simp))⟩

end AugLemmas

/-- The augmented matrix multiplication DP `matMulAugDP` (Section 5.2) is a lockstep
`DistProcess.AuxExtension` of the unaugmented model `matMulDP` (Section 5.1). -/
theorem matMul_auxExtension (R : Type u) [Semiring R] (L M n : ℕ) :
    DistProcess.AuxExtension (matMulDP R L M n) (matMulAugDP R L M n) where
  init_lift s₀ hs₀ := by
    let t₀ : MMState R L M n :=
      ((s₀.updateVal .varAlpha ⟨∅⟩).updateVal .varBeta ⟨∅⟩).updateVal .varGamma ⟨∅⟩
    have hag : DistProcess.AuxAgree (matMulAuxVars R L M n) s₀ t₀ :=
      auxAgree_updateVal_aux_right
        (auxAgree_updateVal_aux_right
          (auxAgree_updateVal_aux_right ((DistProcess.auxAgree_iff _ _ _).mpr ⟨fun _ _ ↦ rfl, rfl⟩)
            .varAlpha ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) ⟨∅⟩)
          .varBeta ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) ⟨∅⟩)
        .varGamma ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) ⟨∅⟩
    refine ⟨t₀, ?_, hag⟩
    rw [matMulDP_isInitial_iff] at hs₀
    rw [matMulAugDP_isInitial_iff]
    obtain ⟨_, _, hN, hn, _, hi, hk, hl, _, hat0, _, _, hatW⟩ := auxAgree_nonaux_eq hag
    have hchEq : s₀.chan = t₀.chan := ((DistProcess.auxAgree_iff _ _ _).mp hag).2
    refine ⟨by simpa [hchEq] using hs₀.1, hN ▸ hs₀.2.1, hi ▸ hs₀.2.2.1, hk ▸ hs₀.2.2.2.1,
      hl ▸ hs₀.2.2.2.2.1, hn ▸ hs₀.2.2.2.2.2.1, hat0 ▸ hs₀.2.2.2.2.2.2.1,
      fun r ↦ hatW r ▸ hs₀.2.2.2.2.2.2.2 r, by simp [t₀], by simp [t₀], by simp [t₀]⟩
  step_lift s s' t μ hag htr := by
    have hstep : MatMulStep s s' := (matMulDP_unlabelledTr_iff s s').mp ⟨μ, htr⟩
    obtain ⟨hA, hB, hN, hn, hC, hi, hk, hl, hp, hat0, hyW, hjW, hatW⟩ := auxAgree_nonaux_eq hag
    cases hstep with
    | m00 h0 hg hs' =>
      let t' := ((t.updateChan (.indexed (iVal t))
        (t.chan (.indexed (iVal t)) ++ [mkWorkerMsg (some (rowA t (iVal t))) 0 (iVal t)]))
        |>.updateVal .varAlpha ⟨insert (iVal t) (alpha t)⟩
        |>.updateVal .varI ⟨iVal t + 1⟩
        |>.updateVal .varAt0 ⟨0⟩)
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m00 (hat0 ▸ h0) (by rw [← hi, ← hn, ← hN]; exact hg) rfl)
      refine ⟨μ', t', htr', ?_⟩
      rw [hs', hA, hi, ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right (auxAgree_updateChan hag _ _)
          .varAlpha ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) .varI _) .varAt0 _
    | m01 h0 hg hs' =>
      let t' := t.updateVal .varAt0 ⟨1⟩
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m01 (hat0 ▸ h0) (by rw [← hi, ← hn, ← hN]; exact hg) rfl)
      exact ⟨μ', t', htr', hs' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨1⟩⟩
    | m12 h0 hg row pNew jNew rest hch hs' =>
      let t' : MMState R L M n := {
        val := (((((t.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
          (Function.update (rowC t) jNew row)).update .varGamma ⟨insert jNew (gamma t)⟩).update
          .varK ⟨kVal t + 1⟩).update .varAt0 ⟨2⟩
        chan := Function.update t.chan (.indexed 0) rest
      }
      have hchEq := ((DistProcess.auxAgree_iff _ _ _).mp hag).2
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m12 (hat0 ▸ h0) (by rw [← hk, ← hN]; exact hg) row pNew jNew rest (hchEq ▸ hch) rfl)
      refine ⟨μ', t', htr', ?_⟩
      have h1 : DistProcess.AuxAgree (matMulAuxVars R L M n)
          ({ val := ((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
               (Function.update (rowC t) jNew row)
             chan := Function.update s.chan (.indexed 0) rest })
          ({ val := ((t.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
               (Function.update (rowC t) jNew row)
             chan := Function.update t.chan (.indexed 0) rest }) :=
        auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
          (auxAgree_updateChan hag (.indexed 0) rest) .varP ⟨pNew⟩) .varJ ⟨jNew⟩) .varC _
      rw [hs', hC, hk]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right h1 .varGamma
          ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _)
        .varK _) .varAt0 _
    | m21Gt h0 hg hs' =>
      let t' := t.updateVal .varAt0 ⟨1⟩
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m21Gt (hat0 ▸ h0) (by rw [← hi, ← hN]; exact hg) rfl)
      exact ⟨μ', t', htr', hs' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨1⟩⟩
    | m21Le h0 hg hs' =>
      let t' := ((t.updateChan (.indexed (pVal t))
        (t.chan (.indexed (pVal t)) ++ [mkWorkerMsg (some (rowA t (iVal t))) 0 (iVal t)]))
        |>.updateVal .varAlpha ⟨insert (pVal t) (alpha t)⟩
        |>.updateVal .varI ⟨iVal t + 1⟩
        |>.updateVal .varAt0 ⟨1⟩)
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m21Le (hat0 ▸ h0) (by rw [← hi, ← hN]; exact hg) rfl)
      refine ⟨μ', t', htr', ?_⟩
      rw [hs', hA, hi, hp, ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right (auxAgree_updateChan hag _ _)
          .varAlpha ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) .varI _) .varAt0 _
    | m13 h0 hg hs' =>
      let t' := t.updateVal .varAt0 ⟨3⟩
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m13 (hat0 ▸ h0) (by rw [← hk, ← hN]; exact hg) rfl)
      exact ⟨μ', t', htr', hs' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨3⟩⟩
    | m33 h0 hg hs' =>
      let t' := ((t.updateChan (.indexed (lVal t))
        (t.chan (.indexed (lVal t)) ++ [mkWorkerMsg none 0 0]))
        |>.updateVal .varL ⟨lVal t + 1⟩
        |>.updateVal .varAt0 ⟨3⟩)
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m33 (hat0 ▸ h0) (by rw [← hl, ← hn]; exact hg) rfl)
      refine ⟨μ', t', htr', ?_⟩
      rw [hs', hl, ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateChan hag _ _) .varL _) .varAt0 _
    | m34 h0 hg hs' =>
      let t' := t.updateVal .varAt0 ⟨4⟩
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.m34 (hat0 ▸ h0) (by rw [← hl, ← hn]; exact hg) rfl)
      exact ⟨μ', t', htr', hs' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨4⟩⟩
    | w01 r h0 yNew jNew rest hch hs' =>
      let t' : MMState R L M n := {
        val := ((((t.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩).update
          .varBeta ⟨insert jNew (beta t)⟩).update
          .varAlpha ⟨(alpha t).erase (r.val + 1)⟩).update (.varAtW r) ⟨1⟩
        chan := Function.update t.chan (.indexed (r.val + 1)) rest
      }
      have hchEq := ((DistProcess.auxAgree_iff _ _ _).mp hag).2
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.w01 r (hatW r ▸ h0) yNew jNew rest (hchEq ▸ hch) rfl)
      refine ⟨μ', t', htr', ?_⟩
      have h1 : DistProcess.AuxAgree (matMulAuxVars R L M n)
          ({ val := (s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩
             chan := Function.update s.chan (.indexed (r.val + 1)) rest })
          ({ val := (t.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩
             chan := Function.update t.chan (.indexed (r.val + 1)) rest }) :=
        auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
          (auxAgree_updateChan hag (.indexed (r.val + 1)) rest) (.varY r) yNew) (.varJW r) ⟨jNew⟩
      rw [hs']
      exact auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right
          (auxAgree_updateVal_aux_right h1 .varBeta
            ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _)
          .varAlpha ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) (.varAtW r) _
    | w10 r h0 hg hs' =>
      let t' := ((t.updateChan (.indexed 0)
        (t.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW t r) (matB t)) (r.val + 1) (jW t r)]))
        |>.updateVal .varBeta ⟨(beta t).erase (jW t r)⟩
        |>.updateVal (.varAtW r) ⟨0⟩)
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.w10 r (hatW r ▸ h0) (hjW r ▸ hg) rfl)
      refine ⟨μ', t', htr', ?_⟩
      rw [hs', hyW r, hB, hjW r, ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right (auxAgree_updateChan hag _ _)
          .varBeta ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) (.varAtW r) _
    | w12 r h0 hg hs' =>
      let t' := t.updateVal (.varAtW r) ⟨2⟩
      obtain ⟨μ', htr'⟩ := (matMulAugDP_unlabelledTr_iff t t').mpr
        (.w12 r (hatW r ▸ h0) (hjW r ▸ hg) rfl)
      exact ⟨μ', t', htr', hs' ▸ auxAgree_updateVal_nonaux hag (.varAtW r) ⟨2⟩⟩
  step_proj s t t' μ' hag htr' := by
    have hstep : MatMulAugStep t t' := (matMulAugDP_unlabelledTr_iff t t').mp ⟨μ', htr'⟩
    obtain ⟨hA, hB, hN, hn, hC, hi, hk, hl, hp, hat0, hyW, hjW, hatW⟩ := auxAgree_nonaux_eq hag
    cases hstep with
    | m00 h0 hg ht' =>
      let s' := ((s.updateChan (.indexed (iVal s))
        (s.chan (.indexed (iVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
        |>.updateVal .varI ⟨iVal s + 1⟩
        |>.updateVal .varAt0 ⟨0⟩)
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m00 (hat0.symm ▸ h0) (by rw [hi, hn, hN]; exact hg) rfl)
      refine ⟨μ, s', htr, ?_⟩
      rw [ht', ← hA, ← hi, ← ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right (auxAgree_updateChan hag _ _)
          .varAlpha ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) .varI _) .varAt0 _
    | m01 h0 hg ht' =>
      let s' := s.updateVal .varAt0 ⟨1⟩
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m01 (hat0.symm ▸ h0) (by rw [hi, hn, hN]; exact hg) rfl)
      exact ⟨μ, s', htr, ht' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨1⟩⟩
    | m12 h0 hg row pNew jNew rest hch ht' =>
      let s' : MMState R L M n := {
        val := ((((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
          (Function.update (rowC s) jNew row)).update .varK ⟨kVal s + 1⟩).update .varAt0 ⟨2⟩
        chan := Function.update s.chan (.indexed 0) rest
      }
      have hchEq := ((DistProcess.auxAgree_iff _ _ _).mp hag).2
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m12 (hat0.symm ▸ h0) (by rw [hk, hN]; exact hg) row pNew jNew rest (hchEq.symm ▸ hch) rfl)
      refine ⟨μ, s', htr, ?_⟩
      have h1 : DistProcess.AuxAgree (matMulAuxVars R L M n)
          ({ val := ((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
               (Function.update (rowC s) jNew row)
             chan := Function.update s.chan (.indexed 0) rest })
          ({ val := ((t.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
               (Function.update (rowC s) jNew row)
             chan := Function.update t.chan (.indexed 0) rest }) :=
        auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
          (auxAgree_updateChan hag (.indexed 0) rest) .varP ⟨pNew⟩) .varJ ⟨jNew⟩) .varC _
      rw [ht', ← hC, ← hk]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right h1 .varGamma
          ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _)
        .varK _) .varAt0 _
    | m21Gt h0 hg ht' =>
      let s' := s.updateVal .varAt0 ⟨1⟩
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m21Gt (hat0.symm ▸ h0) (by rw [hi, hN]; exact hg) rfl)
      exact ⟨μ, s', htr, ht' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨1⟩⟩
    | m21Le h0 hg ht' =>
      let s' := ((s.updateChan (.indexed (pVal s))
        (s.chan (.indexed (pVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
        |>.updateVal .varI ⟨iVal s + 1⟩
        |>.updateVal .varAt0 ⟨1⟩)
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m21Le (hat0.symm ▸ h0) (by rw [hi, hN]; exact hg) rfl)
      refine ⟨μ, s', htr, ?_⟩
      rw [ht', ← hA, ← hi, ← hp, ← ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right (auxAgree_updateChan hag _ _)
          .varAlpha ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) .varI _) .varAt0 _
    | m13 h0 hg ht' =>
      let s' := s.updateVal .varAt0 ⟨3⟩
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m13 (hat0.symm ▸ h0) (by rw [hk, hN]; exact hg) rfl)
      exact ⟨μ, s', htr, ht' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨3⟩⟩
    | m33 h0 hg ht' =>
      let s' := ((s.updateChan (.indexed (lVal s))
        (s.chan (.indexed (lVal s)) ++ [mkWorkerMsg none 0 0]))
        |>.updateVal .varL ⟨lVal s + 1⟩
        |>.updateVal .varAt0 ⟨3⟩)
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m33 (hat0.symm ▸ h0) (by rw [hl, hn]; exact hg) rfl)
      refine ⟨μ, s', htr, ?_⟩
      rw [ht', ← hl, ← ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
        (auxAgree_updateChan hag _ _) .varL _) .varAt0 _
    | m34 h0 hg ht' =>
      let s' := s.updateVal .varAt0 ⟨4⟩
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.m34 (hat0.symm ▸ h0) (by rw [hl, hn]; exact hg) rfl)
      exact ⟨μ, s', htr, ht' ▸ auxAgree_updateVal_nonaux hag .varAt0 ⟨4⟩⟩
    | w01 r h0 yNew jNew rest hch ht' =>
      let s' : MMState R L M n := {
        val := ((s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩).update (.varAtW r) ⟨1⟩
        chan := Function.update s.chan (.indexed (r.val + 1)) rest
      }
      have hchEq := ((DistProcess.auxAgree_iff _ _ _).mp hag).2
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.w01 r ((hatW r).symm ▸ h0) yNew jNew rest (hchEq.symm ▸ hch) rfl)
      refine ⟨μ, s', htr, ?_⟩
      have h1 : DistProcess.AuxAgree (matMulAuxVars R L M n)
          ({ val := (s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩
             chan := Function.update s.chan (.indexed (r.val + 1)) rest })
          ({ val := (t.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩
             chan := Function.update t.chan (.indexed (r.val + 1)) rest }) :=
        auxAgree_updateVal_nonaux (auxAgree_updateVal_nonaux
          (auxAgree_updateChan hag (.indexed (r.val + 1)) rest) (.varY r) yNew) (.varJW r) ⟨jNew⟩
      rw [ht']
      exact auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right
          (auxAgree_updateVal_aux_right h1 .varBeta
            ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _)
          .varAlpha ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) (.varAtW r) _
    | w10 r h0 hg ht' =>
      let s' := ((s.updateChan (.indexed 0)
        (s.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW s r) (matB s)) (r.val + 1) (jW s r)]))
        |>.updateVal (.varAtW r) ⟨0⟩)
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.w10 r ((hatW r).symm ▸ h0) ((hjW r).symm ▸ hg) rfl)
      refine ⟨μ, s', htr, ?_⟩
      rw [ht', ← hyW r, ← hB, ← hjW r, ← ((DistProcess.auxAgree_iff _ _ _).mp hag).2]
      exact auxAgree_updateVal_nonaux
        (auxAgree_updateVal_aux_right (auxAgree_updateChan hag _ _)
          .varBeta ((mem_matMulAuxVars_iff R L M n _).mpr (by simp)) _) (.varAtW r) _
    | w12 r h0 hg ht' =>
      let s' := s.updateVal (.varAtW r) ⟨2⟩
      obtain ⟨μ, htr⟩ := (matMulDP_unlabelledTr_iff s s').mpr
        (.w12 r ((hatW r).symm ▸ h0) ((hjW r).symm ▸ hg) rfl)
      exact ⟨μ, s', htr, ht' ▸ auxAgree_updateVal_nonaux hag (.varAtW r) ⟨2⟩⟩
  terminal_iff s t hag := by
    rw [matMulDP_isTerminal_iff, matMulAugDP_isTerminal_iff]
    obtain ⟨_, _, _, _, _, _, _, _, _, hat0, _, _, hatW⟩ := auxAgree_nonaux_eq hag
    simp only [hat0, hatW]

end Papers.arxiv_2110_08537

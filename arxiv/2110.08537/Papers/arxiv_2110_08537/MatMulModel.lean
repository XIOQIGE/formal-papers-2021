module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08537.MatMulSig

import Mathlib.Data.Set.Insert

/-!
# Unaugmented Matrix Multiplication MPI Process `𝒫_Π` (Section 5.1)

This module formalizes the unaugmented distributed process `𝒫_Π` modeling the matrix
multiplication MPI program `Π` from Section 5.1 (diagrams (8)–(9)) of Andrew M. Mironov,
*"Verification of MPI programs"* (`arXiv:2110.08537`).

## Main definitions

- `managerSP`, `workerSP`, `matMulDP`: sequential processes `P_0` (diagram (8)) and
  `P_1, ..., P_n` (diagram (9)) assembled into `𝒫_Π`.
- `MatMulStep`: explicit 11-case characterization of transitions in `matMulDP`.

## Main results

- `matMulDP_isInitial_iff`, `matMulDP_isTerminal_iff`, `matMulDP_unlabelledTr_iff`: exact
  characterizations of initial states, terminal states, and transitions of `𝒫_Π`.
-/

public section

namespace Papers.arxiv_2110_08537

universe u

section UnaugDef

variable (R : Type u) [Semiring R] (L M n : ℕ)

/-- Manager edge `0 → 0` (diagram (8)). -/
def edgeM00 : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨0⟩
  dst := ⟨0⟩
  action := {
    elems := [
      .guard (mmLe R L M n (.var .varI) (mmMin R L M n (.var .varn) (.var .varN))),
      .send (mmChan R L M n (.var .varI))
        (mmMsgW R L M n (mmRowA R L M n (.var .varI)) (mmNat R L M n 0) (.var .varI)),
      .assign (.var .varI) (mmSucc R L M n (.var .varI))
    ]
    comm_le_one := by simp
  }

/-- Manager edge `0 → 1` (diagrams (8) and (10)). -/
@[expose]
def edgeM01 : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨0⟩
  dst := ⟨1⟩
  action := {
    elems := [.guard (mmGt R L M n (.var .varI) (mmMin R L M n (.var .varn) (.var .varN)))]
    comm_le_one := by simp
  }

/-- Manager edge `1 → 2` (diagram (8)). -/
def edgeM12 : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨1⟩
  dst := ⟨2⟩
  action := {
    elems := [
      .guard (mmLt R L M n (.var .varK) (.var .varN)),
      .recv (mmChan R L M n (mmNat R L M n 0)) (patRecvC R L M n),
      .assign (.var .varK) (mmSucc R L M n (.var .varK))
    ]
    comm_le_one := by simp
  }

/-- Manager edge `2 → 1` when `i > N` (diagrams (8) and (10)). -/
@[expose]
def edgeM21Gt : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨2⟩
  dst := ⟨1⟩
  action := {
    elems := [.guard (mmGt R L M n (.var .varI) (.var .varN))]
    comm_le_one := by simp
  }

/-- Manager edge `2 → 1` when `i ≤ N` (diagram (8)). -/
def edgeM21Le : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨2⟩
  dst := ⟨1⟩
  action := {
    elems := [
      .guard (mmLe R L M n (.var .varI) (.var .varN)),
      .send (mmChan R L M n (.var .varP))
        (mmMsgW R L M n (mmRowA R L M n (.var .varI)) (mmNat R L M n 0) (.var .varI)),
      .assign (.var .varI) (mmSucc R L M n (.var .varI))
    ]
    comm_le_one := by simp
  }

/-- Manager edge `1 → 3` (diagrams (8) and (10)). -/
@[expose]
def edgeM13 : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨1⟩
  dst := ⟨3⟩
  action := {
    elems := [.guard (mmGe R L M n (.var .varK) (.var .varN))]
    comm_le_one := by simp
  }

/-- Manager edge `3 → 3` (diagrams (8) and (10)). -/
@[expose]
def edgeM33 : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨3⟩
  dst := ⟨3⟩
  action := {
    elems := [
      .guard (mmLe R L M n (.var .varL) (.var .varn)),
      .send (mmChan R L M n (.var .varL))
        (mmMsgW R L M n (.val none) (mmNat R L M n 0) (mmNat R L M n 0)),
      .assign (.var .varL) (mmSucc R L M n (.var .varL))
    ]
    comm_le_one := by simp
  }

/-- Manager edge `3 → 4` (diagrams (8) and (10)). -/
@[expose]
def edgeM34 : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 5)) where
  src := ⟨3⟩
  dst := ⟨4⟩
  action := {
    elems := [.guard (mmGt R L M n (.var .varL) (.var .varn))]
    comm_le_one := by simp
  }

/-- Worker `r` edge `0 → 1` (diagram (9)). -/
def edgeW01 (r : Fin n) : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 3)) where
  src := ⟨0⟩
  dst := ⟨1⟩
  action := {
    elems := [.recv (mmChan R L M n (mmNat R L M n (r.val + 1))) (patRecvW R L M n r)]
    comm_le_one := by simp
  }

/-- Worker `r` edge `1 → 0` (diagram (9)). -/
def edgeW10 (r : Fin n) : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 3)) where
  src := ⟨1⟩
  dst := ⟨0⟩
  action := {
    elems := [
      .guard (mmNe R L M n (.var (.varJW r)) (mmNat R L M n 0)),
      .send (mmChan R L M n (mmNat R L M n 0))
        (mmMsgM R L M n (mmVecMul R L M n (.var (.varY r)))
          (mmNat R L M n (r.val + 1)) (.var (.varJW r)))
    ]
    comm_le_one := by simp
  }

/-- Worker `r` edge `1 → 2` (diagrams (9) and (11)). -/
@[expose]
def edgeW12 (r : Fin n) : SPEdge (matMulSig R L M n) (ULift.{u} (Fin 3)) where
  src := ⟨1⟩
  dst := ⟨2⟩
  action := {
    elems := [.guard (mmEq R L M n (.var (.varJW r)) (mmNat R L M n 0))]
    comm_le_one := by simp
  }

@[simp] theorem edgeM01_src : (edgeM01 R L M n).src = ⟨0⟩ := rfl
@[simp] theorem edgeM01_dst : (edgeM01 R L M n).dst = ⟨1⟩ := rfl
@[simp] theorem edgeM01_action_elems : (edgeM01 R L M n).action.elems =
    [.guard (mmGt R L M n (.var .varI) (mmMin R L M n (.var .varn) (.var .varN)))] := rfl

@[simp] theorem edgeM21Gt_src : (edgeM21Gt R L M n).src = ⟨2⟩ := rfl
@[simp] theorem edgeM21Gt_dst : (edgeM21Gt R L M n).dst = ⟨1⟩ := rfl
@[simp] theorem edgeM21Gt_action_elems : (edgeM21Gt R L M n).action.elems =
    [.guard (mmGt R L M n (.var .varI) (.var .varN))] := rfl

@[simp] theorem edgeM13_src : (edgeM13 R L M n).src = ⟨1⟩ := rfl
@[simp] theorem edgeM13_dst : (edgeM13 R L M n).dst = ⟨3⟩ := rfl
@[simp] theorem edgeM13_action_elems : (edgeM13 R L M n).action.elems =
    [.guard (mmGe R L M n (.var .varK) (.var .varN))] := rfl

@[simp] theorem edgeM33_src : (edgeM33 R L M n).src = ⟨3⟩ := rfl
@[simp] theorem edgeM33_dst : (edgeM33 R L M n).dst = ⟨3⟩ := rfl
@[simp] theorem edgeM33_action_elems : (edgeM33 R L M n).action.elems = [
    .guard (mmLe R L M n (.var .varL) (.var .varn)),
    .send (mmChan R L M n (.var .varL))
      (mmMsgW R L M n (.val none) (mmNat R L M n 0) (mmNat R L M n 0)),
    .assign (.var .varL) (mmSucc R L M n (.var .varL))
  ] := rfl

@[simp] theorem edgeM34_src : (edgeM34 R L M n).src = ⟨3⟩ := rfl
@[simp] theorem edgeM34_dst : (edgeM34 R L M n).dst = ⟨4⟩ := rfl
@[simp] theorem edgeM34_action_elems : (edgeM34 R L M n).action.elems =
    [.guard (mmGt R L M n (.var .varL) (.var .varn))] := rfl

@[simp] theorem edgeW12_src (r : Fin n) : (edgeW12 R L M n r).src = ⟨1⟩ := rfl
@[simp] theorem edgeW12_dst (r : Fin n) : (edgeW12 R L M n r).dst = ⟨2⟩ := rfl
@[simp] theorem edgeW12_action_elems (r : Fin n) : (edgeW12 R L M n r).action.elems =
    [.guard (mmEq R L M n (.var (.varJW r)) (mmNat R L M n 0))] := rfl

/-- Unaugmented manager sequential process `P_0` (Section 5.1, diagram (8)). -/
def managerSP : SeqProcess (matMulSig R L M n) where
  nodeTy := .node0
  initNode := ⟨0⟩
  atVar := .varAt0
  edges := {edgeM00 R L M n, edgeM01 R L M n, edgeM12 R L M n, edgeM21Gt R L M n,
            edgeM21Le R L M n, edgeM13 R L M n, edgeM33 R L M n, edgeM34 R L M n}
  inputVars := managerInputVars R L M n
  privVars := managerPrivVars R L M n
  atVar_mem_priv := (mem_managerPrivVars_iff R L M n _).mpr (by simp)
  disjoint_input_priv := disjoint_managerInput_managerPriv R L M n
  initCond := managerInitCond R L M n

/-- Unaugmented worker sequential process `P_{r+1}` (Section 5.1, diagram (9)). -/
def workerSP (r : Fin n) : SeqProcess (matMulSig R L M n) where
  nodeTy := .nodeW
  initNode := ⟨0⟩
  atVar := .varAtW r
  edges := {edgeW01 R L M n r, edgeW10 R L M n r, edgeW12 R L M n r}
  inputVars := workerInputVars R L M n
  privVars := workerPrivVars R L M n r
  atVar_mem_priv := (mem_workerPrivVars_iff R L M n r _).mpr (by simp)
  disjoint_input_priv := disjoint_workerInput_workerPriv R L M n r
  initCond := .val ⟨true⟩

private def unaugProc : Fin (n + 1) → SeqProcess (matMulSig R L M n)
  | ⟨0, _⟩ => managerSP R L M n
  | ⟨r + 1, hr⟩ => workerSP R L M n ⟨r, Nat.lt_of_succ_lt_succ hr⟩

/-- The unaugmented matrix multiplication distributed process `𝒫_Π` with `n` workers
(Section 5.1, diagrams (8)–(9)). -/
def matMulDP : DistProcess (matMulSig R L M n) (Fin (n + 1)) where
  proc := unaugProc R L M n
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
  auxVars := ∅
  disjoint_input_aux := fun _ ↦ Set.disjoint_empty _
  disjoint_priv_aux := fun _ ↦ Set.disjoint_empty _
  auxInitCond := Term.val ⟨true⟩

end UnaugDef

section UnaugLemmas

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Explicit characterization of initial states of `matMulDP`. -/
theorem matMulDP_isInitial_iff (s : MMState R L M n) :
    (matMulDP R L M n).IsInitial s ↔
      (∀ c, s.chan c = []) ∧
      1 ≤ nRows s ∧ iVal s = 1 ∧ kVal s = 0 ∧ lVal s = 1 ∧ nWorkersVar s = n ∧
      at0 s = 0 ∧ ∀ r : Fin n, atW s r = 0 := by
  rw [DistProcess.isInitial_iff]
  constructor
  · rintro ⟨hproc, _⟩
    have h0 := (SeqProcess.isInitial_iff _ _).mp (hproc ⟨0, Nat.zero_lt_succ n⟩)
    rcases h0 with ⟨hchan, hcond, hat0⟩
    have hcond' := (evalBool_managerInitCond_iff s.val).mp hcond
    refine ⟨hchan, hcond'.1, hcond'.2.1, hcond'.2.2.1, hcond'.2.2.2.1, hcond'.2.2.2.2,
      congrArg ULift.down hat0, fun r ↦ ?_⟩
    exact congrArg ULift.down ((SeqProcess.isInitial_iff _ _).mp
      (hproc ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)).2.2
  · rintro ⟨hchan, hN, hi, hk, hl, hn, hat0, hatW⟩
    refine ⟨fun idx ↦ ?_, by simp [matMulDP]⟩
    rw [SeqProcess.isInitial_iff]
    rcases idx with ⟨_ | r, hr⟩
    · refine ⟨hchan, ?_, ULift.ext hat0⟩
      exact (evalBool_managerInitCond_iff s.val).mpr ⟨hN, hi, hk, hl, hn⟩
    · refine ⟨hchan, by simp [matMulDP, unaugProc, workerSP],
        ULift.ext (hatW ⟨r, Nat.lt_of_succ_lt_succ hr⟩)⟩

/-- A state of `matMulDP` is terminal iff `at_{P_0} = 4` and `at_{P_r} = 2` for every worker. -/
theorem matMulDP_isTerminal_iff (s : MMState R L M n) :
    (matMulDP R L M n).IsTerminal s ↔ at0 s = 4 ∧ ∀ r : Fin n, atW s r = 2 := by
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
      hr (edgeW01 R L M n r) (Or.inl rfl)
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
          (by simp [edgeM00, edgeM12, edgeM21Le])
    · intro heq
      rcases he with rfl | rfl | rfl <;>
        exact absurd ((congrArg ULift.down heq).trans (hatW ⟨r, Nat.lt_of_succ_lt_succ hr⟩))
          (by simp [edgeW01, edgeW10])

/-- Explicit case classification of every transition in the unaugmented model `matMulDP`
(diagrams (8) and (9)). -/
inductive MatMulStep (s s' : MMState R L M n) : Prop where
  | m00 (hat : at0 s = 0) (hguard : iVal s ≤ min (nWorkersVar s) (nRows s))
      (hs' : s' = ((s.updateChan (.indexed (iVal s))
        (s.chan (.indexed (iVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
        |>.updateVal .varI ⟨iVal s + 1⟩
        |>.updateVal .varAt0 ⟨0⟩)) : MatMulStep s s'
  | m01 (hat : at0 s = 0) (hguard : iVal s > min (nWorkersVar s) (nRows s))
      (hs' : s' = s.updateVal .varAt0 ⟨1⟩) : MatMulStep s s'
  | m12 (hat : at0 s = 1) (hguard : kVal s < nRows s)
      (row : Fin M → R) (pNew jNew : ℕ) (rest : Queue (matMulSig R L M n))
      (hchan : s.chan (.indexed 0) = mkManagerMsg row pNew jNew :: rest)
      (hs' : s' = {
        val := ((((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
          (Function.update (rowC s) jNew row)).update .varK ⟨kVal s + 1⟩).update .varAt0 ⟨2⟩
        chan := Function.update s.chan (.indexed 0) rest
      }) : MatMulStep s s'
  | m21Gt (hat : at0 s = 2) (hguard : iVal s > nRows s)
      (hs' : s' = s.updateVal .varAt0 ⟨1⟩) : MatMulStep s s'
  | m21Le (hat : at0 s = 2) (hguard : iVal s ≤ nRows s)
      (hs' : s' = ((s.updateChan (.indexed (pVal s))
        (s.chan (.indexed (pVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
        |>.updateVal .varI ⟨iVal s + 1⟩
        |>.updateVal .varAt0 ⟨1⟩)) : MatMulStep s s'
  | m13 (hat : at0 s = 1) (hguard : kVal s ≥ nRows s)
      (hs' : s' = s.updateVal .varAt0 ⟨3⟩) : MatMulStep s s'
  | m33 (hat : at0 s = 3) (hguard : lVal s ≤ nWorkersVar s)
      (hs' : s' = ((s.updateChan (.indexed (lVal s))
        (s.chan (.indexed (lVal s)) ++ [mkWorkerMsg none 0 0]))
        |>.updateVal .varL ⟨lVal s + 1⟩
        |>.updateVal .varAt0 ⟨3⟩)) : MatMulStep s s'
  | m34 (hat : at0 s = 3) (hguard : lVal s > nWorkersVar s)
      (hs' : s' = s.updateVal .varAt0 ⟨4⟩) : MatMulStep s s'
  | w01 (r : Fin n) (hat : atW s r = 0)
      (yNew : Option (Fin L → R)) (jNew : ℕ) (rest : Queue (matMulSig R L M n))
      (hchan : s.chan (.indexed (r.val + 1)) = mkWorkerMsg yNew 0 jNew :: rest)
      (hs' : s' = {
        val := ((s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩).update (.varAtW r) ⟨1⟩
        chan := Function.update s.chan (.indexed (r.val + 1)) rest
      }) : MatMulStep s s'
  | w10 (r : Fin n) (hat : atW s r = 1) (hguard : jW s r ≠ 0)
      (hs' : s' = ((s.updateChan (.indexed 0)
        (s.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW s r) (matB s)) (r.val + 1) (jW s r)]))
        |>.updateVal (.varAtW r) ⟨0⟩)) : MatMulStep s s'
  | w12 (r : Fin n) (hat : atW s r = 1) (hguard : jW s r = 0)
      (hs' : s' = s.updateVal (.varAtW r) ⟨2⟩) : MatMulStep s s'

/-- Every transition of the unaugmented model `matMulDP` corresponds 1-to-1 with `MatMulStep`. -/
theorem matMulDP_unlabelledTr_iff (s s' : MMState R L M n) :
    (matMulDP R L M n).lts.UnlabelledTr s s' ↔ MatMulStep s s' := by
  have hMmut : ∀ x ∈ managerPrivVars R L M n,
      x ∈ (matMulDP R L M n).mutVars ⟨0, Nat.zero_lt_succ n⟩ :=
    fun x h ↦ (DistProcess.mem_mutVars_iff _ _ _).mpr (Or.inl h)
  constructor
  · rintro ⟨⟨idx, e⟩, htr⟩
    rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff] at htr
    rcases htr with ⟨he, hat, sMid, hstep, rfl⟩
    rcases idx with ⟨_ | r, hr⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Action.step_iff, edgeM00, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmLe, eval_mmMin, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, s3, ⟨⟨_, hi⟩, hch3⟩, rfl⟩
        subst s1; subst s2
        apply MatMulStep.m00 (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hi, ProcessState.updateChan_val,
            eval_mmSucc, Term.eval_var]; rfl
        · simp only [ProcessState.updateVal_chan, hch3, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgW, eval_mmRowA, eval_mmNat, Term.eval_var]; rfl
      · simp only [Action.step_iff, edgeM01, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, evalBool_mmGt, eval_mmMin, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulStep.m01 (congrArg ULift.down hat) hg rfl
      · simp only [Action.step_iff, edgeM12, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_recv_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmLt, evalChan_mmChan, eval_mmNat, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, ⟨⟨row, ⟨pNew⟩, ⟨jNew⟩⟩, rest, hch, hupd, hch2⟩,
          s3, ⟨⟨_, hk⟩, hch3⟩, rfl⟩
        subst s1
        have hupd' := (patRecvC_updates_iff
          (hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)))
          (hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)))
          (hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)))
          s.val s2.val (row, ⟨pNew⟩, ⟨jNew⟩)).mp hupd
        have hk2 : s2.val.get .varK = ⟨kVal s⟩ := by
          rw [hupd', Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
            Valuation.update_of_ne _ _ (by simp)]; rfl
        have hs3val : s3.val = (((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
            (Function.update (rowC s) jNew row)).update .varK ⟨kVal s + 1⟩ := by
          rw [hk, eval_mmSucc, Term.eval_var, hk2, hupd']; rfl
        apply MatMulStep.m12 (congrArg ULift.down hat) hg row pNew jNew rest hch
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hs3val]; rfl
        · simp only [ProcessState.updateVal_chan, hch3, hch2]
      · simp only [Action.step_iff, edgeM21Gt, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulStep.m21Gt (congrArg ULift.down hat) hg rfl
      · simp only [Action.step_iff, edgeM21Le, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmLe, Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, s3, ⟨⟨_, hi⟩, hch3⟩, rfl⟩
        subst s1; subst s2
        apply MatMulStep.m21Le (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hi, ProcessState.updateChan_val,
            eval_mmSucc, Term.eval_var]; rfl
        · simp only [ProcessState.updateVal_chan, hch3, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgW, eval_mmRowA, eval_mmNat, Term.eval_var]; rfl
      · simp only [Action.step_iff, edgeM13, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, evalBool_mmGe, Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulStep.m13 (congrArg ULift.down hat) hg rfl
      · simp only [Action.step_iff, edgeM33, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
          Pattern.updates_var_iff, evalBool_mmLe, Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, s3, ⟨⟨_, hl⟩, hch3⟩, rfl⟩
        subst s1; subst s2
        apply MatMulStep.m33 (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hl, ProcessState.updateChan_val,
            eval_mmSucc, Term.eval_var]; rfl
        · simp only [ProcessState.updateVal_chan, hch3, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgW, eval_mmNat, Term.eval_var, Term.eval_val]; rfl
      · simp only [Action.step_iff, edgeM34, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulStep.m34 (congrArg ULift.down hat) hg rfl
    · let rf : Fin n := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      have hWmut : ∀ x ∈ workerPrivVars R L M n rf,
          x ∈ (matMulDP R L M n).mutVars ⟨r + 1, hr⟩ :=
        fun x h ↦ (DistProcess.mem_mutVars_iff _ _ _).mpr (Or.inl h)
      rcases he with rfl | rfl | rfl
      · simp only [Action.step_iff, edgeW01, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_recv_iff, evalChan_mmChan, eval_mmNat] at hstep
        rcases hstep with ⟨s1, ⟨⟨yNew, ⟨zNew⟩, ⟨jNew⟩⟩, rest, hch, hupd, hch1⟩, rfl⟩
        obtain ⟨rfl, hupd'⟩ := (patRecvW_updates_iff rf
          (hWmut _ ((mem_workerPrivVars_iff R L M n rf _).mpr (by simp)))
          (hWmut _ ((mem_workerPrivVars_iff R L M n rf _).mpr (by simp)))
          s.val s1.val (yNew, ⟨zNew⟩, ⟨jNew⟩)).mp hupd
        apply MatMulStep.w01 rf (congrArg ULift.down hat) yNew jNew rest hch
        apply ProcessState.ext
        · simp only [ProcessState.updateVal_val, hupd']; rfl
        · simp only [ProcessState.updateVal_chan, hch1]; rfl
      · simp only [Action.step_iff, edgeW10, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, ElemAction.step_send_iff, evalBool_mmNe, eval_mmNat,
          Term.eval_var, decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, s2, hs2, rfl⟩; subst s1; subst s2
        apply MatMulStep.w10 rf (congrArg ULift.down hat) hg
        apply ProcessState.ext
        · rfl
        · simp only [ProcessState.updateVal_chan, ProcessState.updateChan_chan,
            evalChan_mmChan, eval_mmMsgM, eval_mmVecMul, eval_mmNat, Term.eval_var]; rfl
      · simp only [Action.step_iff, edgeW12, Action.StepList.cons_iff, Action.StepList.nil_iff,
          ElemAction.step_guard_iff, evalBool_mmEq, eval_mmNat, Term.eval_var,
          decide_eq_true_eq] at hstep
        rcases hstep with ⟨s1, ⟨hg, hs1⟩, rfl⟩; subst s1
        exact MatMulStep.w12 rf (congrArg ULift.down hat) hg rfl
  · intro hcase
    cases hcase with
    | m00 hat hg hs' =>
      let s2 := s.updateChan (.indexed (iVal s))
        (s.chan (.indexed (iVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)])
      let s3 := s2.updateVal .varI ⟨iVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM00 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inl rfl, ULift.ext hat, s3, ?_, hs'⟩
      simp only [Action.step_iff, edgeM00, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmLe, eval_mmMin, evalChan_mmChan, eval_mmMsgW,
        eval_mmRowA, eval_mmNat, eval_mmSucc, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, s2, rfl, s3,
        ⟨⟨hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)), rfl⟩, rfl⟩, rfl⟩
    | m01 hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM01 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inl rfl), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM01, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, evalBool_mmGt, eval_mmMin, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | m12 hat hg row pNew jNew rest hch hs' =>
      let s2 : MMState R L M n := {
        val := ((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
          (Function.update (rowC s) jNew row)
        chan := Function.update s.chan (.indexed 0) rest
      }
      let s3 : MMState R L M n := s2.updateVal .varK ⟨kVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM12 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        ULift.ext hat, s3, ?_, by rw [hs']; apply ProcessState.ext <;> rfl⟩
      simp only [Action.step_iff, edgeM12, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_recv_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmLt, evalChan_mmChan, eval_mmNat, eval_mmSucc,
        Term.eval_var, decide_eq_true_eq]
      have hk2 : s2.val.get .varK = ⟨kVal s⟩ := by
        simp only [s2]
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
          Valuation.update_of_ne _ _ (by simp)]; rfl
      refine ⟨s, ⟨hg, rfl⟩, s2, ⟨(row, ⟨pNew⟩, ⟨jNew⟩), rest, hch, ?_, rfl⟩,
        s3, ⟨⟨hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)), ?_⟩, rfl⟩, rfl⟩
      · exact (patRecvC_updates_iff
          (hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)))
          (hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)))
          (hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)))
          s.val s2.val (row, ⟨pNew⟩, ⟨jNew⟩)).mpr rfl
      · simp only [s3, ProcessState.updateVal_val, hk2]
    | m21Gt hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM21Gt R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM21Gt, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | m21Le hat hg hs' =>
      let s2 := s.updateChan (.indexed (pVal s))
        (s.chan (.indexed (pVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)])
      let s3 := s2.updateVal .varI ⟨iVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM21Le R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ULift.ext hat, s3, ?_, hs'⟩
      simp only [Action.step_iff, edgeM21Le, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmLe, evalChan_mmChan, eval_mmMsgW, eval_mmRowA,
        eval_mmNat, eval_mmSucc, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, s2, rfl, s3,
        ⟨⟨hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)), rfl⟩, rfl⟩, rfl⟩
    | m13 hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM13 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM13, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, evalBool_mmGe, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | m33 hat hg hs' =>
      let s2 := s.updateChan (.indexed (lVal s))
        (s.chan (.indexed (lVal s)) ++ [mkWorkerMsg none 0 0])
      let s3 := s2.updateVal .varL ⟨lVal s + 1⟩
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM33 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        ULift.ext hat, s3, ?_, hs'⟩
      simp only [Action.step_iff, edgeM33, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_send_iff, ElemAction.step_assign_iff,
        Pattern.updates_var_iff, evalBool_mmLe, evalChan_mmChan, eval_mmMsgW, eval_mmNat,
        eval_mmSucc, Term.eval_var, Term.eval_val, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, s2, rfl, s3,
        ⟨⟨hMmut _ ((mem_managerPrivVars_iff R L M n _).mpr (by simp)), rfl⟩, rfl⟩, rfl⟩
    | m34 hat hg hs' =>
      refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, edgeM34 R L M n⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
        ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeM34, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, evalBool_mmGt, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩
    | w01 r hat yNew jNew rest hch hs' =>
      have hWmut : ∀ x ∈ workerPrivVars R L M n r,
          x ∈ (matMulDP R L M n).mutVars ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
        fun x h ↦ (DistProcess.mem_mutVars_iff _ _ _).mpr (Or.inl h)
      let s1 : MMState R L M n := {
        val := (s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩
        chan := Function.update s.chan (.indexed (r.val + 1)) rest
      }
      refine ⟨⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, edgeW01 R L M n r⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inl rfl, ULift.ext hat, s1, ?_, by rw [hs']; apply ProcessState.ext <;> rfl⟩
      simp only [Action.step_iff, edgeW01, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_recv_iff, evalChan_mmChan, eval_mmNat]
      refine ⟨s1, ⟨(yNew, ⟨0⟩, ⟨jNew⟩), rest, hch, ?_, rfl⟩, rfl⟩
      exact (patRecvW_updates_iff r
        (hWmut _ ((mem_workerPrivVars_iff R L M n r _).mpr (by simp)))
        (hWmut _ ((mem_workerPrivVars_iff R L M n r _).mpr (by simp)))
        s.val s1.val (yNew, ⟨0⟩, ⟨jNew⟩)).mpr ⟨rfl, rfl⟩
    | w10 r hat hg hs' =>
      let s2 := s.updateChan (.indexed 0)
        (s.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW s r) (matB s)) (r.val + 1) (jW s r)])
      refine ⟨⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, edgeW10 R L M n r⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inl rfl), ULift.ext hat, s2, ?_, hs'⟩
      simp only [Action.step_iff, edgeW10, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, ElemAction.step_send_iff, evalBool_mmNe, evalChan_mmChan,
        eval_mmMsgM, eval_mmVecMul, eval_mmNat, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, s2, rfl, rfl⟩
    | w12 r hat hg hs' =>
      refine ⟨⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, edgeW12 R L M n r⟩, ?_⟩
      rw [DistProcess.lts_tr_iff, SeqProcess.edgeStep_iff]
      refine ⟨Or.inr (Or.inr rfl), ULift.ext hat, s, ?_, hs'⟩
      simp only [Action.step_iff, edgeW12, Action.StepList.cons_iff, Action.StepList.nil_iff,
        ElemAction.step_guard_iff, evalBool_mmEq, eval_mmNat, Term.eval_var, decide_eq_true_eq]
      exact ⟨s, ⟨hg, rfl⟩, rfl⟩

end UnaugLemmas

end Papers.arxiv_2110_08537

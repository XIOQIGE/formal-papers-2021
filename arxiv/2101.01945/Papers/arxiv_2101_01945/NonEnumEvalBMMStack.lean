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

public import Papers.arxiv_2101_01945.NonEnumEvalBMMPhases

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Stack Engine (Part 2): Phase 2 & Subtree Induction (`execWhile_frame_spec`)
-/

namespace Papers.arxiv_2101_01945

public section

private theorem bmmStack_with_triple {α β γ : Type*} {P : Prop} (x : α × β × γ)
    (h : ∀ a b c, x = (a, b, c) → P) : P := h x.1 x.2.1 x.2.2 rfl

private theorem exec_seqList_append (l1 l2 : List RAMProg) (inp : RAMInput) (st : RAMState) :
    (RAMProg.seqList (l1 ++ l2)).exec inp st =
      let (st1, s1, m1) := (RAMProg.seqList l1).exec inp st
      let (st2, s2, m2) := (RAMProg.seqList l2).exec inp st1
      (st2, s1 + s2, max m1 m2) := by
  induction l1 generalizing st with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases l2 with
      | nil => simp
      | cons q qs => simp
    | cons p2 ps2 =>
      change (RAMProg.seq p (RAMProg.seqList ((p2 :: ps2) ++ l2))).exec inp st =
        let (st1, s1, m1) := (RAMProg.seq p (RAMProg.seqList (p2 :: ps2))).exec inp st
        let (st2, s2, m2) := (RAMProg.seqList l2).exec inp st1
        (st2, s1 + s2, max m1 m2)
      simp only [
        RAMProg.exec_seq,
        ih]
      rcases p.exec inp st with ⟨st1, s1, m1⟩
      rcases (RAMProg.seqList (p2 :: ps2)).exec inp st1 with ⟨st2, s2, m2⟩
      rcases (RAMProg.seqList l2).exec inp st2 with ⟨st3, s3, m3⟩
      simp [Nat.add_assoc, max_assoc]

private def tcPhase2HeadList (M : WordRAM) : List RAMProg :=
  [ .assign 13 (matBankExpr 12 1)
  , .assign 14 (matBankExpr 5 4)
  , .assign 15 (matBankExpr 11 1)
  , .assign 16 (matBankExpr 5 3)
  , .assign 17 (matBankExpr 5 6)
  , .assign 18 (matBankExpr 5 5)
  , .assign 19 (matBankExpr 5 7)
  , callBMMProg M 8 9 13 14 17 5 12
  , callBMMProg M 8 9 15 16 18 5 13
  , callBMMProg M 8 9 18 13 19 5 14
  , .assign 16 (matBankExpr 5 8)
  , callBMMProg M 8 9 19 14 16 5 15
  , .assign 18 (matBankExpr 5 9)
  , orMatProg 15 16 18 9 32 33 34
  ]

private def tcPhase2TailList : List RAMProg :=
  [ .assign 35 (.lit 0)
  , .assign 36 (.lit 0)
  , writeQuadProg 13 7 2 8 35 36 32 33 34
  , .assign 35 (.lit 0)
  , .assign 36 (.reg 8)
  , writeQuadProg 17 7 2 8 35 36 32 33 34
  , .assign 35 (.reg 8)
  , .assign 36 (.lit 0)
  , writeQuadProg 19 7 2 8 35 36 32 33 34
  , .assign 35 (.reg 8)
  , .assign 36 (.reg 8)
  , writeQuadProg 18 7 2 8 35 36 32 33 34
  , .assign 4 (.reg 0)
  ]

private theorem tcPhase2Head_spec (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT : BMMTimeBound M T)
    (inp : RAMInput) (st : RAMState)
    (id sp h maxId maxSp maxM : ℕ)
    (E P1 Dstar Cmat : Fin h → Fin h → Bool)
    (hid : 1 ≤ id) (hid_le : 2 * id + 1 ≤ maxId) (_hsp_le : sp ≤ maxSp)
    (hm_le : 2 * h ≤ maxM)
    (hr0 : st.regs 0 = sp - 1) (hr2 : st.regs 2 = 2 * h)
    (hr5 : st.regs 5 = tcBaseOff M + 16 * id)
    (hr7 : st.regs 7 = tcBank M id 1) (hr8 : st.regs 8 = h) (hr9 : st.regs 9 = h * h)
    (hr11 : st.regs 11 = tcBaseOff M + 16 * (2 * id + 1))
    (hr12 : st.regs 12 = tcBaseOff M + 16 * (2 * id))
    (hEEq : MatEq st (tcBank M (2 * id) 1) E)
    (hP1Eq : MatEq st (tcBank M id 4) P1)
    (hDsEq : MatEq st (tcBank M (2 * id + 1) 1) Dstar)
    (hCEq : MatEq st (tcBank M id 3) Cmat)
    (hClean : ScratchClean st)
    (hSl12 : ∀ b a, st.mem (Nat.pair (tcSlice M id 12) b) a = 0)
    (hSl13 : ∀ b a, st.mem (Nat.pair (tcSlice M id 13) b) a = 0)
    (hSl14 : ∀ b a, st.mem (Nat.pair (tcSlice M id 14) b) a = 0)
    (hSl15 : ∀ b a, st.mem (Nat.pair (tcSlice M id 15) b) a = 0) :
    let maxSl := tcSlice M maxId 15
    let P3 := boolMatMul E P1; let P4 := boolMatMul Dstar Cmat
    let P5 := boolMatMul P4 E; let P6 := boolMatMul P5 P1
    let F := boolMatOr Dstar P6
    let (st5, s1, m1) := (RAMProg.seqList (tcPhase2HeadList M)).exec inp st
    st5.regs 0 = sp - 1 ∧ st5.regs 2 = 2 * h ∧ st5.regs 7 = tcBank M id 1 ∧
    st5.regs 8 = h ∧ st5.regs 13 = tcBank M (2 * id) 1 ∧ st5.regs 17 = tcBank M id 6 ∧
    st5.regs 18 = tcBank M id 9 ∧ st5.regs 19 = tcBank M id 7 ∧
    (∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 →
      ¬ InSubtreeBank M id b → ∀ a, st5.mem b a = st.mem b a) ∧
    (∀ a, 1 ≤ a → st5.mem 13 a = 0) ∧ (∀ a, st5.mem 20 a = 0) ∧ (∀ a, st5.mem 21 a = 0) ∧
    MatEq st5 (tcBank M (2 * id) 1) E ∧ MatEq st5 (tcBank M id 6) P3 ∧
    MatEq st5 (tcBank M id 7) P5 ∧ MatEq st5 (tcBank M id 9) F ∧
    s1 ≤ 12 * T h + 176 * (h * h) + 4 * M.prog.regBound + 200 ∧
    m1 ≤ tcWordBound M maxM maxSl maxSp (s1 + 1) := by
  intro maxSl P3 P4 P5 P6 F
  set base := tcBaseOff M + 16 * id
  set eB := tcBank M (2 * id) 1
  set p1B := tcBank M id 4
  set dsB := tcBank M (2 * id + 1) 1
  set cB := tcBank M id 3
  set p3B := tcBank M id 6
  set p4B := tcBank M id 5
  set p5B := tcBank M id 7
  set p6B := tcBank M id 8
  set fB := tcBank M id 9
  set st0 := ((((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).setReg
    17 p3B).setReg 18 p4B).setReg 19 p5B
  have hB3 := callBMMProg_spec M hM 8 9 13 14 17 5 12 (by omega) inp st0 h E P1
    eB p1B p3B base
    (by simp [st0, hr8]) (by simp [st0, hr9]) (by simp [st0]) (by simp [st0]) (by simp [st0])
    (by simp [st0, hr5]) (by dsimp [base, tcBaseOff_eq]; omega) hEEq hP1Eq
    (tcBank_ge_100 M (2 * id) 1) (tcBank_ge_100 M id 4) (tcBank_ge_100 M id 6)
    (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
    hSl12 hClean.1 hClean.2.1 hClean.2.2.1 hClean.2.2.2
  apply bmmStack_with_triple ((callBMMProg M 8 9 13 14 17 5 12).exec inp st0)
  intro st1 sM3 mM3 hpM3
  rw [hpM3] at hB3; dsimp only at hB3
  have h1_lt20 := hB3.1; have h1_oth := hB3.2.1; have h1_c13 := hB3.2.2.1
  have h1_c20 := hB3.2.2.2.1; have h1_c21 := hB3.2.2.2.2.1
  have h1_P3 := hB3.2.2.2.2.2.2.1; have hM3_ge := hB3.2.2.2.2.2.2.2.1
  have hsM3 := hB3.2.2.2.2.2.2.2.2.1; have hmM3 := hB3.2.2.2.2.2.2.2.2.2
  have h1_Ds : MatEq st1 dsB Dstar := fun i j ↦ by
    have hge := tcBank_ge_100 M (2 * id + 1) 1
    rw [h1_oth dsB (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))]
    exact hDsEq i j
  have h1_C : MatEq st1 cB Cmat := fun i j ↦ by
    have hge := tcBank_ge_100 M id 3
    rw [h1_oth cB (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact hCEq i j
  have h1_c22 : ∀ a, st1.mem 22 a = 0 := fun a ↦ by
    rw [h1_oth 22 (by decide) (by decide) (by decide) (by have := tcBank_ge_100 M id 6; omega)
      (fun b' ↦ by have : 100 ≤ Nat.pair (base + 12) b' := tcPair_ge_100 M id 12 b'; omega)]
    exact hClean.2.2.2 a
  have hB4 := callBMMProg_spec M hM 8 9 15 16 18 5 13 (by omega) inp st1 h Dstar Cmat
    dsB cB p4B base
    (by rw [h1_lt20 8 (by decide)]; simp [st0, hr8])
    (by rw [h1_lt20 9 (by decide)]; simp [st0, hr9])
    (by rw [h1_lt20 15 (by decide)]; simp [st0])
    (by rw [h1_lt20 16 (by decide)]; simp [st0])
    (by rw [h1_lt20 18 (by decide)]; simp [st0])
    (by rw [h1_lt20 5 (by decide)]; simp [st0, hr5])
    (by dsimp [base, tcBaseOff_eq]; omega) h1_Ds h1_C
    (tcBank_ge_100 M (2 * id + 1) 1) (tcBank_ge_100 M id 3) (tcBank_ge_100 M id 5)
    (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
    (fun b a ↦ by
      have hge : 100 ≤ Nat.pair (base + 13) b := tcPair_ge_100 M id 13 b
      rw [h1_oth (Nat.pair (base + 13) b) (by omega) (by omega) (by omega)
        (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
        (fun b' heq ↦ by
          have := (tcSlice_inj (M := M) (by omega) (by omega) (Nat.pair_eq_pair.mp heq).1).2
          omega)]
      exact hSl13 b a)
    h1_c13 h1_c20 h1_c21 h1_c22
  apply bmmStack_with_triple ((callBMMProg M 8 9 15 16 18 5 13).exec inp st1)
  intro st2 sM4 mM4 hpM4
  rw [hpM4] at hB4; dsimp only at hB4
  have h2_lt20 := hB4.1; have h2_oth := hB4.2.1; have h2_c13 := hB4.2.2.1
  have h2_c20 := hB4.2.2.2.1; have h2_c21 := hB4.2.2.2.2.1
  have h2_P4 := hB4.2.2.2.2.2.2.1; have hM4_ge := hB4.2.2.2.2.2.2.2.1
  have hsM4 := hB4.2.2.2.2.2.2.2.2.1; have hmM4 := hB4.2.2.2.2.2.2.2.2.2
  have h2_lt20' : ∀ r < 20, st2.regs r = st0.regs r :=
    fun r hr ↦ (h2_lt20 r hr).trans (h1_lt20 r hr)
  have h2_E : MatEq st2 eB E := fun i j ↦ by
    have hge := tcBank_ge_100 M (2 * id) 1
    rw [h2_oth eB (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))),
      h1_oth eB (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))]
    exact hEEq i j
  have h2_c22 : ∀ a, st2.mem 22 a = 0 := fun a ↦ by
    rw [h2_oth 22 (by decide) (by decide) (by decide) (by have := tcBank_ge_100 M id 5; omega)
      (fun b' ↦ by have : 100 ≤ Nat.pair (base + 13) b' := tcPair_ge_100 M id 13 b'; omega)]
    exact h1_c22 a
  have hB5 := callBMMProg_spec M hM 8 9 18 13 19 5 14 (by omega) inp st2 h P4 E
    p4B eB p5B base
    (by rw [h2_lt20' 8 (by decide)]; simp [st0, hr8])
    (by rw [h2_lt20' 9 (by decide)]; simp [st0, hr9])
    (by rw [h2_lt20' 18 (by decide)]; simp [st0])
    (by rw [h2_lt20' 13 (by decide)]; simp [st0])
    (by rw [h2_lt20' 19 (by decide)]; simp [st0])
    (by rw [h2_lt20' 5 (by decide)]; simp [st0, hr5])
    (by dsimp [base, tcBaseOff_eq]; omega) h2_P4 h2_E
    (tcBank_ge_100 M id 5) (tcBank_ge_100 M (2 * id) 1) (tcBank_ge_100 M id 7)
    (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
    (fun b a ↦ by
      have hge : 100 ≤ Nat.pair (base + 14) b := tcPair_ge_100 M id 14 b
      rw [h2_oth (Nat.pair (base + 14) b) (by omega) (by omega) (by omega)
        (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
        (fun b' heq ↦ by
          have := (tcSlice_inj (M := M) (by omega) (by omega) (Nat.pair_eq_pair.mp heq).1).2
          omega),
        h1_oth (Nat.pair (base + 14) b) (by omega) (by omega) (by omega)
          (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
          (fun b' heq ↦ by
            have := (tcSlice_inj (M := M) (by omega) (by omega) (Nat.pair_eq_pair.mp heq).1).2
            omega)]
      exact hSl14 b a)
    h2_c13 h2_c20 h2_c21 h2_c22
  apply bmmStack_with_triple ((callBMMProg M 8 9 18 13 19 5 14).exec inp st2)
  intro st3 sM5 mM5 hpM5
  rw [hpM5] at hB5; dsimp only at hB5
  have h3_lt20 := hB5.1; have h3_oth := hB5.2.1; have h3_c13 := hB5.2.2.1
  have h3_c20 := hB5.2.2.2.1; have h3_c21 := hB5.2.2.2.2.1
  have h3_P5 := hB5.2.2.2.2.2.2.1; have hM5_ge := hB5.2.2.2.2.2.2.2.1
  have hsM5 := hB5.2.2.2.2.2.2.2.2.1; have hmM5 := hB5.2.2.2.2.2.2.2.2.2
  have h3_lt20' : ∀ r < 20, st3.regs r = st0.regs r :=
    fun r hr ↦ (h3_lt20 r hr).trans (h2_lt20' r hr)
  set st3' := st3.setReg 16 p6B
  have h3_P1 : MatEq st3' p1B P1 := fun i j ↦ by
    have hge := tcBank_ge_100 M id 4
    simp only [st3', RAMState.setReg_mem]
    rw [h3_oth p1B (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      h2_oth p1B (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      h1_oth p1B (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact hP1Eq i j
  have h3_c22 : ∀ a, st3'.mem 22 a = 0 := fun a ↦ by
    simp only [st3', RAMState.setReg_mem]
    rw [h3_oth 22 (by decide) (by decide) (by decide) (by have := tcBank_ge_100 M id 7; omega)
      (fun b' ↦ by have : 100 ≤ Nat.pair (base + 14) b' := tcPair_ge_100 M id 14 b'; omega)]
    exact h2_c22 a
  have hB6 := callBMMProg_spec M hM 8 9 19 14 16 5 15 (by omega) inp st3' h P5 P1
    p5B p1B p6B base
    (by simp [st3', h3_lt20' 8 (by decide), st0, hr8])
    (by simp [st3', h3_lt20' 9 (by decide), st0, hr9])
    (by simp [st3', h3_lt20' 19 (by decide), st0])
    (by simp [st3', h3_lt20' 14 (by decide), st0])
    (by simp [st3'])
    (by simp [st3', h3_lt20' 5 (by decide), st0, hr5])
    (by dsimp [base, tcBaseOff_eq]; omega) h3_P5 h3_P1
    (tcBank_ge_100 M id 7) (tcBank_ge_100 M id 4) (tcBank_ge_100 M id 8)
    (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
    (fun b a ↦ by
      have hge : 100 ≤ Nat.pair (base + 15) b := tcPair_ge_100 M id 15 b
      simp only [st3', RAMState.setReg_mem]
      rw [h3_oth (Nat.pair (base + 15) b) (by omega) (by omega) (by omega)
        (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
        (fun b' heq ↦ by
          have := (tcSlice_inj (M := M) (by omega) (by omega) (Nat.pair_eq_pair.mp heq).1).2
          omega),
        h2_oth (Nat.pair (base + 15) b) (by omega) (by omega) (by omega)
          (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
          (fun b' heq ↦ by
            have := (tcSlice_inj (M := M) (by omega) (by omega) (Nat.pair_eq_pair.mp heq).1).2
            omega),
        h1_oth (Nat.pair (base + 15) b) (by omega) (by omega) (by omega)
          (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
          (fun b' heq ↦ by
            have := (tcSlice_inj (M := M) (by omega) (by omega) (Nat.pair_eq_pair.mp heq).1).2
            omega)]
      exact hSl15 b a)
    h3_c13 h3_c20 h3_c21 h3_c22
  apply bmmStack_with_triple ((callBMMProg M 8 9 19 14 16 5 15).exec inp st3')
  intro st4 sM6 mM6 hpM6
  rw [hpM6] at hB6; dsimp only at hB6
  have h4_lt20 := hB6.1; have h4_oth := hB6.2.1; have h4_c13 := hB6.2.2.1
  have h4_c20 := hB6.2.2.2.1; have h4_c21 := hB6.2.2.2.2.1
  have h4_P6 := hB6.2.2.2.2.2.2.1; have hM6_ge := hB6.2.2.2.2.2.2.2.1
  have hsM6 := hB6.2.2.2.2.2.2.2.2.1; have hmM6 := hB6.2.2.2.2.2.2.2.2.2
  set st4' := st4.setReg 18 fB
  have h4_Ds : MatEq st4' dsB Dstar := fun i j ↦ by
    have hge := tcBank_ge_100 M (2 * id + 1) 1
    simp only [st4', RAMState.setReg_mem]
    rw [h4_oth dsB (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))),
      show st3'.mem dsB _ = st3.mem dsB _ from rfl,
      h3_oth dsB (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))),
      h2_oth dsB (by omega) (by omega) (by omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))]
    exact h1_Ds i j
  have hOr := orMatProg_spec 15 16 18 9 32 33 34 (by decide) inp st4' dsB p6B fB (h * h)
    (by simp [st4', h4_lt20 15 (by decide), st3', h3_lt20' 15 (by decide), st0])
    (by simp [st4', h4_lt20 16 (by decide), st3'])
    (by simp [st4'])
    (by simp [st4', h4_lt20 9 (by decide), st3', h3_lt20' 9 (by decide), st0, hr9])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
    (matEq_le_one h4_Ds) (matEq_le_one h4_P6)
  apply bmmStack_with_triple ((orMatProg 15 16 18 9 32 33 34).exec inp st4')
  intro st5 sOr mOr hpOr
  rw [hpOr] at hOr; dsimp only at hOr
  have h5_reg := hOr.1; have h5_oth := hOr.2.1; have h5_val := hOr.2.2.2.1
  have hsOr := hOr.2.2.2.2.1; have hmOr := hOr.2.2.2.2.2
  have h5_lt16 : ∀ r < 16, st5.regs r = st0.regs r := fun r hr ↦ by
    rw [h5_reg r (by omega) (by omega) (by omega),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 18), h4_lt20 r (by omega),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 16), h3_lt20' r (by omega)]
  have hrun : (RAMProg.seqList (tcPhase2HeadList M)).exec inp st =
      (st5, 54 + sM3 + sM4 + sM5 + sM6 + sOr,
        max ((matBankExpr 12 1).maxVal inp st.regs)
        (max ((matBankExpr 5 4).maxVal inp (st.setReg 13 eB).regs)
        (max ((matBankExpr 11 1).maxVal inp ((st.setReg 13 eB).setReg 14 p1B).regs)
        (max ((matBankExpr 5 3).maxVal inp (((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).regs)
        (max ((matBankExpr 5 6).maxVal inp
          ((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).regs)
        (max ((matBankExpr 5 5).maxVal inp
          (((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).setReg 17 p3B).regs)
        (max ((matBankExpr 5 7).maxVal inp
          ((((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).setReg 17 p3B).setReg
            18 p4B).regs)
        (max mM3 (max mM4 (max mM5
        (max ((matBankExpr 5 8).maxVal inp st3.regs)
        (max mM6 (max ((matBankExpr 5 9).maxVal inp st4.regs) mOr))))))))))))) := by
    change (RAMProg.seq (.assign 13 _) (RAMProg.seq (.assign 14 _) (RAMProg.seq (.assign 15 _)
      (RAMProg.seq (.assign 16 _) (RAMProg.seq (.assign 17 _) (RAMProg.seq (.assign 18 _)
      (RAMProg.seq (.assign 19 _) (RAMProg.seq (callBMMProg M 8 9 13 14 17 5 12)
      (RAMProg.seq (callBMMProg M 8 9 15 16 18 5 13)
      (RAMProg.seq (callBMMProg M 8 9 18 13 19 5 14)
      (RAMProg.seq (.assign 16 (matBankExpr 5 8))
      (RAMProg.seq (callBMMProg M 8 9 19 14 16 5 15)
      (RAMProg.seq (.assign 18 (matBankExpr 5 9))
        (orMatProg 15 16 18 9 32 33 34)))))))))))))).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [matBankExpr_eval,
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 16),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 17),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
      hr5, hr11, hr12]
    have hst0_eq : ((((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).setReg
        17 p3B).setReg 18 p4B).setReg 19 p5B = st0 := rfl
    have hops : ∀ r sl, (matBankExpr r sl).ops = 5 := fun _ _ ↦ rfl
    simp only [show Nat.pair (tcBaseOff M + 16 * (2 * id) + 1) 0 = eB from rfl,
      show Nat.pair (base + 4) 0 = p1B from rfl,
      show Nat.pair (tcBaseOff M + 16 * (2 * id + 1) + 1) 0 = dsB from rfl,
      show Nat.pair (base + 3) 0 = cB from rfl,
      show Nat.pair (base + 6) 0 = p3B from rfl,
      show Nat.pair (base + 5) 0 = p4B from rfl,
      show Nat.pair (base + 7) 0 = p5B from rfl, hops, hst0_eq]
    rw [hpM3]; dsimp only; rw [hpM4]; dsimp only; rw [hpM5]; dsimp only
    rw [h3_lt20' 5 (by decide), show st0.regs 5 = base by simp [st0, hr5],
      show Nat.pair (base + 8) 0 = p6B from rfl,
      show st3.setReg 16 p6B = st3' from rfl, hpM6]; dsimp only
    rw [h4_lt20 5 (by decide), show st3'.regs 5 = base by
        simp [st3', h3_lt20' 5 (by decide), st0, hr5],
      show Nat.pair (base + 9) 0 = fB from rfl,
      show st4.setReg 18 fB = st4' from rfl, hpOr]; dsimp only
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  rw [hrun]; dsimp only
  set s1 := 54 + sM3 + sM4 + sM5 + sM6 + sOr
  set Btot := tcWordBound M maxM maxSl maxSp (s1 + 1)
  have hT3 : M.time (encodeBMM { n := h, A := E, B := P1 }) ≤ T h := hT _
  have hT4 : M.time (encodeBMM { n := h, A := Dstar, B := Cmat }) ≤ T h := hT _
  have hT5 : M.time (encodeBMM { n := h, A := P4, B := E }) ≤ T h := hT _
  have hT6 : M.time (encodeBMM { n := h, A := P5, B := P1 }) ≤ T h := hT _
  have h5_F : MatEq st5 fB F := fun i j ↦ by
    have hij : i.val * h + j.val < h * h := by
      calc i.val * h + j.val < i.val * h + h := by omega
        _ = (i.val + 1) * h := by ring
        _ ≤ h * h := Nat.mul_le_mul_right h i.isLt
    rw [h5_val _ hij, h4_Ds i j, show st4'.mem p6B _ = st4.mem p6B _ from rfl, h4_P6 i j]
    dsimp only [F, P6, boolMatOr_eq]
    by_cases h1 : Dstar i j = true <;> by_cases h2 : boolMatMul P5 P1 i j = true <;> simp [h1, h2]
  have h5_E : MatEq st5 eB E := fun i j ↦ by
    have hge := tcBank_ge_100 M (2 * id) 1
    rw [h5_oth eB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))),
      show st4'.mem eB _ = st4.mem eB _ from rfl,
      h4_oth eB (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))),
      show st3'.mem eB _ = st3.mem eB _ from rfl,
      h3_oth eB (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))]
    exact h2_E i j
  have h5_P3 : MatEq st5 p3B P3 := fun i j ↦ by
    have hge := tcBank_ge_100 M id 6
    rw [h5_oth p3B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      show st4'.mem p3B _ = st4.mem p3B _ from rfl,
      h4_oth p3B (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      show st3'.mem p3B _ = st3.mem p3B _ from rfl,
      h3_oth p3B (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      h2_oth p3B (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact h1_P3 i j
  have h5_P5 : MatEq st5 p5B P5 := fun i j ↦ by
    have hge := tcBank_ge_100 M id 7
    rw [h5_oth p5B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      show st4'.mem p5B _ = st4.mem p5B _ from rfl,
      h4_oth p5B (by omega) (by omega) (by omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact h3_P5 i j
  have hfB_ge := tcBank_ge_100 M id 9
  refine ⟨by rw [h5_lt16 0 (by decide)]; simp [st0, hr0],
    by rw [h5_lt16 2 (by decide)]; simp [st0, hr2],
    by rw [h5_lt16 7 (by decide)]; simp [st0, hr7],
    by rw [h5_lt16 8 (by decide)]; simp [st0, hr8],
    by rw [h5_lt16 13 (by decide)]; simp [st0],
    by rw [h5_reg 17 (by decide) (by decide) (by decide),
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 18), h4_lt20 17 (by decide),
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 16), h3_lt20' 17 (by decide)]
       simp [st0],
    by rw [h5_reg 18 (by decide) (by decide) (by decide)]; simp [st4'],
    by rw [h5_reg 19 (by decide) (by decide) (by decide),
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 18), h4_lt20 19 (by decide),
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 16), h3_lt20' 19 (by decide)]
       simp [st0],
    fun b h13 h20 h21 hns a ↦ by
      have hne_s : ∀ slot < 16, ∀ b', b ≠ Nat.pair (tcSlice M id slot) b' :=
        fun slot hs b' heq ↦ hns ⟨id, slot, b', isDesc_refl id, hs, heq⟩
      rw [h5_oth b (hne_s 9 (by decide) 0), show st4'.mem b a = st4.mem b a from rfl,
        h4_oth b h13 h20 h21 (hne_s 8 (by decide) 0) (hne_s 15 (by decide)),
        show st3'.mem b a = st3.mem b a from rfl,
        h3_oth b h13 h20 h21 (hne_s 7 (by decide) 0) (hne_s 14 (by decide)),
        h2_oth b h13 h20 h21 (hne_s 5 (by decide) 0) (hne_s 13 (by decide)),
        h1_oth b h13 h20 h21 (hne_s 6 (by decide) 0) (hne_s 12 (by decide))]
      rfl,
    fun a ha ↦ by rw [h5_oth 13 (by omega)]; exact h4_c13 a ha,
    fun a ↦ by rw [h5_oth 20 (by omega)]; exact h4_c20 a,
    fun a ↦ by rw [h5_oth 21 (by omega)]; exact h4_c21 a,
    h5_E, h5_P3, h5_P5, h5_F, ?_, ?_⟩
  · clear * - hsM3 hsM4 hsM5 hsM6 hsOr hT3 hT4 hT5 hT6; dsimp only [s1]; omega
  · have hBtot_mm : maxM * maxM + 20 ≤ Btot := by dsimp [Btot, tcWordBound_eq]; omega
    have hBtot_sl : maxSl + 20 ≤ Btot := by dsimp [Btot, tcWordBound_eq]; omega
    have hhh_mm : h * h ≤ maxM * maxM := Nat.mul_le_mul (by omega) (by omega)
    have hmb_le : ∀ id' slot, id' ≤ maxId → slot < 16 →
        tcBank M id' slot ≤ Btot := fun id' slot h1 h2 ↦ tcBank_le_wordBound M h1 h2
    have hM3_bd : mM3 ≤ Btot := hmM3.trans (max_le
      (max_le (hmb_le (2 * id) 1 (by omega) (by decide))
        (max_le (hmb_le id 4 (by omega) (by decide)) (hmb_le id 6 (by omega) (by decide))))
      (max_le (tcPair_le_wordBound M (by omega) (by decide))
        (callBMM_word_le M hM _ _ maxM maxSl maxSp (s1 + 1) (by dsimp; omega)
          (by dsimp [base, maxSl, tcSlice_eq]; omega)
          (by clear * - hM3_ge; dsimp only [s1]; omega))))
    have hM4_bd : mM4 ≤ Btot := hmM4.trans (max_le
      (max_le (hmb_le (2 * id + 1) 1 (by omega) (by decide))
        (max_le (hmb_le id 3 (by omega) (by decide)) (hmb_le id 5 (by omega) (by decide))))
      (max_le (tcPair_le_wordBound M (by omega) (by decide))
        (callBMM_word_le M hM _ _ maxM maxSl maxSp (s1 + 1) (by dsimp; omega)
          (by dsimp [base, maxSl, tcSlice_eq]; omega)
          (by clear * - hM4_ge; dsimp only [s1]; omega))))
    have hM5_bd : mM5 ≤ Btot := hmM5.trans (max_le
      (max_le (hmb_le id 5 (by omega) (by decide))
        (max_le (hmb_le (2 * id) 1 (by omega) (by decide)) (hmb_le id 7 (by omega) (by decide))))
      (max_le (tcPair_le_wordBound M (by omega) (by decide))
        (callBMM_word_le M hM _ _ maxM maxSl maxSp (s1 + 1) (by dsimp; omega)
          (by dsimp [base, maxSl, tcSlice_eq]; omega)
          (by clear * - hM5_ge; dsimp only [s1]; omega))))
    have hM6_bd : mM6 ≤ Btot := hmM6.trans (max_le
      (max_le (hmb_le id 7 (by omega) (by decide))
        (max_le (hmb_le id 4 (by omega) (by decide)) (hmb_le id 8 (by omega) (by decide))))
      (max_le (tcPair_le_wordBound M (by omega) (by decide))
        (callBMM_word_le M hM _ _ maxM maxSl maxSp (s1 + 1) (by dsimp; omega)
          (by dsimp [base, maxSl, tcSlice_eq]; omega)
          (by clear * - hM6_ge; dsimp only [s1]; omega))))
    have hmOr_bd : mOr ≤ Btot := hmOr.trans (max_le
      (max_le (hmb_le (2 * id + 1) 1 (by omega) (by decide))
        (max_le (hmb_le id 8 (by omega) (by decide)) (hmb_le id 9 (by omega) (by decide))))
      (max_le (by clear * - hhh_mm hBtot_mm; omega) (by clear * - hBtot_mm; omega)))
    have hme : ∀ r sl regs id', regs r = tcBaseOff M + 16 * id' → id' ≤ maxId → sl < 16 →
        (matBankExpr r sl).maxVal inp regs ≤ Btot := fun r sl regs id' hr hi hs ↦
      (matBankExpr_maxVal_le r sl inp regs).trans (by
        rw [hr]
        exact max_le (hmb_le id' sl hi hs)
          (max_le (by dsimp [maxSl, tcSlice_eq] at hBtot_sl; omega) (by omega)))
    have hst3_r5 : st3.regs 5 = tcBaseOff M + 16 * id := by
      rw [h3_lt20' 5 (by decide)]; simp [st0, hr5, base]
    have hst4_r5 : st4.regs 5 = tcBaseOff M + 16 * id := by
      rw [h4_lt20 5 (by decide)]; simp [st3', h3_lt20' 5 (by decide), st0, hr5, base]
    have he1 := hme 12 1 st.regs (2 * id) hr12 (by omega) (by decide)
    have he2 := hme 5 4 (st.setReg 13 eB).regs id (by simp [hr5, base]) (by omega) (by decide)
    have he3 := hme 11 1 ((st.setReg 13 eB).setReg 14 p1B).regs (2 * id + 1)
      (by simp [hr11]) (by omega) (by decide)
    have he4 := hme 5 3 (((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).regs id
      (by simp [hr5, base]) (by omega) (by decide)
    have he5 := hme 5 6 ((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).regs id
      (by simp [hr5, base]) (by omega) (by decide)
    have he6 := hme 5 5
      (((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).setReg 17 p3B).regs id
      (by simp [hr5, base]) (by omega) (by decide)
    have he7 := hme 5 7
      ((((((st.setReg 13 eB).setReg 14 p1B).setReg 15 dsB).setReg 16 cB).setReg 17 p3B).setReg
        18 p4B).regs id (by simp [hr5, base]) (by omega) (by decide)
    have he8 := hme 5 8 st3.regs id hst3_r5 (by omega) (by decide)
    have he9 := hme 5 9 st4.regs id hst4_r5 (by omega) (by decide)
    clear * - hM3_bd hM4_bd hM5_bd hM6_bd hmOr_bd he1 he2 he3 he4 he5 he6 he7 he8 he9
    exact max_le he1 (max_le he2 (max_le he3 (max_le he4 (max_le he5 (max_le he6 (max_le he7
      (max_le hM3_bd (max_le hM4_bd (max_le hM5_bd (max_le he8
        (max_le hM6_bd (max_le he9 hmOr_bd))))))))))))

private theorem tcPhase2Tail_spec (M : WordRAM)
    (inp : RAMInput) (st5 : RAMState)
    (id sp h maxId maxSp maxM : ℕ)
    (E P3 P5 F : Fin h → Fin h → Bool)
    (hid : 1 ≤ id) (hid_le : 2 * id + 1 ≤ maxId) (hsp_le : sp ≤ maxSp) (hm_le : 2 * h ≤ maxM)
    (h5_r0 : st5.regs 0 = sp - 1) (h5_r2 : st5.regs 2 = 2 * h)
    (h5_r7 : st5.regs 7 = tcBank M id 1) (h5_r8 : st5.regs 8 = h)
    (h5_r13 : st5.regs 13 = tcBank M (2 * id) 1) (h5_r17 : st5.regs 17 = tcBank M id 6)
    (h5_r18 : st5.regs 18 = tcBank M id 9) (h5_r19 : st5.regs 19 = tcBank M id 7)
    (h5_E : MatEq st5 (tcBank M (2 * id) 1) E) (h5_P3 : MatEq st5 (tcBank M id 6) P3)
    (h5_P5 : MatEq st5 (tcBank M id 7) P5) (h5_F : MatEq st5 (tcBank M id 9) F) :
    let maxSl := tcSlice M maxId 15
    let (stF, s2, m2) := (RAMProg.seqList tcPhase2TailList).exec inp st5
    stF.regs 4 = sp - 1 ∧
    (∀ b, b ≠ tcBank M id 1 → ∀ a, stF.mem b a = st5.mem b a) ∧
    MatEq stF (tcBank M id 1) (assembleQuad E P3 P5 F) ∧
    s2 ≤ 64 * (h * h) + 16 * h + 25 ∧
    m2 ≤ tcWordBound M maxM maxSl maxSp 0 := by
  intro maxSl
  set outB := tcBank M id 1
  set eB := tcBank M (2 * id) 1
  set p3B := tcBank M id 6
  set p5B := tcBank M id 7
  set fB := tcBank M id 9
  set st5w := (st5.setReg 35 0).setReg 36 0
  have hW1 := writeQuadProg_spec 13 7 2 8 35 36 32 33 34 (by decide) inp st5w eB outB (2 * h) h 0 0
    (by simp [st5w, h5_r13]) (by simp [st5w, h5_r7])
    (by simp [st5w, h5_r2]) (by simp [st5w, h5_r8])
    (by simp [st5w]) (by simp [st5w])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))) (by omega) (by omega)
    (fun a ha ↦ by simpa [st5w] using matEq_le_one h5_E a ha)
  apply bmmStack_with_triple ((writeQuadProg 13 7 2 8 35 36 32 33 34).exec inp st5w)
  intro st6 sW1 mW1 hpW1
  rw [hpW1] at hW1; dsimp only at hW1
  have h6_reg := hW1.1; have h6_oth := hW1.2.1; have h6_set := hW1.2.2.1
  have hsW1 := hW1.2.2.2.2.1; have hmW1 := hW1.2.2.2.2.2
  have h6_lt20 : ∀ r < 20, st6.regs r = st5.regs r := fun r hr ↦
    (h6_reg r (by omega) (by omega) (by omega)).trans (by
      simp [st5w, RAMState.setReg_regs_ne _ (by omega : r ≠ 36),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 35)])
  set st6w := (st6.setReg 35 0).setReg 36 h
  have hW2 := writeQuadProg_spec 17 7 2 8 35 36 32 33 34 (by decide) inp st6w p3B outB (2 * h) h 0 h
    (by simp [st6w, h6_lt20 17 (by decide), h5_r17])
    (by simp [st6w, h6_lt20 7 (by decide), h5_r7])
    (by simp [st6w, h6_lt20 2 (by decide), h5_r2])
    (by simp [st6w, h6_lt20 8 (by decide), h5_r8])
    (by simp [st6w]) (by simp [st6w])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    (fun a ha ↦ by
      simp only [st6w, RAMState.setReg_mem]
      rw [h6_oth p3B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      simpa [st5w] using matEq_le_one h5_P3 a ha)
  apply bmmStack_with_triple ((writeQuadProg 17 7 2 8 35 36 32 33 34).exec inp st6w)
  intro st7 sW2 mW2 hpW2
  rw [hpW2] at hW2; dsimp only at hW2
  have h7_reg := hW2.1; have h7_oth := hW2.2.1; have h7_set := hW2.2.2.1
  have h7_keep := hW2.2.2.2.1; have hsW2 := hW2.2.2.2.2.1; have hmW2 := hW2.2.2.2.2.2
  have h7_lt20 : ∀ r < 20, st7.regs r = st5.regs r := fun r hr ↦
    (h7_reg r (by omega) (by omega) (by omega)).trans (by
      simp [st6w, RAMState.setReg_regs_ne _ (by omega : r ≠ 36),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 35), h6_lt20 r hr])
  set st7w := (st7.setReg 35 h).setReg 36 0
  have hW3 := writeQuadProg_spec 19 7 2 8 35 36 32 33 34 (by decide) inp st7w p5B outB (2 * h) h h 0
    (by simp [st7w, h7_lt20 19 (by decide), h5_r19])
    (by simp [st7w, h7_lt20 7 (by decide), h5_r7])
    (by simp [st7w, h7_lt20 2 (by decide), h5_r2])
    (by simp [st7w, h7_lt20 8 (by decide), h5_r8])
    (by simp [st7w]) (by simp [st7w])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    (fun a ha ↦ by
      simp only [st7w, RAMState.setReg_mem]
      rw [h7_oth p5B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
        show st6w.mem p5B a = st6.mem p5B a from rfl,
        h6_oth p5B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      simpa [st5w] using matEq_le_one h5_P5 a ha)
  apply bmmStack_with_triple ((writeQuadProg 19 7 2 8 35 36 32 33 34).exec inp st7w)
  intro st8 sW3 mW3 hpW3
  rw [hpW3] at hW3; dsimp only at hW3
  have h8_reg := hW3.1; have h8_oth := hW3.2.1; have h8_set := hW3.2.2.1
  have h8_keep := hW3.2.2.2.1; have hsW3 := hW3.2.2.2.2.1; have hmW3 := hW3.2.2.2.2.2
  have h8_lt20 : ∀ r < 20, st8.regs r = st5.regs r := fun r hr ↦
    (h8_reg r (by omega) (by omega) (by omega)).trans (by
      simp [st7w, RAMState.setReg_regs_ne _ (by omega : r ≠ 36),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 35), h7_lt20 r hr])
  set st8w := (st8.setReg 35 h).setReg 36 h
  have hW4 := writeQuadProg_spec 18 7 2 8 35 36 32 33 34 (by decide) inp st8w fB outB (2 * h) h h h
    (by simp [st8w, h8_lt20 18 (by decide), h5_r18])
    (by simp [st8w, h8_lt20 7 (by decide), h5_r7])
    (by simp [st8w, h8_lt20 2 (by decide), h5_r2])
    (by simp [st8w, h8_lt20 8 (by decide), h5_r8])
    (by simp [st8w]) (by simp [st8w])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    (fun a ha ↦ by
      simp only [st8w, RAMState.setReg_mem]
      rw [h8_oth fB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
        show st7w.mem fB a = st7.mem fB a from rfl,
        h7_oth fB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
        show st6w.mem fB a = st6.mem fB a from rfl,
        h6_oth fB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      simpa [st5w] using matEq_le_one h5_F a ha)
  apply bmmStack_with_triple ((writeQuadProg 18 7 2 8 35 36 32 33 34).exec inp st8w)
  intro st9 sW4 mW4 hpW4
  rw [hpW4] at hW4; dsimp only at hW4
  have h9_reg := hW4.1; have h9_oth := hW4.2.1; have h9_set := hW4.2.2.1
  have h9_keep := hW4.2.2.2.1; have hsW4 := hW4.2.2.2.2.1; have hmW4 := hW4.2.2.2.2.2
  have h9_r0 : st9.regs 0 = sp - 1 := by
    rw [h9_reg 0 (by decide) (by decide) (by decide),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 36),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 35),
      h8_lt20 0 (by decide), h5_r0]
  set stF := st9.setReg 4 (sp - 1)
  have hrun : (RAMProg.seqList tcPhase2TailList).exec inp st5 =
      (stF, 9 + sW1 + sW2 + sW3 + sW4,
        max 0 (max 0 (max mW1 (max 0 (max h (max mW2 (max h (max 0 (max mW3
          (max h (max h (max mW4 (sp - 1))))))))))))) := by
    change (RAMProg.seq (.assign 35 _) (RAMProg.seq (.assign 36 _)
      (RAMProg.seq (writeQuadProg 13 7 2 8 35 36 32 33 34)
      (RAMProg.seq (.assign 35 _) (RAMProg.seq (.assign 36 _)
      (RAMProg.seq (writeQuadProg 17 7 2 8 35 36 32 33 34)
      (RAMProg.seq (.assign 35 _) (RAMProg.seq (.assign 36 _)
      (RAMProg.seq (writeQuadProg 19 7 2 8 35 36 32 33 34)
      (RAMProg.seq (.assign 35 _) (RAMProg.seq (.assign 36 _)
      (RAMProg.seq (writeQuadProg 18 7 2 8 35 36 32 33 34)
        (.assign 4 (.reg 0)))))))))))))).exec inp st5 = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show (st5.setReg 35 0).setReg 36 0 = st5w from rfl, hpW1]; dsimp only
    rw [RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 35), h6_lt20 8 (by decide), h5_r8,
      show (st6.setReg 35 0).setReg 36 h = st6w from rfl, hpW2]; dsimp only
    rw [h7_lt20 8 (by decide), h5_r8,
      show (st7.setReg 35 h).setReg 36 0 = st7w from rfl, hpW3]; dsimp only
    rw [h8_lt20 8 (by decide), h5_r8,
      RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 35), h8_lt20 8 (by decide), h5_r8,
      show (st8.setReg 35 h).setReg 36 h = st8w from rfl, hpW4]; dsimp only
    rw [h9_r0]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  rw [hrun]; dsimp only
  have hcell_ne : ∀ r1 c1 r2 c2, c1 < 2 * h → c2 < 2 * h →
      (r1 ≠ r2 ∨ c1 ≠ c2) → r1 * (2 * h) + c1 ≠ r2 * (2 * h) + c2 := by
    intro r1 c1 r2 c2 hc1 hc2 hne heq
    have h2h : 0 < 2 * h := by omega
    have hd := congrArg (· / (2 * h)) heq
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2h, Nat.div_eq_of_lt hc1, Nat.zero_add,
      Nat.add_comm, Nat.add_mul_div_right _ _ h2h, Nat.div_eq_of_lt hc2, Nat.zero_add] at hd
    have hm := congrArg (· % (2 * h)) heq
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc2] at hm
    rcases hne with h | h <;> exact h (by omega)
  refine ⟨by simp [stF], fun b hne a ↦ ?_, fun x y ↦ ?_, ?_, ?_⟩
  · simp only [stF, RAMState.setReg_mem]
    rw [h9_oth b hne, show st8w.mem b a = st8.mem b a from rfl,
      h8_oth b hne, show st7w.mem b a = st7.mem b a from rfl,
      h7_oth b hne, show st6w.mem b a = st6.mem b a from rfl,
      h6_oth b hne]
    rfl
  · simp only [stF, RAMState.setReg_mem]
    by_cases hx : x.val < h <;> by_cases hy : y.val < h <;>
      simp only [assembleQuad_eq, hx, hy, ↓reduceDIte]
    · rw [h9_keep _ (fun i hi j hj ↦
            hcell_ne x.val y.val (h + i) (h + j) y.isLt (by omega) (Or.inl (by omega))),
        show st8w.mem outB _ = st8.mem outB _ from rfl,
        h8_keep _ (fun i hi j hj ↦
          hcell_ne x.val y.val (h + i) (0 + j) y.isLt (by omega) (Or.inl (by omega))),
        show st7w.mem outB _ = st7.mem outB _ from rfl,
        h7_keep _ (fun i hi j hj ↦
          hcell_ne x.val y.val (0 + i) (h + j) y.isLt (by omega) (Or.inr (by omega))),
        show st6w.mem outB _ = st6.mem outB _ from rfl]
      simpa using (h6_set x.val hx y.val hy).trans (h5_E ⟨x.val, hx⟩ ⟨y.val, hy⟩)
    · rw [h9_keep _ (fun i hi j hj ↦
            hcell_ne x.val y.val (h + i) (h + j) y.isLt (by omega) (Or.inl (by omega))),
        show st8w.mem outB _ = st8.mem outB _ from rfl,
        h8_keep _ (fun i hi j hj ↦
          hcell_ne x.val y.val (h + i) (0 + j) y.isLt (by omega) (Or.inl (by omega))),
        show st7w.mem outB _ = st7.mem outB _ from rfl]
      have hy_eq : h + (y.val - h) = y.val := by omega
      have hset := h7_set x.val hx (y.val - h) (by omega)
      simp only [Nat.zero_add, hy_eq] at hset
      rw [hset, show st6w.mem p3B _ = st6.mem p3B _ from rfl,
        h6_oth p3B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      exact h5_P3 ⟨x.val, hx⟩ ⟨y.val - h, by omega⟩
    · rw [h9_keep _ (fun i hi j hj ↦
            hcell_ne x.val y.val (h + i) (h + j) y.isLt (by omega) (Or.inr (by omega))),
        show st8w.mem outB _ = st8.mem outB _ from rfl]
      have hx_eq : h + (x.val - h) = x.val := by omega
      have hset := h8_set (x.val - h) (by omega) y.val hy
      simp only [Nat.zero_add, hx_eq] at hset
      rw [hset, show st7w.mem p5B _ = st7.mem p5B _ from rfl,
        h7_oth p5B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
        show st6w.mem p5B _ = st6.mem p5B _ from rfl,
        h6_oth p5B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      exact h5_P5 ⟨x.val - h, by omega⟩ ⟨y.val, hy⟩
    · have hx_eq : h + (x.val - h) = x.val := by omega
      have hy_eq : h + (y.val - h) = y.val := by omega
      have hset := h9_set (x.val - h) (by omega) (y.val - h) (by omega)
      simp only [hx_eq, hy_eq] at hset
      rw [hset, show st8w.mem fB _ = st8.mem fB _ from rfl,
        h8_oth fB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
        show st7w.mem fB _ = st7.mem fB _ from rfl,
        h7_oth fB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
        show st6w.mem fB _ = st6.mem fB _ from rfl,
        h6_oth fB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      exact h5_F ⟨x.val - h, by omega⟩ ⟨y.val - h, by omega⟩
  · have h16 : 16 * h * h = 16 * (h * h) := by ring
    clear * - hsW1 hsW2 hsW3 hsW4 h16; omega
  · set Btot := tcWordBound M maxM maxSl maxSp 0
    have hBtot_mm : maxM * maxM + 20 ≤ Btot := by dsimp [Btot, tcWordBound_eq]; omega
    have hBtot_sp : maxSp + 20 ≤ Btot := by dsimp [Btot, tcWordBound_eq]; omega
    have h2hm : (2 * h) * (2 * h) ≤ maxM * maxM := Nat.mul_le_mul hm_le hm_le
    have h2h_le : 2 * h ≤ maxM * maxM := hm_le.trans (Nat.le_mul_self maxM)
    have hmb_le : ∀ id' slot, id' ≤ maxId → slot < 16 →
        tcBank M id' slot ≤ Btot := fun id' slot h1 h2 ↦ tcBank_le_wordBound M h1 h2
    have hmW1_bd : mW1 ≤ Btot := hmW1.trans (max_le
      (max_le (hmb_le (2 * id) 1 (by omega) (by decide)) (hmb_le id 1 (by omega) (by decide)))
      (max_le (by clear * - h2hm hBtot_mm; omega)
        (max_le (by clear * - h2h_le hBtot_mm; omega)
          (max_le (by clear * - h2h_le hBtot_mm; omega) (by clear * - hBtot_mm; omega)))))
    have hmW2_bd : mW2 ≤ Btot := hmW2.trans (max_le
      (max_le (hmb_le id 6 (by omega) (by decide)) (hmb_le id 1 (by omega) (by decide)))
      (max_le (by clear * - h2hm hBtot_mm; omega)
        (max_le (by clear * - h2h_le hBtot_mm; omega)
          (max_le (by clear * - h2h_le hBtot_mm; omega) (by clear * - hBtot_mm; omega)))))
    have hmW3_bd : mW3 ≤ Btot := hmW3.trans (max_le
      (max_le (hmb_le id 7 (by omega) (by decide)) (hmb_le id 1 (by omega) (by decide)))
      (max_le (by clear * - h2hm hBtot_mm; omega)
        (max_le (by clear * - h2h_le hBtot_mm; omega)
          (max_le (by clear * - h2h_le hBtot_mm; omega) (by clear * - hBtot_mm; omega)))))
    have hmW4_bd : mW4 ≤ Btot := hmW4.trans (max_le
      (max_le (hmb_le id 9 (by omega) (by decide)) (hmb_le id 1 (by omega) (by decide)))
      (max_le (by clear * - h2hm hBtot_mm; omega)
        (max_le (by clear * - h2h_le hBtot_mm; omega)
          (max_le (by clear * - h2h_le hBtot_mm; omega) (by clear * - hBtot_mm; omega)))))
    clear * - hmW1_bd hmW2_bd hmW3_bd hmW4_bd hBtot_mm hBtot_sp h2h_le hsp_le
    repeat first
      | apply max_le
      | exact hmW1_bd | exact hmW2_bd | exact hmW3_bd | exact hmW4_bd | omega

private theorem tcPhase2Prog_spec_eq (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT : BMMTimeBound M T)
    (inp : RAMInput) (st : RAMState)
    (id sp h maxId maxSp maxM : ℕ)
    (E P1 Dstar Cmat : Fin h → Fin h → Bool)
    (hid : 1 ≤ id) (_hsp : 1 ≤ sp) (hid_le : 2 * id + 1 ≤ maxId) (hsp_le : sp ≤ maxSp)
    (hm_le : 2 * h ≤ maxM)
    (hr0 : st.regs 0 = sp - 1) (hr2 : st.regs 2 = 2 * h)
    (hr5 : st.regs 5 = tcBaseOff M + 16 * id)
    (hr7 : st.regs 7 = tcBank M id 1) (hr8 : st.regs 8 = h) (hr9 : st.regs 9 = h * h)
    (hr11 : st.regs 11 = tcBaseOff M + 16 * (2 * id + 1))
    (hr12 : st.regs 12 = tcBaseOff M + 16 * (2 * id))
    (hEEq : MatEq st (tcBank M (2 * id) 1) E)
    (hP1Eq : MatEq st (tcBank M id 4) P1)
    (hDsEq : MatEq st (tcBank M (2 * id + 1) 1) Dstar)
    (hCEq : MatEq st (tcBank M id 3) Cmat)
    (hClean : ScratchClean st)
    (hSl12 : ∀ b a, st.mem (Nat.pair (tcSlice M id 12) b) a = 0)
    (hSl13 : ∀ b a, st.mem (Nat.pair (tcSlice M id 13) b) a = 0)
    (hSl14 : ∀ b a, st.mem (Nat.pair (tcSlice M id 14) b) a = 0)
    (hSl15 : ∀ b a, st.mem (Nat.pair (tcSlice M id 15) b) a = 0)
    (st' : RAMState) (s m : ℕ)
    (hp : (tcPhase2Prog M).exec inp st = (st', s, m)) :
    let maxSl := tcSlice M maxId 15
    let P3 := boolMatMul E P1; let P4 := boolMatMul Dstar Cmat
    let P5 := boolMatMul P4 E; let P6 := boolMatMul P5 P1
    let F := boolMatOr Dstar P6
    st'.regs 4 = sp - 1 ∧
    (∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 →
      ¬ InSubtreeBank M id b → ∀ a, st'.mem b a = st.mem b a) ∧
    MatEq st' (tcBank M id 1) (assembleQuad E P3 P5 F) ∧
    ScratchClean st' ∧
    s ≤ 12 * T h + 240 * (h * h) + 16 * h + 4 * M.prog.regBound + 230 ∧
    m ≤ tcWordBound M maxM maxSl maxSp (s + 1) := by
  intro maxSl P3 P4 P5 P6 F
  have hsplit : (tcPhase2Prog M).exec inp st =
      let (st5, s1, m1) := (RAMProg.seqList (tcPhase2HeadList M)).exec inp st
      let (stF, s2, m2) := (RAMProg.seqList tcPhase2TailList).exec inp st5
      (stF, s1 + s2, max m1 m2) :=
    exec_seqList_append (tcPhase2HeadList M) tcPhase2TailList inp st
  rw [hsplit] at hp
  have hH := tcPhase2Head_spec M hM T hT inp st id sp h maxId maxSp maxM E P1 Dstar Cmat
    hid hid_le hsp_le hm_le hr0 hr2 hr5 hr7 hr8 hr9 hr11 hr12 hEEq hP1Eq hDsEq hCEq
    hClean hSl12 hSl13 hSl14 hSl15
  apply bmmStack_with_triple ((RAMProg.seqList (tcPhase2HeadList M)).exec inp st)
  intro st5 s1 m1 hpH
  rw [hpH] at hH hp; dsimp only at hH hp
  have h5_r0 := hH.1; have h5_r2 := hH.2.1; have h5_r7 := hH.2.2.1; have h5_r8 := hH.2.2.2.1
  have h5_r13 := hH.2.2.2.2.1; have h5_r17 := hH.2.2.2.2.2.1
  have h5_r18 := hH.2.2.2.2.2.2.1; have h5_r19 := hH.2.2.2.2.2.2.2.1
  have h5_oth := hH.2.2.2.2.2.2.2.2.1; have h5_c13 := hH.2.2.2.2.2.2.2.2.2.1
  have h5_c20 := hH.2.2.2.2.2.2.2.2.2.2.1; have h5_c21 := hH.2.2.2.2.2.2.2.2.2.2.2.1
  have h5_E := hH.2.2.2.2.2.2.2.2.2.2.2.2.1; have h5_P3 := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h5_P5 := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h5_F := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs1 := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm1 := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTail := tcPhase2Tail_spec M inp st5 id sp h maxId maxSp maxM E P3 P5 F
    hid hid_le hsp_le hm_le h5_r0 h5_r2 h5_r7 h5_r8 h5_r13 h5_r17 h5_r18 h5_r19
    h5_E h5_P3 h5_P5 h5_F
  apply bmmStack_with_triple ((RAMProg.seqList tcPhase2TailList).exec inp st5)
  intro stF s2 m2 hpT
  rw [hpT] at hTail hp; dsimp only at hTail hp
  cases hp
  have hF_r4 := hTail.1; have hF_oth := hTail.2.1; have hF_out := hTail.2.2.1
  have hs2 := hTail.2.2.2.1; have hm2 := hTail.2.2.2.2
  have hout_ge := tcBank_ge_100 M id 1
  have hoth_nonSub : ∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 → ¬ InSubtreeBank M id b →
      ∀ a, st'.mem b a = st.mem b a := fun b h13 h20 h21 hns a ↦
    (hF_oth b (fun heq ↦ hns ⟨id, 1, 0, isDesc_refl id, by decide, heq⟩) a).trans
      (h5_oth b h13 h20 h21 hns a)
  refine ⟨hF_r4, hoth_nonSub, hF_out,
    ⟨fun a ha ↦ (hF_oth 13 (by omega) a).trans (h5_c13 a ha),
      fun a ↦ (hF_oth 20 (by omega) a).trans (h5_c20 a),
      fun a ↦ (hF_oth 21 (by omega) a).trans (h5_c21 a),
      fun a ↦ (hoth_nonSub 22 (by decide) (by decide) (by decide)
        (not_inSubtreeBank_lt100 M id 22 (by decide)) a).trans (hClean.2.2.2 a)⟩,
    by clear * - hs1 hs2; omega,
    max_le (hm1.trans (tcWordBound_mono M maxM maxSl maxSp (by omega)))
      (hm2.trans (tcWordBound_mono M maxM maxSl maxSp (by omega)))⟩

/-- Specification of `tcPhase2Prog M`: computes `P3 = E P1`, `P4 = D^* C`, `P5 = P4 E`,
`P6 = P5 P1`, `F = D^* ∨ P6`, assembles `[[E, P3], [P5, F]]` into `outBank id`, and pops. -/
theorem tcPhase2Prog_spec (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT : BMMTimeBound M T)
    (inp : RAMInput) (st : RAMState)
    (id sp h maxId maxSp maxM : ℕ)
    (E P1 Dstar Cmat : Fin h → Fin h → Bool)
    (hid : 1 ≤ id) (hsp : 1 ≤ sp) (hid_le : 2 * id + 1 ≤ maxId) (hsp_le : sp ≤ maxSp)
    (hm_le : 2 * h ≤ maxM)
    (hr0 : st.regs 0 = sp - 1) (hr2 : st.regs 2 = 2 * h)
    (hr5 : st.regs 5 = tcBaseOff M + 16 * id)
    (hr7 : st.regs 7 = tcBank M id 1) (hr8 : st.regs 8 = h) (hr9 : st.regs 9 = h * h)
    (hr11 : st.regs 11 = tcBaseOff M + 16 * (2 * id + 1))
    (hr12 : st.regs 12 = tcBaseOff M + 16 * (2 * id))
    (hEEq : MatEq st (tcBank M (2 * id) 1) E)
    (hP1Eq : MatEq st (tcBank M id 4) P1)
    (hDsEq : MatEq st (tcBank M (2 * id + 1) 1) Dstar)
    (hCEq : MatEq st (tcBank M id 3) Cmat)
    (hClean : ScratchClean st)
    (hSl12 : ∀ b a, st.mem (Nat.pair (tcSlice M id 12) b) a = 0)
    (hSl13 : ∀ b a, st.mem (Nat.pair (tcSlice M id 13) b) a = 0)
    (hSl14 : ∀ b a, st.mem (Nat.pair (tcSlice M id 14) b) a = 0)
    (hSl15 : ∀ b a, st.mem (Nat.pair (tcSlice M id 15) b) a = 0) :
    let maxSl := tcSlice M maxId 15
    let P3 := boolMatMul E P1; let P4 := boolMatMul Dstar Cmat
    let P5 := boolMatMul P4 E; let P6 := boolMatMul P5 P1
    let F := boolMatOr Dstar P6
    ∃ st' s m, (tcPhase2Prog M).exec inp st = (st', s, m) ∧
      st'.regs 4 = sp - 1 ∧
      (∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 →
        ¬ InSubtreeBank M id b → ∀ a, st'.mem b a = st.mem b a) ∧
      MatEq st' (tcBank M id 1) (assembleQuad E P3 P5 F) ∧
      ScratchClean st' ∧
      s ≤ 12 * T h + 240 * (h * h) + 16 * h + 4 * M.prog.regBound + 230 ∧
      m ≤ tcWordBound M maxM maxSl maxSp (s + 1) := by
  dsimp only
  rcases hp : (tcPhase2Prog M).exec inp st with ⟨st', s, m⟩
  exact ⟨st', s, m, rfl, tcPhase2Prog_spec_eq M hM T hT inp st id sp h maxId maxSp maxM
    E P1 Dstar Cmat hid hsp hid_le hsp_le hm_le hr0 hr2 hr5 hr7 hr8 hr9 hr11 hr12
    hEEq hP1Eq hDsEq hCEq hClean hSl12 hSl13 hSl14 hSl15 st' s m hp⟩

private def tcDispState (M : WordRAM) (st : RAMState) (id sp h ph : ℕ) : RAMState :=
  ((((((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg
    5 (tcBaseOff M + 16 * id)).setReg 6 (tcBank M id 0)).setReg 7 (tcBank M id 1)).setReg
    8 h).setReg 9 (h * h)).setReg 11 (tcBaseOff M + 16 * (2 * id + 1))).setReg
    12 (tcBaseOff M + 16 * (2 * id))

private theorem tcDispState_eq (M : WordRAM) (st : RAMState) (id sp h ph : ℕ) :
    ((((((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg
      5 (tcBaseOff M + 16 * id)).setReg 6 (tcBank M id 0)).setReg 7 (tcBank M id 1)).setReg
      8 h).setReg 9 (h * h)).setReg 11 (tcBaseOff M + 16 * (2 * id + 1))).setReg
      12 (tcBaseOff M + 16 * (2 * id)) = tcDispState M st id sp h ph := rfl

private theorem tcDispState_regs (M : WordRAM) (st : RAMState) (id sp h ph : ℕ) :
    (tcDispState M st id sp h ph).regs 0 = sp - 1 ∧
    (tcDispState M st id sp h ph).regs 1 = id ∧
    (tcDispState M st id sp h ph).regs 2 = 2 * h ∧
    (tcDispState M st id sp h ph).regs 4 = st.regs 4 ∧
    (tcDispState M st id sp h ph).regs 5 = tcBaseOff M + 16 * id ∧
    (tcDispState M st id sp h ph).regs 6 = tcBank M id 0 ∧
    (tcDispState M st id sp h ph).regs 7 = tcBank M id 1 ∧
    (tcDispState M st id sp h ph).regs 8 = h ∧
    (tcDispState M st id sp h ph).regs 9 = h * h ∧
    (tcDispState M st id sp h ph).regs 11 = tcBaseOff M + 16 * (2 * id + 1) ∧
    (tcDispState M st id sp h ph).regs 12 = tcBaseOff M + 16 * (2 * id) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tcDispState]

private theorem execWhile_frame_zero (M : WordRAM) (T : ℕ → ℕ)
    (maxM maxId maxSp : ℕ) (inp : RAMInput)
    (id sp rem : ℕ) (R : Fin (2 ^ 0) → Fin (2 ^ 0) → Bool) (st : RAMState)
    (_hid : 1 ≤ id) (hid_le : (id + 1) * 2 ^ 0 ≤ maxId) (_hm_le : 2 ^ 0 ≤ maxM)
    (hsp : 1 ≤ sp) (hsp_le : sp + 0 ≤ maxSp) (_hrefl : ∀ x, R x x = true)
    (hr4 : st.regs 4 = sp) (hstkId : st.mem 10 (sp - 1) = id)
    (hstkM : st.mem 11 (sp - 1) = 2 ^ 0) (hstkPh : st.mem 12 (sp - 1) = 0)
    (_hInEq : MatEq st (tcBank M id 0) R) (hClean : ScratchClean st)
    (_hSubZ : ∀ b, InSubtreeBank M id b → b ≠ tcBank M id 0 → ∀ a, st.mem b a = 0) :
    let maxSl := tcSlice M maxId 15
    ∃ st' s m,
      RAMProg.execWhile (.reg 4) inp ((tcStepBody M).exec inp) (tcIters 0 + rem) st =
        (let (stF, sF, mF) := RAMProg.execWhile (.reg 4) inp ((tcStepBody M).exec inp) rem st'
         (stF, s + sF, max m mF)) ∧
      st'.regs 4 = sp - 1 ∧
      (∀ t < sp - 1, st'.mem 10 t = st.mem 10 t ∧ st'.mem 11 t = st.mem 11 t ∧
        st'.mem 12 t = st.mem 12 t) ∧
      (∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → b ≠ 13 → b ≠ 20 → b ≠ 21 →
        ¬ InSubtreeBank M id b → ∀ a, st'.mem b a = st.mem b a) ∧
      MatEq st' (tcBank M id 1) (boolMatTC R) ∧
      ScratchClean st' ∧
      s ≤ tcStepBound M T 0 ∧
      m ≤ tcWordBound M maxM maxSl maxSp (s + 1) := by
  dsimp only
  set maxSl := tcSlice M maxId 15
  have hcond : (RAMExpr.reg 4).eval inp st.regs ≠ 0 := by simp [hr4]; omega
  have hsplit : tcIters 0 + rem = rem + 1 := by simp [tcIters_zero]; omega
  rw [hsplit, execWhile_succ_ne (.reg 4) inp _ rem st hcond]
  set base := tcBaseOff M + 16 * id
  set inB := tcBank M id 0
  set outB := tcBank M id 1
  set Btot := tcWordBound M maxM maxSl maxSp 26
  have hid_max : id ≤ maxId := by simp at hid_le; omega
  have hbase_le : base ≤ maxSl := by dsimp [base, maxSl, tcSlice_eq]; omega
  have hinB_le : inB ≤ Btot := tcBank_le_wordBound M hid_max (by omega)
  have houtB_le : outB ≤ Btot := tcBank_le_wordBound M hid_max (by omega)
  have hBtot_sl : maxSl + 20 ≤ Btot := by dsimp [Btot, tcWordBound_eq]; omega
  have hBtot_sp : maxSp + 20 ≤ Btot := by dsimp [Btot, tcWordBound_eq]; omega
  set mStep0 := max (max (sp - 1) (max sp 1))
    (max (max (max 10 (sp - 1)) id)
      (max (max (max 11 (sp - 1)) 1)
        (max (max (max 12 (sp - 1)) 0)
          (max (max base (max (tcBaseOff M) (max (16 * id) (max 16 id))))
            (max ((matBankExpr 5 0).maxVal inp
                (((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 1).setReg 3 0).setReg
                  5 base).regs)
              (max ((matBankExpr 5 1).maxVal inp
                  ((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 1).setReg 3 0).setReg
                    5 base).setReg 6 inB).regs)
                (max (max 1 (max 1 1))
                  (max (max outB (max 0 1)) (sp - 1)))))))))
  have hstep0 : (tcStepBody M).exec inp st =
      (((((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 1).setReg 3 0).setReg 5 base).setReg
        6 inB).setReg 7 outB).setMem outB 0 1).setReg 4 (sp - 1),
      24, mStep0) := by
    change (RAMProg.seq (.assign 0 _) (RAMProg.seq (.load 1 _ _) (RAMProg.seq (.load 2 _ _)
      (RAMProg.seq (.load 3 _ _) (RAMProg.seq (.assign 5 _) (RAMProg.seq (.assign 6 _)
      (RAMProg.seq (.assign 7 _) (.ite (.binOp .eq (.reg 2) (.lit 1))
        (RAMProg.seq (.store (.reg 7) (.lit 0) (.lit 1)) (.assign 4 (.reg 0))) _)))))))).exec
      inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 5),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 5),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 7),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
      hr4, hstkId, hstkM, hstkPh, pow_zero, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true, matBankExpr_eval]
    have hops0 : (matBankExpr 5 0).ops = 5 := rfl
    have hops1 : (matBankExpr 5 1).ops = 5 := rfl
    simp only [hops0, hops1]
    exact Prod.ext rfl (Prod.ext rfl rfl)
  rw [hstep0]
  set st' := ((((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 1).setReg 3 0).setReg
    5 base).setReg 6 inB).setReg 7 outB).setMem outB 0 1).setReg 4 (sp - 1)
  have hout_ge : 100 ≤ outB := tcBank_ge_100 M id 1
  have hmax0 : (matBankExpr 5 0).maxVal inp
      (((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 1).setReg 3 0).setReg 5 base).regs ≤
      Btot := by
    refine (matBankExpr_maxVal_le 5 0 inp _).trans ?_
    simp only [RAMState.setReg_regs_self]
    have : Nat.pair (base + 0) 0 = inB := rfl
    rw [this]; exact max_le hinB_le (max_le (by omega) (by omega))
  have hmax1 : (matBankExpr 5 1).maxVal inp
      ((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 1).setReg 3 0).setReg 5 base).setReg
        6 inB).regs ≤ Btot := by
    refine (matBankExpr_maxVal_le 5 1 inp _).trans ?_
    simp only [RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6), RAMState.setReg_regs_self]
    have : Nat.pair (base + 1) 0 = outB := rfl
    rw [this]; exact max_le houtB_le (max_le (by omega) (by omega))
  refine ⟨st', 25, max sp mStep0, ?_, by simp [st'], fun t _ ↦ ?_, fun b _ _ _ _ _ _ hnsub a ↦ ?_,
    fun i j ↦ ?_, ?_, by simp [tcStepBound_zero], ?_⟩
  · dsimp [-ne_eq]
    rw [hr4]
    apply bmmStack_with_triple (RAMProg.execWhile (.reg 4) inp ((tcStepBody M).exec inp) rem st')
    intro stF sF mF hr
    rw [hr]; dsimp only
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; simp [max_assoc]))
  · simp [st', RAMState.setMem_eq, show (10 : ℕ) ≠ outB by omega, show (11 : ℕ) ≠ outB by omega,
      show (12 : ℕ) ≠ outB by omega]
  · have hne : b ≠ outB := fun h ↦ hnsub ⟨id, 1, 0, isDesc_refl id, by decide, h⟩
    simp [st', RAMState.setMem_eq, hne]
  · simp [st', RAMState.setMem_eq, boolMatTC_one]
  · rcases hClean with ⟨c13, c20, c21, c22⟩
    refine ⟨fun a ha ↦ by simp [st', RAMState.setMem_eq, show (13 : ℕ) ≠ outB by omega, c13 a ha],
      fun a ↦ by simp [st', RAMState.setMem_eq, show (20 : ℕ) ≠ outB by omega, c20 a],
      fun a ↦ by simp [st', RAMState.setMem_eq, show (21 : ℕ) ≠ outB by omega, c21 a],
      fun a ↦ by simp [st', RAMState.setMem_eq, show (22 : ℕ) ≠ outB by omega, c22 a]⟩
  · change max sp mStep0 ≤ Btot
    clear * - hmax0 hmax1 houtB_le hBtot_sl hBtot_sp hbase_le hsp_le
    dsimp only [mStep0]
    exact max_le (by omega) (max_le (by omega)
      (max_le (by dsimp only [base] at hbase_le; omega)
        (max_le (by omega) (max_le (by omega)
          (max_le (by dsimp only [base] at hbase_le ⊢; omega)
            (max_le hmax0 (max_le hmax1
              (max_le (by omega) (max_le (max_le houtB_le (by omega)) (by omega))))))))))

-- `execWhile_frame_spec` stitches phases 0, 1, 2 and both recursive IH calls
-- cleanly by induction on `d`.
/-- **Structural-induction verification of the explicit-stack Fischer–Meyer engine**:
Starting with top-of-stack `(id, 2^d, ph = 0)` at `sp ≥ 1`, `inBank id = R` (reflexive), clean
scratch banks, and clean memory on all subtree banks other than `inBank id`, executing
`tcIters d + rem` iterations of `tcStepBody M` returns to `sp - 1` with `outBank id = R^*`,
`s ≤ tcStepBound M T d`, and `m ≤ tcWordBound M maxM (tcSlice M maxId 15) maxSp (s + 1)`. -/
theorem execWhile_frame_spec (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT : BMMTimeBound M T)
    (maxM maxId maxSp : ℕ) (inp : RAMInput) :
    let maxSl := tcSlice M maxId 15
    ∀ d : ℕ, ∀ (id sp rem : ℕ) (R : Fin (2 ^ d) → Fin (2 ^ d) → Bool) (st : RAMState),
      1 ≤ id →
      (id + 1) * 2 ^ d ≤ maxId →
      2 ^ d ≤ maxM →
      1 ≤ sp →
      sp + d ≤ maxSp →
      (∀ x, R x x = true) →
      st.regs 4 = sp →
      st.mem 10 (sp - 1) = id →
      st.mem 11 (sp - 1) = 2 ^ d →
      st.mem 12 (sp - 1) = 0 →
      MatEq st (tcBank M id 0) R →
      ScratchClean st →
      (∀ b, InSubtreeBank M id b → b ≠ tcBank M id 0 → ∀ a, st.mem b a = 0) →
      ∃ st' s m,
        RAMProg.execWhile (.reg 4) inp ((tcStepBody M).exec inp) (tcIters d + rem) st =
          (let (stF, sF, mF) := RAMProg.execWhile (.reg 4) inp ((tcStepBody M).exec inp) rem st'
           (stF, s + sF, max m mF)) ∧
        st'.regs 4 = sp - 1 ∧
        (∀ t < sp - 1, st'.mem 10 t = st.mem 10 t ∧ st'.mem 11 t = st.mem 11 t ∧
          st'.mem 12 t = st.mem 12 t) ∧
        (∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → b ≠ 13 → b ≠ 20 → b ≠ 21 →
          ¬ InSubtreeBank M id b → ∀ a, st'.mem b a = st.mem b a) ∧
        MatEq st' (tcBank M id 1) (boolMatTC R) ∧
        ScratchClean st' ∧
        s ≤ tcStepBound M T d ∧
        m ≤ tcWordBound M maxM maxSl maxSp (s + 1) := by
  intro maxSl d
  induction d with
  | zero => exact execWhile_frame_zero M T maxM maxId maxSp inp
  | succ d ih =>
    intro id sp rem R st hid hid_le hm_le hsp hsp_le hrefl hr4 hstkId hstkM hstkPh
      hInEq hClean hSubZ
    set h := 2 ^ d
    have hm_eq : 2 ^ (d + 1) = 2 * h := by dsimp [h]; ring
    have hh_pos : 1 ≤ h := Nat.one_le_pow d 2 (by omega)
    have h2id1_le : 2 * id + 1 ≤ maxId := by
      have h1 : (id + 1) * (2 * h) ≤ maxId := hm_eq ▸ hid_le
      have h2 : (id + 1) * (2 * h) = (2 * id + 2) * h := by ring
      have h3 : (2 * id + 2) * 1 ≤ (2 * id + 2) * h := Nat.mul_le_mul_left _ hh_pos
      omega
    have hR_id_le : ((2 * id + 1) + 1) * 2 ^ d ≤ maxId := by
      have : ((2 * id + 1) + 1) * 2 ^ d = (id + 1) * 2 ^ (d + 1) := by ring
      omega
    have hL_id_le : ((2 * id) + 1) * 2 ^ d ≤ maxId := by
      have : ((2 * id) + 1) * 2 ^ d ≤ (id + 1) * 2 ^ (d + 1) := by
        have h1 : (id + 1) * 2 ^ (d + 1) = (2 * id + 2) * 2 ^ d := by ring
        rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    let R' : Fin (2 * h) → Fin (2 * h) → Bool := castMat hm_eq R
    have hR'_refl : ∀ x, R' x x = true := fun x ↦ hrefl _
    have hInEq' : MatEq st (tcBank M id 0) R' := (matEq_castMat hm_eq).mpr hInEq
    have hsplit1 : tcIters (d + 1) + rem = (tcIters d + (1 + (tcIters d + (1 + rem)))) + 1 := by
      simp [tcIters_succ]; omega
    -- Step 1: Phase 0
    have hcond0 : (RAMExpr.reg 4).eval inp st.regs ≠ 0 := by simp [hr4]; omega
    rw [hsplit1, execWhile_succ_ne (.reg 4) inp _ _ st hcond0]
    obtain ⟨sD0, mD0, hD0_eq, hsD0, hmD0⟩ := tcStepBody_dispatch M inp st id sp h 0 maxId maxSp maxM
      0 hh_pos hsp (by omega) h2id1_le (by omega) (by omega) hr4 hstkId
      (by rw [← hm_eq]; exact hstkM) hstkPh
    dsimp only at hD0_eq
    simp only [↓reduceIte] at hD0_eq
    rw [tcDispState_eq] at hD0_eq
    set stP0 := tcDispState M st id sp h 0
    have hd0 := tcDispState_regs M st id sp h 0
    have hPh0 := tcPhase0Prog_spec M inp stP0 id sp h maxId maxSp maxM 0 R' hid hsp h2id1_le
      (by omega) (by omega) hd0.1 hd0.2.1 hd0.2.2.1 (hd0.2.2.2.1.trans hr4)
      hd0.2.2.2.2.2.1 hd0.2.2.2.2.2.2.2.1 hd0.2.2.2.2.2.2.2.2.2.1 hInEq' hClean
    apply bmmStack_with_triple (tcPhase0Prog.exec inp stP0)
    intro st1 sPh0 mPh0 hp0
    rw [hp0] at hPh0 hD0_eq; dsimp only at hPh0 hD0_eq
    have h1_r4 := hPh0.1; have h1_s10 := hPh0.2.1; have h1_s11 := hPh0.2.2.1
    have h1_s12 := hPh0.2.2.2.1; have h1_ph1 := hPh0.2.2.2.2.1
    have h1_stk01 := hPh0.2.2.2.2.2.1; have h1_stk2 := hPh0.2.2.2.2.2.2.1
    have h1_oth := hPh0.2.2.2.2.2.2.2.1; have h1_D := hPh0.2.2.2.2.2.2.2.2.1
    have h1_clean := hPh0.2.2.2.2.2.2.2.2.2.1
    have hsPh0 := hPh0.2.2.2.2.2.2.2.2.2.2.1; have hmPh0 := hPh0.2.2.2.2.2.2.2.2.2.2.2
    rw [hD0_eq]; dsimp only
    -- Step 2: IH on right child `2 * id + 1`
    have hR := ih (2 * id + 1) (sp + 1) (1 + (tcIters d + (1 + rem))) (quadD R') st1
      (by omega) hR_id_le (by omega) (by omega) (by omega)
      (fun x ↦ hR'_refl ⟨h + x.val, by omega⟩) h1_r4 (by simpa using h1_s10)
      (by simpa using h1_s11) (by simpa using h1_s12) h1_D h1_clean
      (fun b hb hne a ↦ by
        have hb10 : b ≠ 10 := fun heq ↦ not_inSubtreeBank_lt100 M _ 10 (by decide) (heq ▸ hb)
        have hb11 : b ≠ 11 := fun heq ↦ not_inSubtreeBank_lt100 M _ 11 (by decide) (heq ▸ hb)
        have hb12 : b ≠ 12 := fun heq ↦ not_inSubtreeBank_lt100 M _ 12 (by decide) (heq ▸ hb)
        rw [h1_oth b hb10 hb11 hb12 hne]
        exact hSubZ b (inSubtreeBank_mono (fun _ ↦ isDesc_of_right) hb)
          (fun heq ↦ (tcBank_not_inSubtree_child hid (by decide)).2 (heq ▸ hb)) a)
    rcases hR with ⟨st2, sR, mR, hR_body⟩
    have hR_eq := hR_body.1; have h2_r4 := hR_body.2.1; have h2_stk := hR_body.2.2.1
    have h2_oth := hR_body.2.2.2.1; have h2_Ds := hR_body.2.2.2.2.1
    have h2_clean := hR_body.2.2.2.2.2.1; have hsR := hR_body.2.2.2.2.2.2.1
    have hmR := hR_body.2.2.2.2.2.2.2
    rw [hR_eq]; dsimp only
    -- Step 3: Phase 1
    have h100_ne : ∀ b, 100 ≤ b →
        b ≠ 10 ∧ b ≠ 11 ∧ b ≠ 12 ∧ b ≠ 13 ∧ b ≠ 20 ∧ b ≠ 21 :=
      fun b hb ↦ by clear * - hb; omega
    have h2_r4' : st2.regs 4 = sp := by clear * - h2_r4; omega
    have hsp_sub_lt : sp - 1 < sp + 1 - 1 := by clear * - hsp; omega
    have hsp_sub_lt' : sp - 1 < sp := Nat.sub_lt hsp Nat.one_pos
    have h2_stk_top := h2_stk (sp - 1) hsp_sub_lt
    have h2_id : st2.mem 10 (sp - 1) = id :=
      h2_stk_top.1.trans ((h1_stk01 (sp - 1) hsp_sub_lt').1.trans hstkId)
    have h2_m : st2.mem 11 (sp - 1) = 2 * h :=
      h2_stk_top.2.1.trans ((h1_stk01 (sp - 1) hsp_sub_lt').2.trans (hm_eq ▸ hstkM))
    have h2_ph : st2.mem 12 (sp - 1) = 1 := h2_stk_top.2.2.trans h1_ph1
    have hcond1 : (RAMExpr.reg 4).eval inp st2.regs ≠ 0 := by
      clear * - h2_r4' hsp; simp [h2_r4']; omega
    have hsplit2 : 1 + (tcIters d + (1 + rem)) = (tcIters d + (1 + rem)) + 1 := Nat.add_comm 1 _
    rw [hsplit2, execWhile_succ_ne (.reg 4) inp _ _ st2 hcond1]
    obtain ⟨sD1, mD1, hD1_eq, hsD1, hmD1⟩ :=
      tcStepBody_dispatch M inp st2 id sp h 1 maxId maxSp maxM
      0 hh_pos hsp (by decide) h2id1_le (by clear * - hsp_le; omega)
      (by clear * - hm_le hm_eq; omega) h2_r4' h2_id h2_m h2_ph
    dsimp only at hD1_eq
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hD1_eq
    rw [tcDispState_eq] at hD1_eq
    set stP1 := tcDispState M st2 id sp h 1
    have hd1 := tcDispState_regs M st2 id sp h 1
    have h2_inR : MatEq st2 (tcBank M id 0) R' := fun i j ↦ by
      have hn := h100_ne _ (tcBank_ge_100 M id 0)
      rw [h2_oth (tcBank M id 0) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
        (tcBank_not_inSubtree_child hid (by decide)).2,
        h1_oth (tcBank M id 0) hn.1 hn.2.1 hn.2.2.1
          (tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl (by clear * - hid; omega)))]
      exact hInEq' i j
    have h2_sl_zero : ∀ slot, 10 ≤ slot → slot < 16 → ∀ b a,
        st2.mem (Nat.pair (tcSlice M id slot) b) a = 0 := fun slot hs1 hs2 b a ↦ by
      have hn := h100_ne _ (tcPair_ge_100 M id slot b)
      have hns : ¬ InSubtreeBank M (2 * id + 1) (Nat.pair (tcSlice M id slot) b) := by
        rintro ⟨id', s', b', hd, hs', heq⟩
        have hEq := tcSlice_inj hs2 hs' (Nat.pair_eq_pair.mp heq).1
        rw [← hEq.1] at hd; exact not_isDesc_right_self hid hd
      rw [h2_oth _ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2 hns,
        h1_oth _ hn.1 hn.2.1 hn.2.2.1
          (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inl (by clear * - hid; omega))))]
      exact hSubZ _ ⟨id, slot, b, isDesc_refl id, hs2, rfl⟩
        (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inr (by clear * - hs1; omega)))) a
    have hPh1 := tcPhase1Prog_spec M hM T hT inp stP1 id sp h maxId maxSp maxM R'
      (boolMatTC (quadD R')) hid hsp h2id1_le (by clear * - hsp_le; omega)
      (by clear * - hm_le hm_eq; omega)
      hd1.1 hd1.2.1 hd1.2.2.1 (hd1.2.2.2.1.trans h2_r4') hd1.2.2.2.2.1
      hd1.2.2.2.2.2.1 hd1.2.2.2.2.2.2.2.1 hd1.2.2.2.2.2.2.2.2.1
      hd1.2.2.2.2.2.2.2.2.2.1 hd1.2.2.2.2.2.2.2.2.2.2 h2_inR h2_Ds h2_clean
      (h2_sl_zero 10 (by decide) (by decide)) (h2_sl_zero 11 (by decide) (by decide))
    apply bmmStack_with_triple ((tcPhase1Prog M).exec inp stP1)
    intro st3 sPh1 mPh1 hp1
    rw [hp1] at hPh1 hD1_eq; dsimp only at hPh1 hD1_eq
    have h3_r4 := hPh1.1; have h3_s10 := hPh1.2.1; have h3_s11 := hPh1.2.2.1
    have h3_s12 := hPh1.2.2.2.1; have h3_ph2 := hPh1.2.2.2.2.1
    have h3_stk01 := hPh1.2.2.2.2.2.1; have h3_stk2 := hPh1.2.2.2.2.2.2.1
    have h3_oth := hPh1.2.2.2.2.2.2.2.1; have h3_C := hPh1.2.2.2.2.2.2.2.2.1
    have h3_P1 := hPh1.2.2.2.2.2.2.2.2.2.1; have h3_S := hPh1.2.2.2.2.2.2.2.2.2.2.1
    have h3_clean := hPh1.2.2.2.2.2.2.2.2.2.2.2.1
    have hsPh1 := hPh1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmPh1 := hPh1.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hD1_eq]; dsimp only
    -- Step 4: IH on left child `2 * id`
    let P1 := boolMatMul (quadB R') (boolMatTC (quadD R'))
    let P2 := boolMatMul P1 (quadC R')
    let S_mat := boolMatOr (quadA R') P2
    have hS_refl : ∀ x, S_mat x x = true := fun x ↦
      (boolMatOr_eq_true _ _ x x).mpr (Or.inl (hR'_refl ⟨x.val, by clear * - x; omega⟩))
    have hL := ih (2 * id) (sp + 1) (1 + rem) S_mat st3 (by clear * - hid; omega) hL_id_le
      (by clear * - hm_le hm_eq; omega) (Nat.succ_pos sp) (by clear * - hsp_le; omega)
      hS_refl h3_r4 (by simpa using h3_s10) (by simpa using h3_s11)
      (by simpa using h3_s12) h3_S h3_clean
      (fun b hb hne a ↦ by
        have hb_ge : 100 ≤ b := by
          rcases hb with ⟨id', s', b', _, _, rfl⟩; exact tcPair_ge_100 M id' s' b'
        have hn := h100_ne b hb_ge
        have hne_id : ∀ slot < 16, ∀ b', b ≠ Nat.pair (tcSlice M id slot) b' :=
          fun slot hs b' heq ↦ by
            rcases hb with ⟨id', s', b'', hd, hs', rfl⟩
            have hEq := tcSlice_inj hs' hs (Nat.pair_eq_pair.mp heq).1
            rw [hEq.1] at hd; exact not_isDesc_left_self hid hd
        rw [h3_oth b hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
          (hne_id 2 (by decide) 0) (hne_id 3 (by decide) 0) (hne_id 4 (by decide) 0)
          (hne_id 5 (by decide) 0) (hne_id 6 (by decide) 0) hne
          (hne_id 10 (by decide)) (hne_id 11 (by decide))]
        simp only [stP1, tcDispState, RAMState.setReg_mem]
        rw [h2_oth b hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
            (fun hr ↦ inSubtree_left_right_disj hid hb hr),
          h1_oth b hn.1 hn.2.1 hn.2.2.1
            (fun heq ↦ inSubtree_left_right_disj hid hb
              ⟨2 * id + 1, 0, 0, isDesc_refl _, by decide, heq⟩)]
        exact hSubZ b (inSubtreeBank_mono (fun _ ↦ isDesc_of_left) hb) (hne_id 0 (by decide) 0) a)
    rcases hL with ⟨st4, sL, mL, hL_body⟩
    have hL_eq := hL_body.1; have h4_r4 := hL_body.2.1; have h4_stk := hL_body.2.2.1
    have h4_oth := hL_body.2.2.2.1; have h4_E := hL_body.2.2.2.2.1
    have h4_clean := hL_body.2.2.2.2.2.1; have hsL := hL_body.2.2.2.2.2.2.1
    have hmL := hL_body.2.2.2.2.2.2.2
    rw [hL_eq]; dsimp only
    -- Step 5: Phase 2
    have h4_r4' : st4.regs 4 = sp := by clear * - h4_r4; omega
    have h4_stk_top := h4_stk (sp - 1) hsp_sub_lt
    have h4_id : st4.mem 10 (sp - 1) = id :=
      h4_stk_top.1.trans ((h3_stk01 (sp - 1) hsp_sub_lt').1.trans h2_id)
    have h4_m : st4.mem 11 (sp - 1) = 2 * h :=
      h4_stk_top.2.1.trans ((h3_stk01 (sp - 1) hsp_sub_lt').2.trans h2_m)
    have h4_ph : st4.mem 12 (sp - 1) = 2 := h4_stk_top.2.2.trans h3_ph2
    have hcond2 : (RAMExpr.reg 4).eval inp st4.regs ≠ 0 := by
      clear * - h4_r4' hsp; simp [h4_r4']; omega
    have hsplit3 : 1 + rem = rem + 1 := Nat.add_comm 1 rem
    rw [hsplit3, execWhile_succ_ne (.reg 4) inp _ _ st4 hcond2]
    obtain ⟨sD2, mD2, hD2_eq, hsD2, hmD2⟩ :=
      tcStepBody_dispatch M inp st4 id sp h 2 maxId maxSp maxM
      0 hh_pos hsp (by decide) h2id1_le (by clear * - hsp_le; omega)
      (by clear * - hm_le hm_eq; omega) h4_r4' h4_id h4_m h4_ph
    dsimp only at hD2_eq
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hD2_eq
    rw [tcDispState_eq] at hD2_eq
    set stP2 := tcDispState M st4 id sp h 2
    have hd2 := tcDispState_regs M st4 id sp h 2
    have h4_P1 : MatEq st4 (tcBank M id 4) P1 := fun i j ↦ by
      have hn := h100_ne _ (tcBank_ge_100 M id 4)
      rw [h4_oth (tcBank M id 4) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
        (tcBank_not_inSubtree_child hid (by decide)).1]
      exact h3_P1 i j
    have h4_C : MatEq st4 (tcBank M id 3) (quadC R') := fun i j ↦ by
      have hn := h100_ne _ (tcBank_ge_100 M id 3)
      rw [h4_oth (tcBank M id 3) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
        (tcBank_not_inSubtree_child hid (by decide)).1]
      exact h3_C i j
    have h2id_ne : 2 * id + 1 ≠ id := by clear * - hid; omega
    have h2id_ne2 : 2 * id + 1 ≠ 2 * id := by omega
    have h4_Ds : MatEq st4 (tcBank M (2 * id + 1) 1) (boolMatTC (quadD R')) := fun i j ↦ by
      have hn := h100_ne _ (tcBank_ge_100 M (2 * id + 1) 1)
      rw [h4_oth (tcBank M (2 * id + 1) 1) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1
          hn.2.2.2.2.2
          (fun hl ↦ inSubtree_left_right_disj hid hl
            ⟨2 * id + 1, 1, 0, isDesc_refl _, by decide, rfl⟩),
        h3_oth (tcBank M (2 * id + 1) 1) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1
          hn.2.2.2.2.2
          (tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne))
          (tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne))
          (tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne))
          (tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne))
          (tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne))
          (tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne2))
          (fun b' ↦ tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne))
          (fun b' ↦ tcBank_ne_of_ne_slice (by decide) (by decide) (Or.inl h2id_ne))]
      exact h2_Ds i j
    have h4_sl_zero : ∀ slot, 12 ≤ slot → slot < 16 → ∀ b a,
        st4.mem (Nat.pair (tcSlice M id slot) b) a = 0 := fun slot hs1 hs2 b a ↦ by
      have hn := h100_ne _ (tcPair_ge_100 M id slot b)
      have hnsL : ¬ InSubtreeBank M (2 * id) (Nat.pair (tcSlice M id slot) b) := by
        rintro ⟨id', s', b', hd, hs', heq⟩
        have hEq := tcSlice_inj hs2 hs' (Nat.pair_eq_pair.mp heq).1
        rw [← hEq.1] at hd; exact not_isDesc_left_self hid hd
      rw [h4_oth _ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2 hnsL,
        h3_oth _ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
          (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inr (by clear * - hs1; omega))))
          (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inr (by clear * - hs1; omega))))
          (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inr (by clear * - hs1; omega))))
          (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inr (by clear * - hs1; omega))))
          (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inr (by clear * - hs1; omega))))
          (Ne.symm (tcBank_ne_of_ne_slice (by decide) hs2 (Or.inl (by clear * - hid; omega))))
          (fun b' heq ↦ by
            have h' := (tcSlice_inj (M := M) hs2 (by decide) (Nat.pair_eq_pair.mp heq).1).2
            clear * - hs1 h'; omega)
          (fun b' heq ↦ by
            have h' := (tcSlice_inj (M := M) hs2 (by decide) (Nat.pair_eq_pair.mp heq).1).2
            clear * - hs1 h'; omega)]
      exact h2_sl_zero slot (by clear * - hs1; omega) hs2 b a
    apply bmmStack_with_triple ((tcPhase2Prog M).exec inp stP2)
    intro st5 sPh2 mPh2 hp2
    have hPh2 := tcPhase2Prog_spec_eq M hM T hT inp stP2 id sp h maxId maxSp maxM
      (boolMatTC S_mat) P1 (boolMatTC (quadD R')) (quadC R') hid hsp h2id1_le
      (by clear * - hsp_le; omega) (by clear * - hm_le hm_eq; omega)
      hd2.1 hd2.2.2.1 hd2.2.2.2.2.1 hd2.2.2.2.2.2.2.1 hd2.2.2.2.2.2.2.2.1
      hd2.2.2.2.2.2.2.2.2.1 hd2.2.2.2.2.2.2.2.2.2.1 hd2.2.2.2.2.2.2.2.2.2.2
      h4_E h4_P1 h4_Ds h4_C h4_clean
      (h4_sl_zero 12 (by decide) (by decide)) (h4_sl_zero 13 (by decide) (by decide))
      (h4_sl_zero 14 (by decide) (by decide)) (h4_sl_zero 15 (by decide) (by decide))
      st5 sPh2 mPh2 hp2
    rw [hp2] at hD2_eq; dsimp only at hPh2 hD2_eq
    have h5_r4 := hPh2.1; have h5_oth := hPh2.2.1; have h5_out := hPh2.2.2.1
    have h5_clean := hPh2.2.2.2.1; have hsPh2 := hPh2.2.2.2.2.1; have hmPh2 := hPh2.2.2.2.2.2
    rw [hD2_eq]; dsimp only
    set sTot := 1 + (sD0 + sPh0) + sR + (1 + (sD1 + sPh1)) + sL + (1 + (sD2 + sPh2))
    set mTot := max sp (max (max mD0 mPh0) (max mR (max sp (max (max mD1 mPh1)
      (max mL (max sp (max mD2 mPh2)))))))
    refine ⟨st5, sTot, mTot, ?_, h5_r4, fun t ht ↦ ?_, fun b h10 h11 h12 h13 h20 h21 hns a ↦ ?_,
      ?_, h5_clean, ?_, ?_⟩
    · dsimp [-ne_eq]
      rw [hr4, h2_r4', h4_r4']
      apply bmmStack_with_triple (RAMProg.execWhile (.reg 4) inp ((tcStepBody M).exec inp) rem st5)
      intro stF sF mF hr
      rw [hr]; dsimp only
      exact Prod.ext rfl (Prod.ext (by clear * -; dsimp only [sTot]; omega)
        (by simp [mTot, max_assoc]))
    · have h5_stk : ∀ bk, bk = 10 ∨ bk = 11 ∨ bk = 12 → st5.mem bk t = st4.mem bk t :=
        fun bk hbk ↦ h5_oth bk (by clear * - hbk; omega) (by clear * - hbk; omega)
          (by clear * - hbk; omega)
          (not_inSubtreeBank_lt100 M id bk (by clear * - hbk; omega)) t
      have ht_sp : t < sp := Nat.lt_of_lt_of_le ht (Nat.sub_le sp 1)
      have ht_sp1 : t < sp + 1 - 1 := by clear * - ht_sp; omega
      have h4t := h4_stk t ht_sp1
      have h3t01 := h3_stk01 t ht_sp
      have h3t2 := h3_stk2 t ht
      have h2t := h2_stk t ht_sp1
      have h1t01 := h1_stk01 t ht_sp
      have h1t2 := h1_stk2 t ht
      exact ⟨(h5_stk 10 (Or.inl rfl)).trans (h4t.1.trans (h3t01.1.trans (h2t.1.trans h1t01.1))),
        (h5_stk 11 (Or.inr (Or.inl rfl))).trans
          (h4t.2.1.trans (h3t01.2.trans (h2t.2.1.trans h1t01.2))),
        (h5_stk 12 (Or.inr (Or.inr rfl))).trans (h4t.2.2.trans (h3t2.trans (h2t.2.2.trans h1t2)))⟩
    · have hnsL : ¬ InSubtreeBank M (2 * id) b :=
        fun hl ↦ hns (inSubtreeBank_mono (fun _ ↦ isDesc_of_left) hl)
      have hnsR : ¬ InSubtreeBank M (2 * id + 1) b :=
        fun hr ↦ hns (inSubtreeBank_mono (fun _ ↦ isDesc_of_right) hr)
      have hne_id : ∀ slot < 16, ∀ b', b ≠ Nat.pair (tcSlice M id slot) b' :=
        fun slot hs b' heq ↦ hns ⟨id, slot, b', isDesc_refl id, hs, heq⟩
      rw [h5_oth b h13 h20 h21 hns a]
      simp only [stP2, tcDispState, RAMState.setReg_mem]
      rw [h4_oth b h10 h11 h12 h13 h20 h21 hnsL a,
        h3_oth b h10 h11 h12 h13 h20 h21 (hne_id 2 (by decide) 0) (hne_id 3 (by decide) 0)
          (hne_id 4 (by decide) 0) (hne_id 5 (by decide) 0) (hne_id 6 (by decide) 0)
          (fun heq ↦ hnsL ⟨2 * id, 0, 0, isDesc_refl _, by decide, heq⟩)
          (hne_id 10 (by decide)) (hne_id 11 (by decide)) a]
      simp only [stP1, tcDispState, RAMState.setReg_mem]
      rw [h2_oth b h10 h11 h12 h13 h20 h21 hnsR a,
        h1_oth b h10 h11 h12 (fun heq ↦ hnsR ⟨2 * id + 1, 0, 0, isDesc_refl _, by decide, heq⟩) a]
      rfl
    · have hFM := blockTC_eq_reflTransGen R'
      intro i j
      have h1 := h5_out (i.cast hm_eq) (j.cast hm_eq)
      rw [hFM (i.cast hm_eq) (j.cast hm_eq), boolMatTC_castMat hm_eq R] at h1
      simpa [Fin.val_cast, hm_eq] using h1
    · have hh_sq : h ≤ h * h := Nat.le_mul_self h
      clear * - hsD0 hsPh0 hsR hsD1 hsPh1 hsL hsD2 hsPh2 hh_sq
      dsimp only [tcStepBound_zero, tcStepBound_succ, sTot, h] at *; omega
    · have hmono : ∀ S', S' ≤ sTot + 1 →
          tcWordBound M maxM maxSl maxSp S' ≤ tcWordBound M maxM maxSl maxSp (sTot + 1) :=
        fun _ hle ↦ tcWordBound_mono M maxM maxSl maxSp hle
      have hspB : sp ≤ tcWordBound M maxM maxSl maxSp (sTot + 1) := by
        clear * - hsp_le; dsimp [tcWordBound_eq]; omega
      exact max_le hspB (max_le
        (max_le (hmD0.trans (hmono 0 (Nat.zero_le _))) (hmPh0.trans (hmono 0 (Nat.zero_le _))))
        (max_le (hmR.trans (hmono (sR + 1) (by clear * -; dsimp only [sTot]; omega)))
          (max_le hspB (max_le
            (max_le (hmD1.trans (hmono 0 (Nat.zero_le _)))
              (hmPh1.trans (hmono (sPh1 + 1) (by clear * -; dsimp only [sTot]; omega))))
            (max_le (hmL.trans (hmono (sL + 1) (by clear * -; dsimp only [sTot]; omega)))
              (max_le hspB (max_le (hmD2.trans (hmono 0 (Nat.zero_le _)))
                (hmPh2.trans (hmono (sPh2 + 1) (by clear * -; dsimp only [sTot]; omega))))))))))

end

end Papers.arxiv_2101_01945


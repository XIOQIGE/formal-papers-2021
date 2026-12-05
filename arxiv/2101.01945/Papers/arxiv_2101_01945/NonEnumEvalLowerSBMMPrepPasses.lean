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

public import Papers.arxiv_2101_01945.NonEnumEvalLowerSBMMMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Passes 1–3 Verification Helpers for `sbmmPrep`)

Factors the first three linear-time passes of `sbmmPrep` (header + `listA` map/degrees, `listB`
map/degrees, and CSR offset prefix sum) into standalone theorems so each pass verifies cleanly
within default Lean heartbeats.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Phase 0 header initialization of `sbmmPrep`. -/
@[expose] def sbmmInitProg : RAMProg := RAMProg.seqList
  [ .readIn 0 0 (.lit 0), .readIn 1 0 (.lit 1), .readIn 2 0 (.lit 2), .assign 3 (.lit 0) ]

/-- Pass 1 loop body of `sbmmPrep` over `listA`. -/
@[expose] def sbmmBody1 : RAMProg := RAMProg.seqList
  [ .readIn 5 1 (.reg 4), .readIn 6 2 (.reg 4)
  , .load 7 (.lit 20) (.reg 5)
  , .ite (.binOp .eq (.reg 7) (.lit 0))
      (RAMProg.seqList
        [ .store (.lit 20) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
        , .store (.lit 23) (.reg 3) (.reg 5)
        , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
      .skip
  , .load 7 (.lit 21) (.reg 6)
  , .ite (.binOp .eq (.reg 7) (.lit 0))
      (RAMProg.seqList
        [ .store (.lit 21) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
        , .store (.lit 23) (.reg 3) (.reg 6)
        , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
      .skip
  , .load 7 (.lit 20) (.reg 5)
  , .assign 8 (.binOp .sub (.reg 7) (.lit 1))
  , .load 9 (.lit 24) (.reg 8)
  , .store (.lit 24) (.reg 8) (.binOp .add (.reg 9) (.lit 1))
  ]

/-- Pass 2 loop body of `sbmmPrep` over `listB`. -/
@[expose] def sbmmBody2 : RAMProg := RAMProg.seqList
  [ .readIn 5 3 (.reg 4), .readIn 6 4 (.reg 4)
  , .load 7 (.lit 21) (.reg 5)
  , .ite (.binOp .eq (.reg 7) (.lit 0))
      (RAMProg.seqList
        [ .store (.lit 21) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
        , .store (.lit 23) (.reg 3) (.reg 5)
        , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
      .skip
  , .load 7 (.lit 22) (.reg 6)
  , .ite (.binOp .eq (.reg 7) (.lit 0))
      (RAMProg.seqList
        [ .store (.lit 22) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
        , .store (.lit 23) (.reg 3) (.reg 6)
        , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
      .skip
  , .load 7 (.lit 21) (.reg 5)
  , .assign 8 (.binOp .sub (.reg 7) (.lit 1))
  , .load 9 (.lit 24) (.reg 8)
  , .store (.lit 24) (.reg 8) (.binOp .add (.reg 9) (.lit 1))
  ]

/-- Pass 3 prefix-sum loop body of `sbmmPrep`. -/
@[expose] def sbmmBody3 : RAMProg := RAMProg.seqList
  [ .store (.lit 11) (.binOp .mul (.lit 2) (.reg 4)) (.reg 10)
  , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 4)) (.lit 1)) (.reg 10)
  , .store (.lit 25) (.reg 4) (.reg 10)
  , .load 7 (.lit 24) (.reg 4)
  , .assign 10 (.binOp .add (.reg 10) (.reg 7))
  ]

/-- Pass 4 scatter loop body of `sbmmPrep` over `listA`. -/
@[expose] def sbmmBody4 : RAMProg := RAMProg.seqList
  [ .readIn 5 1 (.reg 4), .readIn 6 2 (.reg 4)
  , .load 7 (.lit 20) (.reg 5), .assign 8 (.binOp .sub (.reg 7) (.lit 1))
  , .load 7 (.lit 21) (.reg 6), .assign 9 (.binOp .sub (.reg 7) (.lit 1))
  , .load 11 (.lit 25) (.reg 8)
  , .store (.lit 12) (.reg 11) (.reg 9)
  , .store (.lit 25) (.reg 8) (.binOp .add (.reg 11) (.lit 1))
  ]

theorem sbmmBody4_eq :
    sbmmBody4 =
      RAMProg.seqList
        [ .readIn 5 1 (.reg 4), .readIn 6 2 (.reg 4)
        , .load 7 (.lit 20) (.reg 5), .assign 8 (.binOp .sub (.reg 7) (.lit 1))
        , .load 7 (.lit 21) (.reg 6), .assign 9 (.binOp .sub (.reg 7) (.lit 1))
        , .load 11 (.lit 25) (.reg 8)
        , .store (.lit 12) (.reg 11) (.reg 9)
        , .store (.lit 25) (.reg 8) (.binOp .add (.reg 11) (.lit 1))
        ] := rfl

/-- Pass 5 scatter loop body of `sbmmPrep` over `listB`. -/
@[expose] def sbmmBody5 : RAMProg := RAMProg.seqList
  [ .readIn 5 3 (.reg 4), .readIn 6 4 (.reg 4)
  , .load 7 (.lit 21) (.reg 5), .assign 8 (.binOp .sub (.reg 7) (.lit 1))
  , .load 7 (.lit 22) (.reg 6), .assign 9 (.binOp .sub (.reg 7) (.lit 1))
  , .load 11 (.lit 25) (.reg 8)
  , .store (.lit 12) (.reg 11) (.reg 9)
  , .store (.lit 25) (.reg 8) (.binOp .add (.reg 11) (.lit 1))
  ]

theorem sbmmBody5_eq :
    sbmmBody5 =
      RAMProg.seqList
        [ .readIn 5 3 (.reg 4), .readIn 6 4 (.reg 4)
        , .load 7 (.lit 21) (.reg 5), .assign 8 (.binOp .sub (.reg 7) (.lit 1))
        , .load 7 (.lit 22) (.reg 6), .assign 9 (.binOp .sub (.reg 7) (.lit 1))
        , .load 11 (.lit 25) (.reg 8)
        , .store (.lit 12) (.reg 11) (.reg 9)
        , .store (.lit 25) (.reg 8) (.binOp .add (.reg 11) (.lit 1))
        ] := rfl

/-- Phase 6 finalization program of `sbmmPrep`. -/
@[expose] def sbmmFinProg : RAMProg := RAMProg.seqList
  [ .store (.lit 10) (.lit 0) (.reg 3), .store (.lit 10) (.lit 1) (.lit 2)
  , .store (.lit 10) (.lit 2) (.reg 10)
  , .store (.lit 13) (.lit 0) (.lit 3), .store (.lit 13) (.lit 1) (.lit 1)
  , .store (.lit 13) (.lit 2) (.lit 1)
  , .assign 30 (.lit 3)
  , .assign 31 (.binOp .add (.binOp .mul (.lit 2) (.reg 3)) (.lit 1))
  , .assign 32 (.reg 10), .assign 33 (.lit 3), .assign 38 (.lit 0)
  , .assign 34 (.lit 10), .assign 35 (.lit 11), .assign 36 (.lit 12)
  , .assign 37 (.lit 13), .assign 39 (.lit 14)
  ]

theorem sbmmFinProg_eq :
    sbmmFinProg =
      RAMProg.seqList
        [ .store (.lit 10) (.lit 0) (.reg 3), .store (.lit 10) (.lit 1) (.lit 2)
        , .store (.lit 10) (.lit 2) (.reg 10)
        , .store (.lit 13) (.lit 0) (.lit 3), .store (.lit 13) (.lit 1) (.lit 1)
        , .store (.lit 13) (.lit 2) (.lit 1)
        , .assign 30 (.lit 3)
        , .assign 31 (.binOp .add (.binOp .mul (.lit 2) (.reg 3)) (.lit 1))
        , .assign 32 (.reg 10), .assign 33 (.lit 3), .assign 38 (.lit 0)
        , .assign 34 (.lit 10), .assign 35 (.lit 11), .assign 36 (.lit 12)
        , .assign 37 (.lit 13), .assign 39 (.lit 14)
        ] := rfl

/-- Prefix sum of adjacency-list lengths in `sbmmDB I`. -/
@[expose] def sbmmOffFn (I : SBMMInst) (u : ℕ) : ℕ :=
  ∑ v ∈ Finset.range u, (sbmmAdjNat I v).length

theorem sbmmOffFn_eq (I : SBMMInst) (u : ℕ) :
    sbmmOffFn I u = ∑ v ∈ Finset.range u, (sbmmAdjNat I v).length := rfl

theorem sbmmPrep_seqList_append (inp : RAMInput) (xs ys : List RAMProg) (hy : ys ≠ [])
    (st : RAMState) :
    (RAMProg.seqList (xs ++ ys)).exec inp st =
      let r1 := (RAMProg.seqList xs).exec inp st
      let r2 := (RAMProg.seqList ys).exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
  induction xs generalizing st with
  | nil =>
    simp only [List.nil_append, RAMProg.seqList_nil,
      RAMProg.exec_skip,
      Nat.zero_add, Nat.zero_max]
  | cons x xs ih =>
    cases xs with
    | nil => cases ys with | nil => exact (hy rfl).elim | cons y ys' => rfl
    | cons x' xs' =>
      change (RAMProg.seq x (RAMProg.seqList ((x' :: xs') ++ ys))).exec inp st = _
      dsimp only [RAMProg.exec_seq]; rw [ih]
      exact Prod.ext rfl (Prod.ext (Nat.add_assoc _ _ _).symm (max_assoc _ _ _).symm)

theorem sbmmOffFn_total (I : SBMMInst) :
    sbmmOffFn I (sbmmMap I).numV = I.listA.length + I.listB.length := by
  dsimp only [sbmmOffFn]
  have hE := sbmmDB_card_edges I
  change (sbmmDB I).toAdjSigmaGraph.toSigmaGraph.edges.card = I.listA.length + I.listB.length at hE
  rw [AdjSigmaGraph.card_toSigmaGraph_edges] at hE
  rw [← hE]
  have hsum :
      (∑ u : Fin (sbmmDB I).numVerts, ∑ x : Option (Fin 1), ((sbmmDB I).adj u x).length) =
        ∑ u ∈ Finset.range (sbmmMap I).numV, (sbmmAdjNat I u).length := by
    rw [← Fin.sum_univ_eq_sum_range (fun u ↦ (sbmmAdjNat I u).length)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Fintype.sum_option, List.length_nil, Nat.zero_add, Fintype.sum_unique,
      sbmmDB_numVerts, sbmmDB_adj, List.length_map, List.length_attach]
  exact hsum.symm

theorem sbmmOffFn_le (I : SBMMInst) {u : ℕ} (hu : u ≤ (sbmmMap I).numV) :
    sbmmOffFn I u ≤ I.listA.length + I.listB.length := by
  rw [← sbmmOffFn_total I]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hu)

/-- Specification of Phase 0 + Pass 1 (`sbmmInitProg` followed by
`forRange 4 (.reg 1) sbmmBody1`). -/
theorem sbmmPrep_pass1_spec (I : SBMMInst) :
    let inp₁ := encodeSBMM I
    let n := I.n
    let lenA := I.listA.length
    let lenB := I.listB.length
    let E := lenA + lenB
    let WB := max (n + 2) (4 * E + 30)
    let st0 : RAMState := (((RAMState.init.setReg 0 n).setReg 1 lenA).setReg 2 lenB).setReg 3 0
    ∃ s0 m0 st1 s1 m1,
      sbmmInitProg.exec inp₁ .init = (st0, s0, m0) ∧ s0 ≤ 8 ∧ m0 ≤ WB ∧
      RAMProg.execFor 4 (sbmmBody1.exec inp₁) lenA 0 st0 = (st1, s1, m1) ∧
      st1.regs 0 = n ∧ st1.regs 1 = lenA ∧ st1.regs 2 = lenB ∧
      st1.regs 3 = (sbmmMapA I lenA).numV ∧
      (∀ r ≥ 20, st1.regs r = 0) ∧
      (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, st1.mem b a = 0) ∧
      (∀ x, st1.mem 20 x = (sbmmMapA I lenA).id0 x) ∧
      (∀ x, st1.mem 21 x = (sbmmMapA I lenA).id1 x) ∧
      (∀ x, st1.mem 22 x = (sbmmMapA I lenA).id2 x) ∧
      (∀ v, st1.mem 23 v = (sbmmMapA I lenA).orig v) ∧
      (∀ u, st1.mem 24 u = if u < (sbmmMapA I lenA).numV ∧ (sbmmMapA I lenA).layer u = 0 then
        ((I.listA.take lenA).filter (fun p ↦ p.1.val = (sbmmMapA I lenA).orig u)).length else 0) ∧
      s1 ≤ 36 * lenA ∧ m1 ≤ max lenA WB := by
  set inp₁ := encodeSBMM I; set n := I.n; set lenA := I.listA.length; set lenB := I.listB.length
  set E := lenA + lenB; set WB := max (n + 2) (4 * E + 30)
  have hWB_n : n + 2 ≤ WB := le_max_left _ _
  have hWB_E : 4 * E + 30 ≤ WB := le_max_right _ _
  have hreads := encodeSBMM_reads I
  set st0 : RAMState := (((RAMState.init.setReg 0 n).setReg 1 lenA).setReg 2 lenB).setReg 3 0
  have hinit : ∃ s0 m0, sbmmInitProg.exec inp₁ .init = (st0, s0, m0) ∧ s0 ≤ 8 ∧ m0 ≤ WB := by
    dsimp [-ne_eq, sbmmInitProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hreads.1, hreads.2.1, hreads.2.2.1]
    refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
    repeat' first | apply max_le | omega
  rcases hinit with ⟨s0, m0, hp0, hs0, hm0⟩
  let Inv1 : ℕ → RAMState → Prop := fun t s ↦
    let mt := sbmmMapA I t
    s.regs 0 = n ∧ s.regs 1 = lenA ∧ s.regs 2 = lenB ∧ s.regs 3 = mt.numV ∧
    (∀ r ≥ 20, s.regs r = 0) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, s.mem b a = 0) ∧
    (∀ x, s.mem 20 x = mt.id0 x) ∧ (∀ x, s.mem 21 x = mt.id1 x) ∧
    (∀ x, s.mem 22 x = mt.id2 x) ∧ (∀ v, s.mem 23 v = mt.orig v) ∧
    (∀ u, s.mem 24 u = if u < mt.numV ∧ mt.layer u = 0 then
        ((I.listA.take t).filter (fun p ↦ p.1.val = mt.orig u)).length else 0)
  have hP1 := RAMProg.execFor_inv 4 (sbmmBody1.exec inp₁) lenA Inv1 (fun _ ↦ 35) WB
    (fun t ht s hs ↦ by
      rcases hs with ⟨r0, r1, r2, r3, r20, hoth, hm20, hm21, hm22, hm23, hm24⟩
      set mt := sbmmMapA I t
      obtain ⟨hmt_wf, hmt_num, hmt_A, _⟩ := sbmmMapA_spec I t ht.le
      change mt.numV ≤ 2 * t at hmt_num
      set p := I.listA[t]
      set m1 := mt.add0 p.1.val
      set m2 := m1.add1 p.2.val
      have hm2_eq : sbmmMapA I (t + 1) = m2 := sbmmMapA_succ I ht
      obtain ⟨hm1_wf, hm1_ne, hm1_num, hm1_0p, _, _, hm1_ol⟩ := SBMMMap.wf_add0 hmt_wf p.1.isLt
      obtain ⟨hm2_wf, _, hm2_num, hm2_0p, _, _, hm2_ol⟩ := SBMMMap.wf_add1 hm1_wf p.2.isLt
      change m1.numV ≤ mt.numV + 1 at hm1_num
      change m2.numV ≤ m1.numV + 1 at hm2_num
      have hread : inp₁.read 1 t = p.1.val ∧ inp₁.read 2 t = p.2.val := hreads.2.2.2.1 t ht
      have hp1_lt : p.1.val < n := p.1.isLt
      have hp2_lt : p.2.val < n := p.2.isLt
      have hm1_num_le : m1.numV ≤ 2 * lenA := by omega
      have hm1_ge : mt.numV ≤ m1.numV := by dsimp only [m1, SBMMMap.add0_eq]; split_ifs <;> simp
      have hm2_ge : m1.numV ≤ m2.numV := by dsimp only [m2, SBMMMap.add1_eq]; split_ifs <;> simp
      have hm2_num_le : m2.numV ≤ 2 * lenA := by omega
      have hstepA : ∃ stA sA mA,
          (RAMProg.seqList
            [ .readIn 5 1 (.reg 4), .readIn 6 2 (.reg 4), .load 7 (.lit 20) (.reg 5)
            , .ite (.binOp .eq (.reg 7) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 20) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
                  , .store (.lit 23) (.reg 3) (.reg 5)
                  , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                .skip ]).exec inp₁ (s.setReg 4 t) = (stA, sA, mA) ∧
          stA.regs 0 = n ∧ stA.regs 1 = lenA ∧ stA.regs 2 = lenB ∧ stA.regs 3 = m1.numV ∧
          stA.regs 5 = p.1.val ∧ stA.regs 6 = p.2.val ∧ (∀ r ≥ 20, stA.regs r = 0) ∧
          (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, stA.mem b a = 0) ∧
          (∀ x, stA.mem 20 x = m1.id0 x) ∧ (∀ x, stA.mem 21 x = m1.id1 x) ∧
          (∀ x, stA.mem 22 x = m1.id2 x) ∧ (∀ v, stA.mem 23 v = m1.orig v) ∧
          (∀ u, stA.mem 24 u = s.mem 24 u) ∧ sA ≤ 14 ∧ mA ≤ WB := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 5),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4),
          hread.1, hread.2, hm20, r3]
        by_cases hz : mt.id0 p.1.val = 0
        · simp only [hz, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
          refine ⟨_, _, _, rfl, by simp [r0], by simp [r1], by simp [r2],
            by simp [m1, SBMMMap.add0_eq, hz], by simp, by simp,
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 7 by omega,
              show r ≠ 6 by omega, show r ≠ 5 by omega, show r ≠ 4 by omega,
              r20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [RAMState.setMem_eq, hb0, hb3,
              hoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by
              dsimp only [m1, SBMMMap.add0_eq]; simp only [hz, ↓reduceIte]
              by_cases hx : x = p.1.val <;> simp [RAMState.setMem_eq, Function.update, hx, hm20],
            fun x ↦ by dsimp only [m1, SBMMMap.add0_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hm21],
            fun x ↦ by dsimp only [m1, SBMMMap.add0_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hm22],
            fun v ↦ by
              dsimp only [m1, SBMMMap.add0_eq]; simp only [hz, ↓reduceIte]
              by_cases hv : v = mt.numV <;> simp [RAMState.setMem_eq, Function.update, hv, hm23],
            fun u ↦ by simp [RAMState.setMem_eq], by omega, by repeat' first | apply max_le | omega⟩
        · simp only [hz, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
          have hle : mt.id0 p.1.val ≤ mt.numV := hmt_wf.1 p.1.val
          refine ⟨_, _, _, rfl, by simp [r0], by simp [r1], by simp [r2],
            by simp [m1, SBMMMap.add0_eq, hz, r3], by simp, by simp,
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 7 by omega, show r ≠ 6 by omega,
              show r ≠ 5 by omega, show r ≠ 4 by omega, r20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [hoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by simp [m1, SBMMMap.add0_eq, hz, hm20],
            fun x ↦ by simp [m1, SBMMMap.add0_eq, hz, hm21],
            fun x ↦ by simp [m1, SBMMMap.add0_eq, hz, hm22],
            fun v ↦ by simp [m1, SBMMMap.add0_eq, hz, hm23],
            fun u ↦ rfl, by omega, by repeat' first | apply max_le | omega⟩
      rcases hstepA with ⟨stA, sA, mA, hpA, hA0, hA1, hA2, hA3, hA5, hA6, hA20, hAoth, hA20m,
        hA21m, hA22m, hA23m, hA24m, hsA, hmA⟩
      have hstepB : ∃ stB sB mB,
          (RAMProg.seqList
            [ .load 7 (.lit 21) (.reg 6)
            , .ite (.binOp .eq (.reg 7) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 21) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
                  , .store (.lit 23) (.reg 3) (.reg 6)
                  , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                .skip ]).exec inp₁ stA = (stB, sB, mB) ∧
          stB.regs 0 = n ∧ stB.regs 1 = lenA ∧ stB.regs 2 = lenB ∧ stB.regs 3 = m2.numV ∧
          stB.regs 5 = p.1.val ∧ (∀ r ≥ 20, stB.regs r = 0) ∧
          (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, stB.mem b a = 0) ∧
          (∀ x, stB.mem 20 x = m2.id0 x) ∧ (∀ x, stB.mem 21 x = m2.id1 x) ∧
          (∀ x, stB.mem 22 x = m2.id2 x) ∧ (∀ v, stB.mem 23 v = m2.orig v) ∧
          (∀ u, stB.mem 24 u = s.mem 24 u) ∧ sB ≤ 12 ∧ mB ≤ WB := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7),
          hA6, hA21m, hA3]
        by_cases hz : m1.id1 p.2.val = 0
        · simp only [hz, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
          refine ⟨_, _, _, rfl, by simp [hA0], by simp [hA1], by simp [hA2],
            by simp [m2, SBMMMap.add1_eq, hz], by simp [hA5],
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 7 by omega,
              hA20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [RAMState.setMem_eq, hb1, hb3,
              hAoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by dsimp only [m2, SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hA20m],
            fun x ↦ by
              dsimp only [m2, SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
              by_cases hx : x = p.2.val <;> simp [RAMState.setMem_eq, Function.update, hx, hA21m],
            fun x ↦ by dsimp only [m2, SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hA22m],
            fun v ↦ by
              dsimp only [m2, SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
              by_cases hv : v = m1.numV <;> simp [RAMState.setMem_eq, Function.update, hv, hA23m],
            fun u ↦ by simp [RAMState.setMem_eq, hA24m], by omega,
              by repeat' first | apply max_le | omega⟩
        · simp only [hz, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
          have hle : m1.id1 p.2.val ≤ m1.numV := hm1_wf.2.1 p.2.val
          refine ⟨_, _, _, rfl, by simp [hA0], by simp [hA1], by simp [hA2],
            by simp [m2, SBMMMap.add1_eq, hz, hA3], by simp [hA5],
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 7 by omega, hA20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [hAoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by simp [m2, SBMMMap.add1_eq, hz, hA20m],
            fun x ↦ by simp [m2, SBMMMap.add1_eq, hz, hA21m],
            fun x ↦ by simp [m2, SBMMMap.add1_eq, hz, hA22m],
            fun v ↦ by simp [m2, SBMMMap.add1_eq, hz, hA23m],
            fun u ↦ hA24m u, by omega, by repeat' first | apply max_le | omega⟩
      rcases hstepB with ⟨stB, sB, mB, hpB, hB0, hB1, hB2, hB3, hB5, hB20, hBoth, hB20m, hB21m,
        hB22m, hB23m, hB24m, hsB, hmB⟩
      have hsplit1 : sbmmBody1 = RAMProg.seqList
          ([ .readIn 5 1 (.reg 4), .readIn 6 2 (.reg 4), .load 7 (.lit 20) (.reg 5)
           , .ite (.binOp .eq (.reg 7) (.lit 0))
               (RAMProg.seqList
                 [ .store (.lit 20) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
                 , .store (.lit 23) (.reg 3) (.reg 5)
                 , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
               .skip ] ++
           ([ .load 7 (.lit 21) (.reg 6)
            , .ite (.binOp .eq (.reg 7) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 21) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
                  , .store (.lit 23) (.reg 3) (.reg 6)
                  , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                .skip ] ++
            [ .load 7 (.lit 20) (.reg 5), .assign 8 (.binOp .sub (.reg 7) (.lit 1))
            , .load 9 (.lit 24) (.reg 8)
            , .store (.lit 24) (.reg 8) (.binOp .add (.reg 9) (.lit 1)) ])) := rfl
      rw [hsplit1, sbmmPrep_seqList_append _ _ _ (by decide), hpA]; dsimp only
      rw [sbmmPrep_seqList_append _ _ _ (by decide), hpB]; dsimp only
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
        hB5, hB20m, hB24m]
      set u0 := m2.id0 p.1.val - 1
      have hu0_ne : m2.id0 p.1.val ≠ 0 := by rw [hm2_0p]; exact hm1_ne
      have hu0_lt : u0 < m2.numV := by
        have hle : m2.id0 p.1.val ≤ m2.numV := hm2_wf.1 p.1.val; omega
      have hu0_inv : m2.orig u0 = p.1.val ∧ m2.layer u0 = 0 := hm2_wf.2.2.2.2.2.1 p.1.val hu0_ne
      have hs24_le : s.mem 24 u0 ≤ t := by
        rw [hm24 u0]; split_ifs
        · exact (List.length_filter_le _ _).trans (by simp)
        · exact Nat.zero_le _
      dsimp only [Inv1]; rw [hm2_eq]
      refine ⟨⟨by simp [hB0], by simp [hB1], by simp [hB2], by simp [hB3],
        fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 9 by omega, show r ≠ 8 by omega,
          show r ≠ 7 by omega, hB20 r hr],
        fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [RAMState.setMem_eq, hb4,
          hBoth b hb0 hb1 hb2 hb3 hb4 a],
        fun x ↦ by simp [RAMState.setMem_eq, hB20m], fun x ↦ by simp [RAMState.setMem_eq, hB21m],
        fun x ↦ by simp [RAMState.setMem_eq, hB22m], fun v ↦ by simp [RAMState.setMem_eq, hB23m],
        fun u ↦ ?_⟩, by omega, ?_⟩
      · simp only [RAMState.setMem_eq, true_and]
        rw [List.take_succ_eq_append_getElem ht, List.filter_append, List.filter_cons,
          List.filter_nil]
        by_cases hue : u = u0
        · subst hue
          simp only [↓reduceIte, hu0_lt, hu0_inv.2, hu0_inv.1, and_self, List.length_append]
          rw [hm24 u0]
          by_cases hlt_old : u0 < mt.numV
          · have hol := hm1_ol u0 hlt_old
            have hol2 := hm2_ol u0 (lt_of_lt_of_le hlt_old hm1_ge)
            have horig : mt.orig u0 = p.1.val := by
              rw [← hol.1, ← hol2.1]; exact hu0_inv.1
            have hlay : mt.layer u0 = 0 := by
              rw [← hol.2, ← hol2.2]; exact hu0_inv.2
            simp [hlt_old, horig, hlay, p]
          · simp only [hlt_old, false_and, ↓reduceIte, Nat.zero_add]
            have hmt0 : mt.id0 p.1.val = 0 := by
              by_contra hnz
              have hle : mt.id0 p.1.val ≤ mt.numV := hmt_wf.1 p.1.val
              have heq := hm1_0p p.1.val hnz
              have hu0_eq : u0 = mt.id0 p.1.val - 1 := by
                dsimp only [u0]; rw [hm2_0p p.1.val, heq]
              omega
            have hnil : (I.listA.take t).filter (fun q ↦ q.1.val = p.1.val) = [] := by
              rw [List.filter_eq_nil_iff]
              intro q hq; simp only [decide_eq_true_eq]
              intro hqp; have := (hmt_A q hq).1; rw [hqp] at this; exact this hmt0
            simp [hnil, p]
        · simp only [hue, ↓reduceIte, RAMState.setReg_mem]
          rw [hB24m u, hm24 u]
          by_cases hlt_old : u < mt.numV
          · have hol := hm1_ol u hlt_old
            have hol2 := hm2_ol u (lt_of_lt_of_le hlt_old hm1_ge)
            have hlt_new : u < m2.numV := by omega
            have horig_eq : m2.orig u = mt.orig u := hol2.1.trans hol.1
            have hlay_eq : m2.layer u = mt.layer u := hol2.2.trans hol.2
            have hne_p : m2.layer u = 0 → p.1.val ≠ m2.orig u := by
              intro hl0 ho
              rcases hm2_wf.2.2.2.2.2.2.2.2 u hlt_new with ⟨_, hid⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
              · change m2.id0 (m2.orig u) = u + 1 at hid
                rw [← ho] at hid; exact hue (by dsimp only [u0]; omega)
              · change m2.layer u = 1 at hl; omega
              · change m2.layer u = 2 at hl; omega
            by_cases hl0 : mt.layer u = 0
            · have hl0' : m2.layer u = 0 := hlay_eq.trans hl0
              have hne' : p.1.val ≠ mt.orig u := by rw [← horig_eq]; exact hne_p hl0'
              simp [hlt_old, hlt_new, hl0, hl0', horig_eq, hne', p]
            · have hl0' : m2.layer u ≠ 0 := by rw [hlay_eq]; exact hl0
              simp [hlt_old, hlt_new, hl0, hl0']
          · simp only [hlt_old, false_and, ↓reduceIte]
            by_cases hnew : u < m2.numV ∧ m2.layer u = 0
            · exfalso; apply hue
              by_cases hu_m1 : u < m1.numV
              · have hadd0 : mt.id0 p.1.val = 0 := by
                  by_contra hnz
                  have : m1.numV = mt.numV := by simp [m1, SBMMMap.add0_eq, hnz]
                  omega
                have h1eq : m1.numV = mt.numV + 1 := by simp [m1, SBMMMap.add0_eq, hadd0]
                have hid : m1.id0 p.1.val = mt.numV + 1 := by simp [m1, SBMMMap.add0_eq, hadd0]
                dsimp only [u0]; rw [hm2_0p, hid]; omega
              · have hadd1 : m1.id1 p.2.val = 0 := by
                  by_contra hnz
                  have : m2.numV = m1.numV := by simp [m2, SBMMMap.add1_eq, hnz]
                  omega
                have h2eq : m2.numV = m1.numV + 1 := by simp [m2, SBMMMap.add1_eq, hadd1]
                have hu_eq : u = m1.numV := by omega
                have hl1 : m2.layer u = 1 := by simp [m2, SBMMMap.add1_eq, hadd1, hu_eq]
                omega
            · simp [hnew]
      · have hle0 : m2.id0 p.1.val ≤ m2.numV := hm2_wf.1 p.1.val
        repeat' first | apply max_le | exact hmA | exact hmB | omega)
    st0 ⟨by simp [st0], by simp [st0], by simp [st0], by simp [st0, sbmmMapA_eq, SBMMMap.empty_eq],
      fun r hr ↦ by simp [st0, RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 2 by omega,
        show r ≠ 1 by omega, show r ≠ 0 by omega, RAMState.init_eq],
      fun _ _ _ _ _ _ _ ↦ by simp [st0, RAMState.init_eq],
      fun _ ↦ by simp [st0, sbmmMapA_eq, SBMMMap.empty_eq, RAMState.init_eq],
      fun _ ↦ by simp [st0, sbmmMapA_eq, SBMMMap.empty_eq, RAMState.init_eq],
      fun _ ↦ by simp [st0, sbmmMapA_eq, SBMMMap.empty_eq, RAMState.init_eq],
      fun _ ↦ by simp [st0, sbmmMapA_eq, SBMMMap.empty_eq, RAMState.init_eq],
      fun _ ↦ by simp [st0, sbmmMapA_eq, SBMMMap.empty_eq, RAMState.init_eq]⟩
  rcases hp1 : RAMProg.execFor 4 (sbmmBody1.exec inp₁) lenA 0 st0 with ⟨st1, s1, m1⟩
  rw [hp1] at hP1; dsimp only at hP1
  rcases hP1 with ⟨⟨h1r0, h1r1, h1r2, h1r3, h1r20, h1oth, h1m20, h1m21, h1m22, h1m23, h1m24⟩,
    hs1, hm1⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs1
  exact ⟨s0, m0, st1, s1, m1, hp0, hs0, hm0, hp1, h1r0, h1r1, h1r2, h1r3, h1r20, h1oth, h1m20,
    h1m21, h1m22, h1m23, h1m24, by omega, hm1⟩

/-- Specification of Pass 2 (`forRange 4 (.reg 2) sbmmBody2` over `listB`). -/
theorem sbmmPrep_pass2_spec (I : SBMMInst) (st1 : RAMState)
    (h1r0 : st1.regs 0 = I.n) (h1r1 : st1.regs 1 = I.listA.length)
    (h1r2 : st1.regs 2 = I.listB.length) (h1r3 : st1.regs 3 = (sbmmMapA I I.listA.length).numV)
    (h1r20 : ∀ r ≥ 20, st1.regs r = 0)
    (h1oth : ∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, st1.mem b a = 0)
    (h1m20 : ∀ x, st1.mem 20 x = (sbmmMapA I I.listA.length).id0 x)
    (h1m21 : ∀ x, st1.mem 21 x = (sbmmMapA I I.listA.length).id1 x)
    (h1m22 : ∀ x, st1.mem 22 x = (sbmmMapA I I.listA.length).id2 x)
    (h1m23 : ∀ v, st1.mem 23 v = (sbmmMapA I I.listA.length).orig v)
    (h1m24 : ∀ u, st1.mem 24 u = if u < (sbmmMapA I I.listA.length).numV ∧
      (sbmmMapA I I.listA.length).layer u = 0 then
        ((I.listA.take I.listA.length).filter
          (fun p ↦ p.1.val = (sbmmMapA I I.listA.length).orig u)).length else 0) :
    let inp₁ := encodeSBMM I
    let mF := sbmmMap I
    let E := I.listA.length + I.listB.length
    let WB := max (I.n + 2) (4 * E + 30)
    ∃ st2 s2 m2,
      RAMProg.execFor 4 (sbmmBody2.exec inp₁) I.listB.length 0 st1 = (st2, s2, m2) ∧
      st2.regs 0 = I.n ∧ st2.regs 1 = I.listA.length ∧ st2.regs 2 = I.listB.length ∧
      st2.regs 3 = mF.numV ∧ (∀ r ≥ 20, st2.regs r = 0) ∧
      (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, st2.mem b a = 0) ∧
      (∀ x, st2.mem 20 x = mF.id0 x) ∧ (∀ x, st2.mem 21 x = mF.id1 x) ∧
      (∀ x, st2.mem 22 x = mF.id2 x) ∧ (∀ v, st2.mem 23 v = mF.orig v) ∧
      (∀ u < mF.numV, st2.mem 24 u = (sbmmAdjNat I u).length) ∧
      s2 ≤ 36 * I.listB.length ∧ m2 ≤ max I.listB.length WB := by
  set inp₁ := encodeSBMM I; set mF := sbmmMap I; set n := I.n
  set lenA := I.listA.length; set lenB := I.listB.length; set E := lenA + lenB
  set WB := max (n + 2) (4 * E + 30)
  have hWB_n : n + 2 ≤ WB := le_max_left _ _
  have hWB_E : 4 * E + 30 ≤ WB := le_max_right _ _
  have hreads := encodeSBMM_reads I
  let Inv2 : ℕ → RAMState → Prop := fun t s ↦
    let mt := sbmmMapB I t
    s.regs 0 = n ∧ s.regs 1 = lenA ∧ s.regs 2 = lenB ∧ s.regs 3 = mt.numV ∧
    (∀ r ≥ 20, s.regs r = 0) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, s.mem b a = 0) ∧
    (∀ x, s.mem 20 x = mt.id0 x) ∧ (∀ x, s.mem 21 x = mt.id1 x) ∧
    (∀ x, s.mem 22 x = mt.id2 x) ∧ (∀ v, s.mem 23 v = mt.orig v) ∧
    (∀ u, s.mem 24 u =
      if u < mt.numV ∧ mt.layer u = 0 then
        (I.listA.filter (fun p ↦ p.1.val = mt.orig u)).length
      else if u < mt.numV ∧ mt.layer u = 1 then
        ((I.listB.take t).filter (fun p ↦ p.1.val = mt.orig u)).length
      else 0)
  have hP2 := RAMProg.execFor_inv 4 (sbmmBody2.exec inp₁) lenB Inv2 (fun _ ↦ 35) WB
    (fun t ht s hs ↦ by
      rcases hs with ⟨r0, r1, r2, r3, r20, hoth, hm20, hm21, hm22, hm23, hm24⟩
      set mt := sbmmMapB I t
      obtain ⟨hmt_wf, hmt_num, _, _, hmt_B⟩ := sbmmMapB_spec I t ht.le
      change mt.numV ≤ 2 * (lenA + t) at hmt_num
      set p := I.listB[t]
      set m1' := mt.add1 p.1.val
      set m2' := m1'.add2 p.2.val
      have hm2_eq : sbmmMapB I (t + 1) = m2' := sbmmMapB_succ I ht
      obtain ⟨hm1_wf, hm1_ne, hm1_num, _, hm1_1p, _, hm1_ol⟩ := SBMMMap.wf_add1 hmt_wf p.1.isLt
      obtain ⟨hm2_wf, _, hm2_num, _, hm2_1p, _, hm2_ol⟩ := SBMMMap.wf_add2 hm1_wf p.2.isLt
      change m1'.numV ≤ mt.numV + 1 at hm1_num
      change m2'.numV ≤ m1'.numV + 1 at hm2_num
      have hread : inp₁.read 3 t = p.1.val ∧ inp₁.read 4 t = p.2.val := hreads.2.2.2.2 t ht
      have hp1_lt : p.1.val < n := p.1.isLt
      have hp2_lt : p.2.val < n := p.2.isLt
      have hm1'_num_le : m1'.numV ≤ 2 * E := by omega
      have hm1_ge : mt.numV ≤ m1'.numV := by dsimp only [m1', SBMMMap.add1_eq]; split_ifs <;> simp
      have hm2_ge : m1'.numV ≤ m2'.numV := by dsimp only [m2', SBMMMap.add2_eq]; split_ifs <;> simp
      have hm2_num_le : m2'.numV ≤ 2 * E := by omega
      have hstepA : ∃ stA sA mA,
          (RAMProg.seqList
            [ .readIn 5 3 (.reg 4), .readIn 6 4 (.reg 4), .load 7 (.lit 21) (.reg 5)
            , .ite (.binOp .eq (.reg 7) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 21) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
                  , .store (.lit 23) (.reg 3) (.reg 5)
                  , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                .skip ]).exec inp₁ (s.setReg 4 t) = (stA, sA, mA) ∧
          stA.regs 0 = n ∧ stA.regs 1 = lenA ∧ stA.regs 2 = lenB ∧ stA.regs 3 = m1'.numV ∧
          stA.regs 5 = p.1.val ∧ stA.regs 6 = p.2.val ∧ (∀ r ≥ 20, stA.regs r = 0) ∧
          (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, stA.mem b a = 0) ∧
          (∀ x, stA.mem 20 x = m1'.id0 x) ∧ (∀ x, stA.mem 21 x = m1'.id1 x) ∧
          (∀ x, stA.mem 22 x = m1'.id2 x) ∧ (∀ v, stA.mem 23 v = m1'.orig v) ∧
          (∀ u, stA.mem 24 u = s.mem 24 u) ∧ sA ≤ 14 ∧ mA ≤ WB := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 5),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4),
          hread.1, hread.2, hm21, r3]
        by_cases hz : mt.id1 p.1.val = 0
        · simp only [hz, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
          refine ⟨_, _, _, rfl, by simp [r0], by simp [r1], by simp [r2],
            by simp [m1', SBMMMap.add1_eq, hz], by simp, by simp,
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 7 by omega,
              show r ≠ 6 by omega, show r ≠ 5 by omega, show r ≠ 4 by omega,
              r20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [RAMState.setMem_eq, hb1, hb3,
              hoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by dsimp only [m1', SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hm20],
            fun x ↦ by
              dsimp only [m1', SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
              by_cases hx : x = p.1.val <;> simp [RAMState.setMem_eq, Function.update, hx, hm21],
            fun x ↦ by dsimp only [m1', SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hm22],
            fun v ↦ by
              dsimp only [m1', SBMMMap.add1_eq]; simp only [hz, ↓reduceIte]
              by_cases hv : v = mt.numV <;> simp [RAMState.setMem_eq, Function.update, hv, hm23],
            fun u ↦ by simp [RAMState.setMem_eq], by omega, by repeat' first | apply max_le | omega⟩
        · simp only [hz, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
          have hle : mt.id1 p.1.val ≤ mt.numV := hmt_wf.2.1 p.1.val
          refine ⟨_, _, _, rfl, by simp [r0], by simp [r1], by simp [r2],
            by simp [m1', SBMMMap.add1_eq, hz, r3], by simp, by simp,
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 7 by omega, show r ≠ 6 by omega,
              show r ≠ 5 by omega, show r ≠ 4 by omega, r20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [hoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by simp [m1', SBMMMap.add1_eq, hz, hm20],
            fun x ↦ by simp [m1', SBMMMap.add1_eq, hz, hm21],
            fun x ↦ by simp [m1', SBMMMap.add1_eq, hz, hm22],
            fun v ↦ by simp [m1', SBMMMap.add1_eq, hz, hm23],
            fun u ↦ rfl, by omega, by repeat' first | apply max_le | omega⟩
      rcases hstepA with ⟨stA, sA, mA, hpA, hA0, hA1, hA2, hA3, hA5, hA6, hA20, hAoth, hA20m,
        hA21m, hA22m, hA23m, hA24m, hsA, hmA⟩
      have hstepB : ∃ stB sB mB,
          (RAMProg.seqList
            [ .load 7 (.lit 22) (.reg 6)
            , .ite (.binOp .eq (.reg 7) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 22) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
                  , .store (.lit 23) (.reg 3) (.reg 6)
                  , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                .skip ]).exec inp₁ stA = (stB, sB, mB) ∧
          stB.regs 0 = n ∧ stB.regs 1 = lenA ∧ stB.regs 2 = lenB ∧ stB.regs 3 = m2'.numV ∧
          stB.regs 5 = p.1.val ∧ (∀ r ≥ 20, stB.regs r = 0) ∧
          (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, stB.mem b a = 0) ∧
          (∀ x, stB.mem 20 x = m2'.id0 x) ∧ (∀ x, stB.mem 21 x = m2'.id1 x) ∧
          (∀ x, stB.mem 22 x = m2'.id2 x) ∧ (∀ v, stB.mem 23 v = m2'.orig v) ∧
          (∀ u, stB.mem 24 u = s.mem 24 u) ∧ sB ≤ 12 ∧ mB ≤ WB := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7),
          hA6, hA22m, hA3]
        by_cases hz : m1'.id2 p.2.val = 0
        · simp only [hz, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
          refine ⟨_, _, _, rfl, by simp [hA0], by simp [hA1], by simp [hA2],
            by simp [m2', SBMMMap.add2_eq, hz], by simp [hA5],
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 7 by omega,
              hA20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [RAMState.setMem_eq, hb2, hb3,
              hAoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by dsimp only [m2', SBMMMap.add2_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hA20m],
            fun x ↦ by dsimp only [m2', SBMMMap.add2_eq]; simp only [hz, ↓reduceIte]
                       simp [RAMState.setMem_eq, hA21m],
            fun x ↦ by
              dsimp only [m2', SBMMMap.add2_eq]; simp only [hz, ↓reduceIte]
              by_cases hx : x = p.2.val <;> simp [RAMState.setMem_eq, Function.update, hx, hA22m],
            fun v ↦ by
              dsimp only [m2', SBMMMap.add2_eq]; simp only [hz, ↓reduceIte]
              by_cases hv : v = m1'.numV <;> simp [RAMState.setMem_eq, Function.update, hv, hA23m],
            fun u ↦ by simp [RAMState.setMem_eq, hA24m], by omega,
              by repeat' first | apply max_le | omega⟩
        · simp only [hz, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
          have hle : m1'.id2 p.2.val ≤ m1'.numV := hm1_wf.2.2.1 p.2.val
          refine ⟨_, _, _, rfl, by simp [hA0], by simp [hA1], by simp [hA2],
            by simp [m2', SBMMMap.add2_eq, hz, hA3], by simp [hA5],
            fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 7 by omega, hA20 r hr],
            fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [hAoth b hb0 hb1 hb2 hb3 hb4 a],
            fun x ↦ by simp [m2', SBMMMap.add2_eq, hz, hA20m],
            fun x ↦ by simp [m2', SBMMMap.add2_eq, hz, hA21m],
            fun x ↦ by simp [m2', SBMMMap.add2_eq, hz, hA22m],
            fun v ↦ by simp [m2', SBMMMap.add2_eq, hz, hA23m],
            fun u ↦ hA24m u, by omega, by repeat' first | apply max_le | omega⟩
      rcases hstepB with ⟨stB, sB, mB, hpB, hB0, hB1, hB2, hB3, hB5, hB20, hBoth, hB20m, hB21m,
        hB22m, hB23m, hB24m, hsB, hmB⟩
      have hsplit2 : sbmmBody2 = RAMProg.seqList
          ([ .readIn 5 3 (.reg 4), .readIn 6 4 (.reg 4), .load 7 (.lit 21) (.reg 5)
           , .ite (.binOp .eq (.reg 7) (.lit 0))
               (RAMProg.seqList
                 [ .store (.lit 21) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
                 , .store (.lit 23) (.reg 3) (.reg 5)
                 , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
               .skip ] ++
           ([ .load 7 (.lit 22) (.reg 6)
            , .ite (.binOp .eq (.reg 7) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 22) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
                  , .store (.lit 23) (.reg 3) (.reg 6)
                  , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                .skip ] ++
            [ .load 7 (.lit 21) (.reg 5), .assign 8 (.binOp .sub (.reg 7) (.lit 1))
            , .load 9 (.lit 24) (.reg 8)
            , .store (.lit 24) (.reg 8) (.binOp .add (.reg 9) (.lit 1)) ])) := rfl
      rw [hsplit2, sbmmPrep_seqList_append _ _ _ (by decide), hpA]; dsimp only
      rw [sbmmPrep_seqList_append _ _ _ (by decide), hpB]; dsimp only
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
        hB5, hB21m, hB24m]
      set u1 := m2'.id1 p.1.val - 1
      have hu1_ne : m2'.id1 p.1.val ≠ 0 := by rw [hm2_1p]; exact hm1_ne
      have hu1_lt : u1 < m2'.numV := by
        have hle : m2'.id1 p.1.val ≤ m2'.numV := hm2_wf.2.1 p.1.val; omega
      have hu1_inv : m2'.orig u1 = p.1.val ∧ m2'.layer u1 = 1 :=
        hm2_wf.2.2.2.2.2.2.1 p.1.val hu1_ne
      have hs24_le : s.mem 24 u1 ≤ E := by
        rw [hm24 u1]; split_ifs
        · exact (List.length_filter_le _ _).trans (by omega)
        · exact (List.length_filter_le _ _).trans (by simp; omega)
        · exact Nat.zero_le _
      dsimp only [Inv2]; rw [hm2_eq]
      refine ⟨⟨by simp [hB0], by simp [hB1], by simp [hB2], by simp [hB3],
        fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 9 by omega, show r ≠ 8 by omega,
          show r ≠ 7 by omega, hB20 r hr],
        fun b hb0 hb1 hb2 hb3 hb4 a ↦ by simp [RAMState.setMem_eq, hb4,
          hBoth b hb0 hb1 hb2 hb3 hb4 a],
        fun x ↦ by simp [RAMState.setMem_eq, hB20m], fun x ↦ by simp [RAMState.setMem_eq, hB21m],
        fun x ↦ by simp [RAMState.setMem_eq, hB22m], fun v ↦ by simp [RAMState.setMem_eq, hB23m],
        fun u ↦ ?_⟩, by omega, ?_⟩
      · simp only [RAMState.setMem_eq, true_and]
        rw [List.take_succ_eq_append_getElem ht, List.filter_append, List.filter_cons,
          List.filter_nil]
        by_cases hue : u = u1
        · subst hue
          simp only [↓reduceIte, hu1_lt, hu1_inv.2, hu1_inv.1, show (1 : ℕ) ≠ 0 by omega,
            and_false, and_self, List.length_append]
          rw [hm24 u1]
          by_cases hlt_old : u1 < mt.numV
          · have hol := hm1_ol u1 hlt_old
            have hol2 := hm2_ol u1 (lt_of_lt_of_le hlt_old hm1_ge)
            have horig : mt.orig u1 = p.1.val := by rw [← hol.1, ← hol2.1]; exact hu1_inv.1
            have hlay : mt.layer u1 = 1 := by rw [← hol.2, ← hol2.2]; exact hu1_inv.2
            simp [hlt_old, horig, hlay, p]
          · simp only [hlt_old, false_and, ↓reduceIte, Nat.zero_add]
            have hmt1 : mt.id1 p.1.val = 0 := by
              by_contra hnz
              have hle : mt.id1 p.1.val ≤ mt.numV := hmt_wf.2.1 p.1.val
              have heq := hm1_1p p.1.val hnz
              have : u1 = mt.id1 p.1.val - 1 := by dsimp only [u1]; rw [hm2_1p p.1.val, heq]
              omega
            have hnil : (I.listB.take t).filter (fun q ↦ q.1.val = p.1.val) = [] := by
              rw [List.filter_eq_nil_iff]
              intro q hq; simp only [decide_eq_true_eq]
              intro hqp; have := (hmt_B q hq).1; rw [hqp] at this; exact this hmt1
            simp [hnil, p]
        · simp only [hue, ↓reduceIte, RAMState.setReg_mem]
          rw [hB24m u, hm24 u]
          by_cases hlt_old : u < mt.numV
          · have hol := hm1_ol u hlt_old
            have hol2 := hm2_ol u (lt_of_lt_of_le hlt_old hm1_ge)
            have hlt_new : u < m2'.numV := by omega
            have horig_eq : m2'.orig u = mt.orig u := hol2.1.trans hol.1
            have hlay_eq : m2'.layer u = mt.layer u := hol2.2.trans hol.2
            have hne_p : m2'.layer u = 1 → p.1.val ≠ m2'.orig u := by
              intro hl1 ho
              rcases hm2_wf.2.2.2.2.2.2.2.2 u hlt_new with ⟨hl, _⟩ | ⟨_, hid⟩ | ⟨hl, _⟩
              · change m2'.layer u = 0 at hl; omega
              · change m2'.id1 (m2'.orig u) = u + 1 at hid
                rw [← ho] at hid; exact hue (by dsimp only [u1]; omega)
              · change m2'.layer u = 2 at hl; omega
            by_cases hl0 : mt.layer u = 0
            · have hl0' : m2'.layer u = 0 := hlay_eq.trans hl0
              simp [hlt_old, hlt_new, hl0, hl0', horig_eq]
            · have hl0' : m2'.layer u ≠ 0 := by rw [hlay_eq]; exact hl0
              by_cases hl1 : mt.layer u = 1
              · have hl1' : m2'.layer u = 1 := hlay_eq.trans hl1
                have hne' : p.1.val ≠ mt.orig u := by rw [← horig_eq]; exact hne_p hl1'
                simp [hlt_old, hlt_new, hl1, hl1', horig_eq, hne', p]
              · have hl1' : m2'.layer u ≠ 1 := by rw [hlay_eq]; exact hl1
                simp [hlt_old, hlt_new, hl0, hl0', hl1, hl1']
          · simp only [hlt_old, false_and, ↓reduceIte]
            have hnot0 : ¬ (u < m2'.numV ∧ m2'.layer u = 0) := by
              rintro ⟨hlt, hl0⟩
              by_cases hu_m1 : u < m1'.numV
              · have hadd1 : mt.id1 p.1.val = 0 := by
                  by_contra hnz; have : m1'.numV = mt.numV := by simp [m1', SBMMMap.add1_eq, hnz]
                  omega
                have hu_eq : u = mt.numV := by
                  have : m1'.numV = mt.numV + 1 := by simp [m1', SBMMMap.add1_eq, hadd1]
                  omega
                have hl1 : m1'.layer u = 1 := by simp [m1', SBMMMap.add1_eq, hadd1, hu_eq]
                have := (hm2_ol u hu_m1).2; change m2'.layer u = m1'.layer u at this; omega
              · have hadd2 : m1'.id2 p.2.val = 0 := by
                  by_contra hnz; have : m2'.numV = m1'.numV := by simp [m2', SBMMMap.add2_eq, hnz]
                  omega
                have hu_eq : u = m1'.numV := by
                  have : m2'.numV = m1'.numV + 1 := by simp [m2', SBMMMap.add2_eq, hadd2]
                  omega
                have hl2 : m2'.layer u = 2 := by simp [m2', SBMMMap.add2_eq, hadd2, hu_eq]
                omega
            have hnot1 : ¬ (u < m2'.numV ∧ m2'.layer u = 1) := by
              rintro ⟨hlt, hl1⟩
              apply hue
              by_cases hu_m1 : u < m1'.numV
              · have hadd1 : mt.id1 p.1.val = 0 := by
                  by_contra hnz; have : m1'.numV = mt.numV := by simp [m1', SBMMMap.add1_eq, hnz]
                  omega
                have hu_eq : u = mt.numV := by
                  have : m1'.numV = mt.numV + 1 := by simp [m1', SBMMMap.add1_eq, hadd1]
                  omega
                have hid : m1'.id1 p.1.val = mt.numV + 1 := by simp [m1', SBMMMap.add1_eq, hadd1]
                dsimp only [u1]; rw [hm2_1p, hid]; omega
              · have hadd2 : m1'.id2 p.2.val = 0 := by
                  by_contra hnz; have : m2'.numV = m1'.numV := by simp [m2', SBMMMap.add2_eq, hnz]
                  omega
                have hu_eq : u = m1'.numV := by
                  have : m2'.numV = m1'.numV + 1 := by simp [m2', SBMMMap.add2_eq, hadd2]
                  omega
                have hl2 : m2'.layer u = 2 := by simp [m2', SBMMMap.add2_eq, hadd2, hu_eq]
                omega
            simp [hnot0, hnot1]
      · have hle1 : m2'.id1 p.1.val ≤ m2'.numV := hm2_wf.2.1 p.1.val
        repeat' first | apply max_le | exact hmA | exact hmB | omega)
    st1 (by
      have htake : I.listA.take lenA = I.listA := List.take_of_length_le le_rfl
      have h0eq : sbmmMapB I 0 = sbmmMapA I lenA := rfl
      refine ⟨h1r0, h1r1, h1r2, h1r3, h1r20, h1oth, h1m20, h1m21, h1m22, h1m23, fun u ↦ ?_⟩
      rw [h1m24 u, htake, h0eq]
      by_cases h0 : u < (sbmmMapA I lenA).numV ∧ (sbmmMapA I lenA).layer u = 0
      · simp [h0]
      · simp [h0, List.take_zero])
  rcases hp2 : RAMProg.execFor 4 (sbmmBody2.exec inp₁) lenB 0 st1 with ⟨st2, s2, m2⟩
  rw [hp2] at hP2; dsimp only at hP2
  rcases hP2 with ⟨⟨h2r0, h2r1, h2r2, h2r3, h2r20, h2oth, h2m20, h2m21, h2m22, h2m23, h2m24⟩,
    hs2, hm2⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs2
  refine ⟨st2, s2, m2, hp2, h2r0, h2r1, h2r2, h2r3, h2r20, h2oth, h2m20, h2m21, h2m22, h2m23,
    fun u hu ↦ ?_, by omega, hm2⟩
  have hmF_eq : sbmmMapB I lenB = mF := rfl
  rw [h2m24 u, List.take_of_length_le le_rfl, hmF_eq]
  dsimp only [sbmmAdjNat_eq]
  rw [show sbmmMap I = mF from rfl]
  by_cases h0 : mF.layer u = 0
  · simp [hu, h0]
  · by_cases h1 : mF.layer u = 1
    · simp [hu, h1]
    · simp [hu, h0, h1]

/-- Specification of Pass 3 (`forRange 4 (.reg 3) sbmmBody3` computing CSR offsets). -/
theorem sbmmPrep_pass3_spec (I : SBMMInst) (st2 : RAMState)
    (h2r0 : st2.regs 0 = I.n) (h2r1 : st2.regs 1 = I.listA.length)
    (h2r2 : st2.regs 2 = I.listB.length) (h2r3 : st2.regs 3 = (sbmmMap I).numV)
    (h2r20 : ∀ r ≥ 20, st2.regs r = 0)
    (h2oth : ∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → ∀ a, st2.mem b a = 0)
    (h2deg : ∀ u < (sbmmMap I).numV, st2.mem 24 u = (sbmmAdjNat I u).length) :
    let inp₁ := encodeSBMM I
    let mF := sbmmMap I
    let E := I.listA.length + I.listB.length
    let WB := max (I.n + 2) (4 * E + 30)
    ∃ st3 s3 m3,
      RAMProg.execFor 4 (sbmmBody3.exec inp₁) mF.numV 0 (st2.setReg 10 0) = (st3, s3, m3) ∧
      st3.regs 0 = I.n ∧ st3.regs 1 = I.listA.length ∧ st3.regs 2 = I.listB.length ∧
      st3.regs 3 = mF.numV ∧ st3.regs 10 = E ∧ (∀ r ≥ 20, st3.regs r = 0) ∧
      (∀ b, b ≠ 11 → b ≠ 25 → ∀ a, st3.mem b a = st2.mem b a) ∧
      (∀ v < mF.numV, st3.mem 11 (2 * v) = sbmmOffFn I v ∧
        st3.mem 11 (2 * v + 1) = sbmmOffFn I v ∧ st3.mem 25 v = sbmmOffFn I v) ∧
      (∀ a ≥ 2 * mF.numV, st3.mem 11 a = 0) ∧
      s3 ≤ 17 * mF.numV ∧ m3 ≤ max mF.numV WB := by
  set inp₁ := encodeSBMM I; set mF := sbmmMap I
  set E := I.listA.length + I.listB.length; set WB := max (I.n + 2) (4 * E + 30)
  have hWB_E : 4 * E + 30 ≤ WB := le_max_right _ _
  have hmF_num : mF.numV ≤ 2 * E := (sbmmMap_spec I).2.1
  let Inv3 : ℕ → RAMState → Prop := fun u s ↦
    s.regs 0 = I.n ∧ s.regs 1 = I.listA.length ∧ s.regs 2 = I.listB.length ∧ s.regs 3 = mF.numV ∧
    s.regs 10 = sbmmOffFn I u ∧ (∀ r ≥ 20, s.regs r = 0) ∧
    (∀ b, b ≠ 11 → b ≠ 25 → ∀ a, s.mem b a = st2.mem b a) ∧
    (∀ v < u, s.mem 11 (2 * v) = sbmmOffFn I v ∧ s.mem 11 (2 * v + 1) = sbmmOffFn I v ∧
      s.mem 25 v = sbmmOffFn I v) ∧
    (∀ a ≥ 2 * u, s.mem 11 a = 0)
  have hP3 := RAMProg.execFor_inv 4 (sbmmBody3.exec inp₁) mF.numV Inv3 (fun _ ↦ 16) WB
    (fun u hu s hs ↦ by
      rcases hs with ⟨r0, r1, r2, r3, r10, r20, hoth, hdone, hz11⟩
      have hdeg_u : s.mem 24 u = (sbmmAdjNat I u).length := by
        rw [hoth 24 (by decide) (by decide) u]; exact h2deg u hu
      have hoff_succ : sbmmOffFn I (u + 1) = sbmmOffFn I u + (sbmmAdjNat I u).length := by
        simp [sbmmOffFn, Finset.sum_range_succ]
      have hle_next : sbmmOffFn I u + (sbmmAdjNat I u).length ≤ E := by
        rw [← hoff_succ]; exact sbmmOffFn_le I hu
      dsimp [-ne_eq, sbmmBody3, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 7),
        RAMState.setReg_mem,
        RAMState.setMem_mem_of_ne_bank _ (by decide : (24 : ℕ) ≠ 25),
        RAMState.setMem_mem_of_ne_bank _ (by decide : (24 : ℕ) ≠ 11), r10, hdeg_u]
      refine ⟨⟨by simp [r0], by simp [r1], by simp [r2], by simp [r3], by simp [hoff_succ],
        fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 10 by omega, show r ≠ 7 by omega,
          show r ≠ 4 by omega, r20 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, hoth b hb1 hb2 a],
        fun v hv ↦ ?_,
        fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 2 * u + 1 by omega,
          show a ≠ 2 * u by omega, hz11 a (by omega)]⟩, by omega,
            by repeat' first | apply max_le | omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
      · have hp := hdone v hlt
        simp [RAMState.setMem_eq, show 2 * v ≠ 2 * u + 1 by omega, show 2 * v ≠ 2 * u by omega,
          show 2 * v + 1 ≠ 2 * u by omega, show v ≠ u by omega, hp.1, hp.2.1, hp.2.2]
      · subst heq; simp [RAMState.setMem_eq])
    (st2.setReg 10 0)
    ⟨by simp [h2r0], by simp [h2r1], by simp [h2r2], by simp [h2r3], by simp [sbmmOffFn],
      fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 10 by omega, h2r20 r hr],
      fun _ _ _ _ ↦ rfl, fun _ h ↦ by omega,
      fun a _ ↦ h2oth 11 (by decide) (by decide) (by decide) (by decide) (by decide) a⟩
  rcases hp3 : RAMProg.execFor 4 (sbmmBody3.exec inp₁) mF.numV 0 (st2.setReg 10 0) with
    ⟨st3, s3, m3⟩
  rw [hp3] at hP3; dsimp only at hP3
  rcases hP3 with ⟨⟨h3r0, h3r1, h3r2, h3r3, h3r10, h3r20, h3oth, h3done, h3z11⟩, hs3, hm3⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs3
  exact ⟨st3, s3, m3, hp3, h3r0, h3r1, h3r2, h3r3, h3r10.trans (sbmmOffFn_total I), h3r20,
    h3oth, h3done, h3z11, by omega, hm3⟩

end

end Papers.arxiv_2101_01945

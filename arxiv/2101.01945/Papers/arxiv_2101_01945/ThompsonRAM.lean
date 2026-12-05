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

public import Papers.arxiv_2101_01945.GraphTraversal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Word-RAM Thompson NFA Kernel and Inductive Step Lemmas (Atom, Plus, Concat)
-/

public section

namespace Papers.arxiv_2101_01945

/-! ### Helper: Splitting `execFor` Across Contiguous Ranges -/

/-- Splitting `RAMProg.execFor` across `a + b` consecutive iterations. -/
theorem RAMProg.execFor_add (rIdx : ℕ) (run : RAMState → RAMState × ℕ × ℕ) :
    ∀ (a b start : ℕ) (st : RAMState),
      let (st₁, s₁, m₁) := RAMProg.execFor rIdx run a start st
      let (st₂, s₂, m₂) := RAMProg.execFor rIdx run b (start + a) st₁
      RAMProg.execFor rIdx run (a + b) start st = (st₂, s₁ + s₂, max m₁ m₂)
  | 0, b, start, st => by
    simp [RAMProg.execFor_zero]
  | a + 1, b, start, st => by
    have hadd : a + 1 + b = (a + b) + 1 := by omega
    rw [hadd]
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    rcases hr : run (st.setReg rIdx start) with ⟨st1, s1, m1⟩
    have ih := RAMProg.execFor_add rIdx run a b (start + 1) st1
    rcases ha : RAMProg.execFor rIdx run a (start + 1) st1 with ⟨stA, sA, mA⟩
    rw [ha] at ih
    dsimp only at ih
    have hidx : start + 1 + a = start + (a + 1) := by omega
    rw [hidx] at ih
    rcases hb : RAMProg.execFor rIdx run b (start + (a + 1)) stA with ⟨stB, sB, mB⟩
    rw [hb] at ih
    dsimp only at ih
    rw [ih]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; omega
    · dsimp only; simp only [max_assoc]

/-! ### Proposition 2.3: Right-to-Left 1-Word-Stack Thompson NFA Construction (`O(|q|)`) -/

/-- Edge predicate for the out-degree-≤-2 Thompson NFA bank layout
`(degB, lbl1B, dst1B, lbl2B, dst2B)`. -/
@[expose] def hasThompsonEdge (degB lbl1B dst1B lbl2B dst2B : ℕ)
    (st : RAMState) (s c t : ℕ) : Prop :=
  (1 ≤ st.mem degB s ∧ st.mem lbl1B s = c ∧ st.mem dst1B s = t) ∨
  (2 ≤ st.mem degB s ∧ st.mem lbl2B s = c ∧ st.mem dst2B s = t)

theorem hasThompsonEdge_iff (degB lbl1B dst1B lbl2B dst2B : ℕ) (st : RAMState) (s c t : ℕ) :
    hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st s c t ↔
      (1 ≤ st.mem degB s ∧ st.mem lbl1B s = c ∧ st.mem dst1B s = t) ∨
        (2 ≤ st.mem degB s ∧ st.mem lbl2B s = c ∧ st.mem dst2B s = t) := Iff.rfl

/-- Append one directed labeled transition `(uE, lblE, dstE)` into the out-degree-≤-2 Thompson
NFA table `(degB, lbl1B, dst1B, lbl2B, dst2B)`, using scratch register `rTmp`. -/
@[expose] def addThompsonEdge (uE lblE dstE : RAMExpr)
    (rTmp degB lbl1B dst1B lbl2B dst2B : ℕ) : RAMProg :=
  RAMProg.seqList
    [ .load rTmp (.lit degB) uE
    , .ite (.binOp .eq (.reg rTmp) (.lit 0))
        (RAMProg.seqList
          [ .store (.lit lbl1B) uE lblE
          , .store (.lit dst1B) uE dstE
          , .store (.lit degB) uE (.lit 1)
          ])
        (RAMProg.seqList
          [ .store (.lit lbl2B) uE lblE
          , .store (.lit dst2B) uE dstE
          , .store (.lit degB) uE (.lit 2)
          ])
    ]

private theorem thompson_banks_le_max (a b1 b2 b3 b4 b5 c : ℕ) :
    let BMax := max a (max b1 (max b2 (max b3 (max b4 (max b5 c)))))
    b1 ≤ BMax ∧ b2 ≤ BMax ∧ b3 ≤ BMax ∧ b4 ≤ BMax ∧ b5 ≤ BMax ∧ c ≤ BMax :=
  ⟨(le_max_left _ _).trans (le_max_right _ _),
   ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
   ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _),
   ((le_max_left _ _).trans ((le_max_right _ _).trans
     ((le_max_right _ _).trans (le_max_right _ _)))).trans (le_max_right _ _),
   ((le_max_left _ _).trans ((le_max_right _ _).trans
     ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans
     (le_max_right _ _),
   ((le_max_right _ _).trans ((le_max_right _ _).trans
     ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans
     (le_max_right _ _)⟩

theorem addThompsonEdge_spec (uE lblE dstE : RAMExpr)
    (rTmp degB lbl1B dst1B lbl2B dst2B : ℕ)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B].Nodup)
    (hu_noTmp : ∀ inp regs v, uE.eval inp (Function.update regs rTmp v) = uE.eval inp regs ∧
      uE.maxVal inp (Function.update regs rTmp v) = uE.maxVal inp regs)
    (hl_noTmp : ∀ inp regs v, lblE.eval inp (Function.update regs rTmp v) = lblE.eval inp regs ∧
      lblE.maxVal inp (Function.update regs rTmp v) = lblE.maxVal inp regs)
    (hd_noTmp : ∀ inp regs v, dstE.eval inp (Function.update regs rTmp v) = dstE.eval inp regs ∧
      dstE.maxVal inp (Function.update regs rTmp v) = dstE.maxVal inp regs)
    (inp : RAMInput) (st : RAMState)
    (hdeg : st.mem degB (uE.eval inp st.regs) ≤ 1) :
    let u := uE.eval inp st.regs
    let lbl := lblE.eval inp st.regs
    let dst := dstE.eval inp st.regs
    let (st', steps, maxW) :=
      (addThompsonEdge uE lblE dstE rTmp degB lbl1B dst1B lbl2B dst2B).exec inp st
    st'.mem degB u = st.mem degB u + 1 ∧
    (∀ s ≠ u, st'.mem degB s = st.mem degB s ∧ st'.mem lbl1B s = st.mem lbl1B s ∧
      st'.mem dst1B s = st.mem dst1B s ∧ st'.mem lbl2B s = st.mem lbl2B s ∧
      st'.mem dst2B s = st.mem dst2B s) ∧
    (∀ s c t, hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st' s c t ↔
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st s c t ∨ (s = u ∧ c = lbl ∧ t = dst)) ∧
    (∀ b, b ≠ degB → b ≠ lbl1B → b ≠ dst1B → b ≠ lbl2B → b ≠ dst2B →
      ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ r ≠ rTmp, st'.regs r = st.regs r) ∧
    steps ≤ 4 * uE.ops + lblE.ops + dstE.ops + 6 ∧
    maxW ≤ max (max (uE.maxVal inp st.regs) (max (lblE.maxVal inp st.regs)
        (dstE.maxVal inp st.regs)))
      (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B 2))))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hb_disj
  rcases hb_disj with ⟨⟨h_dl1, h_dd1, h_dl2, h_dd2⟩, ⟨h_l1d1, h_l1l2, h_l1d2⟩,
    ⟨h_d1l2, h_d1d2⟩, h_l2d2⟩
  set u := uE.eval inp st.regs
  set lbl := lblE.eval inp st.regs
  set dst := dstE.eval inp st.regs
  set d0 := st.mem degB u
  set BMax := max (max (uE.maxVal inp st.regs) (max (lblE.maxVal inp st.regs)
      (dstE.maxVal inp st.regs)))
    (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B 2)))))
  have hu_le : uE.maxVal inp st.regs ≤ BMax := (le_max_left _ _).trans (le_max_left _ _)
  have hl_le : lblE.maxVal inp st.regs ≤ BMax :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hd_le : dstE.maxVal inp st.regs ≤ BMax :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  obtain ⟨hdegB_le, hl1B_le, hd1B_le, hl2B_le, hd2B_le, h2_le⟩ :=
    thompson_banks_le_max _ degB lbl1B dst1B lbl2B dst2B 2
  have h1_le : 1 ≤ BMax := (by omega : 1 ≤ 2).trans h2_le
  have h0_le : 0 ≤ BMax := Nat.zero_le _
  by_cases hz : d0 = 0
  · -- deg = 0 branch
    have hreg0 : (st.setReg rTmp 0).regs = Function.update st.regs rTmp 0 := rfl
    have hst1_u := hu_noTmp inp st.regs 0
    have hst1_l := hl_noTmp inp st.regs 0
    have hst1_d := hd_noTmp inp st.regs 0
    have hexec : (addThompsonEdge uE lblE dstE rTmp degB lbl1B dst1B lbl2B dst2B).exec inp st =
        ((((st.setReg rTmp 0).setMem lbl1B u lbl).setMem dst1B u dst).setMem degB u 1,
          4 * uE.ops + lblE.ops + dstE.ops + 6,
          max (max (max degB (uE.maxVal inp st.regs)) 0)
            (max (max 1 (max 0 0))
              (max (max lbl1B (max (uE.maxVal inp st.regs) (lblE.maxVal inp st.regs)))
                (max (max dst1B (max (uE.maxVal inp st.regs) (dstE.maxVal inp st.regs)))
                  (max degB (max (uE.maxVal inp st.regs) 1)))))) := by
      dsimp [-ne_eq, addThompsonEdge, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      rw [show uE.eval inp st.regs = u from rfl, show st.mem degB u = d0 from rfl, hz]
      simp only [RAMState.setReg_regs_self, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true, hreg0, hst1_u.1, hst1_u.2, hst1_l.1, hst1_l.2,
        hst1_d.1, hst1_d.2]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only; omega
      · rfl
    dsimp only
    rw [hexec]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
    · simp [RAMState.setMem_eq, d0, hz]
    · intro s hs
      simp [RAMState.setMem_eq, hs, RAMState.setReg_mem]
    · intro s c t
      by_cases hs : s = u
      · subst hs
        simp [hasThompsonEdge, RAMState.setMem_eq, h_dl1.symm, h_dd1.symm, h_l1d1,
          show st.mem degB u = 0 from hz, RAMState.setReg_mem]
        tauto
      · simp [hasThompsonEdge, RAMState.setMem_eq, hs, RAMState.setReg_mem]
    · intro b h1 h2 h3 _ _ a
      simp [RAMState.setMem_eq, h1, h2, h3, RAMState.setReg_mem]
    · intro r hr
      simp [RAMState.setMem_regs, hr]
    · repeat first
        | apply max_le | exact hu_le | exact hl_le | exact hd_le
        | exact hdegB_le | exact hl1B_le | exact hd1B_le | exact h1_le | exact h0_le
  · -- deg = 1 branch
    have hd1 : d0 = 1 := by omega
    have hreg1 : (st.setReg rTmp 1).regs = Function.update st.regs rTmp 1 := rfl
    have hst1_u := hu_noTmp inp st.regs 1
    have hst1_l := hl_noTmp inp st.regs 1
    have hst1_d := hd_noTmp inp st.regs 1
    have hexec : (addThompsonEdge uE lblE dstE rTmp degB lbl1B dst1B lbl2B dst2B).exec inp st =
        ((((st.setReg rTmp 1).setMem lbl2B u lbl).setMem dst2B u dst).setMem degB u 2,
          4 * uE.ops + lblE.ops + dstE.ops + 6,
          max (max (max degB (uE.maxVal inp st.regs)) 1)
            (max (max 0 (max 1 0))
              (max (max lbl2B (max (uE.maxVal inp st.regs) (lblE.maxVal inp st.regs)))
                (max (max dst2B (max (uE.maxVal inp st.regs) (dstE.maxVal inp st.regs)))
                  (max degB (max (uE.maxVal inp st.regs) 2)))))) := by
      dsimp [-ne_eq, addThompsonEdge, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      rw [show uE.eval inp st.regs = u from rfl, show st.mem degB u = d0 from rfl, hd1]
      simp only [RAMState.setReg_regs_self, one_ne_zero, ↓reduceIte, ne_eq,
        not_true_eq_false, hreg1, hst1_u.1, hst1_u.2, hst1_l.1, hst1_l.2,
        hst1_d.1, hst1_d.2]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only; omega
      · rfl
    dsimp only
    rw [hexec]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
    · simp [RAMState.setMem_eq, d0, hd1]
    · intro s hs
      simp [RAMState.setMem_eq, hs, RAMState.setReg_mem]
    · intro s c t
      by_cases hs : s = u
      · subst hs
        simp [hasThompsonEdge, RAMState.setMem_eq, h_dl2.symm, h_dd2.symm, h_l2d2, h_dl1.symm,
          h_dd1.symm, h_l1l2, h_l1d2, h_d1l2, h_d1d2, show st.mem degB u = 1 from hd1,
          RAMState.setReg_mem]
        tauto
      · simp [hasThompsonEdge, RAMState.setMem_eq, hs, RAMState.setReg_mem]
    · intro b h1 _ _ h4 h5 a
      simp [RAMState.setMem_eq, h1, h4, h5, RAMState.setReg_mem]
    · intro r hr
      simp [RAMState.setMem_regs, hr]
    · repeat first
        | apply max_le | exact hu_le | exact hl_le | exact hd_le
        | exact hdegB_le | exact hl2B_le | exact hd2B_le | exact h2_le | exact h1_le | exact h0_le

/-- Body of one right-to-left token step of `buildThompsonProg`. -/
@[expose] def buildThompsonBody (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ) :
    RAMProg :=
  let rSP := rOff
  let rStep := rOff + 1
  let rP := rOff + 2
  let rTok := rOff + 3
  let rR := rOff + 4
  let rS := rOff + 5
  let rTmp := rOff + 6
  let rTwoP := rOff + 7
  let addE := fun uE lblE dstE ↦ addThompsonEdge uE lblE dstE rTmp degB lbl1B dst1B lbl2B dst2B
  let pushP := RAMProg.seqList
    [ .store (.lit stkB) (.reg rSP) (.reg rP)
    , .assign rSP (.binOp .add (.reg rSP) (.lit 1))
    ]
  let popTo := fun rDst ↦ RAMProg.seqList
    [ .assign rSP (.binOp .sub (.reg rSP) (.lit 1))
    , .load rDst (.lit stkB) (.reg rSP)
    ]
  RAMProg.seqList
    [ .assign rP (.binOp .sub (.binOp .sub (.reg rL) (.lit 1)) (.reg rStep))
    , .assign rTwoP (.binOp .mul (.lit 2) (.reg rP))
    , .readIn rTok tokBank (.reg rP)
    , .ite (.binOp .lt (.reg rTok) (.reg rK))
        (RAMProg.seqList
          [ addE (.reg rTwoP) (.reg rTok) (.binOp .add (.reg rTwoP) (.lit 1))
          , pushP
          ])
        (.ite (.binOp .eq (.reg rTok) (.reg rK))
          (RAMProg.seqList
            [ popTo rR
            , addE (.reg rTwoP) (.lit 0) (.binOp .mul (.lit 2) (.reg rR))
            , addE (.binOp .add (.binOp .mul (.lit 2) (.reg rR)) (.lit 1)) (.lit 0)
                (.binOp .add (.reg rTwoP) (.lit 1))
            , addE (.binOp .add (.reg rTwoP) (.lit 1)) (.lit 0) (.reg rTwoP)
            , pushP
            ])
          (.ite (.binOp .eq (.reg rTok) (.binOp .add (.reg rK) (.lit 1)))
            (RAMProg.seqList
              [ popTo rR
              , popTo rS
              , addE (.reg rTwoP) (.lit 0) (.binOp .mul (.lit 2) (.reg rR))
              , addE (.binOp .add (.binOp .mul (.lit 2) (.reg rR)) (.lit 1)) (.lit 0)
                  (.binOp .mul (.lit 2) (.reg rS))
              , addE (.binOp .add (.binOp .mul (.lit 2) (.reg rS)) (.lit 1)) (.lit 0)
                  (.binOp .add (.reg rTwoP) (.lit 1))
              , pushP
              ])
            (RAMProg.seqList
              [ popTo rR
              , popTo rS
              , addE (.reg rTwoP) (.lit 0) (.binOp .mul (.lit 2) (.reg rR))
              , addE (.reg rTwoP) (.lit 0) (.binOp .mul (.lit 2) (.reg rS))
              , addE (.binOp .add (.binOp .mul (.lit 2) (.reg rR)) (.lit 1)) (.lit 0)
                  (.binOp .add (.reg rTwoP) (.lit 1))
              , addE (.binOp .add (.binOp .mul (.lit 2) (.reg rS)) (.lit 1)) (.lit 0)
                  (.binOp .add (.reg rTwoP) (.lit 1))
              , pushP
              ])))
    ]

private theorem ram_exec_seq (p₁ p₂ : RAMProg) (inp : RAMInput) (st : RAMState) :
    (RAMProg.seq p₁ p₂).exec inp st =
      let r1 := p₁.exec inp st
      let r2 := p₂.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := rfl

private theorem ram_exec_ite_pos {c p₁ p₂ inp st} (h : c.eval inp st.regs ≠ 0) :
    (RAMProg.ite c p₁ p₂).exec inp st =
      let r1 := p₁.exec inp st
      (r1.1, 1 + c.ops + r1.2.1, max (c.maxVal inp st.regs) r1.2.2) := by
  simp [RAMProg.exec_ite, h]

private theorem ram_exec_ite_neg {c p₁ p₂ inp st} (h : c.eval inp st.regs = 0) :
    (RAMProg.ite c p₁ p₂).exec inp st =
      let r2 := p₂.exec inp st
      (r2.1, 1 + c.ops + r2.2.1, max (c.maxVal inp st.regs) r2.2.2) := by
  simp [RAMProg.exec_ite, h]

private theorem buildThompsonBody_exec_prefix
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (inp : RAMInput) (st : RAMState) (L i p tok : ℕ)
    (hL : st.regs rL = L) (hi : st.regs (rOff + 1) = i)
    (hp : L - 1 - i = p) (htok : inp.read tokBank p = tok) :
    let stP := ((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3) tok
    let addE := fun uE lblE dstE ↦
      addThompsonEdge uE lblE dstE (rOff + 6) degB lbl1B dst1B lbl2B dst2B
    let pushP := RAMProg.seqList
      [ .store (.lit stkB) (.reg rOff) (.reg (rOff + 2))
      , .assign rOff (.binOp .add (.reg rOff) (.lit 1)) ]
    let popTo := fun rDst ↦ RAMProg.seqList
      [ .assign rOff (.binOp .sub (.reg rOff) (.lit 1))
      , .load rDst (.lit stkB) (.reg rOff) ]
    let branch := RAMProg.ite (.binOp .lt (.reg (rOff + 3)) (.reg rK))
      (RAMProg.seqList
        [ addE (.reg (rOff + 7)) (.reg (rOff + 3)) (.binOp .add (.reg (rOff + 7)) (.lit 1))
        , pushP ])
      (.ite (.binOp .eq (.reg (rOff + 3)) (.reg rK))
        (RAMProg.seqList
          [ popTo (rOff + 4)
          , addE (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
          , addE (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1)) (.lit 0)
              (.binOp .add (.reg (rOff + 7)) (.lit 1))
          , addE (.binOp .add (.reg (rOff + 7)) (.lit 1)) (.lit 0) (.reg (rOff + 7))
          , pushP ])
        (.ite (.binOp .eq (.reg (rOff + 3)) (.binOp .add (.reg rK) (.lit 1)))
          (RAMProg.seqList
            [ popTo (rOff + 4), popTo (rOff + 5)
            , addE (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
            , addE (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1)) (.lit 0)
                (.binOp .mul (.lit 2) (.reg (rOff + 5)))
            , addE (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1)) (.lit 0)
                (.binOp .add (.reg (rOff + 7)) (.lit 1))
            , pushP ])
          (RAMProg.seqList
            [ popTo (rOff + 4), popTo (rOff + 5)
            , addE (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
            , addE (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5)))
            , addE (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1)) (.lit 0)
                (.binOp .add (.reg (rOff + 7)) (.lit 1))
            , addE (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1)) (.lit 0)
                (.binOp .add (.reg (rOff + 7)) (.lit 1))
            , pushP ])))
    let rB := branch.exec inp stP
    (buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st =
      (rB.1, 6 + rB.2.1,
        max (max p (max (max (L - 1) (max L 1)) i))
          (max (max (2 * p) (max 2 p)) (max (max p tok) rB.2.2))) := by
  dsimp only [buildThompsonBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  rw [ram_exec_seq]; dsimp only
  rw [ram_exec_seq]; dsimp only
  rw [ram_exec_seq]; dsimp only
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [hL, hi, hp, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 7), htok]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only; omega

theorem buildThompsonBody_exec_atom
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (inp : RAMInput) (st : RAMState) (K L i p tok : ℕ)
    (hK : st.regs rK = K) (hL : st.regs rL = L) (hi : st.regs (rOff + 1) = i)
    (hp : L - 1 - i = p) (htok : inp.read tokBank p = tok) (hlt : tok < K) :
    let st0 := ((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3) tok
    let r1 := (addThompsonEdge (.reg (rOff + 7)) (.reg (rOff + 3))
      (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec
      inp st0
    let stF := (r1.1.setMem stkB (r1.1.regs rOff) (r1.1.regs (rOff + 2))).setReg rOff
      (r1.1.regs rOff + 1)
    (buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st =
      (stF, 11 + r1.2.1,
        max (max p (max (max (L - 1) (max L 1)) i))
          (max (max (2 * p) (max 2 p)) (max (max p tok)
            (max (max 1 (max tok K))
              (max r1.2.2 (max (max stkB (max (r1.1.regs rOff) (r1.1.regs (rOff + 2))))
                (max (r1.1.regs rOff + 1) (max (r1.1.regs rOff) 1)))))))) := by
  rw [buildThompsonBody_exec_prefix tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    inp st L i p tok hL hi hp htok]
  dsimp only
  set st0 := ((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3) tok
  have hst0_K : st0.regs rK = K := by
    simp [st0, RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 7),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 2), hK]
  have hcond : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).eval inp st0.regs ≠ 0 := by
    simp [st0, hst0_K, hlt]
  rw [ram_exec_ite_pos hcond]
  have hcm : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).maxVal inp st0.regs =
      max 1 (max tok K) := by
    simp [st0, hst0_K, hlt]
  rw [hcm]
  dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  rw [ram_exec_seq]; dsimp only
  rw [ram_exec_seq]; dsimp only
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only; omega

theorem buildThompsonBody_exec_plus
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (inp : RAMInput) (st : RAMState) (K L i p sp r : ℕ)
    (hK : st.regs rK = K) (hL : st.regs rL = L) (hi : st.regs (rOff + 1) = i)
    (hsp : st.regs rOff = sp + 1) (htop : st.mem stkB sp = r)
    (hp : L - 1 - i = p) (htok : inp.read tokBank p = K) :
    let st0 := ((((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3) K).setReg
      rOff sp).setReg (rOff + 4) r
    let r1 := (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
      (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0
    let r2 := (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
      (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
      dst2B).exec inp r1.1
    let r3 := (addThompsonEdge (.binOp .add (.reg (rOff + 7)) (.lit 1)) (.lit 0)
      (.reg (rOff + 7)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp r2.1
    let stF := (r3.1.setMem stkB (r3.1.regs rOff) (r3.1.regs (rOff + 2))).setReg rOff
      (r3.1.regs rOff + 1)
    (buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st =
      (stF, 16 + (r1.2.1 + (r2.2.1 + r3.2.1)),
        max (max p (max (max (L - 1) (max L 1)) i))
          (max (max (2 * p) (max 2 p)) (max (max p K)
            (max (max 0 (max K K)) (max (max 1 (max K K))
              (max (max (max sp (max (sp + 1) 1)) (max (max stkB sp) r))
                (max r1.2.2 (max r2.2.2 (max r3.2.2
                  (max (max stkB (max (r3.1.regs rOff) (r3.1.regs (rOff + 2))))
                    (max (r3.1.regs rOff + 1) (max (r3.1.regs rOff) 1)))))))))))) := by
  rw [buildThompsonBody_exec_prefix tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    inp st L i p K hL hi hp htok]
  dsimp only
  set stP := ((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3) K
  have hstP_K : stP.regs rK = K := by
    simp [stP, RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 7),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 2), hK]
  have hstP_sp : stP.regs rOff = sp + 1 := by simp [stP, hsp]
  have hc1 : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).eval inp stP.regs = 0 := by
    simp [stP, hstP_K]
  have hc2 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.reg rK)).eval inp stP.regs ≠ 0 := by
    simp [stP, hstP_K]
  rw [ram_exec_ite_neg hc1, ram_exec_ite_pos hc2]
  have hm1 : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).maxVal inp stP.regs =
      max 0 (max K K) := by simp [stP, hstP_K]
  have hm2 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.reg rK)).maxVal inp stP.regs =
      max 1 (max K K) := by simp [stP, hstP_K]
  rw [hm1, hm2]
  dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  repeat (rw [ram_exec_seq]; dsimp only)
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [hstP_sp, Nat.add_sub_cancel, RAMState.setReg_regs_self, RAMState.setReg_mem,
    stP, htop]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only; omega

theorem buildThompsonBody_exec_concat
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (inp : RAMInput) (st : RAMState) (K L i p sp r1v r2v : ℕ)
    (hK : st.regs rK = K) (hL : st.regs rL = L) (hi : st.regs (rOff + 1) = i)
    (hsp : st.regs rOff = sp + 2) (htop1 : st.mem stkB (sp + 1) = r1v)
    (htop2 : st.mem stkB sp = r2v) (hp : L - 1 - i = p) (htok : inp.read tokBank p = K + 1) :
    let st0 := ((((((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3)
      (K + 1)).setReg rOff (sp + 1)).setReg (rOff + 4) r1v).setReg rOff sp).setReg (rOff + 5) r2v
    let r1 := (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
      (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0
    let r2 := (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
      (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5))) (rOff + 6) degB lbl1B dst1B lbl2B
      dst2B).exec inp r1.1
    let r3 := (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
      (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
      dst2B).exec inp r2.1
    let stF := (r3.1.setMem stkB (r3.1.regs rOff) (r3.1.regs (rOff + 2))).setReg rOff
      (r3.1.regs rOff + 1)
    (buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st =
      (stF, 22 + (r1.2.1 + (r2.2.1 + r3.2.1)),
        max (max p (max (max (L - 1) (max L 1)) i))
          (max (max (2 * p) (max 2 p)) (max (max p (K + 1))
            (max (max 0 (max (K + 1) K)) (max (max 0 (max (K + 1) K))
              (max (max 1 (max (K + 1) (max (K + 1) (max K 1))))
                (max (max (max (sp + 1) (max (sp + 2) 1)) (max (max stkB (sp + 1)) r1v))
                  (max (max (max sp (max (sp + 1) 1)) (max (max stkB sp) r2v))
                    (max r1.2.2 (max r2.2.2 (max r3.2.2
                      (max (max stkB (max (r3.1.regs rOff) (r3.1.regs (rOff + 2))))
                        (max (r3.1.regs rOff + 1) (max (r3.1.regs rOff) 1)))))))))))))) := by
  rw [buildThompsonBody_exec_prefix tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    inp st L i p (K + 1) hL hi hp htok]
  dsimp only
  set stP := ((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3) (K + 1)
  have hstP_K : stP.regs rK = K := by
    simp [stP, RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 7),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 2), hK]
  have hstP_sp : stP.regs rOff = sp + 2 := by simp [stP, hsp]
  have hc1 : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).eval inp stP.regs = 0 := by
    simp [stP, hstP_K]
  have hc2 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.reg rK)).eval inp stP.regs = 0 := by
    simp [stP, hstP_K]
  have hc3 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.binOp .add (.reg rK) (.lit 1))).eval inp
      stP.regs ≠ 0 := by simp [stP, hstP_K]
  rw [ram_exec_ite_neg hc1, ram_exec_ite_neg hc2, ram_exec_ite_pos hc3]
  have hm1 : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).maxVal inp stP.regs =
      max 0 (max (K + 1) K) := by simp [stP, hstP_K]
  have hm2 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.reg rK)).maxVal inp stP.regs =
      max 0 (max (K + 1) K) := by simp [stP, hstP_K]
  have hm3 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.binOp .add (.reg rK) (.lit 1))).maxVal inp
      stP.regs = max 1 (max (K + 1) (max (K + 1) (max K 1))) := by
    simp [stP, hstP_K]
  rw [hm1, hm2, hm3]
  dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  repeat (rw [ram_exec_seq]; dsimp only)
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  have hsub2 : sp + 2 - 1 = sp + 1 := by omega
  simp only [hstP_sp, hsub2, Nat.add_sub_cancel, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 4),
    RAMState.setReg_mem, stP, htop1, htop2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only; omega

theorem buildThompsonBody_exec_alt
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (inp : RAMInput) (st : RAMState) (K L i p sp r1v r2v : ℕ)
    (hK : st.regs rK = K) (hL : st.regs rL = L) (hi : st.regs (rOff + 1) = i)
    (hsp : st.regs rOff = sp + 2) (htop1 : st.mem stkB (sp + 1) = r1v)
    (htop2 : st.mem stkB sp = r2v) (hp : L - 1 - i = p) (htok : inp.read tokBank p = K + 2) :
    let st0 := ((((((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3)
      (K + 2)).setReg rOff (sp + 1)).setReg (rOff + 4) r1v).setReg rOff sp).setReg (rOff + 5) r2v
    let r1 := (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
      (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0
    let r2 := (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5)))
      (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp r1.1
    let r3 := (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
      (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
      dst2B).exec inp r2.1
    let r4 := (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
      (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
      dst2B).exec inp r3.1
    let stF := (r4.1.setMem stkB (r4.1.regs rOff) (r4.1.regs (rOff + 2))).setReg rOff
      (r4.1.regs rOff + 1)
    (buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st =
      (stF, 22 + (r1.2.1 + (r2.2.1 + (r3.2.1 + r4.2.1))),
        max (max p (max (max (L - 1) (max L 1)) i))
          (max (max (2 * p) (max 2 p)) (max (max p (K + 2))
            (max (max 0 (max (K + 2) K)) (max (max 0 (max (K + 2) K))
              (max (max 0 (max (K + 2) (max (K + 1) (max K 1))))
                (max (max (max (sp + 1) (max (sp + 2) 1)) (max (max stkB (sp + 1)) r1v))
                  (max (max (max sp (max (sp + 1) 1)) (max (max stkB sp) r2v))
                    (max r1.2.2 (max r2.2.2 (max r3.2.2 (max r4.2.2
                      (max (max stkB (max (r4.1.regs rOff) (r4.1.regs (rOff + 2))))
                        (max (r4.1.regs rOff + 1) (max (r4.1.regs rOff) 1))))))))))))))) := by
  rw [buildThompsonBody_exec_prefix tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    inp st L i p (K + 2) hL hi hp htok]
  dsimp only
  set stP := ((st.setReg (rOff + 2) p).setReg (rOff + 7) (2 * p)).setReg (rOff + 3) (K + 2)
  have hstP_K : stP.regs rK = K := by
    simp [stP, RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 7),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 2), hK]
  have hstP_sp : stP.regs rOff = sp + 2 := by simp [stP, hsp]
  have hc1 : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).eval inp stP.regs = 0 := by
    simp [stP, hstP_K]
  have hc2 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.reg rK)).eval inp stP.regs = 0 := by
    simp [stP, hstP_K]
  have hc3 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.binOp .add (.reg rK) (.lit 1))).eval inp
      stP.regs = 0 := by
    simp [stP, hstP_K]
  rw [ram_exec_ite_neg hc1, ram_exec_ite_neg hc2, ram_exec_ite_neg hc3]
  have hm1 : (RAMExpr.binOp .lt (.reg (rOff + 3)) (.reg rK)).maxVal inp stP.regs =
      max 0 (max (K + 2) K) := by simp [stP, hstP_K]
  have hm2 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.reg rK)).maxVal inp stP.regs =
      max 0 (max (K + 2) K) := by simp [stP, hstP_K]
  have hm3 : (RAMExpr.binOp .eq (.reg (rOff + 3)) (.binOp .add (.reg rK) (.lit 1))).maxVal inp
      stP.regs = max 0 (max (K + 2) (max (K + 1) (max K 1))) := by
    simp [stP, hstP_K]
  rw [hm1, hm2, hm3]
  dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  repeat (rw [ram_exec_seq]; dsimp only)
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  have hsub2 : sp + 2 - 1 = sp + 1 := by omega
  simp only [hstP_sp, hsub2, Nat.add_sub_cancel, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 4),
    RAMState.setReg_mem, stP, htop1, htop2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only; omega

/-- Complete `O(|q|)` Word-RAM kernel constructing `ThompsonRaw.ofRE q` from prefix tokens in input
bank `tokBank` (with `K = |Σ| + 1` in `rK` and `L = q.nodeCount` in `rL`). Uses scratch registers
`rOff..rOff+7`. Assumes `degB[0..2*L-1]` is initialized to `0` (or resets it explicitly). -/
@[expose] def buildThompsonProg (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ) :
    RAMProg :=
  RAMProg.seqList
    [ .forRange (rOff + 1) (.binOp .mul (.lit 2) (.reg rL))
        (.store (.lit degB) (.reg (rOff + 1)) (.lit 0))
    , .assign rOff (.lit 0)
    , .forRange (rOff + 1) (.reg rL)
        (buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB)
    ]


/-- Per-subexpression postcondition of `buildThompsonBody` on `α : RE Sym`. -/
@[expose] def ThompsonSliceSpec {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (inp : RAMInput) (L : ℕ) (α : RE Sym) : Prop :=
  let K := Fintype.card Sym + 1
  let body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  let BMax := max (max (2 * L) (K + 3))
    (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
  ∀ (p sp : ℕ) (st : RAMState),
    p + α.nodeCount ≤ L →
    (∀ i < α.nodeCount, inp.read tokBank (p + i) = α.toPrefixTokens.getD i 0) →
    st.regs rK = K →
    st.regs rL = L →
    st.regs rOff = sp →
    sp + α.nodeCount ≤ L →
    (∀ s, 2 * p ≤ s → s < 2 * (p + α.nodeCount) → st.mem degB s = 0) →
    let (st', steps, maxW) :=
      RAMProg.execFor (rOff + 1) (body.exec inp) α.nodeCount (L - (p + α.nodeCount)) st
    st'.regs rOff = sp + 1 ∧
    st'.mem stkB sp = p ∧
    (∀ i < sp, st'.mem stkB i = st.mem stkB i) ∧
    (∀ r < rOff, st'.regs r = st.regs r) ∧
    (∀ b, b ≠ degB → b ≠ lbl1B → b ≠ dst1B → b ≠ lbl2B → b ≠ dst2B → b ≠ stkB →
      ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ s, (s < 2 * p ∨ 2 * (p + α.nodeCount) ≤ s) →
      st'.mem degB s = st.mem degB s ∧ st'.mem lbl1B s = st.mem lbl1B s ∧
      st'.mem dst1B s = st.mem dst1B s ∧ st'.mem lbl2B s = st.mem lbl2B s ∧
      st'.mem dst2B s = st.mem dst2B s) ∧
    (∀ s, 2 * p ≤ s → s < 2 * (p + α.nodeCount) → st'.mem degB s ≤ 2) ∧
    st'.mem degB (2 * p + 1) ≤ 1 ∧
    (∀ s < 2 * α.nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st' (2 * p + s) (optionCode c).val t ↔
        ∃ t' < 2 * α.nodeCount, t = 2 * p + t' ∧ (s, c, t') ∈ (ThompsonRaw.ofRE α).edges) ∧
    (∀ s < 2 * α.nodeCount,
      (1 ≤ st'.mem degB (2 * p + s) → st'.mem lbl1B (2 * p + s) < K ∧
        st'.mem dst1B (2 * p + s) < 2 * (p + α.nodeCount)) ∧
      (2 ≤ st'.mem degB (2 * p + s) → st'.mem lbl2B (2 * p + s) < K ∧
        st'.mem dst2B (2 * p + s) < 2 * (p + α.nodeCount))) ∧
    steps ≤ 75 * α.nodeCount ∧
    maxW ≤ BMax

theorem ThompsonSliceSpec_iff {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ) (inp : RAMInput) (L : ℕ)
    (α : RE Sym) :
    ThompsonSliceSpec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB inp L α ↔
      let K := Fintype.card Sym + 1
        let body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
        let BMax := max (max (2 * L) (K + 3))
          (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
        ∀ (p sp : ℕ) (st : RAMState),
          p + α.nodeCount ≤ L →
          (∀ i < α.nodeCount, inp.read tokBank (p + i) = α.toPrefixTokens.getD i 0) →
          st.regs rK = K →
          st.regs rL = L →
          st.regs rOff = sp →
          sp + α.nodeCount ≤ L →
          (∀ s, 2 * p ≤ s → s < 2 * (p + α.nodeCount) → st.mem degB s = 0) →
          let (st', steps, maxW) :=
            RAMProg.execFor (rOff + 1) (body.exec inp) α.nodeCount (L - (p + α.nodeCount)) st
          st'.regs rOff = sp + 1 ∧
          st'.mem stkB sp = p ∧
          (∀ i < sp, st'.mem stkB i = st.mem stkB i) ∧
          (∀ r < rOff, st'.regs r = st.regs r) ∧
          (∀ b, b ≠ degB → b ≠ lbl1B → b ≠ dst1B → b ≠ lbl2B → b ≠ dst2B → b ≠ stkB →
            ∀ a, st'.mem b a = st.mem b a) ∧
          (∀ s, (s < 2 * p ∨ 2 * (p + α.nodeCount) ≤ s) →
            st'.mem degB s = st.mem degB s ∧ st'.mem lbl1B s = st.mem lbl1B s ∧
            st'.mem dst1B s = st.mem dst1B s ∧ st'.mem lbl2B s = st.mem lbl2B s ∧
            st'.mem dst2B s = st.mem dst2B s) ∧
          (∀ s, 2 * p ≤ s → s < 2 * (p + α.nodeCount) → st'.mem degB s ≤ 2) ∧
          st'.mem degB (2 * p + 1) ≤ 1 ∧
          (∀ s < 2 * α.nodeCount, ∀ (c : Option Sym) (t : ℕ),
            hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st' (2 * p + s) (optionCode c).val t ↔
              ∃ t' < 2 * α.nodeCount, t = 2 * p + t' ∧ (s, c, t') ∈ (ThompsonRaw.ofRE α).edges) ∧
          (∀ s < 2 * α.nodeCount,
            (1 ≤ st'.mem degB (2 * p + s) → st'.mem lbl1B (2 * p + s) < K ∧
              st'.mem dst1B (2 * p + s) < 2 * (p + α.nodeCount)) ∧
            (2 ≤ st'.mem degB (2 * p + s) → st'.mem lbl2B (2 * p + s) < K ∧
              st'.mem dst2B (2 * p + s) < 2 * (p + α.nodeCount))) ∧
          steps ≤ 75 * α.nodeCount ∧
          maxW ≤ BMax := Iff.rfl

theorem buildThompson_slice_atom {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (inp : RAMInput) (L : ℕ) (a : Option Sym) :
    ThompsonSliceSpec (Sym := Sym) tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      inp L (RE.atom a) := by
  dsimp only [ThompsonSliceSpec]
  have hb5 : [degB, lbl1B, dst1B, lbl2B, dst2B].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj ⊢
    tauto
  have hstk_ne : stkB ≠ degB ∧ stkB ≠ lbl1B ∧ stkB ≠ dst1B ∧ stkB ≠ lbl2B ∧ stkB ≠ dst2B := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj
    refine ⟨hb_disj.1.2.2.2.2.symm, hb_disj.2.1.2.2.2.symm, hb_disj.2.2.1.2.2.symm,
      hb_disj.2.2.2.1.2.symm, hb_disj.2.2.2.2.symm⟩
  set K := Fintype.card Sym + 1
  set body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  set BMax := max (max (2 * L) (K + 3))
    (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
  have h2L_le : 2 * L ≤ BMax := (le_max_left _ _).trans (le_max_left _ _)
  have hK3_le : K + 3 ≤ BMax := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨hdegB_le, hl1B_le, hd1B_le, hl2B_le, hd2B_le, hstk2_le⟩ :=
    thompson_banks_le_max _ degB lbl1B dst1B lbl2B dst2B (max stkB 2)
  have hstkB_le : stkB ≤ BMax := (le_max_left _ _).trans hstk2_le
  have h2_le : 2 ≤ BMax := (le_max_right _ _).trans hstk2_le
  have hK_pos : 0 < K := Nat.succ_pos _
  have hB_leaf : ∀ x, x ≤ max (2 * L) (K + 3) → x ≤ BMax := fun _ hx ↦
    hx.trans (le_max_left _ _)
  -- Helper for `addThompsonEdge` preserving `BMax` and tracking exact edge/label bounds
  have haddE := fun (uE lblE dstE : RAMExpr)
      (hu : ∀ inp regs v, uE.eval inp (Function.update regs (rOff + 6) v) = uE.eval inp regs ∧
        uE.maxVal inp (Function.update regs (rOff + 6) v) = uE.maxVal inp regs)
      (hl : ∀ inp regs v, lblE.eval inp (Function.update regs (rOff + 6) v) = lblE.eval inp regs ∧
        lblE.maxVal inp (Function.update regs (rOff + 6) v) = lblE.maxVal inp regs)
      (hd : ∀ inp regs v, dstE.eval inp (Function.update regs (rOff + 6) v) = dstE.eval inp regs ∧
        dstE.maxVal inp (Function.update regs (rOff + 6) v) = dstE.maxVal inp regs)
      (s : RAMState) (hdeg : s.mem degB (uE.eval inp s.regs) ≤ 1) ↦
    addThompsonEdge_spec uE lblE dstE (rOff + 6) degB lbl1B dst1B lbl2B dst2B
      hb5 hu hl hd inp s hdeg
  intro p sp st hpL htok hrK_eq hrL_eq hrSP_eq hspL hdeg0
  have htok0 : inp.read tokBank p = (optionCode a).val := by
    have := htok 0 (by simp)
    cases a with
    | none => simpa using this
    | some c =>
      simp only [Nat.add_zero, RE.toPrefixTokens_atom_some,
        List.getD_cons_zero] at this
      simpa [optionCode_some, Nat.add_comm] using this
  have htok_lt : (optionCode a).val < K := (optionCode a).isLt
  have hstep_idx : L - (p + 1) = L - (p + (RE.atom a).nodeCount) := rfl
  have hp_calc : L - 1 - (L - (p + 1)) = p := by
    have : (RE.atom a).nodeCount = 1 := rfl; omega
  set st0 := (((st.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
    (rOff + 7) (2 * p)).setReg (rOff + 3) (optionCode a).val
  have h0_deg : st0.mem degB (2 * p) = 0 := by
    simp only [st0, RAMState.setReg_mem]
    exact hdeg0 (2 * p) le_rfl (by simp)
  let add0 := addThompsonEdge (.reg (rOff + 7)) (.reg (rOff + 3))
    (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have h0_spec := haddE (.reg (rOff + 7)) (.reg (rOff + 3))
    (.binOp .add (.reg (rOff + 7)) (.lit 1))
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ regs v ↦ by simp [Function.update])
    st0 (by simp [st0, h0_deg])
  rcases ha0 : add0.exec inp st0 with ⟨st1, sa0, ma0⟩
  rw [show (addThompsonEdge (.reg (rOff + 7)) (.reg (rOff + 3))
    (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0 =
    (st1, sa0, ma0) from ha0] at h0_spec
  dsimp only at h0_spec
  dsimp [-ne_eq] at h0_spec
  have h0_r7 : st0.regs (rOff + 7) = 2 * p := by simp [st0]
  have h0_r3 : st0.regs (rOff + 3) = (optionCode a).val := by simp [st0]
  rw [h0_r7, h0_r3] at h0_spec
  rcases h0_spec with ⟨h1_deg, h1_othS, h1_edge, h1_othB, h1_reg, hsa0, hma0⟩
  have h1_rSP : st1.regs rOff = sp := by
    rw [h1_reg rOff (by omega)]
    simp [st0, hrSP_eq]
  have h1_rP : st1.regs (rOff + 2) = p := by
    rw [h1_reg (rOff + 2) (by omega)]
    simp [st0]
  set st2 := (st1.setMem stkB sp p).setReg rOff (sp + 1)
  have hrK_K : st.regs rK = K := hrK_eq
  have hma0_le : ma0 ≤ BMax := hma0.trans (max_le
    (max_le (hB_leaf _ (by omega)) (max_le (hB_leaf _ (by omega))
      (max_le (hB_leaf _ (by omega)) (max_le (hB_leaf _ (by omega)) (hB_leaf _ (by omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hrun : ∃ s1 m1, RAMProg.execFor (rOff + 1) (body.exec inp) (RE.atom a).nodeCount
      (L - (p + (RE.atom a).nodeCount)) st = (st2, s1, m1) ∧ s1 ≤ 20 + sa0 ∧ m1 ≤ BMax := by
    change ∃ s1 m1, RAMProg.execFor (rOff + 1) (body.exec inp) 1 (L - (p + 1)) st =
      (st2, s1, m1) ∧ _
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ, body]
    rw [buildThompsonBody_exec_atom tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK inp (st.setReg (rOff + 1) (L - (p + 1))) K L (L - (p + 1)) p (optionCode a).val
      (by simp [RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 1), hrK_K])
      (by simp [RAMState.setReg_regs_ne _ (by omega : rL ≠ rOff + 1), hrL_eq])
      (by simp) hp_calc htok0 htok_lt]
    dsimp only
    rw [show (((st.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
      (rOff + 7) (2 * p)).setReg (rOff + 3) (optionCode a).val = st0 from rfl,
      show (addThompsonEdge (.reg (rOff + 7)) (.reg (rOff + 3))
        (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec
        inp st0 = (st1, sa0, ma0) from ha0]
    dsimp only
    rw [h1_rSP, h1_rP]
    refine ⟨_, _, rfl, by omega, ?_⟩
    simp only [max_le_iff]
    repeat' constructor
    all_goals first
      | exact hma0_le | exact hstkB_le | exact Nat.zero_le _
      | exact hB_leaf _ (by clear * - hpL hspL htok_lt; omega)
  rcases hrun with ⟨s1, m1, hrun, hs1, hm1⟩
  rw [hrun]
  dsimp only
  have hnc : (RE.atom a).nodeCount = 1 := rfl
  refine ⟨by simp [st2], by simp [st2, RAMState.setMem_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, hm1⟩
  · intro i hi
    simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ sp by omega, and_false,
      ↓reduceIte]
    rw [h1_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2]
    simp [st0]
  · intro r hr
    have hrne : r ≠ rOff ∧ r ≠ rOff + 6 ∧ r ≠ rOff + 3 ∧ r ≠ rOff + 7 ∧ r ≠ rOff + 2 ∧
        r ≠ rOff + 1 := by omega
    simp only [st2, RAMState.setReg_regs_ne _ hrne.1, RAMState.setMem_regs]
    rw [h1_reg r hrne.2.1]
    simp [st0, RAMState.setReg_regs_ne _ hrne.2.2.1, RAMState.setReg_regs_ne _ hrne.2.2.2.1,
      RAMState.setReg_regs_ne _ hrne.2.2.2.2.1, RAMState.setReg_regs_ne _ hrne.2.2.2.2.2]
  · intro b hb1 hb2 hb3 hb4 hb5' hb6 x
    simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq, hb6, false_and, ↓reduceIte]
    rw [h1_othB b hb1 hb2 hb3 hb4 hb5']
    simp [st0]
  · intro s hs
    have hne : s ≠ 2 * p := by omega
    have hoth := h1_othS s hne
    simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq, hstk_ne.1.symm, hstk_ne.2.1.symm,
      hstk_ne.2.2.1.symm, hstk_ne.2.2.2.1.symm, hstk_ne.2.2.2.2.symm, false_and, ↓reduceIte]
    simpa [st0] using hoth
  · intro s hs1 hs2
    simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq, hstk_ne.1.symm, false_and, ↓reduceIte]
    by_cases hsu : s = 2 * p
    · subst hsu; rw [h1_deg, h0_deg]; omega
    · rw [(h1_othS s hsu).1]; simp only [st0, RAMState.setReg_mem]
      rw [hdeg0 s hs1 hs2]; omega
  · simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq, hstk_ne.1.symm, false_and, ↓reduceIte]
    rw [(h1_othS (2 * p + 1) (by omega)).1]; simp only [st0, RAMState.setReg_mem]
    rw [hdeg0 (2 * p + 1) (by omega) (by omega)]; omega
  · intro s hs c t
    have hst2_edge : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st2 (2 * p + s)
        (optionCode c).val t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st1 (2 * p + s) (optionCode c).val t := by
      simp [hasThompsonEdge, st2, RAMState.setReg_mem, RAMState.setMem_eq, hstk_ne.1.symm,
        hstk_ne.2.1.symm, hstk_ne.2.2.1.symm, hstk_ne.2.2.2.1.symm, hstk_ne.2.2.2.2.symm]
    rw [hst2_edge, h1_edge]
    have h0_none : ¬ hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st0 (2 * p + s)
        (optionCode c).val t := by
      have hd0s : st0.mem degB (2 * p + s) = 0 := by
        simp only [st0, RAMState.setReg_mem]
        exact hdeg0 (2 * p + s) (by omega) (by omega)
      simp [hasThompsonEdge, hd0s]
    simp only [h0_none, false_or, ThompsonRaw.ofRE_edges_atom,
      List.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hs0, hc, ht⟩
      have hc' : c = a := optionCode.injective (Fin.ext hc)
      exact ⟨1, by omega, by omega, by omega, hc', rfl⟩
    · rintro ⟨t', _, rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, rfl, by omega⟩
  · intro s hs
    simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq, hstk_ne.1.symm, hstk_ne.2.1.symm,
      hstk_ne.2.2.1.symm, hstk_ne.2.2.2.1.symm, hstk_ne.2.2.2.2.symm, false_and, ↓reduceIte]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.add_zero]
      have h1d : st1.mem degB (2 * p) = 1 := by rw [h1_deg, h0_deg]
      have he1 : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st1 (2 * p)
          (st1.mem lbl1B (2 * p)) (st1.mem dst1B (2 * p)) := Or.inl ⟨by omega, rfl, rfl⟩
      rw [h1_edge] at he1
      have h0n : ¬ hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st0 (2 * p)
          (st1.mem lbl1B (2 * p)) (st1.mem dst1B (2 * p)) := by simp [hasThompsonEdge, h0_deg]
      rcases he1 with hcontra | ⟨_, hlb, hds⟩
      · exact absurd hcontra h0n
      · constructor
        · intro _; exact ⟨by omega, by omega⟩
        · intro h2; omega
    · have hoth := h1_othS (2 * p + s) (by omega)
      have hd0s : st1.mem degB (2 * p + s) = 0 := by
        rw [hoth.1]; simp only [st0, RAMState.setReg_mem]
        exact hdeg0 (2 * p + s) (by omega) (by omega)
      rw [hd0s]; constructor <;> (intro h; omega)

private theorem plus_edges_iff {Sym : Type*} [Fintype Sym]
    (degB lbl1B dst1B lbl2B dst2B : ℕ) (α₁ : RE Sym) (p : ℕ) (stA stF : RAMState)
    (h3_to_A : ∀ s c t,
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA s c t ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * (p + 1)) ∨
        (s = 2 * (p + 1) + 1 ∧ c = 0 ∧ t = 2 * p + 1) ∨
        (s = 2 * p + 1 ∧ c = 0 ∧ t = 2 * p))
    (hA_zero : ∀ s < 2, stA.mem degB (2 * p + s) = 0)
    (hA_edge : ∀ s < 2 * α₁.nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA (2 * (p + 1) + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * α₁.nodeCount ∧ t = 2 * (p + 1) + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE α₁).edges) :
    ∀ s < 2 * (RE.plus α₁).nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF (2 * p + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * (RE.plus α₁).nodeCount ∧ t = 2 * p + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE (RE.plus α₁)).edges := by
  have hnc : (RE.plus α₁).nodeCount = 1 + α₁.nodeCount := rfl
  have hnc1 : 1 ≤ α₁.nodeCount := α₁.one_le_nodeCount
  have hstart1 : (ThompsonRaw.ofRE α₁).start = 0 := ThompsonRaw.ofRE_start α₁
  have hfinal1 : (ThompsonRaw.ofRE α₁).final = 1 := ThompsonRaw.ofRE_final α₁
  have hnum1 : (ThompsonRaw.ofRE α₁).numStates = 2 * α₁.nodeCount :=
    ThompsonRaw.ofRE_numStates α₁
  intro s hs c t
  rw [h3_to_A]
  simp only [ThompsonRaw.ofRE_edges_plus,
    List.mem_cons, List.mem_map,
    hstart1, hfinal1]
  by_cases hs2 : s < 2
  · have hA_no : ¬ hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA (2 * p + s)
        (optionCode c).val t := by
      simp [hasThompsonEdge, hA_zero s hs2]
    simp only [hA_no, false_or]
    constructor
    · rintro (⟨h1e, hc0, rfl⟩ | ⟨h1e, _, _⟩ | ⟨h1e, hc0, rfl⟩)
      · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
        exact ⟨2, by omega, by omega, Or.inl (by ext <;> simp [hc]; omega)⟩
      · omega
      · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
        exact ⟨0, by omega, by omega, Or.inr (Or.inr (Or.inl (by ext <;> simp [hc]; omega)))⟩
    · rintro ⟨t', _, rfl, he⟩
      rcases he with he | he | he | ⟨e₀, he₀, heq⟩
      · rcases Prod.mk.inj he with ⟨hs0, he'⟩
        rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        exact Or.inl ⟨by omega, by simp, by omega⟩
      · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
      · rcases Prod.mk.inj he with ⟨hs1, he'⟩
        rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨by omega, by simp, by omega⟩)
      · rcases Prod.mk.inj heq with ⟨hsge, _⟩; omega
  · have hidx_s : 2 * p + s = 2 * (p + 1) + (s - 2) := by omega
    rw [hidx_s, hA_edge (s - 2) (by omega) c t]
    constructor
    · rintro (⟨t', ht', rfl, he⟩ | ⟨h1e, _, _⟩ | ⟨h1e, hc0, rfl⟩ | ⟨h1e, _, _⟩)
      · refine ⟨2 + t', by omega, by omega, Or.inr (Or.inr (Or.inr ⟨(s - 2, c, t'), he, ?_⟩))⟩
        simp; omega
      · omega
      · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
        exact ⟨1, by omega, by omega, Or.inr (Or.inl (by ext <;> simp [hc]; omega))⟩
      · omega
    · rintro ⟨t', _, rfl, he⟩
      rcases he with he | he | he | ⟨⟨a0, c0, b0⟩, he₀, heq⟩
      · rcases Prod.mk.inj he with ⟨hs0, _⟩; omega
      · rcases Prod.mk.inj he with ⟨hs3, he'⟩
        rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by simp, by omega⟩))
      · rcases Prod.mk.inj he with ⟨hs1, _⟩; omega
      · dsimp only at heq
        rcases Prod.mk.inj heq with ⟨ha0, he'⟩
        rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        have hb0 := (ThompsonRaw.ofRE α₁).hedges _ he₀
        rw [hnum1] at hb0
        dsimp only at hb0
        exact Or.inl ⟨b0, hb0.2, by omega, by rw [show s - 2 = a0 by omega]; exact he₀⟩

theorem buildThompson_slice_plus {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (inp : RAMInput) (L : ℕ) (α₁ : RE Sym)
    (ih₁ : ThompsonSliceSpec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB inp L α₁) :
    ThompsonSliceSpec (Sym := Sym) tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      inp L (RE.plus α₁) := by
  dsimp only [ThompsonSliceSpec] at ih₁ ⊢
  have hnc1 : 1 ≤ α₁.nodeCount := by cases α₁ <;> simp <;> omega
  have hb5 : [degB, lbl1B, dst1B, lbl2B, dst2B].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj ⊢
    tauto
  have hstk_ne : stkB ≠ degB ∧ stkB ≠ lbl1B ∧ stkB ≠ dst1B ∧ stkB ≠ lbl2B ∧ stkB ≠ dst2B := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj
    refine ⟨hb_disj.1.2.2.2.2.symm, hb_disj.2.1.2.2.2.symm, hb_disj.2.2.1.2.2.symm,
      hb_disj.2.2.2.1.2.symm, hb_disj.2.2.2.2.symm⟩
  set K := Fintype.card Sym + 1
  set body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  set BMax := max (max (2 * L) (K + 3))
    (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
  have h2L_le : 2 * L ≤ BMax := (le_max_left _ _).trans (le_max_left _ _)
  have hK3_le : K + 3 ≤ BMax := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨hdegB_le, hl1B_le, hd1B_le, hl2B_le, hd2B_le, hstk2_le⟩ :=
    thompson_banks_le_max _ degB lbl1B dst1B lbl2B dst2B (max stkB 2)
  have hstkB_le : stkB ≤ BMax := (le_max_left _ _).trans hstk2_le
  have h2_le : 2 ≤ BMax := (le_max_right _ _).trans hstk2_le
  have hK_pos : 0 < K := Nat.succ_pos _
  have hB_leaf : ∀ x, x ≤ max (2 * L) (K + 3) → x ≤ BMax := fun _ hx ↦
    hx.trans (le_max_left _ _)
  -- Helper for `addThompsonEdge` preserving `BMax` and tracking exact edge/label bounds
  have haddE := fun (uE lblE dstE : RAMExpr)
      (hu : ∀ inp regs v, uE.eval inp (Function.update regs (rOff + 6) v) = uE.eval inp regs ∧
        uE.maxVal inp (Function.update regs (rOff + 6) v) = uE.maxVal inp regs)
      (hl : ∀ inp regs v, lblE.eval inp (Function.update regs (rOff + 6) v) = lblE.eval inp regs ∧
        lblE.maxVal inp (Function.update regs (rOff + 6) v) = lblE.maxVal inp regs)
      (hd : ∀ inp regs v, dstE.eval inp (Function.update regs (rOff + 6) v) = dstE.eval inp regs ∧
        dstE.maxVal inp (Function.update regs (rOff + 6) v) = dstE.maxVal inp regs)
      (s : RAMState) (hdeg : s.mem degB (uE.eval inp s.regs) ≤ 1) ↦
    addThompsonEdge_spec uE lblE dstE (rOff + 6) degB lbl1B dst1B lbl2B dst2B
      hb5 hu hl hd inp s hdeg
  intro p sp st hpL htok hrK_eq hrL_eq hrSP_eq hspL hdeg0
  have hnc : (RE.plus α₁).nodeCount = 1 + α₁.nodeCount := rfl
  have hsplit : (RE.plus α₁).nodeCount = α₁.nodeCount + 1 := by omega
  have hidx_eq : L - (p + (RE.plus α₁).nodeCount) = L - (p + 1 + α₁.nodeCount) := by omega
  have htok1 : ∀ i < α₁.nodeCount, inp.read tokBank (p + 1 + i) = α₁.toPrefixTokens.getD i 0 := by
    intro i hi
    have := htok (i + 1) (by omega)
    have hidx : p + (i + 1) = p + 1 + i := by omega
    rw [hidx] at this
    simpa using this
  have htok0 : inp.read tokBank p = K := by
    have := htok 0 (by omega)
    simpa [K] using this
  -- Run IH on α₁ at position p + 1
  have hsub := ih₁ (p + 1) sp st (by omega) htok1 hrK_eq hrL_eq hrSP_eq (by omega)
    (fun s hs1 hs2 ↦ hdeg0 s (by omega) (by omega))
  rcases h1 : RAMProg.execFor (rOff + 1) (body.exec inp) α₁.nodeCount
      (L - (p + 1 + α₁.nodeCount)) st with ⟨stA, sA, mA⟩
  rw [h1] at hsub
  dsimp only at hsub
  rcases hsub with ⟨hA_sp, hA_top, hA_stk, hA_reg, hA_othB, hA_othS, hA_deg2, hA_degF,
    hA_edge, hA_bnds, hsA, hmA⟩
  -- Now execute 1 step at index L - (p + 1), which corresponds to token p
  have hstep_idx : L - (p + 1 + α₁.nodeCount) + α₁.nodeCount = L - (p + 1) := by omega
  have hp_calc : L - 1 - (L - (p + 1)) = p := by omega
  set st0 := ((((stA.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
    (rOff + 7) (2 * p)).setReg (rOff + 3) K).setReg rOff sp
  set st0' := st0.setReg (rOff + 4) (p + 1)
  have h0'_degP : st0'.mem degB (2 * p) = 0 := by
    simp only [st0', st0, RAMState.setReg_mem]
    rw [(hA_othS (2 * p) (Or.inl (by omega))).1]
    exact hdeg0 (2 * p) le_rfl (by omega)
  have h0'_degP1 : st0'.mem degB (2 * p + 1) = 0 := by
    simp only [st0', st0, RAMState.setReg_mem]
    rw [(hA_othS (2 * p + 1) (Or.inl (by omega))).1]
    exact hdeg0 (2 * p + 1) (by omega) (by omega)
  have h0'_degR1 : st0'.mem degB (2 * (p + 1) + 1) ≤ 1 := by
    simp only [st0', st0, RAMState.setReg_mem]; exact hA_degF
  -- Edge 1: (2*p, 0, 2*(p+1))
  let add1 := addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he1 := haddE (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    st0' (by simp [st0', st0, h0'_degP])
  rcases ha1 : add1.exec inp st0' with ⟨st1, sa1, ma1⟩
  rw [show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0' = (st1, sa1, ma1) from ha1] at he1
  dsimp only at he1
  dsimp [-ne_eq] at he1
  have h0'_r7 : st0'.regs (rOff + 7) = 2 * p := by simp [st0', st0]
  have h0'_r4 : st0'.regs (rOff + 4) = p + 1 := by simp [st0']
  have h0'_r2 : st0'.regs (rOff + 2) = p := by simp [st0', st0]
  have h0'_r0 : st0'.regs rOff = sp := by simp [st0', st0]
  rw [h0'_r7, h0'_r4] at he1
  rcases he1 with ⟨h1_deg, h1_othS, h1_edge, h1_othB, h1_reg, hsa1, hma1⟩
  -- Edge 2: (2*(p+1)+1, 0, 2*p+1)
  have h1_r7 : st1.regs (rOff + 7) = 2 * p := (h1_reg _ (by omega)).trans h0'_r7
  have h1_r4 : st1.regs (rOff + 4) = p + 1 := (h1_reg _ (by omega)).trans h0'_r4
  have h1_degR1 : st1.mem degB (2 * (p + 1) + 1) ≤ 1 := by
    rw [(h1_othS _ (by omega)).1]; exact h0'_degR1
  let add2 := addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he2 := haddE (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1))
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    st1 (by simp [h1_r4, h1_degR1])
  rcases ha2 : add2.exec inp st1 with ⟨st2, sa2, ma2⟩
  rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec
    inp st1 = (st2, sa2, ma2) from ha2] at he2
  dsimp only at he2
  dsimp [-ne_eq] at he2
  rw [h1_r4, h1_r7] at he2
  rcases he2 with ⟨h2_deg, h2_othS, h2_edge, h2_othB, h2_reg, hsa2, hma2⟩
  -- Edge 3: (2*p+1, 0, 2*p)
  have h2_r7 : st2.regs (rOff + 7) = 2 * p := (h2_reg _ (by omega)).trans h1_r7
  have h2_degP1 : st2.mem degB (2 * p + 1) = 0 := by
    rw [(h2_othS _ (by omega)).1, (h1_othS _ (by omega)).1]; exact h0'_degP1
  let add3 := addThompsonEdge (.binOp .add (.reg (rOff + 7)) (.lit 1)) (.lit 0) (.reg (rOff + 7))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he3 := haddE (.binOp .add (.reg (rOff + 7)) (.lit 1)) (.lit 0) (.reg (rOff + 7))
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    st2 (by simp [h2_r7, h2_degP1])
  rcases ha3 : add3.exec inp st2 with ⟨st3, sa3, ma3⟩
  rw [show (addThompsonEdge (.binOp .add (.reg (rOff + 7)) (.lit 1)) (.lit 0) (.reg (rOff + 7))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st2 = (st3, sa3, ma3) from ha3] at he3
  dsimp only at he3
  dsimp [-ne_eq] at he3
  rw [h2_r7] at he3
  rcases he3 with ⟨h3_deg, h3_othS, h3_edge, h3_othB, h3_reg, hsa3, hma3⟩
  have h3_r0 : st3.regs rOff = sp :=
    (h3_reg _ (by omega)).trans ((h2_reg _ (by omega)).trans ((h1_reg _ (by omega)).trans h0'_r0))
  have h3_r2 : st3.regs (rOff + 2) = p :=
    (h3_reg _ (by omega)).trans ((h2_reg _ (by omega)).trans ((h1_reg _ (by omega)).trans h0'_r2))
  set stF := (st3.setMem stkB sp p).setReg rOff (sp + 1)
  have hrK_K : st.regs rK = K := hrK_eq
  have hma1_le : ma1 ≤ BMax := hma1.trans (max_le
    (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
      (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
        (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
          (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
            (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hma2_le : ma2 ≤ BMax := hma2.trans (max_le
    (max_le (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
      (max_le (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
        (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
          (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))))
        (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))))
      (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
        (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
          (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
            (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hma3_le : ma3 ≤ BMax := hma3.trans (max_le
    (max_le (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
      (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
        (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))))
      (max_le (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))
        (hB_leaf _ (by clear * - hpL hnc1 hnc; omega))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hstep1 : ∃ s1 m1, RAMProg.execFor (rOff + 1) (body.exec inp) 1 (L - (p + 1)) stA =
      (stF, s1, m1) ∧ s1 ≤ 25 + sa1 + sa2 + sa3 ∧ m1 ≤ BMax := by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ, body]
    rw [buildThompsonBody_exec_plus tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK inp (stA.setReg (rOff + 1) (L - (p + 1))) K L (L - (p + 1)) p sp (p + 1)
      (by simp [RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 1), hA_reg rK hrK, hrK_K])
      (by simp [RAMState.setReg_regs_ne _ (by omega : rL ≠ rOff + 1), hA_reg rL hrL, hrL_eq])
      (by simp)
      (by simp [hA_sp])
      (by simp [hA_top]) hp_calc htok0]
    dsimp only
    rw [show (((((stA.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
      (rOff + 7) (2 * p)).setReg (rOff + 3) K).setReg rOff sp).setReg (rOff + 4) (p + 1) =
      st0' from rfl,
      show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
        (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0' = (st1, sa1, ma1) from ha1]
    dsimp only
    rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
        (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
        dst2B).exec inp st1 = (st2, sa2, ma2) from ha2]
    dsimp only
    rw [show (addThompsonEdge (.binOp .add (.reg (rOff + 7)) (.lit 1)) (.lit 0) (.reg (rOff + 7))
        (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st2 = (st3, sa3, ma3) from ha3]
    dsimp only
    rw [h3_r0, h3_r2]
    refine ⟨_, _, rfl, by clear * -; omega, ?_⟩
    simp only [max_le_iff]
    repeat' constructor
    all_goals first
      | exact hma1_le | exact hma2_le | exact hma3_le | exact hstkB_le
      | exact Nat.zero_le _ | exact hB_leaf _ (by clear * - hpL hspL hnc1 hnc; omega)
  rcases hstep1 with ⟨s1, m1, hstep1, hs1, hm1⟩
  have hfull := RAMProg.execFor_add (rOff + 1) (body.exec inp) α₁.nodeCount 1
    (L - (p + 1 + α₁.nodeCount)) st
  rw [h1] at hfull; dsimp only at hfull
  rw [hstep_idx, hstep1] at hfull; dsimp only at hfull
  rw [hidx_eq, hsplit, hfull]
  dsimp only
  clear haddE ha1 ha2 ha3 add1 add2 add3 h1 hstep1 hfull ih₁ body
  have hstF_mem_eq : ∀ b, b ≠ stkB → ∀ a, stF.mem b a = st3.mem b a := fun b hb a ↦ by
    simp [stF, RAMState.setReg_mem, RAMState.setMem_eq, hb]
  have hst0'_mem : ∀ b a, st0'.mem b a = stA.mem b a := fun _ _ ↦ by
    simp [st0', st0, RAMState.setReg_mem]
  have h3_to_A_edge : ∀ s c t,
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA s c t ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * (p + 1)) ∨
        (s = 2 * (p + 1) + 1 ∧ c = 0 ∧ t = 2 * p + 1) ∨
        (s = 2 * p + 1 ∧ c = 0 ∧ t = 2 * p) := by
    intro s c t
    have hF3 : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st3 s c t := by
      simp [hasThompsonEdge, hstF_mem_eq _ hstk_ne.1.symm, hstF_mem_eq _ hstk_ne.2.1.symm,
        hstF_mem_eq _ hstk_ne.2.2.1.symm, hstF_mem_eq _ hstk_ne.2.2.2.1.symm,
        hstF_mem_eq _ hstk_ne.2.2.2.2.symm]
    have h0A : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st0' s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA s c t := by
      simp [hasThompsonEdge, hst0'_mem]
    rw [hF3, h3_edge, h2_edge, h1_edge, h0A]
    simp only [or_assoc]
  refine ⟨by simp [stF], by simp [stF, RAMState.setMem_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, ?_⟩
  · intro i hi
    simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ sp by omega, and_false,
      ↓reduceIte]
    rw [h3_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      h2_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      h1_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      hst0'_mem, hA_stk i hi]
  · intro r hr
    simp only [stF, RAMState.setReg_regs_ne _ (by omega : r ≠ rOff), RAMState.setMem_regs]
    rw [h3_reg r (by omega), h2_reg r (by omega), h1_reg r (by omega)]
    simp only [st0', st0,
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 4),
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff),
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 7),
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 1)]
    exact hA_reg r hr
  · intro b hb1 hb2 hb3 hb4 hb5' hb6 x
    rw [hstF_mem_eq b hb6, h3_othB b hb1 hb2 hb3 hb4 hb5', h2_othB b hb1 hb2 hb3 hb4 hb5',
      h1_othB b hb1 hb2 hb3 hb4 hb5', hst0'_mem, hA_othB b hb1 hb2 hb3 hb4 hb5' hb6]
  · intro s hs
    have hne1 : s ≠ 2 * p := by omega
    have hne2 : s ≠ 2 * (p + 1) + 1 := by omega
    have hne3 : s ≠ 2 * p + 1 := by omega
    have ha_s := hA_othS s (by omega)
    simp only [hstF_mem_eq _ hstk_ne.1.symm, hstF_mem_eq _ hstk_ne.2.1.symm,
      hstF_mem_eq _ hstk_ne.2.2.1.symm, hstF_mem_eq _ hstk_ne.2.2.2.1.symm,
      hstF_mem_eq _ hstk_ne.2.2.2.2.symm]
    rw [(h3_othS s hne3).1, (h3_othS s hne3).2.1, (h3_othS s hne3).2.2.1,
      (h3_othS s hne3).2.2.2.1, (h3_othS s hne3).2.2.2.2,
      (h2_othS s hne2).1, (h2_othS s hne2).2.1, (h2_othS s hne2).2.2.1,
      (h2_othS s hne2).2.2.2.1, (h2_othS s hne2).2.2.2.2,
      (h1_othS s hne1).1, (h1_othS s hne1).2.1, (h1_othS s hne1).2.2.1,
      (h1_othS s hne1).2.2.2.1, (h1_othS s hne1).2.2.2.2]
    simpa [hst0'_mem] using ha_s
  · intro s hs1 hs2
    rw [hstF_mem_eq _ hstk_ne.1.symm]
    by_cases h1s : s = 2 * p + 1
    · subst h1s; rw [h3_deg, h2_degP1]; omega
    · rw [(h3_othS s h1s).1]
      by_cases h2s : s = 2 * (p + 1) + 1
      · subst h2s; rw [h2_deg]; omega
      · rw [(h2_othS s h2s).1]
        by_cases h3s : s = 2 * p
        · subst h3s; rw [h1_deg, h0'_degP]; omega
        · rw [(h1_othS s h3s).1, hst0'_mem]
          exact hA_deg2 s (by omega) (by omega)
  · rw [hstF_mem_eq _ hstk_ne.1.symm, h3_deg, h2_degP1]
  · rw [show α₁.nodeCount + 1 = (RE.plus α₁).nodeCount by omega]
    exact plus_edges_iff degB lbl1B dst1B lbl2B dst2B α₁ p stA stF h3_to_A_edge
      (fun s hs2 ↦ by
        rw [(hA_othS (2 * p + s) (Or.inl (by omega))).1]
        exact hdeg0 (2 * p + s) (by omega) (by omega))
      hA_edge
  · intro s hs
    have hmem_bnd : ∀ c t, hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF (2 * p + s) c t →
        c < K ∧ t < 2 * (p + (α₁.nodeCount + 1)) := by
      intro c t he
      rw [h3_to_A_edge] at he
      rcases he with heA | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · by_cases hs2 : s < 2
        · have hd0s : stA.mem degB (2 * p + s) = 0 := by
            rw [(hA_othS (2 * p + s) (Or.inl (by omega))).1]
            exact hdeg0 (2 * p + s) (by omega) (by omega)
          simp [hasThompsonEdge, hd0s] at heA
        · have hidx_s : 2 * p + s = 2 * (p + 1) + (s - 2) := by omega
          rw [hidx_s] at heA
          have hb := hA_bnds (s - 2) (by omega)
          rcases heA with ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
          · exact ⟨(hb.1 h1).1, by have := (hb.1 h1).2; omega⟩
          · exact ⟨(hb.2 h2).1, by have := (hb.2 h2).2; omega⟩
      · exact ⟨hK_pos, by omega⟩
      · exact ⟨hK_pos, by omega⟩
      · exact ⟨hK_pos, by omega⟩
    exact ⟨fun h1 ↦ hmem_bnd _ _ (Or.inl ⟨h1, rfl, rfl⟩),
           fun h2 ↦ hmem_bnd _ _ (Or.inr ⟨h2, rfl, rfl⟩)⟩
  · exact max_le hmA hm1

end Papers.arxiv_2101_01945

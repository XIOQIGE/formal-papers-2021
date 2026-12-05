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

public import Papers.arxiv_2101_01945.NonEnumEvalBMMStack
public import Papers.arxiv_2101_01945.NonEnumEvalUpper

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Theorem 5.8): Fast Matrix Multiplication Upper Bound for `RPQ-Eval` and `RPQ-Count`

Formalizes **Theorem 5.8** (`bmmUpperBoundEvalTheorem`, `BMMUpperBoundEvalTheorem` in Casel–Schmid):
if `BMM` is solvable in time `O(n^ω)` for `ω ≥ 2`, then both `RPQ-Eval` and `RPQ-Count` are
solvable in time `O(|V_D|^ω |q|^ω)` on the Word-RAM.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Power-of-Two Padding & Padded Reflexive Reachability -/

/-- Next-power-of-two `whileFuel` loop: starting with `r6 = 1` and `r4 = m ≥ 1`, computes
`2 ^ Nat.clog 2 m` in `Nat.clog 2 m + 1` iterations. -/
private theorem execWhile_nextPow2 (inp : RAMInput) (m : ℕ) (hm : 1 ≤ m) (st : RAMState)
    (hr4 : st.regs 4 = m) (hr6 : st.regs 6 = 1) :
    let k := Nat.clog 2 m
    let body : RAMProg := .assign 6 (.binOp .mul (.lit 2) (.reg 6))
    let cond : RAMExpr := .binOp .lt (.reg 6) (.reg 4)
    let (st', s, maxW) := RAMProg.execWhile cond inp (body.exec inp) (m + 1) st
    st'.regs 6 = 2 ^ k ∧
    (∀ r, r ≠ 6 → st'.regs r = st.regs r) ∧
    st'.mem = st.mem ∧
    s ≤ 7 * m + 7 ∧
    maxW ≤ 2 * m + 2 := by
  intro k body cond
  have hpow_ge : m ≤ 2 ^ k := Nat.le_pow_clog (by omega) m
  have hpow_lt : ∀ j < k, 2 ^ j < m := fun j hj ↦ by
    by_contra hge
    have : k ≤ j := Nat.clog_le_iff_le_pow (by omega) |>.mpr (by omega)
    omega
  have hk_le : k ≤ m := by
    by_cases hk0 : k = 0
    · omega
    · have h1 : 2 ^ (k - 1) < m := hpow_lt (k - 1) (by omega)
      have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
      omega
  have hpow_le2m : 2 ^ k ≤ 2 * m := by
    by_cases hk0 : k = 0
    · simp [hk0]; omega
    · have h1 : 2 ^ (k - 1) < m := hpow_lt (k - 1) (by omega)
      have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
  -- Prove by descending induction on `rem` (`j + rem = k`)
  have haux : ∀ (rem j f : ℕ) (s0 : RAMState),
      j + rem = k → rem < f → s0.regs 4 = m → s0.regs 6 = 2 ^ j →
      let (st', s, maxW) := RAMProg.execWhile cond inp (body.exec inp) f s0
      st'.regs 6 = 2 ^ k ∧
      (∀ r, r ≠ 6 → st'.regs r = s0.regs r) ∧
      st'.mem = s0.mem ∧
      s ≤ 7 * rem + 3 ∧
      maxW ≤ 2 * m + 2 := by
    intro rem
    induction rem with
    | zero =>
      intro j f s0 hj hf h4 h6
      have hjk : j = k := by omega
      subst hjk
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hc : cond.eval inp s0.regs = 0 := by
        simp [cond, h4, h6, show ¬ (2 ^ k < m) by omega]
      rw [execWhile_succ_eq cond inp _ f' s0 hc]
      refine ⟨h6, fun _ _ ↦ rfl, rfl, by simp [cond], ?_⟩
      dsimp [-ne_eq, cond]
      rw [h4, h6]; simp only [show ¬ (2 ^ k < m) by omega, ↓reduceIte]
      repeat first | apply max_le | omega
    | succ rem ih =>
      intro j f s0 hj hf h4 h6
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hlt : 2 ^ j < m := hpow_lt j (by omega)
      have hc : cond.eval inp s0.regs ≠ 0 := by
        simp [cond, h4, h6, hlt]
      rw [execWhile_succ_ne cond inp _ f' s0 hc]
      have hbody : body.exec inp s0 = (s0.setReg 6 (2 ^ (j + 1)), 2,
          max (2 ^ (j + 1)) (max 2 (2 ^ j))) := by
        dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [h6, show 2 * 2 ^ j = 2 ^ (j + 1) by ring]
      rw [hbody]
      have hrec := ih (j + 1) f' (s0.setReg 6 (2 ^ (j + 1))) (by omega) (by omega)
        (by simp [h4]) (by simp)
      rcases hp : RAMProg.execWhile cond inp (body.exec inp) f' (s0.setReg 6 (2 ^ (j + 1))) with
        ⟨st', s', m'⟩
      dsimp only; rw [hp] at hrec ⊢; dsimp only at hrec ⊢
      rcases hrec with ⟨h6', hreg', hmem', hs', hm'⟩
      have h2j1_le : 2 ^ (j + 1) ≤ 2 * m := by
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega
      refine ⟨h6', fun r hr ↦ (hreg' r hr).trans (by simp [RAMState.setReg_regs_ne _ hr]),
        hmem', by dsimp [cond]; omega, ?_⟩
      dsimp [-ne_eq, cond]
      rw [h4, h6]; simp only [hlt, ↓reduceIte]
      repeat first | apply max_le | exact hm' | omega
  have h0 := haux k 0 (m + 1) st (by omega) (by omega) hr4 (by simpa using hr6)
  rcases hp0 : RAMProg.execWhile cond inp (body.exec inp) (m + 1) st with ⟨st', s, maxW⟩
  rw [hp0] at h0; dsimp only at h0 ⊢
  exact ⟨h0.1, h0.2.1, h0.2.2.1, by omega, h0.2.2.2.2⟩

/-- Padded reflexive adjacency matrix of a `CSRGraph G` inside `Fin M_pad`
(`G.numVerts ≤ M_pad`). -/
@[expose] noncomputable def csrPaddedMat (G : CSRGraph) (M_pad : ℕ) :
    Fin M_pad → Fin M_pad → Bool :=
  fun x y ↦
    @decide (x = y ∨ (x.val < G.numVerts ∧ y.val < G.numVerts ∧ G.hasEdge x.val y.val))
      (Classical.dec _)

theorem csrPaddedMat_refl (G : CSRGraph) (M_pad : ℕ) (x : Fin M_pad) :
    csrPaddedMat G M_pad x x = true := by
  classical simp [csrPaddedMat]

theorem csrPaddedMat_tc_iff_reaches (G : CSRGraph) (M_pad : ℕ) (hG : G.numVerts ≤ M_pad)
    (a b : Fin M_pad) (ha : a.val < G.numVerts) (_hb : b.val < G.numVerts) :
    boolMatTC (csrPaddedMat G M_pad) a b = true ↔ G.reaches a.val b.val := by
  rw [boolMatTC_eq_true]
  constructor
  · intro h
    suffices ∀ x y : Fin M_pad,
        Relation.ReflTransGen (fun u v ↦ csrPaddedMat G M_pad u v = true) x y →
        x.val < G.numVerts → G.reaches x.val y.val by
      exact this a b h ha
    intro x y hxy
    induction hxy with
    | refl => intro hx; exact ⟨hx, hx, .refl⟩
    | tail _ hstep ih =>
      intro hx
      have hreach1 := ih hx
      classical simp only [csrPaddedMat, decide_eq_true_eq] at hstep
      rcases hstep with rfl | ⟨_, hy, hedge⟩
      · exact hreach1
      · exact ⟨hreach1.1, hy, hreach1.2.2.tail hedge⟩
  · intro h
    have hmono : ∀ p q, p ≤ q → q ≤ G.numVerts → G.off p ≤ G.off q := by
      intro p q hpq hq
      induction hpq with
      | refl => exact le_rfl
      | step _ ih' => exact (ih' (by omega)).trans (G.hmono _ (by omega))
    suffices ∀ u v, Relation.ReflTransGen G.hasEdge u v → u < G.numVerts →
        v < G.numVerts ∧
        ∀ (hu : u < M_pad) (hv : v < M_pad),
          Relation.ReflTransGen (fun x y ↦ csrPaddedMat G M_pad x y = true) ⟨u, hu⟩ ⟨v, hv⟩ by
      exact (this a.val b.val h.2.2 ha).2 a.isLt b.isLt
    intro u v huv
    induction huv with
    | refl => intro huG; exact ⟨huG, fun _ _ ↦ .refl⟩
    | @tail w z _ hedge ih =>
      intro huG
      obtain ⟨hwG, hprev⟩ := ih huG
      have hzG : z < G.numVerts := by
        rcases hedge with ⟨_, k, _, hk2, hdst⟩
        have hk_end : k < G.off G.numVerts :=
          lt_of_lt_of_le hk2 (hmono (w + 1) G.numVerts hwG le_rfl)
        rw [← hdst]; exact G.hdst k hk_end
      refine ⟨hzG, fun hu hz ↦ (hprev hu (lt_of_lt_of_le hwG hG)).tail ?_⟩
      classical simp only [csrPaddedMat, decide_eq_true_eq]
      exact Or.inr ⟨hwG, hzG, hedge⟩

/-! ### 2. Top-Level `bmmEvalProg` and `bmmEvalRAM` -/

/-- Word-RAM program computing `RPQ-Eval` via product graph construction, power-of-two padded
reflexive adjacency matrix, explicit-stack Fischer–Meyer transitive closure calling black-box
`BMM` machine `M`, and lexicographical pair emission into banks `14, 15` (length in `r11`). -/
@[expose] def bmmEvalProg (M : WordRAM) : RAMProg :=
  let inB1 := tcBank M 1 0
  let outB1 := tcBank M 1 1
  RAMProg.seqList
    [ buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    , .store (.lit 9) (.lit 0) (.reg 0), .store (.lit 9) (.lit 1) (.reg 3)
    , .store (.lit 9) (.lit 2) (.reg 4), .assign 11 (.lit 0)
    , .ite (.reg 0) (RAMProg.seqList
        [ .assign 6 (.lit 1)
        , .whileFuel (.binOp .add (.reg 4) (.lit 1)) (.binOp .lt (.reg 6) (.reg 4))
            (.assign 6 (.binOp .mul (.lit 2) (.reg 6)))
        , .store (.lit 9) (.lit 3) (.reg 6)
        , .forRange 8 (.reg 6)
            (.store (.lit inB1) (.binOp .add (.binOp .mul (.reg 8) (.reg 6)) (.reg 8)) (.lit 1))
        , .forRange 8 (.reg 4) (RAMProg.seqList
            [ .load 10 (.lit 1) (.reg 8), .load 11 (.lit 1) (.binOp .add (.reg 8) (.lit 1))
            , .assign 12 (.binOp .sub (.reg 11) (.reg 10))
            , .forRange 13 (.reg 12) (RAMProg.seqList
                [ .load 14 (.lit 2) (.binOp .add (.reg 10) (.reg 13))
                , .store (.lit inB1) (.binOp .add (.binOp .mul (.reg 8) (.reg 6)) (.reg 14))
                    (.lit 1) ]) ])
        , .store (.lit 10) (.lit 0) (.lit 1), .store (.lit 11) (.lit 0) (.reg 6)
        , .store (.lit 12) (.lit 0) (.lit 0), .assign 4 (.lit 1)
        , .assign 15 (.binOp .mul (.lit 4) (.reg 6)), .whileFuel (.reg 15) (.reg 4) (tcStepBody M)
        , .load 0 (.lit 9) (.lit 0), .load 3 (.lit 9) (.lit 1), .load 6 (.lit 9) (.lit 3)
        , .assign 11 (.lit 0)
        , .forRange 1 (.reg 0) (.forRange 2 (.reg 0) (RAMProg.seqList
            [ .load 12 (.lit outB1) (.binOp .add
                (.binOp .mul (.binOp .mul (.reg 1) (.reg 3)) (.reg 6))
                (.binOp .add (.binOp .mul (.reg 2) (.reg 3)) (.lit 1)))
            , .ite (.reg 12) (RAMProg.seqList
                [ .store (.lit 14) (.reg 11) (.reg 1), .store (.lit 15) (.reg 11) (.reg 2)
                , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) .skip ])) ]) .skip ]

/-- Complete `WordRAM` machine for `RPQ-Eval` via black-box `BMM` machine `M`. -/
@[expose] def bmmEvalRAM (M : WordRAM) : WordRAM where
  wExp := 16 * M.wExp + 2 * M.outBank 0 + 24
  hwExp := by have := M.hwExp; omega
  outBanks := 2
  outLenReg := fun _ ↦ 11
  outBank := fun b ↦ if b = 0 then 14 else 15
  prog := bmmEvalProg M

/-! ### 3. Full Verification of `bmmEvalRAM` & Theorem 5.8 -/

private theorem bmmEval_with_triple {α β γ : Type*} (t : α × β × γ) {P : Prop}
    (h : ∀ a b c, t = (a, b, c) → P) : P := h t.1 t.2.1 t.2.2 rfl

private theorem bmmEval_exec_load (r : ℕ) (bank addr : RAMExpr) (inp : RAMInput) (st : RAMState) :
    (RAMProg.load r bank addr).exec inp st =
      (st.setReg r (st.mem (bank.eval inp st.regs) (addr.eval inp st.regs)),
        1 + bank.ops + addr.ops, max (max (bank.maxVal inp st.regs) (addr.maxVal inp st.regs))
          (st.mem (bank.eval inp st.regs) (addr.eval inp st.regs))) := rfl

private theorem bmmEval_exec_store (bank addr val : RAMExpr) (inp : RAMInput) (st : RAMState) :
    (RAMProg.store bank addr val).exec inp st =
      (st.setMem (bank.eval inp st.regs) (addr.eval inp st.regs) (val.eval inp st.regs),
        1 + bank.ops + addr.ops + val.ops, max (bank.maxVal inp st.regs)
          (max (addr.maxVal inp st.regs) (val.maxVal inp st.regs))) := rfl

private theorem bmmEval_exec_ite (cond : RAMExpr) (p₁ p₂ : RAMProg) (inp : RAMInput)
    (st : RAMState) :
    (RAMProg.ite cond p₁ p₂).exec inp st =
      let r := if cond.eval inp st.regs ≠ 0 then p₁.exec inp st else p₂.exec inp st
      (r.1, 1 + cond.ops + r.2.1, max (cond.maxVal inp st.regs) r.2.2) := rfl

private theorem bmmEval_exec_forRange (rIdx : ℕ) (bound : RAMExpr) (body : RAMProg)
    (inp : RAMInput) (st : RAMState) :
    (RAMProg.forRange rIdx bound body).exec inp st =
      let r := RAMProg.execFor rIdx (body.exec inp) (bound.eval inp st.regs) 0 st
      (r.1, 1 + bound.ops + r.2.1, max (bound.maxVal inp st.regs) r.2.2) := rfl

private theorem bmmEval_exec_whileFuel (fuel cond : RAMExpr) (body : RAMProg) (inp : RAMInput)
    (st : RAMState) :
    (RAMProg.whileFuel fuel cond body).exec inp st =
      let r := RAMProg.execWhile cond inp (body.exec inp) (fuel.eval inp st.regs) st
      (r.1, 1 + fuel.ops + r.2.1, max (fuel.maxVal inp st.regs) r.2.2) := rfl

private theorem bmmEval_fill_spec (inp : RAMInput) (inB1 Mpad NQ Mprod : ℕ) (G : CSRGraph)
    (st3 : RAMState)
    (hinB1_ge : 100 ≤ inB1) (hNQ_le_Mpad : NQ ≤ Mpad) (hMp_pos : 0 < Mpad)
    (hG_nv : G.numVerts = NQ) (hG_end : G.off NQ = Mprod)
    (h3_r4 : st3.regs 4 = NQ) (h3_r6 : st3.regs 6 = Mpad)
    (h3_off : ∀ a, st3.mem 1 a = G.off a) (h3_dst : ∀ a, st3.mem 2 a = G.dst a)
    (h3_inZ : ∀ a, st3.mem inB1 a = 0) :
    let Bfill := max inB1 (max (Mpad * Mpad + 20) (max (Mprod + 20) 20))
    let diagBody : RAMProg :=
      .store (.lit inB1) (.binOp .add (.binOp .mul (.reg 8) (.reg 6)) (.reg 8)) (.lit 1)
    let edgeInner : RAMProg := RAMProg.seqList
      [ .load 14 (.lit 2) (.binOp .add (.reg 10) (.reg 13))
      , .store (.lit inB1) (.binOp .add (.binOp .mul (.reg 8) (.reg 6)) (.reg 14)) (.lit 1) ]
    let edgeOuter : RAMProg := RAMProg.seqList
      [ .load 10 (.lit 1) (.reg 8)
      , .load 11 (.lit 1) (.binOp .add (.reg 8) (.lit 1))
      , .assign 12 (.binOp .sub (.reg 11) (.reg 10))
      , .forRange 13 (.reg 12) edgeInner ]
    ∃ st4 sDiag mDiag st5 sEdge mEdge,
      RAMProg.execFor 8 (diagBody.exec inp) Mpad 0 st3 = (st4, sDiag, mDiag) ∧
      RAMProg.execFor 8 (edgeOuter.exec inp) NQ 0 st4 = (st5, sEdge, mEdge) ∧
      st4.regs 4 = NQ ∧ st5.regs 4 = NQ ∧ st5.regs 6 = Mpad ∧
      (∀ b, b ≠ inB1 → ∀ a, st5.mem b a = st3.mem b a) ∧
      MatEq st5 inB1 (csrPaddedMat G Mpad) ∧
      sDiag ≤ Mpad + Mpad * 7 ∧ mDiag ≤ max Mpad Bfill ∧
      sEdge ≤ NQ + (12 * Mprod + 12 * NQ) ∧ mEdge ≤ max NQ Bfill := by
  classical
  dsimp only
  set Bfill := max inB1 (max (Mpad * Mpad + 20) (max (Mprod + 20) 20))
  have hBf_in : inB1 ≤ Bfill := le_max_left _ _
  have hBf_M2 : Mpad * Mpad + 20 ≤ Bfill := (le_max_left _ _).trans (le_max_right _ _)
  have hBf_Mp : Mprod + 20 ≤ Bfill :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hBf_20 : 20 ≤ Bfill :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMp_sq : Mpad ≤ Mpad * Mpad := Nat.le_mul_self Mpad
  have hG_mono : ∀ p q, p ≤ q → q ≤ NQ → G.off p ≤ G.off q := by
    intro p q hpq hq
    induction hpq with
    | refl => exact le_rfl
    | step _ ih' => exact (ih' (by omega)).trans (G.hmono _ (by omega))
  let diagBody : RAMProg :=
    .store (.lit inB1) (.binOp .add (.binOp .mul (.reg 8) (.reg 6)) (.reg 8)) (.lit 1)
  let DiagInv (lim : ℕ) (s : RAMState) : Prop :=
    s.regs 4 = NQ ∧ s.regs 6 = Mpad ∧
    (∀ b, b ≠ inB1 → ∀ a, s.mem b a = st3.mem b a) ∧
    (∀ a, s.mem inB1 a = if ∃ i < lim, a = i * Mpad + i then 1 else 0)
  have hDiag := RAMProg.execFor_inv 8 (diagBody.exec inp) Mpad DiagInv (fun _ ↦ 7) Bfill
    (fun i hi s hs ↦ by
      rcases hs with ⟨hr4, hr6, hoth, hin⟩
      have hii_lt : i * Mpad + i < Mpad * Mpad := by
        calc i * Mpad + i < i * Mpad + Mpad := by omega
          _ = (i + 1) * Mpad := by ring
          _ ≤ Mpad * Mpad := Nat.mul_le_mul_right Mpad hi
      have him_le : i * Mpad ≤ Mpad * Mpad := Nat.mul_le_mul_right Mpad hi.le
      dsimp [-ne_eq, diagBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 8), hr6]
      refine ⟨⟨by simp [RAMState.setMem_regs, hr4], by simp [RAMState.setMem_regs, hr6],
        fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a], fun a ↦ ?_⟩,
        by omega, by repeat first | apply max_le | omega⟩
      by_cases ha : a = i * Mpad + i
      · subst ha
        simp only [RAMState.setMem_eq, and_self, ↓reduceIte]
        have hex : ∃ j < i + 1, i * Mpad + i = j * Mpad + j := ⟨i, by omega, rfl⟩
        simp only [hex, ↓reduceIte]
      · simp only [RAMState.setMem_eq, ha, and_false, ↓reduceIte, RAMState.setReg_mem, hin a]
        have hiff : (∃ j < i, a = j * Mpad + j) ↔ (∃ j < i + 1, a = j * Mpad + j) := by
          constructor
          · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
          · rintro ⟨j, hj, h⟩
            by_cases hji : j = i
            · subst hji; exact False.elim (ha h)
            · exact ⟨j, by omega, h⟩
        simp only [hiff])
    st3 ⟨h3_r4, h3_r6, fun _ _ _ ↦ rfl, fun a ↦ by simp [h3_inZ a]⟩
  apply bmmEval_with_triple (RAMProg.execFor 8 (diagBody.exec inp) Mpad 0 st3)
  intro st4 sDiag mDiag hpDiag
  rw [hpDiag] at hDiag; dsimp only at hDiag
  rcases hDiag with ⟨⟨h4_r4, h4_r6, h4_oth, h4_in⟩, hsDiag, hmDiag⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsDiag
  let edgeInner : RAMProg := RAMProg.seqList
    [ .load 14 (.lit 2) (.binOp .add (.reg 10) (.reg 13))
    , .store (.lit inB1) (.binOp .add (.binOp .mul (.reg 8) (.reg 6)) (.reg 14)) (.lit 1) ]
  let edgeOuter : RAMProg := RAMProg.seqList
    [ .load 10 (.lit 1) (.reg 8)
    , .load 11 (.lit 1) (.binOp .add (.reg 8) (.lit 1))
    , .assign 12 (.binOp .sub (.reg 11) (.reg 10))
    , .forRange 13 (.reg 12) edgeInner ]
  let EdgeInv (wLim : ℕ) (s : RAMState) : Prop :=
    s.regs 4 = NQ ∧ s.regs 6 = Mpad ∧
    (∀ b, b ≠ inB1 → ∀ a, s.mem b a = st3.mem b a) ∧
    (∀ a, s.mem inB1 a =
      if (∃ i < Mpad, a = i * Mpad + i) ∨
         (∃ w < wLim, ∃ p, G.off w ≤ p ∧ p < G.off (w + 1) ∧ a = w * Mpad + G.dst p)
      then 1 else 0)
  have hEdge := RAMProg.execFor_inv 8 (edgeOuter.exec inp) NQ EdgeInv
    (fun w ↦ 12 * (G.off (w + 1) - G.off w) + 12) Bfill
    (fun w hw s hs ↦ by
      rcases hs with ⟨hr4, hr6, hoth, hin⟩
      have ho1_le : G.off w ≤ G.off (w + 1) := G.hmono w (by omega)
      have ho2_le : G.off (w + 1) ≤ Mprod := (hG_mono (w + 1) NQ hw le_rfl).trans hG_end.le
      set offW := G.off w
      set offW1 := G.off (w + 1)
      set deg := offW1 - offW
      set sInit := ((((s.setReg 8 w).setReg 10 offW).setReg 11 offW1).setReg 12 deg)
      let InEInv (jLim : ℕ) (s' : RAMState) : Prop :=
        s'.regs 4 = NQ ∧ s'.regs 6 = Mpad ∧ s'.regs 8 = w ∧ s'.regs 10 = offW ∧
        (∀ b, b ≠ inB1 → ∀ a, s'.mem b a = st3.mem b a) ∧
        (∀ a, s'.mem inB1 a =
          if (∃ i < Mpad, a = i * Mpad + i) ∨
             (∃ w' < w, ∃ p, G.off w' ≤ p ∧ p < G.off (w' + 1) ∧ a = w' * Mpad + G.dst p) ∨
             (∃ j < jLim, a = w * Mpad + G.dst (offW + j))
          then 1 else 0)
      have hInE := RAMProg.execFor_inv 13 (edgeInner.exec inp) deg InEInv (fun _ ↦ 11) Bfill
        (fun j hj s' hs' ↦ by
          rcases hs' with ⟨h4', h6', h8', h10', hoth', hin'⟩
          have hp_lt : offW + j < Mprod := by omega
          have hdst_lt : G.dst (offW + j) < NQ := by
            have := G.hdst (offW + j) (by rw [hG_nv, hG_end]; exact hp_lt); omega
          have hcell_lt : w * Mpad + G.dst (offW + j) < Mpad * Mpad := by
            calc w * Mpad + G.dst (offW + j) < w * Mpad + Mpad := by omega
              _ = (w + 1) * Mpad := by ring
              _ ≤ Mpad * Mpad := Nat.mul_le_mul_right Mpad (by omega)
          have hwm_le : w * Mpad ≤ Mpad * Mpad := Nat.mul_le_mul_right Mpad (by omega)
          dsimp [-ne_eq, edgeInner, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 14),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 14),
            h10', h8', h6', hoth' 2 (by omega), h3_dst]
          refine ⟨⟨by simp [RAMState.setMem_regs, h4'], by simp [RAMState.setMem_regs, h6'],
            by simp [RAMState.setMem_regs, h8'], by simp [RAMState.setMem_regs, h10'],
            fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth' b hb a], fun a ↦ ?_⟩,
            by omega, by repeat first | apply max_le | omega⟩
          by_cases ha : a = w * Mpad + G.dst (offW + j)
          · subst ha
            simp only [RAMState.setMem_eq, and_self, ↓reduceIte]
            have hex : ∃ j' < j + 1, w * Mpad + G.dst (offW + j) = w * Mpad + G.dst (offW + j') :=
              ⟨j, by omega, rfl⟩
            simp only [hex, or_true, ↓reduceIte]
          · simp only [RAMState.setMem_eq, ha, and_false, ↓reduceIte, RAMState.setReg_mem, hin' a]
            have hiff : (∃ j' < j, a = w * Mpad + G.dst (offW + j')) ↔
                (∃ j' < j + 1, a = w * Mpad + G.dst (offW + j')) := by
              constructor
              · rintro ⟨j', hj', h⟩; exact ⟨j', by omega, h⟩
              · rintro ⟨j', hj', h⟩
                by_cases hjj : j' = j
                · subst hjj; exact False.elim (ha h)
                · exact ⟨j', by omega, h⟩
            simp only [hiff])
        sInit
        ⟨by simp [sInit, hr4], by simp [sInit, hr6], by simp [sInit], by simp [sInit],
          fun b hb a ↦ by simpa [sInit] using hoth b hb a,
          fun a ↦ by simpa [sInit] using hin a⟩
      rcases hpInE : RAMProg.execFor 13 (edgeInner.exec inp) deg 0 sInit with ⟨sF, sInE, mInE⟩
      rw [hpInE] at hInE; dsimp only at hInE
      rcases hInE with ⟨⟨hF4, hF6, _, _, hFoth, hFin⟩, hsInE, hmInE⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsInE
      have hout_eq : edgeOuter.exec inp (s.setReg 8 w) =
          (sF, 6 + sInE,
            max (max (max 1 w) offW)
              (max (max (max 1 (max (w + 1) (max w 1))) offW1)
                (max (max deg (max offW1 offW)) (max deg mInE)))) := by
        dsimp [-ne_eq, edgeOuter, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 10),
          RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 11),
          hoth 1 (by omega), h3_off]
        rw [show ((((s.setReg 8 w).setReg 10 offW).setReg 11 offW1).setReg 12 deg) = sInit
            from rfl,
          hpInE]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      rw [hout_eq]; dsimp only
      refine ⟨⟨hF4, hF6, hFoth, fun a ↦ ?_⟩, by omega,
        by repeat first | apply max_le | exact hmInE.trans (max_le (by omega) le_rfl) | omega⟩
      rw [hFin a]
      have hiff :
          ((∃ w' < w, ∃ p, G.off w' ≤ p ∧ p < G.off (w' + 1) ∧ a = w' * Mpad + G.dst p) ∨
           (∃ j < deg, a = w * Mpad + G.dst (offW + j))) ↔
          (∃ w' < w + 1, ∃ p, G.off w' ≤ p ∧ p < G.off (w' + 1) ∧ a = w' * Mpad + G.dst p) := by
        constructor
        · rintro (⟨w', hw', p, h1, h2, ha⟩ | ⟨j, hj, ha⟩)
          · exact ⟨w', by omega, p, h1, h2, ha⟩
          · exact ⟨w, by omega, offW + j, by omega, by omega, ha⟩
        · rintro ⟨w', hw', p, h1, h2, ha⟩
          by_cases hww : w' = w
          · subst hww
            exact Or.inr ⟨p - offW, by omega, by rwa [show offW + (p - offW) = p by omega]⟩
          · exact Or.inl ⟨w', by omega, p, h1, h2, ha⟩
      simp only [hiff])
    st4 ⟨h4_r4, h4_r6, h4_oth, fun a ↦ by simpa using h4_in a⟩
  apply bmmEval_with_triple (RAMProg.execFor 8 (edgeOuter.exec inp) NQ 0 st4)
  intro st5 sEdge mEdge hpEdge
  rw [hpEdge] at hEdge; dsimp only at hEdge
  rcases hEdge with ⟨⟨h5_r4, h5_r6, h5_oth, h5_in⟩, hsEdge, hmEdge⟩
  have hdeg_sum : (Finset.range NQ).sum (fun w ↦ 12 * (G.off (w + 1) - G.off w) + 12) =
      12 * Mprod + 12 * NQ := by
    have htele : ∀ n, n ≤ NQ →
        (Finset.range n).sum (fun w ↦ G.off (w + 1) - G.off w) = G.off n := by
      intro n hn
      induction n with
      | zero => simp [G.hoff0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have := G.hmono n (by omega); omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele NQ le_rfl,
      Finset.sum_const, Finset.card_range, smul_eq_mul, hG_end]; ring
  rw [hdeg_sum] at hsEdge
  have h5_mat : MatEq st5 inB1 (csrPaddedMat G Mpad) := fun x y ↦ by
    rw [h5_in]
    have hxy_inj : ∀ r1 c1 r2 c2, c1 < Mpad → c2 < Mpad →
        r1 * Mpad + c1 = r2 * Mpad + c2 → r1 = r2 ∧ c1 = c2 := fun r1 c1 r2 c2 hc1 hc2 heq ↦ by
      have hd := congrArg (· / Mpad) heq
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMp_pos, Nat.div_eq_of_lt hc1,
        Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ hMp_pos,
        Nat.div_eq_of_lt hc2, Nat.zero_add] at hd
      have hm := congrArg (· % Mpad) heq
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1,
        Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc2] at hm
      exact ⟨hd, hm⟩
    have hiff : ((∃ i < Mpad, x.val * Mpad + y.val = i * Mpad + i) ∨
        (∃ w < NQ, ∃ p, G.off w ≤ p ∧ p < G.off (w + 1) ∧
          x.val * Mpad + y.val = w * Mpad + G.dst p)) ↔
        (x = y ∨ (x.val < G.numVerts ∧ y.val < G.numVerts ∧ G.hasEdge x.val y.val)) := by
      constructor
      · rintro (⟨i, hi, heq⟩ | ⟨w, hw, p, h1, h2, heq⟩)
        · have ⟨hx, hy⟩ := hxy_inj x.val y.val i i y.isLt hi heq
          exact Or.inl (Fin.ext (by omega))
        · have hp_lt : p < G.off G.numVerts := by
            rw [hG_nv]; exact lt_of_lt_of_le h2 (hG_mono (w + 1) NQ hw le_rfl)
          have hdp_lt : G.dst p < NQ := by have := G.hdst p hp_lt; omega
          have ⟨hx, hy⟩ := hxy_inj x.val y.val w (G.dst p) y.isLt (by omega) heq
          exact Or.inr ⟨by omega, by omega, ⟨by omega, p, hx ▸ h1, hx ▸ h2, hy.symm⟩⟩
      · rintro (rfl | ⟨hx, _, _, p, h1, h2, hdst⟩)
        · exact Or.inl ⟨x.val, x.isLt, rfl⟩
        · exact Or.inr ⟨x.val, by omega, p, h1, h2, by rw [hdst]⟩
    simp only [csrPaddedMat, decide_eq_true_eq, hiff]
  exact ⟨st4, sDiag, mDiag, st5, sEdge, mEdge, hpDiag, hpEdge, h4_r4, h5_r4, h5_r6,
    h5_oth, h5_mat, hsDiag, hmDiag, hsEdge, hmEdge⟩

private theorem bmmEval_scan_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (inp : RAMInput) (outB1 Mpad : ℕ) (G : CSRGraph)
    (st7 : RAMState)
    (houtB1_ge : 100 ≤ outB1)
    (hNQ_le_Mpad : D.numVerts * (2 * q.nodeCount) ≤ Mpad)
    (hG_nv : G.numVerts = D.numVerts * (2 * q.nodeCount))
    (hG_reaches : ∀ u v : Fin D.numVerts,
      G.reaches (u.val * (2 * q.nodeCount) + 0) (v.val * (2 * q.nodeCount) + 1) ↔
        (u, v) ∈ rpqEval D.toGraphDB q)
    (h7_out : MatEq st7 outB1 (boolMatTC (csrPaddedMat G Mpad))) :
    let N := D.numVerts
    let Q := 2 * q.nodeCount
    let st8 := (((st7.setReg 0 N).setReg 3 Q).setReg 6 Mpad).setReg 11 0
    let Bsc := max outB1 (max (Mpad * Mpad + 20) (max (N * N + 20) 20))
    let scanInner : RAMProg := RAMProg.seqList
      [ .load 12 (.lit outB1)
          (.binOp .add (.binOp .mul (.binOp .mul (.reg 1) (.reg 3)) (.reg 6))
            (.binOp .add (.binOp .mul (.reg 2) (.reg 3)) (.lit 1)))
      , .ite (.reg 12)
          (RAMProg.seqList
            [ .store (.lit 14) (.reg 11) (.reg 1)
            , .store (.lit 15) (.reg 11) (.reg 2)
            , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ])
          .skip ]
    let scanOuter : RAMProg := .forRange 2 (.reg 0) scanInner
    ∃ stF sSc mSc,
      RAMProg.execFor 1 (scanOuter.exec inp) N 0 st8 = (stF, sSc, mSc) ∧
      stF.regs 11 = (D.rpqEvalNat q).card ∧
      (∀ i < (D.rpqEvalNat q).card, ∀ j < (D.rpqEvalNat q).card, i < j →
        stF.mem 14 i < stF.mem 14 j ∨ (stF.mem 14 i = stF.mem 14 j ∧ stF.mem 15 i < stF.mem 15 j)) ∧
      (∀ p : ℕ × ℕ, p ∈ D.rpqEvalNat q ↔
        ∃ i < (D.rpqEvalNat q).card, (stF.mem 14 i, stF.mem 15 i) = p) ∧
      sSc ≤ N + N * (17 * N + 2) ∧ mSc ≤ max N Bsc := by
  dsimp only
  set N := D.numVerts
  set Q := 2 * q.nodeCount
  have hQ_ge2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  set st8 := (((st7.setReg 0 N).setReg 3 Q).setReg 6 Mpad).setReg 11 0
  let prefixSet (uLim vLim : ℕ) : Finset (ℕ × ℕ) :=
    (D.rpqEvalNat q).filter (fun p ↦ p.1 < uLim ∨ (p.1 = uLim ∧ p.2 < vLim))
  have hpref_card_le : ∀ u v, (prefixSet u v).card ≤ N * N := fun u v ↦ by
    calc (prefixSet u v).card ≤ (D.rpqEvalNat q).card := Finset.card_filter_le _ _
      _ ≤ (Finset.range N ×ˢ Finset.range N).card := by
          apply Finset.card_le_card
          intro ⟨a, b⟩ hab
          rw [AdjGraphDB.mem_rpqEvalNat_iff] at hab
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hab.1, Finset.mem_range.mpr hab.2.1⟩
      _ = N * N := by simp
  set Bsc := max outB1 (max (Mpad * Mpad + 20) (max (N * N + 20) 20))
  have hBs_out : outB1 ≤ Bsc := le_max_left _ _
  have hBs_M2 : Mpad * Mpad + 20 ≤ Bsc := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBs_N2 : N * N + 20 ≤ Bsc :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hBs_20 : 20 ≤ Bsc :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMp_sq : Mpad ≤ Mpad * Mpad := Nat.le_mul_self Mpad
  have hN_sq : N ≤ N * N := Nat.le_mul_self N
  let scanInner : RAMProg := RAMProg.seqList
    [ .load 12 (.lit outB1)
        (.binOp .add (.binOp .mul (.binOp .mul (.reg 1) (.reg 3)) (.reg 6))
          (.binOp .add (.binOp .mul (.reg 2) (.reg 3)) (.lit 1)))
    , .ite (.reg 12)
        (RAMProg.seqList
          [ .store (.lit 14) (.reg 11) (.reg 1)
          , .store (.lit 15) (.reg 11) (.reg 2)
          , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ])
        .skip ]
  let scanOuter : RAMProg := .forRange 2 (.reg 0) scanInner
  let OutScInv (uLim : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 6 = Mpad ∧
    (∀ a, s.mem outB1 a = st7.mem outB1 a) ∧
    s.regs 11 = (prefixSet uLim 0).card ∧
    (∀ i < s.regs 11, ∀ j < s.regs 11, i < j →
      s.mem 14 i < s.mem 14 j ∨ (s.mem 14 i = s.mem 14 j ∧ s.mem 15 i < s.mem 15 j)) ∧
    (∀ p : ℕ × ℕ, p ∈ prefixSet uLim 0 ↔ ∃ i < s.regs 11, (s.mem 14 i, s.mem 15 i) = p)
  have hScan := RAMProg.execFor_inv 1 (scanOuter.exec inp) N OutScInv (fun _ ↦ 17 * N + 2) Bsc
    (fun u hu s0 hs0 ↦ by
      rcases hs0 with ⟨hr0, hr3, hr6, hmOut, hr11, hord, hmemP⟩
      let InScInv (vLim : ℕ) (s : RAMState) : Prop :=
        s.regs 0 = N ∧ s.regs 1 = u ∧ s.regs 3 = Q ∧ s.regs 6 = Mpad ∧
        (∀ a, s.mem outB1 a = st7.mem outB1 a) ∧
        s.regs 11 = (prefixSet u vLim).card ∧
        (∀ i < s.regs 11, ∀ j < s.regs 11, i < j →
          s.mem 14 i < s.mem 14 j ∨ (s.mem 14 i = s.mem 14 j ∧ s.mem 15 i < s.mem 15 j)) ∧
        (∀ p : ℕ × ℕ, p ∈ prefixSet u vLim ↔ ∃ i < s.regs 11, (s.mem 14 i, s.mem 15 i) = p)
      have hInSc := RAMProg.execFor_inv 2 (scanInner.exec inp) N InScInv (fun _ ↦ 16) Bsc
        (fun v hv s1 hs1 ↦ by
          rcases hs1 with ⟨h0, h1, h3, h6, hmO, h11, hscO, hscM⟩
          have hQ_le_Mp : Q ≤ Mpad := by
            have h1N : 1 ≤ N := by omega
            calc Q = 1 * Q := (Nat.one_mul Q).symm
              _ ≤ N * Q := Nat.mul_le_mul_right Q h1N
              _ ≤ Mpad := hNQ_le_Mpad
          have huQ_lt : u * Q < N * Q := Nat.mul_lt_mul_of_pos_right hu (by omega)
          have hvQ1_lt : v * Q + 1 < N * Q := by
            calc v * Q + 1 < v * Q + Q := by omega
              _ = (v + 1) * Q := by ring
              _ ≤ N * Q := Nat.mul_le_mul_right Q hv
          let aF : Fin Mpad := ⟨u * Q, lt_of_lt_of_le huQ_lt hNQ_le_Mpad⟩
          let bF : Fin Mpad := ⟨v * Q + 1, lt_of_lt_of_le hvQ1_lt hNQ_le_Mpad⟩
          have hcell_val : st7.mem outB1 ((u * Q) * Mpad + (v * Q + 1)) =
              if boolMatTC (csrPaddedMat G Mpad) aF bF then 1 else 0 := h7_out aF bF
          have hreach_iff : boolMatTC (csrPaddedMat G Mpad) aF bF = true ↔
              (⟨u, hu⟩, ⟨v, hv⟩) ∈ rpqEval D.toGraphDB q := by
            rw [csrPaddedMat_tc_iff_reaches G Mpad (hG_nv ▸ hNQ_le_Mpad)
              aF bF (hG_nv ▸ huQ_lt) (hG_nv ▸ hvQ1_lt)]
            simpa [aF, bF] using hG_reaches ⟨u, hu⟩ ⟨v, hv⟩
          have hcell_lt : (u * Q) * Mpad + (v * Q + 1) < Mpad * Mpad := by
            calc (u * Q) * Mpad + (v * Q + 1) < (u * Q) * Mpad + Mpad := by omega
              _ = (u * Q + 1) * Mpad := by ring
              _ ≤ Mpad * Mpad := Nat.mul_le_mul_right Mpad (by omega)
          have huQM : (u * Q) * Mpad ≤ Mpad * Mpad := Nat.mul_le_mul_right Mpad (by omega)
          have h11_le : s1.regs 11 ≤ N * N := h11 ▸ hpref_card_le u v
          dsimp [-ne_eq, scanInner, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 2),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 2),
            h1, h3, h6, hmO, hcell_val]
          cases htc : boolMatTC (csrPaddedMat G Mpad) aF bF
          · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
            have hset_eq : prefixSet u (v + 1) = prefixSet u v := by
              ext ⟨a, b⟩; simp only [prefixSet, Finset.mem_filter]
              constructor
              · rintro ⟨hm, ha | ⟨rfl, hb⟩⟩
                · exact ⟨hm, Or.inl ha⟩
                · by_cases hbv : b = v
                  · subst hbv
                    rw [AdjGraphDB.mem_rpqEvalNat_iff] at hm
                    exact absurd (hreach_iff.mpr hm.2.2) (by simp [htc])
                  · exact ⟨hm, Or.inr ⟨rfl, by omega⟩⟩
              · rintro ⟨hm, ha | ⟨rfl, hb⟩⟩
                · exact ⟨hm, Or.inl ha⟩
                · exact ⟨hm, Or.inr ⟨rfl, by omega⟩⟩
            refine ⟨⟨by simp [h0], by simp [h1], by simp [h3], by simp [h6], hmO,
              by simp [h11, hset_eq],
              fun i hi j hj hij ↦ by
                simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12),
                  RAMState.setReg_mem] at hi hj ⊢
                exact hscO i hi j hj hij,
              fun p ↦ by rw [hset_eq, hscM p]; simp⟩,
              by omega, by repeat first | apply max_le | omega⟩
          · simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
              RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 2),
              RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
              RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 12), h1]
            have huv_mem : (u, v) ∈ D.rpqEvalNat q :=
              (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mpr ⟨hu, hv, hreach_iff.mp htc⟩
            have hnotin : (u, v) ∉ prefixSet u v := by simp [prefixSet]
            have hset_eq : prefixSet u (v + 1) = insert (u, v) (prefixSet u v) := by
              ext ⟨a, b⟩
              simp only [prefixSet, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
              constructor
              · rintro ⟨hm, ha | ⟨rfl, hb⟩⟩
                · exact Or.inr ⟨hm, Or.inl ha⟩
                · by_cases hbv : b = v
                  · exact Or.inl ⟨rfl, hbv⟩
                  · exact Or.inr ⟨hm, Or.inr ⟨rfl, by omega⟩⟩
              · rintro (⟨rfl, rfl⟩ | ⟨hm, ha | ⟨rfl, hb⟩⟩)
                · exact ⟨huv_mem, Or.inr ⟨rfl, by omega⟩⟩
                · exact ⟨hm, Or.inl ha⟩
                · exact ⟨hm, Or.inr ⟨rfl, by omega⟩⟩
            have hcard_succ : (prefixSet u (v + 1)).card = (prefixSet u v).card + 1 := by
              rw [hset_eq, Finset.card_insert_of_notMem hnotin]
            set c := s1.regs 11
            refine ⟨⟨by simp [h0], by simp [h1], by simp [h3], by simp [h6],
              fun a ↦ by simp [RAMState.setMem_eq, show outB1 ≠ 15 by omega,
                show outB1 ≠ 14 by omega, hmO a],
              by simp [c, h11, hcard_succ], ?_, ?_⟩, by omega,
              by repeat first | apply max_le | omega⟩
            · intro i hi j hj hij
              simp only [RAMState.setReg_regs_self] at hi hj
              by_cases hjc : j = c
              · subst hjc
                have hpi : (s1.mem 14 i, s1.mem 15 i) ∈ prefixSet u v :=
                  (hscM _).mpr ⟨i, by omega, rfl⟩
                simp only [RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ c by omega,
                  and_false, ↓reduceIte, show (14 : ℕ) ≠ 15 by decide, false_and, true_and]
                exact (Finset.mem_filter.mp hpi).2
              · simp only [RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ c by omega,
                  show j ≠ c by omega, and_false, ↓reduceIte, show (14 : ℕ) ≠ 15 by decide]
                exact hscO i (by omega) j (by omega) hij
            · intro p; rw [hset_eq, Finset.mem_insert, hscM p]
              constructor
              · rintro (rfl | ⟨i, hi, hp⟩)
                · exact ⟨c, by simp, by simp [RAMState.setMem_eq]⟩
                · exact ⟨i, by simp; omega, by simp [RAMState.setMem_eq, show i ≠ c by omega, hp]⟩
              · rintro ⟨i, hi, hp⟩
                simp only [RAMState.setReg_regs_self] at hi
                by_cases hic : i = c
                · subst hic; simp only [RAMState.setReg_mem, RAMState.setMem_eq,
                    show (14 : ℕ) ≠ 15 by decide, ↓reduceIte, and_true] at hp
                  exact Or.inl hp.symm
                · simp only [RAMState.setReg_mem, RAMState.setMem_eq,
                    show (14 : ℕ) ≠ 15 by decide, ↓reduceIte, hic, and_false] at hp
                  exact Or.inr ⟨i, by omega, hp⟩)
        (s0.setReg 1 u)
        ⟨by simp [hr0], by simp, by simp [hr3], by simp [hr6], hmOut, by simp [hr11],
          by simpa using hord, by simpa using hmemP⟩
      rcases hpInSc : RAMProg.execFor 2 (scanInner.exec inp) N 0 (s0.setReg 1 u) with
        ⟨stS, sInSc, mInSc⟩
      rw [hpInSc] at hInSc; dsimp only at hInSc
      rcases hInSc with ⟨⟨hS0, _, hS3, hS6, hSmO, hS11, hSord, hSmem⟩, hsInSc, hmInSc⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsInSc
      have hpref_next : prefixSet (u + 1) 0 = prefixSet u N := by
        ext ⟨a, b⟩; simp only [prefixSet, Finset.mem_filter]
        constructor
        · rintro ⟨hm, ha | ⟨_, hb⟩⟩
          · by_cases hau : a = u
            · subst hau
              have hm' := (AdjGraphDB.mem_rpqEvalNat_iff D q _ b).mp hm
              exact ⟨hm, Or.inr ⟨rfl, hm'.2.1⟩⟩
            · exact ⟨hm, Or.inl (by omega)⟩
          · omega
        · rintro ⟨hm, ha | ⟨rfl, hb⟩⟩
          · exact ⟨hm, Or.inl (by omega)⟩
          · exact ⟨hm, Or.inl (by omega)⟩
      dsimp [-ne_eq, scanOuter, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [show (s0.setReg 1 u).regs 0 = N by simp [hr0], hpInSc]; dsimp only
      refine ⟨⟨hS0, hS3, hS6, hSmO, by rw [hpref_next]; exact hS11, hSord,
        fun p ↦ by rw [hpref_next]; exact hSmem p⟩, by omega,
        max_le (by omega) (hmInSc.trans (max_le (by omega) le_rfl))⟩)
    st8
    ⟨by simp [st8], by simp [st8], by simp [st8], fun _ ↦ rfl,
      by have hempty : prefixSet 0 0 = ∅ := by ext ⟨a, b⟩; simp [prefixSet]
         simp [st8, hempty],
      fun _ h ↦ by simp [st8] at h, fun ⟨a, b⟩ ↦ by simp [st8, prefixSet]⟩
  apply bmmEval_with_triple (RAMProg.execFor 1 (scanOuter.exec inp) N 0 st8)
  intro stF sSc mSc hpSc
  rw [hpSc] at hScan; dsimp only at hScan
  rcases hScan with ⟨⟨_, _, _, _, hF11, hFord, hFmem⟩, hsSc, hmSc⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsSc
  have hpref_all : prefixSet N 0 = D.rpqEvalNat q := by
    ext ⟨a, b⟩; simp only [prefixSet, Finset.mem_filter]
    constructor
    · exact fun h ↦ h.1
    · intro hm
      have hm' := (AdjGraphDB.mem_rpqEvalNat_iff D q a b).mp hm
      exact ⟨hm, Or.inl hm'.1⟩
  exact ⟨stF, sSc, mSc, hpSc, by rw [hF11, hpref_all],
    fun i hi j hj hij ↦ hFord i (by rw [hF11, hpref_all]; exact hi)
      j (by rw [hF11, hpref_all]; exact hj) hij,
    fun p ↦ by rw [← hpref_all, hFmem p, hF11, hpref_all], hsSc, hmSc⟩

private theorem bmmEval_wordBound (M : WordRAM)
    (BB Z N Q E K Mpad Mprod k sTC mB mPow mDiag mEdge mTC mSc : ℕ)
    (hZ10 : 10 ≤ Z) (hZ_bb : BB ≤ Z) (hsTC_Z : sTC + 3 ≤ Z)
    (hN_b : N ≤ BB) (hQ_b : Q ≤ 2 * BB) (hE_b : E ≤ BB) (hNK_b : N * K + 1 ≤ BB) (hK_b : K ≤ BB)
    (hMpad_lt : Mpad < 2 * (N * Q)) (hMpad_pos : 1 ≤ Mpad) (hk_le_NQ : k ≤ N * Q)
    (hMp_le : Mprod ≤ 2 * Q * (N + E))
    (hmB : mB ≤ max (2 * Q * (N + E) + Q + 2) (max (N * K + 1)
      (max (K + 3) (max 3 (max 4 (max 5 (max 6 (max 7 (max 8 (max 1 (max 2 2)))))))))))
    (hmPow : mPow ≤ 2 * (N * Q) + 2)
    (hmDiag : mDiag ≤ max Mpad (max (tcBank M 1 0) (max (Mpad * Mpad + 20) (max (Mprod + 20) 20))))
    (hmEdge : mEdge ≤ max (N * Q)
      (max (tcBank M 1 0) (max (Mpad * Mpad + 20) (max (Mprod + 20) 20))))
    (hmTC : mTC ≤ tcWordBound M Mpad (tcSlice M (2 * Mpad) 15) (k + 2) (sTC + 1))
    (hmSc : mSc ≤ max N (max (tcBank M 1 1) (max (Mpad * Mpad + 20) (max (N * N + 20) 20)))) :
    max mB (max (max 9 (max 0 N)) (max (max 9 (max 1 Q)) (max (max 9 (max 2 (N * Q)))
      (max 0 (max N (max 1 (max (max (max (N * Q + 1) (max (N * Q) 1)) mPow)
        (max (max 9 (max 3 Mpad)) (max (max Mpad mDiag) (max (max (N * Q) mEdge)
          (max (max 10 (max 0 1)) (max (max 11 (max 0 Mpad)) (max (max 12 (max 0 0))
            (max 1 (max (max (4 * Mpad) (max 4 Mpad)) (max (max (4 * Mpad) (max mTC 0))
              (max (max 9 (max 0 N)) (max (max 9 (max 1 Q)) (max (max 9 (max 3 Mpad))
                (max 0 (max N mSc))))))))))))))))))))) ≤
      Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := by
  have hwE : 1 ≤ M.wExp := M.hwExp
  have hpow : ∀ a b, a ≤ b → Z ^ a ≤ Z ^ b := fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab
  have hZ2_ge100 : 100 ≤ Z ^ 2 := by
    have : Z ^ 2 = Z * Z := by ring
    nlinarith
  have hZ3_eq : Z ^ 3 = Z * Z ^ 2 := by ring
  have hZ4_eq : Z ^ 4 = Z * Z ^ 3 := by rw [pow_succ']
  have hZ7_eq : Z ^ 7 = Z * Z ^ 6 := by ring
  have hZ6_ge100 : 100 ≤ Z ^ 6 := hZ2_ge100.trans (hpow 2 6 (by decide))
  have hZ1_Z7 : Z ≤ Z ^ 7 := Nat.le_self_pow (by decide) Z
  have hZ2_Z7 : Z ^ 2 ≤ Z ^ 7 := hpow 2 7 (by decide)
  have hZ3_Z7 : Z ^ 3 ≤ Z ^ 7 := hpow 3 7 (by decide)
  have hZ4_Z7 : Z ^ 4 ≤ Z ^ 7 := hpow 4 7 (by decide)
  have hZ7_le : Z ^ 7 ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := hpow 7 _ (by omega)
  have hNQ_Z : N * Q ≤ 2 * Z ^ 2 := by
    have h1 := Nat.mul_le_mul hN_b hQ_b
    have h2 : BB * BB ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hZ_bb hZ_bb
    linarith
  have hMpad_Z : Mpad ≤ 4 * Z ^ 2 := by omega
  have hMpad_Z3 : Mpad ≤ Z ^ 3 := by clear * - hMpad_Z hZ10 hZ3_eq; nlinarith
  have hMpad2_Z : Mpad * Mpad ≤ Z ^ 6 := (Nat.mul_le_mul hMpad_Z3 hMpad_Z3).trans_eq (by ring)
  have hMprod_Z : Mprod ≤ Z ^ 3 := by
    have h1 : 2 * Q * (N + E) ≤ 8 * BB ^ 2 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ_b) (Nat.add_le_add hN_b hE_b); linarith
    have hbb_sq : BB ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hZ_bb 2
    clear * - hMp_le h1 hbb_sq hZ10 hZ3_eq; nlinarith
  have hB0_Z : tcBaseOff M ≤ Z ^ (M.outBank 0 + 2) := by
    have h1 : M.outBank 0 + 1 ≤ Z ^ (M.outBank 0 + 1) :=
      (by have := Nat.lt_two_pow_self (n := M.outBank 0 + 1); omega :
        _ ≤ 2 ^ (M.outBank 0 + 1)).trans (Nat.pow_le_pow_left (by omega) _)
    exact max_le ((by omega : 26 ≤ Z ^ 2).trans (hpow 2 _ (by omega)))
      (h1.trans (hpow _ _ (by omega)))
  have hmaxSl_Z : tcSlice M (2 * Mpad) 15 ≤ Z ^ (M.outBank 0 + 6) := by
    have h1 : 16 * (2 * Mpad) + 15 ≤ 130 * Z ^ 2 + 15 := by omega
    have h2 : 130 * Z ^ 2 + 15 ≤ Z ^ 5 := by
      have hZ5 : Z ^ 5 = Z ^ 3 * Z ^ 2 := by ring
      have hZ3_1000 : 1000 ≤ Z ^ 3 := by clear * - hZ10 hZ2_ge100 hZ3_eq; nlinarith
      clear * - hZ2_ge100 hZ5 hZ3_1000; nlinarith
    have h3 : tcBaseOff M ≤ Z ^ (M.outBank 0 + 5) := hB0_Z.trans (hpow _ _ (by omega))
    have h4 : Z ^ 5 ≤ Z ^ (M.outBank 0 + 5) := hpow 5 _ (by omega)
    have h6 : 2 * Z ^ (M.outBank 0 + 5) ≤ Z ^ (M.outBank 0 + 6) := by
      conv_rhs => rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    dsimp [tcSlice_eq]; omega
  have hmaxPair_Z : Nat.pair (tcSlice M (2 * Mpad) 15) (M.outBank 0) + 1 ≤
      Z ^ (2 * M.outBank 0 + 14) := by
    set sl := tcSlice M (2 * Mpad) 15
    rw [nat_pair_eq_of_ge (by dsimp [sl, tcSlice_eq, tcBaseOff_eq]; omega)]
    have hsq : sl * sl ≤ Z ^ (2 * M.outBank 0 + 12) := by
      calc sl * sl ≤ Z ^ (M.outBank 0 + 6) * Z ^ (M.outBank 0 + 6) :=
            Nat.mul_le_mul hmaxSl_Z hmaxSl_Z
        _ = Z ^ (2 * M.outBank 0 + 12) := by rw [← pow_add]; congr 1; omega
    have h1 : sl ≤ Z ^ (2 * M.outBank 0 + 12) := hmaxSl_Z.trans (hpow _ _ (by omega))
    have h2 : M.outBank 0 + 1 ≤ Z ^ (2 * M.outBank 0 + 12) :=
      ((by dsimp [tcBaseOff_eq]; omega : _ ≤ tcBaseOff M).trans hB0_Z).trans (hpow _ _ (by omega))
    have h3 : 3 * Z ^ (2 * M.outBank 0 + 12) ≤ Z ^ (2 * M.outBank 0 + 14) := by
      rw [show Z ^ (2 * M.outBank 0 + 14) = Z ^ 2 * Z ^ (2 * M.outBank 0 + 12) by
        rw [← pow_add]; congr 1; omega]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hmTC_Z : mTC ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := by
    refine hmTC.trans ?_; dsimp only [tcWordBound_eq]
    set maxBase := 2 * Mpad * Mpad + Mpad + 4
    have hmaxBase_Z : maxBase ≤ Z ^ 7 := by
      have h1 : 2 * Mpad * Mpad = 2 * (Mpad * Mpad) := by ring
      have h2 : Mpad ≤ Z ^ 6 := hMpad_Z3.trans (hpow 3 6 (by decide))
      have h3 : 4 ≤ Z ^ 6 := (by omega : 4 ≤ Z).trans (Nat.le_self_pow (by decide) Z)
      have h4 : 4 * Z ^ 6 ≤ Z ^ 7 := by
        conv_rhs => rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      dsimp [maxBase]; omega
    have harg_Z : maxBase + (sTC + 1) + 2 ≤ Z ^ 8 := by
      have hs : sTC + 1 + 2 ≤ Z ^ 7 := (by omega : _ ≤ Z).trans (Nat.le_self_pow (by decide) Z)
      have h2 : 2 * Z ^ 7 ≤ Z ^ 8 := by
        conv_rhs => rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hmw_Z : (maxBase + (sTC + 1) + 2) ^ M.wExp ≤ Z ^ (8 * M.wExp) :=
      (Nat.pow_le_pow_left harg_Z _).trans_eq (pow_mul Z 8 M.wExp).symm
    have hinner_Z : max (max (tcSlice M (2 * Mpad) 15) ((maxBase + (sTC + 1) + 2) ^ M.wExp))
        (maxBase + 1) + 2 ≤ Z ^ (8 * M.wExp + M.outBank 0 + 10) := by
      have e1 : tcSlice M (2 * Mpad) 15 ≤ Z ^ (8 * M.wExp + M.outBank 0 + 9) :=
        hmaxSl_Z.trans (hpow _ _ (by omega))
      have e2 : (maxBase + (sTC + 1) + 2) ^ M.wExp ≤ Z ^ (8 * M.wExp + M.outBank 0 + 9) :=
        hmw_Z.trans (hpow _ _ (by omega))
      have e3 : maxBase + 1 ≤ Z ^ (8 * M.wExp + M.outBank 0 + 9) := by
        have h78 : Z ^ 7 + 1 ≤ Z ^ 8 := by
          have h8 : Z ^ 8 = Z * Z ^ 7 := by rw [pow_succ']
          have h1 : 1 ≤ Z ^ 7 := Nat.one_le_pow 7 Z (by omega)
          clear * - hZ10 h8 h1; nlinarith
        exact (by omega : _ ≤ Z ^ 7 + 1).trans (h78.trans (hpow 8 _ (by omega)))
      have e4 : 2 ≤ Z ^ (8 * M.wExp + M.outBank 0 + 9) :=
        (by omega : 2 ≤ Z).trans (Nat.le_self_pow (by omega) Z)
      have h2 : 2 * Z ^ (8 * M.wExp + M.outBank 0 + 9) ≤ Z ^ (8 * M.wExp + M.outBank 0 + 10) := by
        conv_rhs => rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      have hmx := max_le (max_le e1 e2) e3; omega
    have hbmmW_Z : (max (max (tcSlice M (2 * Mpad) 15) ((maxBase + (sTC + 1) + 2) ^ M.wExp))
        (maxBase + 1) + 2) ^ 2 ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := by
      calc _ ≤ (Z ^ (8 * M.wExp + M.outBank 0 + 10)) ^ 2 := Nat.pow_le_pow_left hinner_Z 2
        _ = Z ^ (16 * M.wExp + 2 * M.outBank 0 + 20) := by rw [← pow_mul]; congr 1; omega
        _ ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := hpow _ _ (by omega)
    refine max_le hbmmW_Z (max_le (hmaxPair_Z.trans (hpow _ _ (by omega))) ?_)
    have h1 : Mpad * Mpad + 20 ≤ Z ^ 7 := by clear * - hMpad2_Z hZ10 hZ7_eq hZ6_ge100; nlinarith
    have h2 : tcSlice M (2 * Mpad) 15 + 20 ≤ Z ^ (M.outBank 0 + 7) := by
      have h7 : Z ^ (M.outBank 0 + 7) = Z * Z ^ (M.outBank 0 + 6) := by rw [pow_succ']
      have h20 : 20 ≤ Z ^ (M.outBank 0 + 6) := (by omega : 20 ≤ Z ^ 2).trans (hpow 2 _ (by omega))
      clear * - hmaxSl_Z hZ10 h7 h20; nlinarith
    have h3 : k + 2 + 20 ≤ Z ^ 3 := by clear * - hk_le_NQ hNQ_Z hZ10 hZ2_ge100 hZ3_eq; nlinarith
    exact max_le (h1.trans (hpow 7 _ (by omega)))
      (max_le (h2.trans (hpow _ _ (by omega))) (h3.trans (hpow 3 _ (by omega))))
  have hinB1_Z : tcBank M 1 0 ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) :=
    (tcBank_le_maxPair M (maxId := 2 * Mpad) (by omega) (by omega)).trans
      ((by omega : _ ≤ Nat.pair (tcSlice M (2 * Mpad) 15) (M.outBank 0) + 1).trans
        (hmaxPair_Z.trans (hpow _ _ (by omega))))
  have houtB1_Z : tcBank M 1 1 ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) :=
    (tcBank_le_maxPair M (maxId := 2 * Mpad) (by omega) (by omega)).trans
      ((by omega : _ ≤ Nat.pair (tcSlice M (2 * Mpad) 15) (M.outBank 0) + 1).trans
        (hmaxPair_Z.trans (hpow _ _ (by omega))))
  have hMpad2_20 : Mpad * Mpad + 20 ≤ Z ^ 7 := by
    clear * - hMpad2_Z hZ10 hZ7_eq hZ6_ge100; nlinarith
  have hN_Z7 : N ≤ Z ^ 7 := hN_b.trans (hZ_bb.trans hZ1_Z7)
  have h2Z_Z2 : 2 * Z ≤ Z ^ 2 := by
    have : Z ^ 2 = Z * Z := by ring
    clear * - hZ10 this; nlinarith
  have hQ_Z7 : Q ≤ Z ^ 7 := (by omega : Q ≤ Z ^ 2).trans hZ2_Z7
  have h20_Z7 : 20 ≤ Z ^ 7 := (by omega : 20 ≤ Z ^ 2).trans hZ2_Z7
  have hNN_20 : N * N + 20 ≤ Z ^ 7 := by
    have h1 : N * N ≤ Z ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (hN_b.trans hZ_bb) (hN_b.trans hZ_bb)
    have h2 : 2 * Z ^ 2 ≤ Z ^ 3 := by clear * - hZ10 hZ3_eq; nlinarith
    omega
  have hMp_20 : Mprod + 20 ≤ Z ^ 7 := by
    have h1 : 20 ≤ Z ^ 3 := (by omega : 20 ≤ Z ^ 2).trans (hpow 2 3 (by decide))
    clear * - hMprod_Z hZ10 hZ4_eq h1 hZ4_Z7; nlinarith
  have hBfill_Z := max_le hinB1_Z (max_le (hMpad2_20.trans hZ7_le)
    (max_le (hMp_20.trans hZ7_le) (h20_Z7.trans hZ7_le)))
  have hBsc_Z := max_le houtB1_Z (max_le (hMpad2_20.trans hZ7_le)
    (max_le (hNN_20.trans hZ7_le) (h20_Z7.trans hZ7_le)))
  have hmB_Z : mB ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := by
    have h1 : 2 * Q * (N + E) + Q + 2 ≤ Z ^ 7 := by
      have hNE : 2 * Q * (N + E) ≤ 8 * Z ^ 2 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ_b) (Nat.add_le_add hN_b hE_b)
        have hbb_sq : BB ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hZ_bb 2
        clear * - this hbb_sq; linarith
      have hZ4 : Z ^ 4 = Z ^ 2 * Z ^ 2 := by ring
      have hQ2 : Q + 2 ≤ 3 * Z ^ 2 := by omega
      clear * - hNE hQ2 hZ2_ge100 hZ4 hZ4_Z7; nlinarith
    have hNK_Z7 : N * K + 1 ≤ Z ^ 7 := hNK_b.trans (hZ_bb.trans hZ1_Z7)
    have hK_Z7 : K + 3 ≤ Z ^ 7 := by
      have : Z + 3 ≤ Z ^ 2 := by clear * - hZ10 hZ2_ge100 h2Z_Z2; omega
      exact (by omega : K + 3 ≤ Z ^ 2).trans hZ2_Z7
    exact (hmB.trans (max_le h1 (max_le hNK_Z7 (max_le hK_Z7 (by omega))))).trans hZ7_le
  have h4M_Z7 : 4 * Mpad ≤ Z ^ 7 := by clear * - hMpad_Z3 hZ10 hZ4_eq hZ4_Z7; nlinarith
  have h4M_Z : 4 * Mpad ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := h4M_Z7.trans hZ7_le
  have hNQ_Z7 : N * Q + 1 ≤ Z ^ 7 := by
    have : 2 * Z ^ 2 + 1 ≤ Z ^ 3 := by clear * - hZ10 hZ2_ge100 hZ3_eq; nlinarith
    omega
  have hmPow_Z : mPow ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := by
    have : 2 * (N * Q) + 2 ≤ Z ^ 7 := by
      have : 4 * Z ^ 2 + 2 ≤ Z ^ 3 := by clear * - hZ10 hZ2_ge100 hZ3_eq; nlinarith
      omega
    exact (hmPow.trans this).trans hZ7_le
  have hmDiag_Z := hmDiag.trans (max_le ((hMpad_Z3.trans hZ3_Z7).trans hZ7_le) hBfill_Z)
  have hmEdge_Z := hmEdge.trans (max_le ((by omega : N * Q ≤ Z ^ 7).trans hZ7_le) hBfill_Z)
  have hmSc_Z := hmSc.trans (max_le (hN_Z7.trans hZ7_le) hBsc_Z)
  repeat first
    | apply max_le | exact hmB_Z | exact hmPow_Z | exact hmDiag_Z | exact hmEdge_Z
    | exact hmTC_Z | exact hmSc_Z | exact h4M_Z
    | exact ((by omega : _ ≤ Z ^ 7).trans hZ7_le)

-- `bmmEvalProg_spec_eq` verifies product CSR build, padding, reflexive adjacency fill,
-- TC engine, and scan, with explicit execution equality to avoid `whnf` at call sites.
private theorem bmmEvalProg_spec_eq (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT : BMMTimeBound M T)
    {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym)
    (stOut : RAMState) (steps maxW : ℕ)
    (hp : (bmmEvalProg M).exec (encodeDBQuery (D, q)) .init = (stOut, steps, maxW)) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let Q := 2 * q.nodeCount
    let E := D.toGraphDB.edges.card
    let k := Nat.clog 2 (N * Q)
    stOut.regs 11 = (D.rpqEvalNat q).card ∧
    (∀ i < (D.rpqEvalNat q).card, ∀ j < (D.rpqEvalNat q).card, i < j →
      stOut.mem 14 i < stOut.mem 14 j ∨
        (stOut.mem 14 i = stOut.mem 14 j ∧ stOut.mem 15 i < stOut.mem 15 j)) ∧
    (∀ p : ℕ × ℕ, p ∈ D.rpqEvalNat q ↔
      ∃ i < (D.rpqEvalNat q).card, (stOut.mem 14 i, stOut.mem 15 i) = p) ∧
    (N = 0 → steps ≤ 100) ∧
    (1 ≤ N → steps ≤ 300 * Q * (N + E) + 30 * (N * Q) + 20 * N * N + tcStepBound M T k + 150) ∧
    maxW ≤ (inp.baseBound + (1 + steps) + 2) ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set Q := 2 * L
  set E := D.toGraphDB.edges.card
  set inB1 := tcBank M 1 0
  set outB1 := tcBank M 1 1
  have hL_pos : 1 ≤ L := q.one_le_nodeCount
  have hQ_ge2 : 2 ≤ Q := by omega
  have hK_pos : 1 ≤ K := by omega
  -- Phase 1: build product graph CSR
  let bp := buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
  have hbp := buildProductCSRProg_spec 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    (by decide) (by omega) (by decide) D q .init
  rcases hpB : bp.exec inp .init with ⟨stB, sB, mB⟩
  dsimp only at hbp
  rw [show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init =
    (stB, sB, mB) from hpB] at hbp
  dsimp only at hbp
  rcases hbp with ⟨hB_rN, _, _, hB_rQ, hB_rNQ, hB_Mprod, hB_off0, hB_offEnd, hB_mono,
    hB_dstLt, hB_edge, hB_othB, _, hsB, hmB⟩
  set Mprod := stB.regs 5
  have hB_z : ∀ b, 9 ≤ b → ∀ a, stB.mem b a = 0 := fun b hb a ↦
    hB_othB b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) a
  set st0 := (((stB.setMem 9 0 N).setMem 9 1 Q).setMem 9 2 (N * Q)).setReg 11 0
  have hAdj := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hNK_b : N * K + 1 ≤ inp.baseBound := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 = N * K + 1 := hAdj.2.1
    have h2 : inp.bankLen 1 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [← h1, ← h2]; exact inp.bankLen_le_baseBound 1
  have hE_b : E ≤ inp.baseBound := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = E := hAdj.2.2.1
    have h2 : inp.bankLen 2 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [← h1, ← h2]; exact inp.bankLen_le_baseBound 2
  have hK_b : K ≤ inp.baseBound := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).read 0 1 = K := hAdj.2.2.2.2.1
    have h2 : inp.read 0 1 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 1 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [← h1, ← h2]; exact inp.read_le_baseBound 0 1
  have hL_b : L ≤ inp.baseBound := by
    have hlen3 : inp.bankLen 3 = L := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    have := inp.bankLen_le_baseBound 3; omega
  have hN_b : N ≤ inp.baseBound := by
    have : N ≤ N * K := Nat.le_mul_of_pos_right N hK_pos; omega
  have hQ_b : Q ≤ 2 * inp.baseBound := by omega
  by_cases hN0 : N = 0
  · -- Degenerate case `N = 0`
    have hN0' : D.numVerts = 0 := hN0
    have hE0 : E = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _; exact Fin.elim0 (hN0' ▸ e.1)
    have hE0' : D.toGraphDB.edges.card = 0 := hE0
    have hEvEmpty : D.rpqEvalNat q = ∅ := by
      ext ⟨a, b⟩; simp [AdjGraphDB.mem_rpqEvalNat_iff, hN0']
    have hrun0 : (bmmEvalProg M).exec inp .init =
        (st0, sB + 5, max mB (max (max 9 (max 0 0)) (max (max 9 (max 1 Q))
          (max (max 9 (max 2 0)) (max 0 0))))) := by
      dsimp only [bmmEvalProg, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [RAMProg.exec_seq, show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp
        .init = (stB, sB, mB) from hpB]; dsimp only
      repeat (rw [RAMProg.exec_seq, bmmEval_exec_store]; dsimp only)
      rw [RAMProg.exec_seq, RAMProg.exec_assign]; dsimp only; rw [bmmEval_exec_ite]
      dsimp [-ne_eq, -RAMProg.exec_seq]
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11),
        hB_rN, hB_rQ, hB_rNQ, hN0', Nat.zero_mul, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [show (((stB.setMem 9 0 0).setMem 9 1 Q).setMem 9 2 0).setReg 11 0 = st0 by
        simp [st0, hN0]]
      exact Prod.ext rfl (Prod.ext rfl (by simp only [max_assoc, max_self]; rfl))
    rw [hrun0] at hp
    rcases Prod.mk.inj hp with ⟨rfl, hp1⟩; rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
    have hsB0 : sB ≤ 55 := by
      have hNE0 : D.numVerts + D.toGraphDB.edges.card = 0 := by omega
      rw [hNE0] at hsB; simpa using hsB
    refine ⟨by simp [st0, hEvEmpty], fun _ hi ↦ by simp [hEvEmpty] at hi,
      fun p ↦ by simp [hEvEmpty], fun _ ↦ by clear * - hsB0; omega,
      fun h1 ↦ by clear * - hN0 h1; omega, ?_⟩
    set Z := inp.baseBound + (1 + (sB + 5)) + 2
    have hZ8 : 8 ≤ Z := by have := inp.two_le_baseBound; clear * - this; omega
    have hZ_bb : inp.baseBound ≤ Z := by clear * -; dsimp [Z]; omega
    have hZ3_le : Z ^ 3 ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) :=
      Nat.pow_le_pow_right (by clear * - hZ8; omega) (by omega)
    have hZ2_le : 2 * Z + 2 ≤ Z ^ 3 := by
      have hZ3 : Z ^ 3 = Z * Z * Z := by ring
      clear * - hZ8 hZ3; nlinarith
    have hK3_le : K + 3 ≤ Z ^ 3 := by clear * - hK_b hZ_bb hZ2_le; omega
    have h10_le : 10 ≤ Z ^ 3 := by clear * - hZ8 hZ2_le; omega
    have hmB_Z : mB ≤ Z ^ 3 := by
      have h1 : 2 * Q * (N + E) + Q + 2 ≤ 2 * Z + 2 := by
        rw [hN0, hE0]; clear * - hQ_b hZ_bb; omega
      have hNK0 : N * K + 1 ≤ Z ^ 3 := by rw [hN0]; clear * - h10_le; omega
      have hmB' : mB ≤ max (2 * Q * (N + E) + Q + 2) (max (N * K + 1)
          (max (K + 3) (max 3 (max 4 (max 5 (max 6 (max 7 (max 8 (max 1 (max 2 2)))))))))) := hmB
      exact hmB'.trans (max_le (h1.trans hZ2_le)
        (max_le hNK0 (max_le hK3_le (by clear * - h10_le; omega))))
    have h9_Z : 9 ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) :=
      (by clear * - h10_le; omega : 9 ≤ Z ^ 3).trans hZ3_le
    have hQ_Z : Q ≤ Z ^ (16 * M.wExp + 2 * M.outBank 0 + 24) :=
      (by clear * - hQ_b hZ_bb hZ2_le; omega : Q ≤ Z ^ 3).trans hZ3_le
    exact max_le (hmB_Z.trans hZ3_le)
      (max_le (max_le h9_Z (Nat.zero_le _))
        (max_le (max_le h9_Z (max_le (by clear * - h9_Z; omega) hQ_Z))
          (max_le (max_le h9_Z (max_le (by clear * - h9_Z; omega) (Nat.zero_le _)))
            (Nat.zero_le _))))
  · -- Main case: `1 ≤ N`, so `N * Q ≥ 2`
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hNQ_pos : 1 ≤ N * Q := Nat.mul_pos hN1 (by omega)
    set k := Nat.clog 2 (N * Q)
    set Mpad := 2 ^ k
    have hNQ_le_Mpad : N * Q ≤ Mpad := Nat.le_pow_clog (by omega) (N * Q)
    have hMpad_lt : Mpad < 2 * (N * Q) := by
      by_cases hk0 : k = 0
      · simp [Mpad, hk0]; omega
      · have h1 : 2 ^ (k - 1) < N * Q := by
          by_contra hge
          have : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
          omega
        have h2 : Mpad = 2 * 2 ^ (k - 1) := by
          dsimp [Mpad]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        omega
    have hk_le_NQ : k ≤ N * Q := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      by_cases hk0 : k = 0
      · omega
      · have h1 : 2 ^ (k - 1) < N * Q := by
          by_contra hge
          have : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
          omega
        have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
        omega
    -- Construct semantic CSRGraph `G`
    let G : CSRGraph :=
      { numVerts := N * Q
        off := fun i ↦ stB.mem 1 i
        dst := fun p ↦ stB.mem 2 p
        hoff0 := hB_off0
        hmono := fun i hi ↦ hB_mono i hi
        hdst := fun p hp ↦ hB_dstLt p (hB_offEnd ▸ hp) }
    have hG_reaches : ∀ u v : Fin N,
        G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔ (u, v) ∈ rpqEval D.toGraphDB q := fun u v ↦
      productCSR_reaches_iff_rpqEval D q G rfl (fun u₁ v₁ p₁ p₂ ↦ hB_edge u₁ v₁ p₁ p₂) u v
    -- Step 2: compute `Mpad = 2^k`
    set st1 := st0.setReg 6 1
    have hPow := execWhile_nextPow2 inp (N * Q) hNQ_pos st1
      (by simp [st1, st0, RAMState.setMem_regs, hB_rNQ, N, Q, L]) (by simp [st1])
    rcases hpPow : RAMProg.execWhile (.binOp .lt (.reg 6) (.reg 4)) inp
        ((RAMProg.assign 6 (.binOp .mul (.lit 2) (.reg 6))).exec inp) (N * Q + 1) st1 with
      ⟨st2, sPow, mPow⟩
    dsimp only at hPow; rw [hpPow] at hPow; dsimp only at hPow
    rcases hPow with ⟨h2_r6, h2_reg, h2_mem, hsPow, hmPow⟩
    set st3 := st2.setMem 9 3 Mpad
    have h3_r4 : st3.regs 4 = N * Q := by
      simp [st3, RAMState.setMem_regs, h2_reg 4 (by decide), st1, st0, hB_rNQ, N, Q, L]
    have h3_r6 : st3.regs 6 = Mpad := by simp [st3, RAMState.setMem_regs, h2_r6, Mpad, k]
    have h3_mem_ne9 : ∀ b, b ≠ 9 → ∀ a, st3.mem b a = stB.mem b a := fun b hb a ↦ by
      simp [st3, RAMState.setMem_eq, hb, h2_mem, st1, st0]
    have hinB1_ge : 100 ≤ inB1 := tcBank_ge_100 M 1 0
    have houtB1_ge : 100 ≤ outB1 := tcBank_ge_100 M 1 1
    -- Steps 3 & 4: fill reflexive diagonal and CSR edges into `inB1`
    set Bfill := max inB1 (max (Mpad * Mpad + 20) (max (Mprod + 20) 20))
    obtain ⟨st4, sDiag, mDiag, st5, sEdge, mEdge, hpDiag, hpEdge, h4_r4, h5_r4, h5_r6,
        h5_oth, h5_mat, hsDiag, hmDiag, hsEdge, hmEdge⟩ :=
      bmmEval_fill_spec inp inB1 Mpad (N * Q) Mprod G st3 hinB1_ge hNQ_le_Mpad (by omega)
        rfl hB_offEnd h3_r4 h3_r6 (fun a ↦ h3_mem_ne9 1 (by decide) a)
        (fun a ↦ h3_mem_ne9 2 (by decide) a)
        (fun a ↦ by rw [h3_mem_ne9 inB1 (by omega), hB_z inB1 (by omega)])
    -- Step 5: initialize stack & run Fischer–Meyer explicit-stack transitive closure
    set st6 := (((((st5.setMem 10 0 1).setMem 11 0 Mpad).setMem 12 0 0).setReg 4 1).setReg
      15 (4 * Mpad))
    have h6_inMat : MatEq st6 inB1 (csrPaddedMat G Mpad) := fun x y ↦ by
      simp only [st6, RAMState.setReg_mem, RAMState.setMem_eq, show inB1 ≠ 12 by omega,
        show inB1 ≠ 11 by omega, show inB1 ≠ 10 by omega, false_and, ↓reduceIte]
      exact h5_mat x y
    have h6_clean : ScratchClean st6 := by
      have hzk : ∀ bk, 13 ≤ bk → bk < 100 → ∀ a, st6.mem bk a = 0 := fun bk hb1 hb2 a ↦ by
        simp only [st6, RAMState.setReg_mem, RAMState.setMem_eq, show bk ≠ 12 by omega,
          show bk ≠ 11 by omega, show bk ≠ 10 by omega, false_and, ↓reduceIte]
        rw [h5_oth bk (by omega), h3_mem_ne9 bk (by omega), hB_z bk (by omega)]
      exact ⟨fun a _ ↦ hzk 13 (by omega) (by omega) a, hzk 20 (by omega) (by omega),
        hzk 21 (by omega) (by omega), hzk 22 (by omega) (by omega)⟩
    have h6_subZ : ∀ b, InSubtreeBank M 1 b → b ≠ inB1 → ∀ a, st6.mem b a = 0 := by
      intro b hb hne a
      have hb_ge : 100 ≤ b := by
        rcases hb with ⟨id', sl', b', _, _, rfl⟩; exact tcPair_ge_100 M id' sl' b'
      simp only [st6, RAMState.setReg_mem, RAMState.setMem_eq, show b ≠ 12 by omega,
        show b ≠ 11 by omega, show b ≠ 10 by omega, false_and, ↓reduceIte]
      rw [h5_oth b hne, h3_mem_ne9 b (by omega), hB_z b (by omega)]
    have hTC_rem : 4 * Mpad = tcIters k + ((4 * Mpad - tcIters k - 1) + 1) := by
      have := tcIters_lt k; dsimp [Mpad]; omega
    obtain ⟨st7, sTC, mTC, hTC_eq, h7_r4, _, h7_oth, h7_out, _, hsTC, hmTC⟩ :=
      execWhile_frame_spec M hM T hT Mpad (2 * Mpad) (k + 2) inp k 1 1
        ((4 * Mpad - tcIters k - 1) + 1) (csrPaddedMat G Mpad) st6
        le_rfl (by dsimp [Mpad]; omega) le_rfl le_rfl (by omega)
        (csrPaddedMat_refl G Mpad) (by simp [st6]) (by simp [st6, RAMState.setMem_eq])
        (by simp [st6, RAMState.setMem_eq, Mpad]) (by simp [st6, RAMState.setMem_eq])
        h6_inMat h6_clean h6_subZ
    rw [← hTC_rem] at hTC_eq
    rw [execWhile_succ_eq (.reg 4) inp _ _ st7 (by simp [h7_r4])] at hTC_eq
    dsimp [-ne_eq] at hTC_eq
    rw [h7_r4] at hTC_eq
    -- Step 6: reload `N, Q, Mpad` from bank 9 and scan all `(u, v)` pairs
    have h7_m9 : ∀ a, st7.mem 9 a = st3.mem 9 a := fun a ↦ by
      rw [h7_oth 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (not_inSubtreeBank_lt100 M 1 9 (by omega)) a]
      simp only [st6, RAMState.setReg_mem, RAMState.setMem_eq, show (9 : ℕ) ≠ 12 by decide,
        show (9 : ℕ) ≠ 11 by decide, show (9 : ℕ) ≠ 10 by decide, false_and, ↓reduceIte]
      rw [h5_oth 9 (by omega)]
    have h7_N : st7.mem 9 0 = N := by rw [h7_m9 0]; simp [st3, RAMState.setMem_eq, h2_mem, st1, st0]
    have h7_Q : st7.mem 9 1 = Q := by rw [h7_m9 1]; simp [st3, RAMState.setMem_eq, h2_mem, st1, st0]
    have h7_Mpad : st7.mem 9 3 = Mpad := by rw [h7_m9 3]; simp [st3, RAMState.setMem_eq]
    set st8 := (((st7.setReg 0 N).setReg 3 Q).setReg 6 Mpad).setReg 11 0
    set Bsc := max outB1 (max (Mpad * Mpad + 20) (max (N * N + 20) 20))
    obtain ⟨stF, sSc, mSc, hpSc, hF11, hFord, hFmem, hsSc, hmSc⟩ :=
      bmmEval_scan_spec D q inp outB1 Mpad G st7 houtB1_ge hNQ_le_Mpad rfl hG_reaches h7_out
    -- Assemble full execution without unfolding `RAMProg.exec` inside subprograms
    have hrun : (bmmEvalProg M).exec inp .init =
        (stF, sB + 24 + sPow + sDiag + sEdge + sTC + sSc,
          max mB (max (max 9 (max 0 N)) (max (max 9 (max 1 Q)) (max (max 9 (max 2 (N * Q)))
            (max 0 (max N (max 1 (max (max (max (N * Q + 1) (max (N * Q) 1)) mPow)
              (max (max 9 (max 3 Mpad)) (max (max Mpad mDiag) (max (max (N * Q) mEdge)
                (max (max 10 (max 0 1)) (max (max 11 (max 0 Mpad)) (max (max 12 (max 0 0))
                  (max 1 (max (max (4 * Mpad) (max 4 Mpad)) (max (max (4 * Mpad) (max mTC 0))
                    (max (max 9 (max 0 N)) (max (max 9 (max 1 Q)) (max (max 9 (max 3 Mpad))
                      (max 0 (max N mSc)))))))))))))))))))))) := by
      dsimp only [bmmEvalProg, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton] at hpEdge hpSc
      rw [RAMProg.exec_seq, show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp
        .init = (stB, sB, mB) from hpB]; dsimp only
      repeat (rw [RAMProg.exec_seq, bmmEval_exec_store]; dsimp only)
      rw [RAMProg.exec_seq, RAMProg.exec_assign]; dsimp only; rw [bmmEval_exec_ite]
      dsimp [-ne_eq, -RAMProg.exec_seq]
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11),
        hB_rN, hB_rQ, hB_rNQ, ne_eq, show D.numVerts ≠ 0 from hN0, not_false_eq_true, ↓reduceIte]
      rw [show (((stB.setMem 9 0 N).setMem 9 1 Q).setMem 9 2 (N * Q)).setReg 11 0 = st0 from rfl,
        RAMProg.exec_seq, RAMProg.exec_assign]; dsimp [-ne_eq, -RAMProg.exec_seq]
      rw [show st0.setReg 6 1 = st1 from rfl, RAMProg.exec_seq, bmmEval_exec_whileFuel]
      dsimp [-ne_eq, -RAMProg.exec_seq]
      rw [show st1.regs 4 = N * Q by simp [st1, st0, RAMState.setMem_regs, hB_rNQ, N, Q, L], hpPow]
      dsimp only; rw [RAMProg.exec_seq, bmmEval_exec_store]
      dsimp [-ne_eq, -RAMProg.exec_seq]
      rw [h2_r6, show st2.setMem 9 3 Mpad = st3 from rfl, RAMProg.exec_seq, bmmEval_exec_forRange]
      dsimp [-ne_eq, -RAMProg.exec_seq]; rw [h3_r6, hpDiag]; dsimp only
      rw [RAMProg.exec_seq, bmmEval_exec_forRange]
      dsimp [-ne_eq, -RAMProg.exec_seq]; rw [h4_r4, hpEdge]; dsimp only
      repeat (rw [RAMProg.exec_seq, bmmEval_exec_store]; dsimp only)
      repeat (rw [RAMProg.exec_seq, RAMProg.exec_assign]; dsimp only)
      dsimp [-ne_eq, -RAMProg.exec_seq]
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 4), h5_r6]
      rw [show (((((st5.setMem 10 0 1).setMem 11 0 Mpad).setMem 12 0 0).setReg 4 1).setReg
        15 (4 * Mpad)) = st6 from rfl, RAMProg.exec_seq, bmmEval_exec_whileFuel]
      dsimp [-ne_eq, -RAMProg.exec_seq]
      rw [show st6.regs 15 = 4 * Mpad by simp [st6], hTC_eq]; dsimp only
      repeat (rw [RAMProg.exec_seq, bmmEval_exec_load]; dsimp only)
      rw [RAMProg.exec_seq, RAMProg.exec_assign]; dsimp only
      rw [bmmEval_exec_forRange]; dsimp [-ne_eq, -RAMProg.exec_seq]
      simp only [h7_N, h7_Q, h7_Mpad]
      rw [show (((st7.setReg 0 N).setReg 3 Q).setReg 6 Mpad).setReg 11 0 = st8 from rfl,
        show st8.regs 0 = N by simp [st8], hpSc]
      exact Prod.ext rfl (Prod.ext (by dsimp only; ring) (by simp only [max_assoc]; rfl))
    rw [hrun] at hp
    rcases Prod.mk.inj hp with ⟨rfl, hp1⟩; rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
    set sTot := sB + 24 + sPow + sDiag + sEdge + sTC + sSc
    have hsteps_le : sTot ≤
        300 * Q * (N + E) + 30 * (N * Q) + 20 * N * N + tcStepBound M T k + 150 := by
      have hsB' : sB ≤ 210 * Q * (N + E) + 55 := hsB
      have hsDiag' : sDiag ≤ 8 * Mpad := by clear * - hsDiag; omega
      have hsEdge' : sEdge ≤ 13 * (N * Q) + 12 * Mprod := by clear * - hsEdge; omega
      have hsSc' : sSc ≤ 17 * N * N + 3 * N := by
        have hSc0 : sSc ≤ N + N * (17 * N + 2) := hsSc
        have hring : N * (17 * N + 2) = 17 * N * N + 2 * N := by ring
        clear * - hSc0 hring; omega
      have hN_le_NN : N ≤ N * N := Nat.le_mul_self N
      have hMp_le : Mprod ≤ 2 * Q * (N + E) := hB_Mprod
      have hNQ_le_QNE : N * Q ≤ Q * (N + E) :=
        (Nat.mul_comm N Q).le.trans (Nat.mul_le_mul_left Q (Nat.le_add_right N E))
      have h210 : 210 * Q * (N + E) + 12 * (2 * Q * (N + E)) + 6 * (Q * (N + E)) ≤
          300 * Q * (N + E) := by
        have h1 : 210 * Q * (N + E) + 12 * (2 * Q * (N + E)) + 6 * (Q * (N + E)) =
            240 * (Q * (N + E)) := by ring
        have h2 : 300 * Q * (N + E) = 300 * (Q * (N + E)) := by ring
        clear * - h1 h2; omega
      have h20 : 17 * N * N + 3 * (N * N) = 20 * N * N := by ring
      clear * - hsB' hsPow hsDiag' hsEdge' hsTC hsSc' hN_le_NN hMp_le hMpad_lt hNQ_le_QNE h210 h20
      dsimp only [sTot]; linarith
    refine ⟨hF11, hFord, hFmem, fun h0 ↦ absurd h0 hN0, fun _ ↦ hsteps_le, ?_⟩
    exact bmmEval_wordBound M inp.baseBound (inp.baseBound + (1 + sTot) + 2) N Q E K Mpad Mprod k
      sTC mB mPow mDiag mEdge mTC mSc
      (by have := inp.two_le_baseBound; clear * - this; dsimp [sTot]; omega)
      (by clear * -; omega) (by clear * -; dsimp [sTot]; omega)
      hN_b hQ_b hE_b hNK_b hK_b hMpad_lt (hNQ_pos.trans hNQ_le_Mpad) hk_le_NQ hB_Mprod
      hmB hmPow hmDiag hmEdge hmTC hmSc

/-- Full specification of `bmmEvalProg M`: product CSR build, padding, reflexive adjacency fill,
transitive closure via black-box `BMM`, and lexicographical pair emission. -/
theorem bmmEvalProg_spec (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT : BMMTimeBound M T)
    {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let Q := 2 * q.nodeCount
    let E := D.toGraphDB.edges.card
    let k := Nat.clog 2 (N * Q)
    let (stF, steps, maxW) := (bmmEvalProg M).exec inp .init
    stF.regs 11 = (D.rpqEvalNat q).card ∧
    (∀ i < (D.rpqEvalNat q).card, ∀ j < (D.rpqEvalNat q).card, i < j →
      stF.mem 14 i < stF.mem 14 j ∨
        (stF.mem 14 i = stF.mem 14 j ∧ stF.mem 15 i < stF.mem 15 j)) ∧
    (∀ p : ℕ × ℕ, p ∈ D.rpqEvalNat q ↔
      ∃ i < (D.rpqEvalNat q).card, (stF.mem 14 i, stF.mem 15 i) = p) ∧
    (N = 0 → steps ≤ 100) ∧
    (1 ≤ N → steps ≤ 300 * Q * (N + E) + 30 * (N * Q) + 20 * N * N + tcStepBound M T k + 150) ∧
    maxW ≤ (inp.baseBound + (1 + steps) + 2) ^ (16 * M.wExp + 2 * M.outBank 0 + 24) := by
  apply bmmEval_with_triple ((bmmEvalProg M).exec (encodeDBQuery (D, q)) .init)
  intro stF steps maxW hp
  dsimp only; rw [hp]; dsimp only
  exact bmmEvalProg_spec_eq M hM T hT D q stF steps maxW hp

private theorem bmmEvalRAM_computes (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT_bd : BMMTimeBound M T)
    (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    (bmmEvalRAM M).Computes (encodeDBQuery (Sym := Sym)) IsRPQEvalOutput := by
  intro ⟨D, q⟩
  apply bmmEval_with_triple ((bmmEvalProg M).exec (encodeDBQuery (D, q)) .init)
  intro stF sF mF hp
  have h := bmmEvalProg_spec_eq M hM T hT_bd D q stF sF mF hp
  rcases h with ⟨hcard, hord, hmem, _, _, hmW⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, WordRAM.runInit_eq,
      show (bmmEvalRAM M).prog = bmmEvalProg M from rfl, hp]
    exact hmW
  · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
      show (bmmEvalRAM M).prog = bmmEvalProg M from rfl, hp]
    simp only [bmmEvalRAM, RAMInput.bankLen_eq, show (0 : ℕ) < 2 by decide, ↓reduceIte, hcard]
  · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
      show (bmmEvalRAM M).prog = bmmEvalProg M from rfl, hp]
    simp only [bmmEvalRAM, RAMInput.bankLen_eq, show (1 : ℕ) < 2 by decide, ↓reduceIte, hcard]
  · intro i hi j hj hij
    rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
      show (bmmEvalRAM M).prog = bmmEvalProg M from rfl, hp]
    simp only [bmmEvalRAM, RAMInput.read_eq, hcard, hi, hj, ↓reduceIte, true_and,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, show (1 : ℕ) ≠ 0 by decide]
    intro heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rcases hord i hi j hj hlt with h | ⟨_, h⟩ <;> omega
    · rcases hord j hj i hi hgt with h | ⟨_, h⟩ <;> omega
  · intro p
    rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
      show (bmmEvalRAM M).prog = bmmEvalProg M from rfl, hp]
    rw [hmem p]
    simp only [bmmEvalRAM, RAMInput.read_eq, hcard, show (0 : ℕ) < 2 by decide,
      show (1 : ℕ) < 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨i, hi, by simp only [hi, ↓reduceIte]; exact heq⟩,
      fun ⟨i, hi, heq⟩ ↦ ⟨i, hi, by simp only [hi, ↓reduceIte] at heq; exact heq⟩⟩

private theorem bmmEvalRAM_runsInTime (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT_bd : BMMTimeBound M T)
    (Sym : Type*) [Fintype Sym]
    (ω C1 : ℝ) (hω : 2 ≤ ω) (hC1 : 0 ≤ C1)
    (hTC_bd : ∀ d : ℕ, (tcStepBound M T d : ℝ) ≤ (40 + C1) * ((2 ^ d : ℕ) : ℝ) ^ ω) :
    (bmmEvalRAM M).RunsInTime (encodeDBQuery (Sym := Sym))
      (fun p ↦ (p.1.numVerts : ℝ) ^ ω * (p.2.size : ℝ) ^ ω) := by
  classical
  set Ctot : ℝ := 1500 * (1 + (Fintype.card Sym : ℝ)) + (40 + C1) * (4 : ℝ) ^ ω + 300
  refine ⟨Ctot, by positivity, fun ⟨D, q⟩ ↦ ?_⟩
  apply bmmEval_with_triple ((bmmEvalProg M).exec (encodeDBQuery (D, q)) .init)
  intro stF sF mF hp
  rcases bmmEvalProg_spec_eq M hM T hT_bd D q stF sF mF hp with ⟨_, _, _, hs0, hs1, _⟩
  have htime_eq : (bmmEvalRAM M).time (encodeDBQuery (D, q)) = 1 + sF := by
    rw [WordRAM.time_eq, WordRAM.runInit_eq, show (bmmEvalRAM M).prog = bmmEvalProg M from rfl, hp]
  rw [htime_eq]; clear hp htime_eq hM hT_bd
  set S := max 1 ((D.numVerts : ℝ) ^ ω * (q.size : ℝ) ^ ω)
  have h1S : (1 : ℝ) ≤ S := le_max_left _ _
  have hPS : (D.numVerts : ℝ) ^ ω * (q.size : ℝ) ^ ω ≤ S := le_max_right _ _
  by_cases hN0 : D.numVerts = 0
  · have ht : ((1 + sF : ℕ) : ℝ) ≤ 101 := by
      have := hs0 hN0; exact_mod_cast (by omega : 1 + sF ≤ 101)
    have hC_ge : (101 : ℝ) ≤ Ctot := by
      have : (0 : ℝ) ≤ (40 + C1) * (4 : ℝ) ^ ω := by positivity
      have : (0 : ℝ) ≤ 1500 * (1 + (Fintype.card Sym : ℝ)) := by positivity
      dsimp only [Ctot]; linarith
    exact ht.trans (hC_ge.trans (le_mul_of_one_le_right (by positivity) h1S))
  · have hN1 : 1 ≤ D.numVerts := Nat.pos_of_ne_zero hN0
    have hq1 : 1 ≤ q.size := le_trans q.one_le_nodeCount (RE.nodeCount_le_size q)
    have hNQ_ge1 : (1 : ℝ) ≤ (D.numVerts : ℝ) * (q.size : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN1) (by exact_mod_cast hq1)
    have hsq_le_ω : ((D.numVerts : ℝ) * (q.size : ℝ)) ^ 2 ≤
        (D.numVerts : ℝ) ^ ω * (q.size : ℝ) ^ ω := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        show ((D.numVerts : ℝ) * (q.size : ℝ)) ^ 2 =
          ((D.numVerts : ℝ) * (q.size : ℝ)) ^ (2 : ℝ) by rw [Real.rpow_two]]
      exact Real.rpow_le_rpow_of_exponent_le hNQ_ge1 hω
    have hE_le : D.toGraphDB.edges.card ≤ (1 + Fintype.card Sym) * (D.numVerts * D.numVerts) := by
      calc D.toGraphDB.edges.card ≤ Fintype.card (Fin D.numVerts × Option Sym × Fin D.numVerts) :=
            Finset.card_le_univ _
        _ = D.numVerts * ((Fintype.card Sym + 1) * D.numVerts) := by
            simp [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
        _ = (1 + Fintype.card Sym) * (D.numVerts * D.numVerts) := by ring
    have hQ_le : 2 * q.nodeCount ≤ 2 * q.size := Nat.mul_le_mul_left 2 (RE.nodeCount_le_size q)
    have hpoly : 300 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) +
        30 * (D.numVerts * (2 * q.nodeCount)) + 20 * D.numVerts * D.numVerts ≤
        1500 * (1 + Fintype.card Sym) * (D.numVerts * q.size) ^ 2 := by
      have hN_le_NN : D.numVerts ≤ D.numVerts * D.numVerts := Nat.le_mul_self _
      have hNE : D.numVerts + D.toGraphDB.edges.card ≤
          2 * (1 + Fintype.card Sym) * (D.numVerts * D.numVerts) := by
        have h1 : D.numVerts * D.numVerts ≤ (1 + Fintype.card Sym) * (D.numVerts * D.numVerts) :=
          Nat.le_mul_of_pos_left _ (by omega)
        linarith
      have hq_le_qq : q.size ≤ q.size * q.size := Nat.le_mul_self _
      have h1 : 300 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) ≤
          1200 * (1 + Fintype.card Sym) * (D.numVerts * q.size) ^ 2 := by
        calc 300 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card)
            ≤ (600 * q.size) * (2 * (1 + Fintype.card Sym) * (D.numVerts * D.numVerts)) :=
              Nat.mul_le_mul (by omega) hNE
          _ = 1200 * (1 + Fintype.card Sym) * (D.numVerts * D.numVerts * q.size) := by ring
          _ ≤ 1200 * (1 + Fintype.card Sym) * (D.numVerts * D.numVerts * (q.size * q.size)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq_le_qq)
          _ = 1200 * (1 + Fintype.card Sym) * (D.numVerts * q.size) ^ 2 := by ring
      have h2 : 30 * (D.numVerts * (2 * q.nodeCount)) ≤ 60 * (D.numVerts * q.size) ^ 2 := by
        have hnq : D.numVerts * q.size ≤ (D.numVerts * q.size) ^ 2 := by
          rw [sq]; exact Nat.le_mul_self _
        have h3 := Nat.mul_le_mul_left D.numVerts hQ_le; linarith
      have h3 : 20 * D.numVerts * D.numVerts ≤ 20 * (D.numVerts * q.size) ^ 2 := by
        have : D.numVerts * D.numVerts ≤ (D.numVerts * q.size) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hq1)
            (Nat.le_mul_of_pos_right _ hq1)
        linarith
      have h4 : (D.numVerts * q.size) ^ 2 ≤ (1 + Fintype.card Sym) * (D.numVerts * q.size) ^ 2 :=
        Nat.le_mul_of_pos_left _ (by omega)
      linarith
    set k := Nat.clog 2 (D.numVerts * (2 * q.nodeCount))
    have h2k_le : 2 ^ k ≤ 4 * (D.numVerts * q.size) := by
      have hMpad_lt : 2 ^ k ≤ 2 * (D.numVerts * (2 * q.nodeCount)) := by
        by_cases hk0 : k = 0
        · simp only [hk0, pow_zero]
          have := q.one_le_nodeCount
          have := Nat.mul_pos hN1 (by omega : 0 < 2 * q.nodeCount); omega
        · have h1 : 2 ^ (k - 1) < D.numVerts * (2 * q.nodeCount) := by
            by_contra hge
            have : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega); omega
          have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          omega
      have := Nat.mul_le_mul_left D.numVerts hQ_le; linarith
    have h2k_rpow : ((2 ^ k : ℕ) : ℝ) ^ ω ≤
        (4 : ℝ) ^ ω * ((D.numVerts : ℝ) ^ ω * (q.size : ℝ) ^ ω) := by
      calc ((2 ^ k : ℕ) : ℝ) ^ ω
          ≤ ((4 : ℝ) * ((D.numVerts : ℝ) * (q.size : ℝ))) ^ ω :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2k_le) (by linarith)
        _ = (4 : ℝ) ^ ω * ((D.numVerts : ℝ) * (q.size : ℝ)) ^ ω :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (4 : ℝ) ^ ω * ((D.numVerts : ℝ) ^ ω * (q.size : ℝ) ^ ω) := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have ht_nat := hs1 hN1
    have ht_R : ((1 + sF : ℕ) : ℝ) ≤
        1500 * (1 + (Fintype.card Sym : ℝ)) * ((D.numVerts : ℝ) * (q.size : ℝ)) ^ 2 +
        (tcStepBound M T k : ℝ) + 151 := by
      exact_mod_cast (by omega : 1 + sF ≤
        1500 * (1 + Fintype.card Sym) * (D.numVerts * q.size) ^ 2 + tcStepBound M T k + 151)
    have htc_R : (tcStepBound M T k : ℝ) ≤
        (40 + C1) * (4 : ℝ) ^ ω * ((D.numVerts : ℝ) ^ ω * (q.size : ℝ) ^ ω) := by
      have := hTC_bd k
      have := mul_le_mul_of_nonneg_left h2k_rpow (by positivity : (0 : ℝ) ≤ 40 + C1)
      linarith
    have hpoly_R := mul_le_mul_of_nonneg_left hsq_le_ω
      (by positivity : (0 : ℝ) ≤ 1500 * (1 + (Fintype.card Sym : ℝ)))
    have hA := mul_le_mul_of_nonneg_left hPS
      (by positivity : (0 : ℝ) ≤ 1500 * (1 + (Fintype.card Sym : ℝ)) + (40 + C1) * (4 : ℝ) ^ ω)
    dsimp only [Ctot]; linarith

/-- **Theorem 5.8** (Casel–Schmid, *BMMUpperBoundEvalTheorem*):
If `BMM` can be solved in time `O(n^ω)` with `ω ≥ 2`, then both `RPQ-Eval` and `RPQ-Count` can be
solved in time `O(|V_D|^ω |q|^ω)` on the Word-RAM. -/
theorem bmmUpperBoundEvalTheorem (Sym : Type*) [Fintype Sym] [DecidableEq Sym]
    (ω : ℝ) (hω : 2 ≤ ω)
    (hBMM : ∃ M : WordRAM, M.Computes encodeBMM IsBMMOutput ∧
      M.RunsInTime encodeBMM (fun I ↦ (I.n : ℝ) ^ ω)) :
    (∃ M : WordRAM, M.Computes (encodeDBQuery (Sym := Sym)) IsRPQEvalOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Sym))
        (fun p ↦ (p.1.numVerts : ℝ) ^ ω * (p.2.size : ℝ) ^ ω)) ∧
    (∃ M : WordRAM, M.Computes (encodeDBQuery (Sym := Sym)) IsRPQCountOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Sym))
        (fun p ↦ (p.1.numVerts : ℝ) ^ ω * (p.2.size : ℝ) ^ ω)) := by
  rcases hBMM with ⟨M, hM, CB, hCB_pos, hCB⟩
  let T : ℕ → ℕ := fun h ↦ Nat.ceil (CB * max 1 ((h : ℝ) ^ ω))
  have hT_bd : BMMTimeBound M T := fun I ↦ Nat.le_of_lt_succ (by
    have h1 := hCB I; have hc : CB * max 1 ((I.n : ℝ) ^ ω) ≤ (T I.n : ℝ) := Nat.le_ceil _
    exact_mod_cast (by linarith : (M.time (encodeBMM I) : ℝ) < (T I.n : ℝ) + 1))
  set C1 : ℝ := 18 * CB + 18 + 450 + 6 * (M.prog.regBound : ℝ) + 600
  have hTC_bd : ∀ d : ℕ, (tcStepBound M T d : ℝ) ≤ (40 + C1) * ((2 ^ d : ℕ) : ℝ) ^ ω := by
    apply tc_recurrence_bound ω 40 C1 hω (by norm_num) (by positivity)
      (fun d ↦ (tcStepBound M T d : ℝ)) (by simp [tcStepBound_zero])
    intro d; simp only [tcStepBound_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    have h2d_ge1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow d 2 (by omega)
    have hpow_ge1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) ^ ω := Real.one_le_rpow h2d_ge1 (by linarith)
    have hsq_le : ((2 ^ d : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) ^ ω := by
      rw [show ((2 ^ d : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) ^ (2 : ℝ) by
        rw [Real.rpow_two]; ring]
      exact Real.rpow_le_rpow_of_exponent_le h2d_ge1 hω
    have hTd : (T (2 ^ d) : ℝ) ≤ (CB + 1) * ((2 ^ d : ℕ) : ℝ) ^ ω := by
      have hceil : (T (2 ^ d) : ℝ) < CB * max 1 (((2 ^ d : ℕ) : ℝ) ^ ω) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [max_eq_right hpow_ge1] at hceil; nlinarith
    nlinarith
  have hEvalC := bmmEvalRAM_computes M hM T hT_bd Sym
  have hEvalT := bmmEvalRAM_runsInTime M hM T hT_bd Sym ω C1 hω (by positivity) hTC_bd
  refine ⟨⟨bmmEvalRAM M, hEvalC, hEvalT⟩, ⟨countOfEvalWrap (bmmEvalRAM M),
    (countOfEvalWrap_spec (bmmEvalRAM M) hEvalC).1, ?_⟩⟩
  obtain ⟨C, hC, hb⟩ := hEvalT
  refine ⟨C + 2, by linarith, fun ⟨D, q⟩ ↦ ?_⟩
  have hbd := hb (D, q)
  have h1 : (1 : ℝ) ≤ max 1 ((D.numVerts : ℝ) ^ ω * (q.size : ℝ) ^ ω) := le_max_left _ _
  have hR : ((countOfEvalWrap (bmmEvalRAM M)).time (encodeDBQuery (D, q)) : ℝ) =
      ((bmmEvalRAM M).time (encodeDBQuery (D, q)) : ℝ) + 2 := by
    exact_mod_cast (countOfEvalWrap_spec (bmmEvalRAM M) hEvalC).2 (D, q)
  linarith

end

end Papers.arxiv_2101_01945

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


public import Papers.arxiv_2101_01945.WilliamsWilliamsBMMBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4: Fill Tripartite Subgraph & Exact Specification
Helper lemmas and exact specification `fillTripartiteProg_spec` for populating bank `11` with
`blockTripartiteGraph I C b p q r`.
-/

namespace Papers.arxiv_2101_01945
public section
private theorem wwIdxLt (b x y : ℕ) (hx : x < 3 * b) (hy : y < 3 * b) :
    x * (3 * b) + y < (3 * b) * (3 * b) := by
  calc x * (3 * b) + y < x * (3 * b) + 3 * b := by omega
    _ = (x + 1) * (3 * b) := by ring
    _ ≤ (3 * b) * (3 * b) := Nat.mul_le_mul_right (3 * b) hx

private theorem wwIdxInj (b x₁ y₁ x₂ y₂ : ℕ) (hy1 : y₁ < 3 * b) (hy2 : y₂ < 3 * b)
    (heq : x₁ * (3 * b) + y₁ = x₂ * (3 * b) + y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h3b : 0 < 3 * b := by omega
  have h1 := congrArg (· / (3 * b)) heq
  have h2 := congrArg (· % (3 * b)) heq
  rw [Nat.add_comm (x₁ * _), Nat.add_mul_div_right _ _ h3b, Nat.div_eq_of_lt hy1, Nat.zero_add,
    Nat.add_comm (x₂ * _), Nat.add_mul_div_right _ _ h3b, Nat.div_eq_of_lt hy2,
    Nat.zero_add] at h1
  rw [Nat.add_comm (x₁ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy1,
    Nat.add_comm (x₂ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy2] at h2
  exact ⟨h1, h2⟩

private theorem btg_UV (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ)
    (x y : Fin (3 * b)) (u v : ℕ) (hu : u < b) (hv : v < b) (hx : x.val = u) (hy : y.val = b + v) :
    (blockTripartiteGraph I C b p q r).adj x y =
      if h : p * b + u < I.n ∧ q * b + v < I.n then
        I.A ⟨p * b + u, h.1⟩ ⟨q * b + v, h.2⟩ else false := by
  simp only [blockTripartiteGraph_adj, hx, hy, hu, show b ≤ b + v ∧ b + v < 2 * b by omega,
    and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem btg_VW (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ)
    (x y : Fin (3 * b)) (v w : ℕ) (hv : v < b) (hw : w < b)
    (hx : x.val = b + v) (hy : y.val = 2 * b + w) :
    (blockTripartiteGraph I C b p q r).adj x y =
      if h : q * b + v < I.n ∧ r * b + w < I.n then
        I.B ⟨q * b + v, h.1⟩ ⟨r * b + w, h.2⟩ else false := by
  simp only [blockTripartiteGraph_adj, hx, hy, show ¬(b + v < b) by omega,
    show b + v < 2 * b by omega, show ¬(2 * b + w < b) by omega,
    show 2 * b ≤ 2 * b + w by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem btg_UW (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ)
    (x y : Fin (3 * b)) (u w : ℕ) (hu : u < b) (_hw : w < b)
    (hx : x.val = u) (hy : y.val = 2 * b + w) :
    (blockTripartiteGraph I C b p q r).adj x y =
      if h : p * b + u < I.n ∧ r * b + w < I.n then
        !C ⟨p * b + u, h.1⟩ ⟨r * b + w, h.2⟩ else false := by
  simp only [blockTripartiteGraph_adj, hx, hy, hu,
    show ¬(b ≤ 2 * b + w ∧ 2 * b + w < 2 * b) by omega,
    show 2 * b ≤ 2 * b + w by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private def wwZBody : RAMProg := .store (.lit 11) (.reg 10) (.lit 0)

private def wwB1Inner : RAMProg := RAMProg.seqList
  [ .assign 12 (.binOp .add (.binOp .mul (.reg 7) (.reg 2)) (.reg 10))
  , .assign 13 (.binOp .add (.binOp .mul (.reg 8) (.reg 2)) (.reg 11))
  , .ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0)) (.binOp .lt (.reg 13) (.reg 0)))
      (RAMProg.seqList
        [ .readIn 14 1 (.binOp .add (.binOp .mul (.reg 12) (.reg 0)) (.reg 13))
        , .ite (.reg 14)
            (RAMProg.seqList
              [ .assign 15 (.binOp .add (.reg 2) (.reg 11))
              , .store (.lit 11)
                  (.binOp .add (.binOp .mul (.reg 10) (.reg 4)) (.reg 15)) (.lit 1)
              , .store (.lit 11)
                  (.binOp .add (.binOp .mul (.reg 15) (.reg 4)) (.reg 10)) (.lit 1)
              ]) .skip
        ]) .skip ]

private def wwB1Outer : RAMProg := .forRange 11 (.reg 2) wwB1Inner

private def wwB2Inner : RAMProg := RAMProg.seqList
  [ .assign 12 (.binOp .add (.binOp .mul (.reg 8) (.reg 2)) (.reg 10))
  , .assign 13 (.binOp .add (.binOp .mul (.reg 9) (.reg 2)) (.reg 11))
  , .ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0)) (.binOp .lt (.reg 13) (.reg 0)))
      (RAMProg.seqList
        [ .readIn 14 2 (.binOp .add (.binOp .mul (.reg 12) (.reg 0)) (.reg 13))
        , .ite (.reg 14)
            (RAMProg.seqList
              [ .assign 15 (.binOp .add (.reg 2) (.reg 10))
              , .assign 16 (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.reg 11))
              , .store (.lit 11)
                  (.binOp .add (.binOp .mul (.reg 15) (.reg 4)) (.reg 16)) (.lit 1)
              , .store (.lit 11)
                  (.binOp .add (.binOp .mul (.reg 16) (.reg 4)) (.reg 15)) (.lit 1)
              ]) .skip
        ]) .skip ]

private def wwB2Outer : RAMProg := .forRange 11 (.reg 2) wwB2Inner

private def wwB3Inner : RAMProg := RAMProg.seqList
  [ .assign 12 (.binOp .add (.binOp .mul (.reg 7) (.reg 2)) (.reg 10))
  , .assign 13 (.binOp .add (.binOp .mul (.reg 9) (.reg 2)) (.reg 11))
  , .ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0)) (.binOp .lt (.reg 13) (.reg 0)))
      (RAMProg.seqList
        [ .load 14 (.lit 0) (.binOp .add (.binOp .mul (.reg 12) (.reg 0)) (.reg 13))
        , .ite (.binOp .eq (.reg 14) (.lit 0))
            (RAMProg.seqList
              [ .assign 16 (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.reg 11))
              , .store (.lit 11)
                  (.binOp .add (.binOp .mul (.reg 10) (.reg 4)) (.reg 16)) (.lit 1)
              , .store (.lit 11)
                  (.binOp .add (.binOp .mul (.reg 16) (.reg 4)) (.reg 10)) (.lit 1)
              ]) .skip
        ]) .skip ]

private def wwB3Outer : RAMProg := .forRange 11 (.reg 2) wwB3Inner

private def wwMemOk (b : ℕ) (st s0 : RAMState) : Prop :=
  (∀ reg, reg < 10 ∨ 18 ≤ reg → s0.regs reg = st.regs reg) ∧
  (∀ bank, bank ≠ 11 → ∀ a, s0.mem bank a = st.mem bank a) ∧
  (∀ a ≥ (3 * b) * (3 * b), s0.mem 11 a = st.mem 11 a)

private def wwBlock1Ok (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ)
    (st : RAMState) (uLim vLim : ℕ) (s0 : RAMState) : Prop :=
  wwMemOk b st s0 ∧
  (∀ x y : Fin (3 * b),
    s0.mem 11 (x.val * (3 * b) + y.val) =
      if (x.val < b ∧ b ≤ y.val ∧ y.val < 2 * b ∧
          (x.val < uLim ∨ (x.val = uLim ∧ y.val - b < vLim))) ∨
         (b ≤ x.val ∧ x.val < 2 * b ∧ y.val < b ∧
          (y.val < uLim ∨ (y.val = uLim ∧ x.val - b < vLim))) then
        if (blockTripartiteGraph I C b p q r).adj x y then 1 else 0
      else 0)

private def wwBlock2Ok (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ)
    (st : RAMState) (vLim wLim : ℕ) (s0 : RAMState) : Prop :=
  wwMemOk b st s0 ∧
  (∀ x y : Fin (3 * b),
    s0.mem 11 (x.val * (3 * b) + y.val) =
      if (x.val < b ∧ b ≤ y.val ∧ y.val < 2 * b) ∨
         (b ≤ x.val ∧ x.val < 2 * b ∧ y.val < b) ∨
         (b ≤ x.val ∧ x.val < 2 * b ∧ 2 * b ≤ y.val ∧
          (x.val - b < vLim ∨ (x.val - b = vLim ∧ y.val - 2 * b < wLim))) ∨
         (2 * b ≤ x.val ∧ b ≤ y.val ∧ y.val < 2 * b ∧
          (y.val - b < vLim ∨ (y.val - b = vLim ∧ x.val - 2 * b < wLim))) then
        if (blockTripartiteGraph I C b p q r).adj x y then 1 else 0
      else 0)

private def wwBlock3Ok (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ)
    (st : RAMState) (uLim wLim : ℕ) (s0 : RAMState) : Prop :=
  wwMemOk b st s0 ∧
  (∀ x y : Fin (3 * b),
    s0.mem 11 (x.val * (3 * b) + y.val) =
      if (x.val < b ∧ b ≤ y.val ∧ y.val < 2 * b) ∨
         (b ≤ x.val ∧ x.val < 2 * b ∧ y.val < b) ∨
         (b ≤ x.val ∧ x.val < 2 * b ∧ 2 * b ≤ y.val) ∨
         (2 * b ≤ x.val ∧ b ≤ y.val ∧ y.val < 2 * b) ∨
         (x.val < b ∧ 2 * b ≤ y.val ∧
          (x.val < uLim ∨ (x.val = uLim ∧ y.val - 2 * b < wLim))) ∨
         (2 * b ≤ x.val ∧ y.val < b ∧
          (y.val < uLim ∨ (y.val = uLim ∧ x.val - 2 * b < wLim))) then
        if (blockTripartiteGraph I C b p q r).adj x y then 1 else 0
      else 0)

private theorem wwB_base_bounds (I : BMMInst) (b B : ℕ) (hb : 1 ≤ b)
    (hB1 : I.n * I.n + 9 * b * b + 20 ≤ B) :
    I.n ≤ I.n * I.n ∧ I.n * I.n ≤ B ∧ I.n ≤ B ∧ 3 * b ≤ B := by
  have h1 : I.n ≤ I.n * I.n := Nat.le_mul_self I.n
  have h2 : I.n * I.n ≤ B := by omega
  have h3 : I.n ≤ B := h1.trans h2
  have h4 : 3 * b ≤ B := by
    have : 3 * b ≤ 9 * b * b := by nlinarith
    omega
  exact ⟨h1, h2, h3, h4⟩

private theorem wwB_grid_bounds (gi gj n B : ℕ) (hgi : gi < n) (hgj : gj < n)
    (hnn : n * n ≤ B) :
    gi * n + gj < n * n ∧ gi * n + gj ≤ B ∧ gi * n ≤ B := by
  have h1 : gi * n + gj < n * n := by
    calc gi * n + gj < gi * n + n := by omega
      _ = (gi + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hgi
  have h2 : gi * n ≤ n * n := Nat.mul_le_mul_right n hgi.le
  exact ⟨h1, h1.le.trans hnn, h2.trans hnn⟩

private theorem ww_sA_regs (s1 : RAMState) (rA rB pA pB idx1 idx2 b sb n gi gj : ℕ)
    (hA0 : rA ≠ 11) (hB0 : rB ≠ 11) (hB1 : rB ≠ 12)
    (hr0 : s1.regs 0 = n) (hr2 : s1.regs 2 = b) (hr4 : s1.regs 4 = sb)
    (hr10 : s1.regs 10 = idx1) (hrA : s1.regs rA = pA) (hrB : s1.regs rB = pB) :
    ((s1.setReg 11 idx2).regs rA = pA ∧
      (s1.setReg 11 idx2).regs 2 = b ∧
      (s1.setReg 11 idx2).regs 10 = idx1 ∧
      ((s1.setReg 11 idx2).setReg 12 gi).regs rB = pB ∧
      ((s1.setReg 11 idx2).setReg 12 gi).regs 2 = b ∧
      ((s1.setReg 11 idx2).setReg 12 gi).regs 11 = idx2) ∧
    ((((s1.setReg 11 idx2).setReg 12 gi).setReg 13 gj).regs 0 = n ∧
      (((s1.setReg 11 idx2).setReg 12 gi).setReg 13 gj).regs 12 = gi ∧
      (((s1.setReg 11 idx2).setReg 12 gi).setReg 13 gj).regs 2 = b ∧
      (((s1.setReg 11 idx2).setReg 12 gi).setReg 13 gj).regs 4 = sb ∧
      (((s1.setReg 11 idx2).setReg 12 gi).setReg 13 gj).regs 10 = idx1 ∧
      (((s1.setReg 11 idx2).setReg 12 gi).setReg 13 gj).regs 11 = idx2) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RAMState.setReg_regs_ne _ hA0, hrA]
  · rw [RAMState.setReg_regs_ne _ (by decide), hr2]
  · rw [RAMState.setReg_regs_ne _ (by decide), hr10]
  · rw [RAMState.setReg_regs_ne _ hB1, RAMState.setReg_regs_ne _ hB0, hrB]
  · rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_ne _ (by decide), hr2]
  · rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_self]
  · simp [hr0]
  · rw [RAMState.setReg_regs_ne _ (by decide), RAMState.setReg_regs_self]
  · simp [hr2]
  · simp [hr4]
  · simp [hr10]
  · simp

private theorem ww_s14_regs (v14 : ℕ) :
    (∀ sA : RAMState, (sA.setReg 14 v14).regs 2 = sA.regs 2) ∧
    (∀ sA : RAMState, (sA.setReg 14 v14).regs 4 = sA.regs 4) ∧
    (∀ sA : RAMState, (sA.setReg 14 v14).regs 10 = sA.regs 10) ∧
    (∀ sA : RAMState, (sA.setReg 14 v14).regs 11 = sA.regs 11) :=
  ⟨fun sA ↦ RAMState.setReg_regs_ne sA (by decide : (2 : ℕ) ≠ 14) v14,
   fun sA ↦ RAMState.setReg_regs_ne sA (by decide : (4 : ℕ) ≠ 14) v14,
   fun sA ↦ RAMState.setReg_regs_ne sA (by decide : (10 : ℕ) ≠ 14) v14,
   fun sA ↦ RAMState.setReg_regs_ne sA (by decide : (11 : ℕ) ≠ 14) v14⟩

private theorem ww_memOk_sA (b : ℕ) (st s1 : RAMState) (k gi gj : ℕ)
    (hmem : wwMemOk b st s1) :
    wwMemOk b st (((s1.setReg 11 k).setReg 12 gi).setReg 13 gj) :=
  ⟨fun reg hreg' ↦ by
    simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ 13),
      RAMState.setReg_regs_ne _ (by omega : reg ≠ 12),
      RAMState.setReg_regs_ne _ (by omega : reg ≠ 11), hmem.1 reg hreg'],
   fun bk hbk a ↦ by simp [hmem.2.1 bk hbk a],
   fun a ha ↦ by simp [hmem.2.2 a ha]⟩

private theorem ww_memOk_sA14 (b : ℕ) (st s1 : RAMState) (k gi gj v14 : ℕ)
    (hmem : wwMemOk b st s1) :
    wwMemOk b st ((((s1.setReg 11 k).setReg 12 gi).setReg 13 gj).setReg 14 v14) :=
  ⟨fun reg hreg' ↦ by
    simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ 14),
      (ww_memOk_sA b st s1 k gi gj hmem).1 reg hreg'],
   fun bk hbk a ↦ by simp [hmem.2.1 bk hbk a],
   fun a ha ↦ by simp [hmem.2.2 a ha]⟩

private theorem ww_memOk_setReg_ge10 {b : ℕ} {st s : RAMState} (r v : ℕ)
    (hr : 10 ≤ r ∧ r < 18) (h : wwMemOk b st s) : wwMemOk b st (s.setReg r v) :=
  ⟨fun reg hreg' ↦ by simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ r), h.1 reg hreg'],
   h.2.1, h.2.2⟩

private theorem ww_memOk_setMem11 {b : ℕ} {st s : RAMState} (a v : ℕ)
    (ha : a < (3 * b) * (3 * b)) (h : wwMemOk b st s) : wwMemOk b st (s.setMem 11 a v) :=
  ⟨h.1, fun bk hbk x ↦ by simp [RAMState.setMem_eq, hbk, h.2.1 bk hbk x],
   fun x hx ↦ by simp [RAMState.setMem_eq, show x ≠ a by omega, h.2.2 x hx]⟩

private theorem ww_cond0 (gi gj n : ℕ) (hlt : ¬(gi < n ∧ gj < n)) :
    (if (if gi < n then 1 else 0) ≠ 0 ∧ (if gj < n then 1 else 0) ≠ 0
      then 1 else 0) = 0 := by
  by_cases h1 : gi < n <;> by_cases h2 : gj < n <;> simp [h1, h2] at hlt ⊢

private theorem wwB1Step (I : BMMInst) (b s p q r B : ℕ)
    (hb : 1 ≤ b) (_hbn : b ≤ I.n) (hp : p < s) (hq : q < s)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b) (hr4 : st.regs 4 = 3 * b)
    (hr7 : st.regs 7 = p) (hr8 : st.regs 8 = q)
    (hB1 : I.n * I.n + 9 * b * b + 20 ≤ B) (hB2 : s * b + b + 20 ≤ B)
    (u : ℕ) (hu : u < b) (s0 : RAMState) (hs0 : wwBlock1Ok I C b p q r st u 0 s0) :
    let res := wwB1Outer.exec (encodeBMM I) (s0.setReg 10 u)
    wwBlock1Ok I C b p q r st (u + 1) 0 res.1 ∧ res.2.1 ≤ 35 * b + 2 ∧ res.2.2 ≤ B := by
  set inp := encodeBMM I; set G := blockTripartiteGraph I C b p q r; let n := I.n
  have h9bb : (3 * b) * (3 * b) = 9 * b * b := by ring
  have hpb_le : p * b + b ≤ s * b := by have := Nat.mul_le_mul_right b hp; linarith
  have hqb_le : q * b + b ≤ s * b := by have := Nat.mul_le_mul_right b hq; linarith
  have hp_le : p ≤ p * b := Nat.le_mul_of_pos_right p hb
  have hq_le : q ≤ q * b := Nat.le_mul_of_pos_right q hb
  obtain ⟨hn_le, hIn_B, hn_B, h3b_B⟩ := wwB_base_bounds I b B hb hB1
  have hnn_B : n * n ≤ B := hIn_B
  have hpb_B : p * b ≤ B := by omega
  have hqb_B : q * b ≤ B := by omega
  let InvI : ℕ → RAMState → Prop := fun v s1 ↦ s1.regs 10 = u ∧ wwBlock1Ok I C b p q r st u v s1
  have hIn := RAMProg.execFor_inv 11 (wwB1Inner.exec inp) b InvI (fun _ ↦ 34) B
    (fun v hv s1 ⟨h10, ⟨hreg, hoth, hge⟩, hcell⟩ ↦ by
      have hr0' : s1.regs 0 = n := (hreg 0 (by omega)).trans hr0
      have hr2' : s1.regs 2 = b := (hreg 2 (by omega)).trans hr2
      have hr4' : s1.regs 4 = 3 * b := (hreg 4 (by omega)).trans hr4
      have hr7' : s1.regs 7 = p := (hreg 7 (by omega)).trans hr7
      have hr8' : s1.regs 8 = q := (hreg 8 (by omega)).trans hr8
      set gi := p * b + u with hgi_eq; set gj := q * b + v with hgj_eq
      have hgi_B : gi ≤ B := by dsimp only [gi]; omega
      have hgj_B : gj ≤ B := by dsimp only [gj]; omega
      set sA := ((s1.setReg 11 v).setReg 12 gi).setReg 13 gj
      obtain ⟨⟨h11_7, h11_2, h11_10, h12_8, h12_2, h12_11⟩,
        ⟨hA_0, hA_12, hA_2, hA_4, hA_10, hA_11⟩⟩ :=
        ww_sA_regs s1 7 8 p q u v b (3 * b) n gi gj (by decide) (by decide) (by decide)
          hr0' hr2' hr4' h10 hr7' hr8'
      by_cases hlt : gi < n ∧ gj < n
      · have hgi_lt := hlt.1; have hgj_lt := hlt.2
        have hreadA : inp.read 1 (gi * n + gj) =
            if I.A ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩ then 1 else 0 :=
          encodeBMM_read_A I ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩
        obtain ⟨hgij_lt, hgij_B, hgin_B⟩ := wwB_grid_bounds gi gj n B hgi_lt hgj_lt hnn_B
        have hu3b : u * (3 * b) + (b + v) < (3 * b) * (3 * b) :=
          wwIdxLt b u (b + v) (by omega) (by omega)
        have hv3b : (b + v) * (3 * b) + u < (3 * b) * (3 * b) :=
          wwIdxLt b (b + v) u (by omega) (by omega)
        cases hA : I.A ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩
        · have hstep : wwB1Inner.exec inp (s1.setReg 11 v) =
              (sA.setReg 14 0, 14,
                max (max gi (max (max (p * b) (max p b)) u))
                  (max (max gj (max (max (q * b) (max q b)) v))
                    (max (max 1 (max (max 1 (max gi n)) (max 1 (max gj n))))
                      (max (max (max (gi * n + gj)
                        (max (max (gi * n) (max gi n)) gj)) 0) 0)))) := by
            change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
              (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
                (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 v) = _
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, h11_7, h11_2, h11_10, ← hgi_eq,
              h12_8, h12_2, h12_11, ← hgj_eq, hA_0, hA_12, hgi_lt, hgj_lt, and_self,
              ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
              hreadA, hA, Bool.false_eq_true]
            rfl
          rw [hstep]
          refine ⟨⟨by simp [sA, h10], ww_memOk_sA14 b st s1 _ gi gj _ ⟨hreg, hoth, hge⟩,
            fun x y ↦ ?_⟩, by omega, ?_⟩
          · simp only [sA, RAMState.setReg_mem]; rw [hcell x y]
            by_cases hxy : (x.val = u ∧ y.val = b + v) ∨ (x.val = b + v ∧ y.val = u)
            · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · have hG : G.adj x y = false :=
                  (btg_UV I C b p q r x y u v hu hv hx hy).trans
                    ((dite_eq_left_of_eq_true (eq_true hlt)).trans hA)
                simp [G, hG, hx, hy, hu, show b ≤ b + v ∧ b + v < 2 * b by omega]
              · have hG : G.adj x y = false := (G.symm x y).trans
                  ((btg_UV I C b p q r y x u v hu hv hy hx).trans
                    ((dite_eq_left_of_eq_true (eq_true hlt)).trans hA))
                simp [G, hG, hx, hy, hu, show b ≤ b + v ∧ b + v < 2 * b by omega]
            · congr 1; apply propext; clear * - hu hv hxy; omega
          · clear * - hB1 hB2 hgi_B hgj_B hgij_B hgin_B hn_B hpb_B hqb_B hp_le hq_le hu hv
            repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hgij_B |
              exact hgin_B | exact hn_B | exact hpb_B | exact hqb_B | omega
        · set sB := (sA.setReg 14 1).setReg 15 (b + v)
          set sC := (sB.setMem 11 (u * (3 * b) + (b + v)) 1).setMem 11 ((b + v) * (3 * b) + u) 1
          obtain ⟨h14_2, h14_4, h14_10, h14_11⟩ := ww_s14_regs 1
          have hstep : wwB1Inner.exec inp (s1.setReg 11 v) =
              (sC, 22,
                max (max gi (max (max (p * b) (max p b)) u))
                  (max (max gj (max (max (q * b) (max q b)) v))
                    (max (max 1 (max (max 1 (max gi n)) (max 1 (max gj n))))
                      (max (max (max (gi * n + gj) (max (max (gi * n) (max gi n)) gj)) 1)
                        (max 1 (max (max (b + v) (max b v))
                          (max (max 11 (max (max (u * (3 * b) + (b + v))
                            (max (max (u * (3 * b)) (max u (3 * b))) (b + v))) 1))
                            (max 11 (max (max ((b + v) * (3 * b) + u)
                              (max (max ((b + v) * (3 * b)) (max (b + v) (3 * b))) u))
                              1))))))))) := by
            change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
              (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
                (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 v) = _
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, h11_7, h11_2, h11_10, ← hgi_eq,
              h12_8, h12_2, h12_11, ← hgj_eq, hA_0, hA_12, h14_2, h14_4, h14_10, h14_11,
              hA_2, hA_4, hA_10, hA_11,
              RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 15),
              RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 15),
              hgi_lt, hgj_lt, and_self, ↓reduceIte, ne_eq, one_ne_zero,
              not_false_eq_true, hreadA, hA]
            rfl
          rw [hstep]
          refine ⟨⟨by simp [sC, sB, sA, h10],
            ww_memOk_setMem11 _ _ hv3b (ww_memOk_setMem11 _ _ hu3b
              (ww_memOk_setReg_ge10 15 _ (by omega)
                (ww_memOk_sA14 b st s1 _ gi gj _ ⟨hreg, hoth, hge⟩))),
            fun x y ↦ ?_⟩, by omega, ?_⟩
          · by_cases hxy1 : x.val = b + v ∧ y.val = u
            · rcases hxy1 with ⟨hx, hy⟩
              have hG : G.adj x y = true := (G.symm x y).trans
                ((btg_UV I C b p q r y x u v hu hv hy hx).trans
                  ((dite_eq_left_of_eq_true (eq_true hlt)).trans hA))
              simp [sC, RAMState.setMem_eq, hx, hy, G, hG, hu,
                show b ≤ b + v ∧ b + v < 2 * b by omega]
            · by_cases hxy2 : x.val = u ∧ y.val = b + v
              · rcases hxy2 with ⟨hx, hy⟩
                have hG : G.adj x y = true :=
                  (btg_UV I C b p q r x y u v hu hv hx hy).trans
                    ((dite_eq_left_of_eq_true (eq_true hlt)).trans hA)
                simp [sC, RAMState.setMem_eq, hx, hy, G, hG, hu,
                  show b ≤ b + v ∧ b + v < 2 * b by omega]
              · have hne1 : x.val * (3 * b) + y.val ≠ (b + v) * (3 * b) + u := fun heq ↦
                  hxy1 (wwIdxInj b x.val y.val (b + v) u y.isLt (by omega) heq)
                have hne2 : x.val * (3 * b) + y.val ≠ u * (3 * b) + (b + v) := fun heq ↦
                  hxy2 (wwIdxInj b x.val y.val u (b + v) y.isLt (by omega) heq)
                simp only [sC, sB, sA, RAMState.setMem_eq, hne1, hne2, and_false,
                  ↓reduceIte, RAMState.setReg_mem]
                rw [hcell x y]; congr 1; apply propext; clear * - hu hv hxy1 hxy2; omega
          · have hmul1 : u * (3 * b) ≤ (3 * b) * (3 * b) := Nat.mul_le_mul_right _ (by omega)
            have hmul2 : (b + v) * (3 * b) ≤ (3 * b) * (3 * b) :=
              Nat.mul_le_mul_right _ (by omega)
            have huc_B : u * (3 * b) + (b + v) ≤ B := by clear * - hu3b hB1 h9bb; omega
            have hvc_B : (b + v) * (3 * b) + u ≤ B := by clear * - hv3b hB1 h9bb; omega
            have hucm_B : u * (3 * b) ≤ B := by clear * - hmul1 hB1 h9bb; omega
            have hvcm_B : (b + v) * (3 * b) ≤ B := by clear * - hmul2 hB1 h9bb; omega
            clear * - hB1 hB2 hgi_B hgj_B hgij_B hgin_B hn_B hpb_B hqb_B h3b_B huc_B hvc_B
              hucm_B hvcm_B hp_le hq_le hu hv
            repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hgij_B |
              exact hgin_B | exact hn_B | exact hpb_B | exact hqb_B | exact h3b_B |
              exact huc_B | exact hvc_B | exact hucm_B | exact hvcm_B | omega
      · have hstep : wwB1Inner.exec inp (s1.setReg 11 v) =
            (sA, 10,
              max (max gi (max (max (p * b) (max p b)) u))
                (max (max gj (max (max (q * b) (max q b)) v))
                  (max (max 0 (max (max (if gi < n then 1 else 0) (max gi n))
                    (max (if gj < n then 1 else 0) (max gj n)))) 0))) := by
          change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
            (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
              (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 v) = _
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self, h11_7, h11_2, h11_10, ← hgi_eq,
            h12_8, h12_2, h12_11, ← hgj_eq, hA_0, hA_12]
          rw [ww_cond0 gi gj n hlt]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rfl
        rw [hstep]
        refine ⟨⟨by simp [sA, h10], ww_memOk_sA b st s1 _ gi gj ⟨hreg, hoth, hge⟩,
          fun x y ↦ ?_⟩, by omega, ?_⟩
        · simp only [sA, RAMState.setReg_mem]; rw [hcell x y]
          by_cases hxy : (x.val = u ∧ y.val = b + v) ∨ (x.val = b + v ∧ y.val = u)
          · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have hG : G.adj x y = false :=
                (btg_UV I C b p q r x y u v hu hv hx hy).trans
                  (dite_eq_right_of_eq_false (eq_false hlt))
              simp [G, hG, hx, hy, hu, show b ≤ b + v ∧ b + v < 2 * b by omega]
            · have hG : G.adj x y = false := (G.symm x y).trans
                ((btg_UV I C b p q r y x u v hu hv hy hx).trans
                  (dite_eq_right_of_eq_false (eq_false hlt)))
              simp [G, hG, hx, hy, hu, show b ≤ b + v ∧ b + v < 2 * b by omega]
          · congr 1; apply propext; clear * - hu hv hxy; omega
        · split_ifs <;>
            { clear * - hgi_B hgj_B hn_B hpb_B hqb_B hp_le hq_le hu hv hB2 hb
              repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hn_B |
                exact hpb_B | exact hqb_B | omega })
    (s0.setReg 10 u)
    ⟨by simp, ⟨fun reg hreg' ↦ by simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ 10),
        hs0.1.1 reg hreg'], hs0.1.2.1, hs0.1.2.2⟩, hs0.2⟩
  rcases hpIn : RAMProg.execFor 11 (wwB1Inner.exec inp) b 0 (s0.setReg 10 u) with ⟨sF, sS, mS⟩
  rw [hpIn] at hIn; dsimp only at hIn
  rcases hIn with ⟨⟨_, hF_mem, hF_cell⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  have hr2_10 : (s0.setReg 10 u).regs 2 = b := by
    rw [RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 10)]
    exact (hs0.1.1 2 (by omega)).trans hr2
  dsimp [-ne_eq, wwB1Outer, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [hr2_10, hpIn]; dsimp only
  refine ⟨⟨hF_mem, fun x y ↦ ?_⟩, by omega,
    max_le (by omega) (hmS.trans (max_le (by omega) le_rfl))⟩
  rw [hF_cell x y]; congr 1; apply propext; clear * - hu; omega

private theorem wwB2Step (I : BMMInst) (b s p q r B : ℕ)
    (hb : 1 ≤ b) (_hbn : b ≤ I.n) (hq : q < s) (hr : r < s)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b) (hr4 : st.regs 4 = 3 * b)
    (hr8 : st.regs 8 = q) (hr9 : st.regs 9 = r)
    (hB1 : I.n * I.n + 9 * b * b + 20 ≤ B) (hB2 : s * b + b + 20 ≤ B)
    (v : ℕ) (hv : v < b) (s0 : RAMState) (hs0 : wwBlock2Ok I C b p q r st v 0 s0) :
    let res := wwB2Outer.exec (encodeBMM I) (s0.setReg 10 v)
    wwBlock2Ok I C b p q r st (v + 1) 0 res.1 ∧ res.2.1 ≤ 38 * b + 2 ∧ res.2.2 ≤ B := by
  set inp := encodeBMM I; set G := blockTripartiteGraph I C b p q r; let n := I.n
  have h9bb : (3 * b) * (3 * b) = 9 * b * b := by ring
  have hqb_le : q * b + b ≤ s * b := by have := Nat.mul_le_mul_right b hq; linarith
  have hrb_le : r * b + b ≤ s * b := by have := Nat.mul_le_mul_right b hr; linarith
  have hq_le : q ≤ q * b := Nat.le_mul_of_pos_right q hb
  have hr_le : r ≤ r * b := Nat.le_mul_of_pos_right r hb
  obtain ⟨hn_le, hIn_B, hn_B, h3b_B⟩ := wwB_base_bounds I b B hb hB1
  have hnn_B : n * n ≤ B := hIn_B
  have hqb_B : q * b ≤ B := by omega
  have hrb_B : r * b ≤ B := by omega
  let InvI : ℕ → RAMState → Prop := fun w s1 ↦ s1.regs 10 = v ∧ wwBlock2Ok I C b p q r st v w s1
  have hIn := RAMProg.execFor_inv 11 (wwB2Inner.exec inp) b InvI (fun _ ↦ 37) B
    (fun w hw s1 ⟨h10, ⟨hreg, hoth, hge⟩, hcell⟩ ↦ by
      have hr0' : s1.regs 0 = n := (hreg 0 (by omega)).trans hr0
      have hr2' : s1.regs 2 = b := (hreg 2 (by omega)).trans hr2
      have hr4' : s1.regs 4 = 3 * b := (hreg 4 (by omega)).trans hr4
      have hr8' : s1.regs 8 = q := (hreg 8 (by omega)).trans hr8
      have hr9' : s1.regs 9 = r := (hreg 9 (by omega)).trans hr9
      set gi := q * b + v with hgi_eq; set gj := r * b + w with hgj_eq
      have hgi_B : gi ≤ B := by dsimp only [gi]; omega
      have hgj_B : gj ≤ B := by dsimp only [gj]; omega
      set sA := ((s1.setReg 11 w).setReg 12 gi).setReg 13 gj
      obtain ⟨⟨h11_8, h11_2, h11_10, h12_9, h12_2, h12_11⟩,
        ⟨hA_0, hA_12, hA_2, hA_4, hA_10, hA_11⟩⟩ :=
        ww_sA_regs s1 8 9 q r v w b (3 * b) n gi gj (by decide) (by decide) (by decide)
          hr0' hr2' hr4' h10 hr8' hr9'
      by_cases hlt : gi < n ∧ gj < n
      · have hgi_lt := hlt.1; have hgj_lt := hlt.2
        have hreadB : inp.read 2 (gi * n + gj) =
            if I.B ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩ then 1 else 0 :=
          encodeBMM_read_B I ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩
        obtain ⟨hgij_lt, hgij_B, hgin_B⟩ := wwB_grid_bounds gi gj n B hgi_lt hgj_lt hnn_B
        have hv3b : (b + v) * (3 * b) + (2 * b + w) < (3 * b) * (3 * b) :=
          wwIdxLt b (b + v) (2 * b + w) (by omega) (by omega)
        have hw3b : (2 * b + w) * (3 * b) + (b + v) < (3 * b) * (3 * b) :=
          wwIdxLt b (2 * b + w) (b + v) (by omega) (by omega)
        cases hB : I.B ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩
        · have hstep : wwB2Inner.exec inp (s1.setReg 11 w) =
              (sA.setReg 14 0, 14,
                max (max gi (max (max (q * b) (max q b)) v))
                  (max (max gj (max (max (r * b) (max r b)) w))
                    (max (max 1 (max (max 1 (max gi n)) (max 1 (max gj n))))
                      (max (max (max (gi * n + gj)
                        (max (max (gi * n) (max gi n)) gj)) 0) 0)))) := by
            change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
              (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
                (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 w) = _
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, h11_8, h11_2, h11_10, ← hgi_eq,
              h12_9, h12_2, h12_11, ← hgj_eq, hA_0, hA_12, hgi_lt, hgj_lt, and_self,
              ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
              hreadB, hB, Bool.false_eq_true]
            rfl
          rw [hstep]
          refine ⟨⟨by simp [sA, h10], ww_memOk_sA14 b st s1 _ gi gj _ ⟨hreg, hoth, hge⟩,
            fun x y ↦ ?_⟩, by omega, ?_⟩
          · simp only [sA, RAMState.setReg_mem]; rw [hcell x y]
            by_cases hxy : (x.val = b + v ∧ y.val = 2 * b + w) ∨ (x.val = 2 * b + w ∧ y.val = b + v)
            · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · have hG : G.adj x y = false :=
                  (btg_VW I C b p q r x y v w hv hw hx hy).trans
                    ((dite_eq_left_of_eq_true (eq_true hlt)).trans hB)
                simp [G, hG, hx, hy, show b ≤ b + v ∧ b + v < 2 * b by omega,
                  show 2 * b ≤ 2 * b + w by omega]
              · have hG : G.adj x y = false := (G.symm x y).trans
                  ((btg_VW I C b p q r y x v w hv hw hy hx).trans
                    ((dite_eq_left_of_eq_true (eq_true hlt)).trans hB))
                simp [G, hG, hx, hy, show b ≤ b + v ∧ b + v < 2 * b by omega,
                  show 2 * b ≤ 2 * b + w by omega]
            · congr 1; apply propext; clear * - hv hw hxy; omega
          · clear * - hB1 hB2 hgi_B hgj_B hgij_B hgin_B hn_B hqb_B hrb_B hq_le hr_le hv hw
            repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hgij_B |
              exact hgin_B | exact hn_B | exact hqb_B | exact hrb_B | omega
        · set sB := ((sA.setReg 14 1).setReg 15 (b + v)).setReg 16 (2 * b + w)
          set sC := (sB.setMem 11 ((b + v) * (3 * b) + (2 * b + w)) 1).setMem 11
            ((2 * b + w) * (3 * b) + (b + v)) 1
          obtain ⟨h14_2, h14_4, h14_10, h14_11⟩ := ww_s14_regs 1
          have hstep : wwB2Inner.exec inp (s1.setReg 11 w) =
              (sC, 25,
                max (max gi (max (max (q * b) (max q b)) v))
                  (max (max gj (max (max (r * b) (max r b)) w))
                    (max (max 1 (max (max 1 (max gi n)) (max 1 (max gj n))))
                      (max (max (max (gi * n + gj) (max (max (gi * n) (max gi n)) gj)) 1)
                        (max 1 (max (max (b + v) (max b v))
                          (max (max (2 * b + w) (max (max (2 * b) (max 2 b)) w))
                            (max (max 11 (max (max ((b + v) * (3 * b) + (2 * b + w))
                              (max (max ((b + v) * (3 * b)) (max (b + v) (3 * b))) (2 * b + w)))
                              1))
                              (max 11 (max (max ((2 * b + w) * (3 * b) + (b + v))
                                (max (max ((2 * b + w) * (3 * b)) (max (2 * b + w) (3 * b)))
                                  (b + v))) 1)))))))))) := by
            change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
              (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
                (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 w) = _
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, h11_8, h11_2, h11_10, ← hgi_eq,
              h12_9, h12_2, h12_11, ← hgj_eq, hA_0, hA_12, h14_2, h14_4, h14_10, h14_11,
              hA_2, hA_4, hA_10, hA_11,
              RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 15),
              RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 15),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16),
              RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 15),
              RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 16),
              hgi_lt, hgj_lt, and_self, ↓reduceIte, ne_eq, one_ne_zero,
              not_false_eq_true, hreadB, hB]
            rfl
          rw [hstep]
          refine ⟨⟨by simp [sC, sB, sA, h10],
            ww_memOk_setMem11 _ _ hw3b (ww_memOk_setMem11 _ _ hv3b
              (ww_memOk_setReg_ge10 16 _ (by omega)
                (ww_memOk_setReg_ge10 15 _ (by omega)
                  (ww_memOk_sA14 b st s1 _ gi gj _ ⟨hreg, hoth, hge⟩)))),
            fun x y ↦ ?_⟩, by omega, ?_⟩
          · by_cases hxy1 : x.val = 2 * b + w ∧ y.val = b + v
            · rcases hxy1 with ⟨hx, hy⟩
              have hG : G.adj x y = true := (G.symm x y).trans
                ((btg_VW I C b p q r y x v w hv hw hy hx).trans
                  ((dite_eq_left_of_eq_true (eq_true hlt)).trans hB))
              simp [sC, RAMState.setMem_eq, hx, hy, G, hG,
                show b ≤ b + v ∧ b + v < 2 * b by omega, show 2 * b ≤ 2 * b + w by omega]
            · by_cases hxy2 : x.val = b + v ∧ y.val = 2 * b + w
              · rcases hxy2 with ⟨hx, hy⟩
                have hG : G.adj x y = true :=
                  (btg_VW I C b p q r x y v w hv hw hx hy).trans
                    ((dite_eq_left_of_eq_true (eq_true hlt)).trans hB)
                simp [sC, RAMState.setMem_eq, hx, hy, G, hG,
                  show b ≤ b + v ∧ b + v < 2 * b by omega, show 2 * b ≤ 2 * b + w by omega]
              · have hne1 : x.val * (3 * b) + y.val ≠ (2 * b + w) * (3 * b) + (b + v) := fun heq ↦
                  hxy1 (wwIdxInj b x.val y.val (2 * b + w) (b + v) y.isLt (by omega) heq)
                have hne2 : x.val * (3 * b) + y.val ≠ (b + v) * (3 * b) + (2 * b + w) := fun heq ↦
                  hxy2 (wwIdxInj b x.val y.val (b + v) (2 * b + w) y.isLt (by omega) heq)
                simp only [sC, sB, sA, RAMState.setMem_eq, hne1, hne2, and_false,
                  ↓reduceIte, RAMState.setReg_mem]
                rw [hcell x y]; congr 1; apply propext; clear * - hv hw hxy1 hxy2; omega
          · have hm1 : (b + v) * (3 * b) ≤ (3 * b) * (3 * b) := Nat.mul_le_mul_right _ (by omega)
            have hm2 : (2 * b + w) * (3 * b) ≤ (3 * b) * (3 * b) :=
              Nat.mul_le_mul_right _ (by omega)
            have hvc_B : (b + v) * (3 * b) + (2 * b + w) ≤ B := by clear * - hv3b hB1 h9bb; omega
            have hwc_B : (2 * b + w) * (3 * b) + (b + v) ≤ B := by clear * - hw3b hB1 h9bb; omega
            have hvcm_B : (b + v) * (3 * b) ≤ B := by clear * - hm1 hB1 h9bb; omega
            have hwcm_B : (2 * b + w) * (3 * b) ≤ B := by clear * - hm2 hB1 h9bb; omega
            clear * - hB1 hB2 hgi_B hgj_B hgij_B hgin_B hn_B hqb_B hrb_B h3b_B hvc_B hwc_B
              hvcm_B hwcm_B hq_le hr_le hv hw
            repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hgij_B |
              exact hgin_B | exact hn_B | exact hqb_B | exact hrb_B | exact h3b_B |
              exact hvc_B | exact hwc_B | exact hvcm_B | exact hwcm_B | omega
      · have hstep : wwB2Inner.exec inp (s1.setReg 11 w) =
            (sA, 10,
              max (max gi (max (max (q * b) (max q b)) v))
                (max (max gj (max (max (r * b) (max r b)) w))
                  (max (max 0 (max (max (if gi < n then 1 else 0) (max gi n))
                    (max (if gj < n then 1 else 0) (max gj n)))) 0))) := by
          change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
            (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
              (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 w) = _
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self, h11_8, h11_2, h11_10, ← hgi_eq,
            h12_9, h12_2, h12_11, ← hgj_eq, hA_0, hA_12]
          rw [ww_cond0 gi gj n hlt]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rfl
        rw [hstep]
        refine ⟨⟨by simp [sA, h10], ww_memOk_sA b st s1 _ gi gj ⟨hreg, hoth, hge⟩,
          fun x y ↦ ?_⟩, by omega, ?_⟩
        · simp only [sA, RAMState.setReg_mem]; rw [hcell x y]
          by_cases hxy : (x.val = b + v ∧ y.val = 2 * b + w) ∨ (x.val = 2 * b + w ∧ y.val = b + v)
          · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have hG : G.adj x y = false :=
                (btg_VW I C b p q r x y v w hv hw hx hy).trans
                  (dite_eq_right_of_eq_false (eq_false hlt))
              simp [G, hG, hx, hy, show b ≤ b + v ∧ b + v < 2 * b by omega,
                show 2 * b ≤ 2 * b + w by omega]
            · have hG : G.adj x y = false := (G.symm x y).trans
                ((btg_VW I C b p q r y x v w hv hw hy hx).trans
                  (dite_eq_right_of_eq_false (eq_false hlt)))
              simp [G, hG, hx, hy, show b ≤ b + v ∧ b + v < 2 * b by omega,
                show 2 * b ≤ 2 * b + w by omega]
          · congr 1; apply propext; clear * - hv hw hxy; omega
        · split_ifs <;>
            { clear * - hgi_B hgj_B hn_B hqb_B hrb_B hq_le hr_le hv hw hB2 hb
              repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hn_B |
                exact hqb_B | exact hrb_B | omega })
    (s0.setReg 10 v)
    ⟨by simp, ⟨fun reg hreg' ↦ by simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ 10),
        hs0.1.1 reg hreg'], hs0.1.2.1, hs0.1.2.2⟩, hs0.2⟩
  rcases hpIn : RAMProg.execFor 11 (wwB2Inner.exec inp) b 0 (s0.setReg 10 v) with ⟨sF, sS, mS⟩
  rw [hpIn] at hIn; dsimp only at hIn
  rcases hIn with ⟨⟨_, hF_mem, hF_cell⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  have hr2_10 : (s0.setReg 10 v).regs 2 = b := by
    rw [RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 10)]
    exact (hs0.1.1 2 (by omega)).trans hr2
  dsimp [-ne_eq, wwB2Outer, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [hr2_10, hpIn]; dsimp only
  refine ⟨⟨hF_mem, fun x y ↦ ?_⟩, by omega,
    max_le (by omega) (hmS.trans (max_le (by omega) le_rfl))⟩
  rw [hF_cell x y]; congr 1; apply propext; clear * - hv; omega

private theorem wwB3Step (I : BMMInst) (b s p q r B : ℕ)
    (hb : 1 ≤ b) (_hbn : b ≤ I.n) (hp : p < s) (hr : r < s)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b) (hr4 : st.regs 4 = 3 * b)
    (hr7 : st.regs 7 = p) (hr9 : st.regs 9 = r)
    (hC : ∀ i j : Fin I.n, (st.mem 0 (i.val * I.n + j.val) ≠ 0) ↔ C i j = true)
    (hB1 : I.n * I.n + 9 * b * b + 20 ≤ B) (hB2 : s * b + b + 20 ≤ B)
    (hB_mem0 : ∀ a < I.n * I.n, st.mem 0 a ≤ B)
    (u : ℕ) (hu : u < b) (s0 : RAMState) (hs0 : wwBlock3Ok I C b p q r st u 0 s0) :
    let res := wwB3Outer.exec (encodeBMM I) (s0.setReg 10 u)
    wwBlock3Ok I C b p q r st (u + 1) 0 res.1 ∧ res.2.1 ≤ 36 * b + 2 ∧ res.2.2 ≤ B := by
  set inp := encodeBMM I; set G := blockTripartiteGraph I C b p q r; let n := I.n
  have h9bb : (3 * b) * (3 * b) = 9 * b * b := by ring
  have hpb_le : p * b + b ≤ s * b := by have := Nat.mul_le_mul_right b hp; linarith
  have hrb_le : r * b + b ≤ s * b := by have := Nat.mul_le_mul_right b hr; linarith
  have hp_le : p ≤ p * b := Nat.le_mul_of_pos_right p hb
  have hr_le : r ≤ r * b := Nat.le_mul_of_pos_right r hb
  obtain ⟨hn_le, hIn_B, hn_B, h3b_B⟩ := wwB_base_bounds I b B hb hB1
  have hnn_B : n * n ≤ B := hIn_B
  have hpb_B : p * b ≤ B := by omega
  have hrb_B : r * b ≤ B := by omega
  let InvI : ℕ → RAMState → Prop := fun w s1 ↦ s1.regs 10 = u ∧ wwBlock3Ok I C b p q r st u w s1
  have hIn := RAMProg.execFor_inv 11 (wwB3Inner.exec inp) b InvI (fun _ ↦ 35) B
    (fun w hw s1 ⟨h10, ⟨hreg, hoth, hge⟩, hcell⟩ ↦ by
      have hr0' : s1.regs 0 = n := (hreg 0 (by omega)).trans hr0
      have hr2' : s1.regs 2 = b := (hreg 2 (by omega)).trans hr2
      have hr4' : s1.regs 4 = 3 * b := (hreg 4 (by omega)).trans hr4
      have hr7' : s1.regs 7 = p := (hreg 7 (by omega)).trans hr7
      have hr9' : s1.regs 9 = r := (hreg 9 (by omega)).trans hr9
      set gi := p * b + u with hgi_eq; set gj := r * b + w with hgj_eq
      have hgi_B : gi ≤ B := by dsimp only [gi]; omega
      have hgj_B : gj ≤ B := by dsimp only [gj]; omega
      set sA := ((s1.setReg 11 w).setReg 12 gi).setReg 13 gj
      obtain ⟨⟨h11_7, h11_2, h11_10, h12_9, h12_2, h12_11⟩,
        ⟨hA_0, hA_12, hA_2, hA_4, hA_10, hA_11⟩⟩ :=
        ww_sA_regs s1 7 9 p r u w b (3 * b) n gi gj (by decide) (by decide) (by decide)
          hr0' hr2' hr4' h10 hr7' hr9'
      by_cases hlt : gi < n ∧ gj < n
      · have hgi_lt := hlt.1; have hgj_lt := hlt.2
        obtain ⟨hgij_lt, hgij_B, hgin_B⟩ := wwB_grid_bounds gi gj n B hgi_lt hgj_lt hnn_B
        have hmem0_eq : s1.mem 0 (gi * n + gj) = st.mem 0 (gi * n + gj) := hoth 0 (by decide) _
        have hmem0_B : st.mem 0 (gi * n + gj) ≤ B := hB_mem0 _ hgij_lt
        have hC_iff : (st.mem 0 (gi * n + gj) ≠ 0) ↔ C ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩ = true :=
          hC ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩
        have hu3b : u * (3 * b) + (2 * b + w) < (3 * b) * (3 * b) :=
          wwIdxLt b u (2 * b + w) (by omega) (by omega)
        have hw3b : (2 * b + w) * (3 * b) + u < (3 * b) * (3 * b) :=
          wwIdxLt b (2 * b + w) u (by omega) (by omega)
        cases hCv : C ⟨gi, hgi_lt⟩ ⟨gj, hgj_lt⟩
        · have hval0 : st.mem 0 (gi * n + gj) = 0 := by
            by_contra hne; exact absurd (hC_iff.mp hne) (by simp [hCv])
          set sB := (sA.setReg 14 0).setReg 16 (2 * b + w)
          set sC := (sB.setMem 11 (u * (3 * b) + (2 * b + w)) 1).setMem 11
            ((2 * b + w) * (3 * b) + u) 1
          obtain ⟨h14_2, h14_4, h14_10, h14_11⟩ := ww_s14_regs 0
          have hstep : wwB3Inner.exec inp (s1.setReg 11 w) =
              (sC, 24,
                max (max gi (max (max (p * b) (max p b)) u))
                  (max (max gj (max (max (r * b) (max r b)) w))
                    (max (max 1 (max (max 1 (max gi n)) (max 1 (max gj n))))
                      (max (max 0 (max (max (gi * n + gj)
                        (max (max (gi * n) (max gi n)) gj)) 0))
                        (max (max 1 (max 0 0))
                          (max (max (2 * b + w) (max (max (2 * b) (max 2 b)) w))
                            (max (max 11 (max (max (u * (3 * b) + (2 * b + w))
                              (max (max (u * (3 * b)) (max u (3 * b))) (2 * b + w))) 1))
                              (max 11 (max (max ((2 * b + w) * (3 * b) + u)
                                (max (max ((2 * b + w) * (3 * b)) (max (2 * b + w) (3 * b))) u))
                                1))))))))) := by
            change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
              (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
                (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 w) = _
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, h11_7, h11_2, h11_10, ← hgi_eq,
              h12_9, h12_2, h12_11, ← hgj_eq, hA_0, hA_12, h14_2, h14_4, h14_10, h14_11,
              hA_2, hA_4, hA_10, hA_11,
              RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 16),
              RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 16),
              hgi_lt, hgj_lt, and_self, ↓reduceIte, ne_eq, one_ne_zero,
              not_false_eq_true, hmem0_eq, hval0]
            rfl
          rw [hstep]
          refine ⟨⟨by simp [sC, sB, sA, h10],
            ww_memOk_setMem11 _ _ hw3b (ww_memOk_setMem11 _ _ hu3b
              (ww_memOk_setReg_ge10 16 _ (by omega)
                (ww_memOk_sA14 b st s1 _ gi gj _ ⟨hreg, hoth, hge⟩))),
            fun x y ↦ ?_⟩, by omega, ?_⟩
          · by_cases hxy1 : x.val = 2 * b + w ∧ y.val = u
            · rcases hxy1 with ⟨hx, hy⟩
              have hG : G.adj x y = true := by
                rw [G.symm x y, btg_UW I C b p q r y x u w hu hw hy hx,
                  dite_eq_left_of_eq_true (eq_true hlt), hCv]; rfl
              simp [sC, RAMState.setMem_eq, hx, hy, G, hG, show u < b from hu,
                show 2 * b ≤ 2 * b + w by omega]
            · by_cases hxy2 : x.val = u ∧ y.val = 2 * b + w
              · rcases hxy2 with ⟨hx, hy⟩
                have hG : G.adj x y = true := by
                  rw [btg_UW I C b p q r x y u w hu hw hx hy,
                    dite_eq_left_of_eq_true (eq_true hlt), hCv]; rfl
                simp [sC, RAMState.setMem_eq, hx, hy, G, hG, show u < b from hu,
                  show 2 * b ≤ 2 * b + w by omega]
              · have hne1 : x.val * (3 * b) + y.val ≠ (2 * b + w) * (3 * b) + u := fun heq ↦
                  hxy1 (wwIdxInj b x.val y.val (2 * b + w) u y.isLt (by omega) heq)
                have hne2 : x.val * (3 * b) + y.val ≠ u * (3 * b) + (2 * b + w) := fun heq ↦
                  hxy2 (wwIdxInj b x.val y.val u (2 * b + w) y.isLt (by omega) heq)
                simp only [sC, sB, sA, RAMState.setMem_eq, hne1, hne2, and_false,
                  ↓reduceIte, RAMState.setReg_mem]
                rw [hcell x y]; congr 1; apply propext; clear * - hu hw hxy1 hxy2; omega
          · have hm1 : u * (3 * b) ≤ (3 * b) * (3 * b) := Nat.mul_le_mul_right _ (by omega)
            have hm2 : (2 * b + w) * (3 * b) ≤ (3 * b) * (3 * b) :=
              Nat.mul_le_mul_right _ (by omega)
            have huc_B : u * (3 * b) + (2 * b + w) ≤ B := by clear * - hu3b hB1 h9bb; omega
            have hwc_B : (2 * b + w) * (3 * b) + u ≤ B := by clear * - hw3b hB1 h9bb; omega
            have hucm_B : u * (3 * b) ≤ B := by clear * - hm1 hB1 h9bb; omega
            have hwcm_B : (2 * b + w) * (3 * b) ≤ B := by clear * - hm2 hB1 h9bb; omega
            clear * - hB1 hB2 hgi_B hgj_B hgij_B hgin_B hn_B hpb_B hrb_B h3b_B huc_B hwc_B
              hucm_B hwcm_B hp_le hr_le hu hw
            repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hgij_B |
              exact hgin_B | exact hn_B | exact hpb_B | exact hrb_B | exact h3b_B |
              exact huc_B | exact hwc_B | exact hucm_B | exact hwcm_B | omega
        · have hvalNe : st.mem 0 (gi * n + gj) ≠ 0 := hC_iff.mpr hCv
          set cv := st.mem 0 (gi * n + gj)
          have hstep : wwB3Inner.exec inp (s1.setReg 11 w) =
              (sA.setReg 14 cv, 15,
                max (max gi (max (max (p * b) (max p b)) u))
                  (max (max gj (max (max (r * b) (max r b)) w))
                    (max (max 1 (max (max 1 (max gi n)) (max 1 (max gj n))))
                      (max (max 0 (max (max (gi * n + gj)
                        (max (max (gi * n) (max gi n)) gj)) cv))
                        (max (max 0 (max cv 0)) 0))))) := by
            change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
              (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
                (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 w) = _
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, h11_7, h11_2, h11_10, ← hgi_eq,
              h12_9, h12_2, h12_11, ← hgj_eq, hA_0, hA_12, hgi_lt, hgj_lt, and_self,
              ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
              hmem0_eq, hvalNe]
            rfl
          rw [hstep]
          refine ⟨⟨by simp [sA, h10], ww_memOk_sA14 b st s1 _ gi gj _ ⟨hreg, hoth, hge⟩,
            fun x y ↦ ?_⟩, by omega, ?_⟩
          · simp only [sA, RAMState.setReg_mem]; rw [hcell x y]
            by_cases hxy : (x.val = u ∧ y.val = 2 * b + w) ∨ (x.val = 2 * b + w ∧ y.val = u)
            · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · have hG : G.adj x y = false := by
                  rw [btg_UW I C b p q r x y u w hu hw hx hy,
                    dite_eq_left_of_eq_true (eq_true hlt), hCv]; rfl
                simp [G, hG, hx, hy, hu, show 2 * b ≤ 2 * b + w by omega]
              · have hG : G.adj x y = false := by
                  rw [G.symm x y, btg_UW I C b p q r y x u w hu hw hy hx,
                    dite_eq_left_of_eq_true (eq_true hlt), hCv]; rfl
                simp [G, hG, hx, hy, hu, show 2 * b ≤ 2 * b + w by omega]
            · congr 1; apply propext; clear * - hu hw hxy; omega
          · clear * - hmem0_B hB1 hB2 hgi_B hgj_B hgij_B hgin_B hn_B hpb_B hrb_B hp_le hr_le
              hu hw
            repeat' first | apply max_le | exact hmem0_B | exact hgi_B | exact hgj_B |
              exact hgij_B | exact hgin_B | exact hn_B | exact hpb_B | exact hrb_B | omega
      · have hstep : wwB3Inner.exec inp (s1.setReg 11 w) =
            (sA, 10,
              max (max gi (max (max (p * b) (max p b)) u))
                (max (max gj (max (max (r * b) (max r b)) w))
                  (max (max 0 (max (max (if gi < n then 1 else 0) (max gi n))
                    (max (if gj < n then 1 else 0) (max gj n)))) 0))) := by
          change (RAMProg.seq (.assign 12 _) (RAMProg.seq (.assign 13 _)
            (.ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0))
              (.binOp .lt (.reg 13) (.reg 0))) _ .skip))).exec inp (s1.setReg 11 w) = _
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self, h11_7, h11_2, h11_10, ← hgi_eq,
            h12_9, h12_2, h12_11, ← hgj_eq, hA_0, hA_12]
          rw [ww_cond0 gi gj n hlt]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rfl
        rw [hstep]
        refine ⟨⟨by simp [sA, h10], ww_memOk_sA b st s1 _ gi gj ⟨hreg, hoth, hge⟩,
          fun x y ↦ ?_⟩, by omega, ?_⟩
        · simp only [sA, RAMState.setReg_mem]; rw [hcell x y]
          by_cases hxy : (x.val = u ∧ y.val = 2 * b + w) ∨ (x.val = 2 * b + w ∧ y.val = u)
          · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have hG : G.adj x y = false :=
                (btg_UW I C b p q r x y u w hu hw hx hy).trans
                  (dite_eq_right_of_eq_false (eq_false hlt))
              simp [G, hG, hx, hy, hu, show 2 * b ≤ 2 * b + w by omega]
            · have hG : G.adj x y = false := (G.symm x y).trans
                ((btg_UW I C b p q r y x u w hu hw hy hx).trans
                  (dite_eq_right_of_eq_false (eq_false hlt)))
              simp [G, hG, hx, hy, hu, show 2 * b ≤ 2 * b + w by omega]
          · congr 1; apply propext; clear * - hu hw hxy; omega
        · split_ifs <;>
            { clear * - hgi_B hgj_B hn_B hpb_B hrb_B hp_le hr_le hu hw hB2 hb
              repeat' first | apply max_le | exact hgi_B | exact hgj_B | exact hn_B |
                exact hpb_B | exact hrb_B | omega })
    (s0.setReg 10 u)
    ⟨by simp, ⟨fun reg hreg' ↦ by simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ 10),
        hs0.1.1 reg hreg'], hs0.1.2.1, hs0.1.2.2⟩, hs0.2⟩
  rcases hpIn : RAMProg.execFor 11 (wwB3Inner.exec inp) b 0 (s0.setReg 10 u) with ⟨sF, sS, mS⟩
  rw [hpIn] at hIn; dsimp only at hIn
  rcases hIn with ⟨⟨_, hF_mem, hF_cell⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  have hr2_10 : (s0.setReg 10 u).regs 2 = b := by
    rw [RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 10)]
    exact (hs0.1.1 2 (by omega)).trans hr2
  dsimp [-ne_eq, wwB3Outer, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [hr2_10, hpIn]; dsimp only
  refine ⟨⟨hF_mem, fun x y ↦ ?_⟩, by omega,
    max_le (by omega) (hmS.trans (max_le (by omega) le_rfl))⟩
  rw [hF_cell x y]; congr 1; apply propext; clear * - hu; omega

/-- Exact specification of `fillTripartiteProg`: populates bank `11` with `encodeTriangle G` for
`G = blockTripartiteGraph I C b p q r` in `O(b²)` steps while preserving all other banks and
registers `< 10` and `≥ 18`. -/
theorem fillTripartiteProg_spec (I : BMMInst) (b s p q r : ℕ)
    (hb : 1 ≤ b) (hbn : b ≤ I.n) (_hs : s = (I.n + b - 1) / b)
    (hp : p < s) (hq : q < s) (hr : r < s)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b) (hr4 : st.regs 4 = 3 * b)
    (hr5 : st.regs 5 = (3 * b) * (3 * b)) (hr7 : st.regs 7 = p) (hr8 : st.regs 8 = q)
    (hr9 : st.regs 9 = r)
    (hC : ∀ i j : Fin I.n, (st.mem 0 (i.val * I.n + j.val) ≠ 0) ↔ C i j = true) :
    let inp := encodeBMM I
    let G := blockTripartiteGraph I C b p q r
    let res := fillTripartiteProg.exec inp st
    (∀ reg, reg < 10 ∨ 18 ≤ reg → res.1.regs reg = st.regs reg) ∧
    (∀ bank, bank ≠ 11 → ∀ a, res.1.mem bank a = st.mem bank a) ∧
    (∀ a < (3 * b) * (3 * b), res.1.mem 11 a = (encodeTriangle G).read 1 a) ∧
    (∀ a ≥ (3 * b) * (3 * b), res.1.mem 11 a = st.mem 11 a) ∧
    res.2.1 ≤ 150 * b * b + 20 ∧
    res.2.2 ≤ max (I.n * I.n + 9 * b * b + 20) (max (s * b + b + 20)
      (Finset.sup (Finset.range (I.n * I.n)) fun a ↦ st.mem 0 a)) := by
  intro inp G
  let n := I.n
  set B := max (n * n + 9 * b * b + 20) (max (s * b + b + 20)
    (Finset.sup (Finset.range (n * n)) fun a ↦ st.mem 0 a))
  have hB1 : n * n + 9 * b * b + 20 ≤ B := le_max_left _ _
  have hB2 : s * b + b + 20 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_mem0 : ∀ a < n * n, st.mem 0 a ≤ B := fun a ha ↦
    (Finset.le_sup (f := fun x ↦ st.mem 0 x) (Finset.mem_range.mpr ha)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have h9bb : (3 * b) * (3 * b) = 9 * b * b := by ring
  let InvZ : ℕ → RAMState → Prop := fun k s0 ↦
    (∀ reg, reg < 10 ∨ 18 ≤ reg → s0.regs reg = st.regs reg) ∧
    (∀ bank, bank ≠ 11 → ∀ a, s0.mem bank a = st.mem bank a) ∧
    (∀ a < k, s0.mem 11 a = 0) ∧
    (∀ a ≥ k, s0.mem 11 a = st.mem 11 a)
  have hz := RAMProg.execFor_inv 10 (wwZBody.exec inp) ((3 * b) * (3 * b)) InvZ (fun _ ↦ 2) B
    (fun k hk s0 hs0 ↦ by
      rcases hs0 with ⟨hreg, hoth, hlt, hge⟩
      dsimp [-ne_eq, wwZBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self]
      refine ⟨⟨fun reg hreg' ↦ by
          rw [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega)]; exact hreg reg hreg',
        fun bank hbk a ↦ by simp [RAMState.setMem_eq, hbk, hoth bank hbk a],
        fun a ha ↦ ?_, fun a ha ↦ ?_⟩, by omega, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
        · simp [RAMState.setMem_eq, show a ≠ k by omega, hlt a h]
        · simp [RAMState.setMem_eq]
      · simp [RAMState.setMem_eq, show a ≠ k by omega, hge a (by omega)]
      · clear * - hk hB1 h9bb; repeat' first | apply max_le | omega)
    st ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
  rcases hpZ : RAMProg.execFor 10 (wwZBody.exec inp) ((3 * b) * (3 * b)) 0 st with ⟨stZ, sZ, mZ⟩
  rw [hpZ] at hz; dsimp only at hz
  rcases hz with ⟨⟨hZ_reg, hZ_oth, hZ_zero, hZ_ge⟩, hsZ, hmZ⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsZ
  have hmZ' : mZ ≤ B := hmZ.trans (max_le (by clear * - hB1 h9bb; omega) le_rfl)
  have hB1 := RAMProg.execFor_inv 10 (wwB1Outer.exec inp) b
    (fun u s0 ↦ wwBlock1Ok I C b p q r st u 0 s0) (fun _ ↦ 35 * b + 2) B
    (fun u hu s0 hs0 ↦ wwB1Step I b s p q r B hb hbn hp hq C st hr0 hr2 hr4 hr7 hr8 hB1 hB2 u hu
      s0 hs0)
    stZ ⟨⟨hZ_reg, hZ_oth, hZ_ge⟩, fun x y ↦ by
      rw [hZ_zero _ (wwIdxLt b x.val y.val x.isLt y.isLt)]
      simp [show ¬(x.val < 0) by omega, show ¬(y.val < 0) by omega]⟩
  rcases hpB1 : RAMProg.execFor 10 (wwB1Outer.exec inp) b 0 stZ with ⟨st1, sB1, mB1⟩
  rw [hpB1] at hB1; dsimp only at hB1
  rcases hB1 with ⟨⟨⟨h1_reg, h1_oth, h1_ge⟩, h1_cell⟩, hsB1, hmB1⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsB1
  have hmB1' : mB1 ≤ B := hmB1.trans (max_le (by clear * - hB2; omega) le_rfl)
  have hB2_init : wwBlock2Ok I C b p q r st 0 0 st1 := ⟨⟨h1_reg, h1_oth, h1_ge⟩, fun x y ↦ by
    rw [h1_cell x y]; congr 1; apply propext; clear * -; omega⟩
  have hB2_res := RAMProg.execFor_inv 10 (wwB2Outer.exec inp) b
    (fun v s0 ↦ wwBlock2Ok I C b p q r st v 0 s0) (fun _ ↦ 38 * b + 2) B
    (fun v hv s0 hs0 ↦ wwB2Step I b s p q r B hb hbn hq hr C st hr0 hr2 hr4 hr8 hr9 hB1 hB2 v hv
      s0 hs0)
    st1 hB2_init
  rcases hpB2 : RAMProg.execFor 10 (wwB2Outer.exec inp) b 0 st1 with ⟨st2, sB2, mB2⟩
  rw [hpB2] at hB2_res; dsimp only at hB2_res
  rcases hB2_res with ⟨⟨⟨h2_reg, h2_oth, h2_ge⟩, h2_cell⟩, hsB2, hmB2⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsB2
  have hmB2' : mB2 ≤ B := hmB2.trans (max_le (by clear * - hB2; omega) le_rfl)
  have hB3_init : wwBlock3Ok I C b p q r st 0 0 st2 := ⟨⟨h2_reg, h2_oth, h2_ge⟩, fun x y ↦ by
    rw [h2_cell x y]; congr 1; apply propext; clear * -; omega⟩
  have hB3_res := RAMProg.execFor_inv 10 (wwB3Outer.exec inp) b
    (fun u s0 ↦ wwBlock3Ok I C b p q r st u 0 s0) (fun _ ↦ 36 * b + 2) B
    (fun u hu s0 hs0 ↦ wwB3Step I b s p q r B hb hbn hp hr C st hr0 hr2 hr4 hr7 hr9 hC
      hB1 hB2 hB_mem0 u hu s0 hs0)
    st2 hB3_init
  rcases hpB3 : RAMProg.execFor 10 (wwB3Outer.exec inp) b 0 st2 with ⟨st3, sB3, mB3⟩
  rw [hpB3] at hB3_res; dsimp only at hB3_res
  rcases hB3_res with ⟨⟨⟨h3_reg, h3_oth, h3_ge⟩, h3_cell⟩, hsB3, hmB3⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsB3
  have hmB3' : mB3 ≤ B := hmB3.trans (max_le (by clear * - hB2; omega) le_rfl)
  have hrun : fillTripartiteProg.exec inp st =
      (st3, 4 + sZ + sB1 + sB2 + sB3,
        max (max ((3 * b) * (3 * b)) mZ)
          (max (max b mB1) (max (max b mB2) (max b mB3)))) := by
    change (RAMProg.seq (.forRange 10 (.reg 5) wwZBody)
      (RAMProg.seq (.forRange 10 (.reg 2) wwB1Outer)
        (RAMProg.seq (.forRange 10 (.reg 2) wwB2Outer)
          (.forRange 10 (.reg 2) wwB3Outer)))).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hr5, hpZ]; dsimp only
    rw [(hZ_reg 2 (by omega)).trans hr2, hpB1]; dsimp only
    rw [(h1_reg 2 (by omega)).trans hr2, hpB2]; dsimp only
    rw [(h2_reg 2 (by omega)).trans hr2, hpB3]; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; clear * -; omega
    · simp only [max_assoc]
  rw [hrun]; dsimp only
  refine ⟨h3_reg, h3_oth, fun a ha ↦ ?_, h3_ge, ?_, ?_⟩
  · have h3b : 0 < 3 * b := by omega
    let x : Fin (3 * b) := ⟨a / (3 * b), Nat.div_lt_of_lt_mul ha⟩
    let y : Fin (3 * b) := ⟨a % (3 * b), Nat.mod_lt a h3b⟩
    have ha_eq : x.val * (3 * b) + y.val = a := by
      dsimp only [x, y]; rw [Nat.mul_comm, Nat.div_add_mod]
    rw [← ha_eq, h3_cell x y,
      show (encodeTriangle G).read 1 (x.val * (3 * b) + y.val) =
        if G.adj x y then 1 else 0 from encodeTriangle_read_adj G x y]
    by_cases hcond :
        x.val < b ∧ b ≤ y.val ∧ y.val < 2 * b ∨
        b ≤ x.val ∧ x.val < 2 * b ∧ y.val < b ∨
        b ≤ x.val ∧ x.val < 2 * b ∧ 2 * b ≤ y.val ∨
        2 * b ≤ x.val ∧ b ≤ y.val ∧ y.val < 2 * b ∨
        x.val < b ∧ 2 * b ≤ y.val ∧ (x.val < b ∨ x.val = b ∧ y.val - 2 * b < 0) ∨
        2 * b ≤ x.val ∧ y.val < b ∧ (y.val < b ∨ y.val = b ∧ x.val - 2 * b < 0)
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, ↓reduceIte]
      have hG0 : G.adj x y = false := by
        simp only [G, blockTripartiteGraph_adj]
        split_ifs <;> first | rfl | omega
      simp [hG0]
  · have hZ_le : sZ ≤ 27 * b * b := by
      have : (3 * b) * (3 * b) + (3 * b) * (3 * b) * 2 = 27 * b * b := by ring
      omega
    have hB1_le : sB1 ≤ 35 * b * b + 3 * b := by
      have : b + b * (35 * b + 2) = 35 * b * b + 3 * b := by ring
      omega
    have hB2_le : sB2 ≤ 38 * b * b + 3 * b := by
      have : b + b * (38 * b + 2) = 38 * b * b + 3 * b := by ring
      omega
    have hB3_le : sB3 ≤ 36 * b * b + 3 * b := by
      have : b + b * (36 * b + 2) = 36 * b * b + 3 * b := by ring
      omega
    clear * - hb hsZ hsB1 hsB2 hsB3 hZ_le hB1_le hB2_le hB3_le; nlinarith
  · clear * - hmZ' hmB1' hmB2' hmB3' hB1 hB2 h9bb
    repeat' first | apply max_le | exact hmZ' | exact hmB1' | exact hmB2' | exact hmB3' | omega

end

end Papers.arxiv_2101_01945

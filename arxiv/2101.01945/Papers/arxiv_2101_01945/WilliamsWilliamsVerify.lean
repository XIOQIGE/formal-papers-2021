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

public import Papers.arxiv_2101_01945.WilliamsWilliamsBMM

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Williams–Williams `Triangle → BMM` Specification & Equivalence

Completes the proof of the Williams & Williams (2010) subcubic equivalence between `BMM` and
`Triangle`:
- `verifyBlockProg_spec`: exact specification and `O(b³)` step bound of the brute-force block
  verifier.
- `bmmOfTriangle_spec`: full correctness, word-boundedness, and amortized running time of
  `bmmOfTriangle T`.
- `combBMM_iff_triangle`: `ComBMMHypothesis 𝒞 ↔ TriangleHypothesis 𝒞` for any algorithm class
  `𝒞 : Set WordRAM` closed under `triangleOfBMM` and `bmmOfTriangle`.
-/

namespace Papers.arxiv_2101_01945

public section

theorem verifyBlock_idx_inj {n i₁ j₁ i₂ j₂ : ℕ} (hj1 : j₁ < n) (hj2 : j₂ < n)
    (h : i₁ * n + j₁ = i₂ * n + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hn : 0 < n := by omega
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  rw [Nat.add_comm (i₁ * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj1, Nat.zero_add,
    Nat.add_comm (i₂ * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj2, Nat.zero_add] at h1
  rw [Nat.add_comm (i₁ * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj1,
    Nat.add_comm (i₂ * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2] at h2
  exact ⟨h1, h2⟩

/-- Amortized loop invariant with monotone step-dependent word bound `B : ℕ → ℕ`. -/
theorem execFor_inv_amortized_mono (rIdx : ℕ) (run : RAMState → RAMState × ℕ × ℕ)
    (bound : ℕ) (Inv : ℕ → RAMState → Prop) (Φ : RAMState → ℕ) (A W : ℕ) (B : ℕ → ℕ)
    (hB_mono : Monotone B)
    (hstep : ∀ i < bound, ∀ st, Inv i st →
      let r := run (st.setReg rIdx i)
      Inv (i + 1) r.1 ∧ Φ st ≤ Φ r.1 ∧ r.2.1 + W * Φ st ≤ A + W * Φ r.1 ∧ r.2.2 ≤ B r.2.1)
    (st0 : RAMState) (h0 : Inv 0 st0) :
    let r := RAMProg.execFor rIdx run bound 0 st0
    Inv bound r.1 ∧ Φ st0 ≤ Φ r.1 ∧
      r.2.1 + W * Φ st0 ≤ bound * (A + 1) + W * Φ r.1 ∧ r.2.2 ≤ max bound (B r.2.1) := by
  suffices h : ∀ rem cur st, cur + rem = bound → Inv cur st →
      let r := RAMProg.execFor rIdx run rem cur st
      Inv bound r.1 ∧ Φ st ≤ Φ r.1 ∧
        r.2.1 + W * Φ st ≤ rem * (A + 1) + W * Φ r.1 ∧ r.2.2 ≤ max bound (B r.2.1) by
    exact h bound 0 st0 (Nat.zero_add bound) h0
  intro rem
  induction rem with
  | zero =>
    intro cur st hEq hInv
    rw [Nat.add_zero] at hEq; subst hEq
    exact ⟨hInv, le_rfl, by simp [RAMProg.execFor_zero],
      by simp [RAMProg.execFor_zero]⟩
  | succ rem ih =>
    intro cur st hEq hInv
    have hcur : cur < bound := by omega
    have hs := hstep cur hcur st hInv
    rcases hr1 : run (st.setReg rIdx cur) with ⟨st1, s1, m1⟩
    rw [hr1] at hs; dsimp only at hs
    rcases hs with ⟨hInv1, hPhi1, hs1, hm1⟩
    have hrem := ih (cur + 1) st1 (by omega) hInv1
    rcases hr2 : RAMProg.execFor rIdx run rem (cur + 1) st1 with ⟨st2, s2, m2⟩
    rw [hr2] at hrem; dsimp only at hrem
    rcases hrem with ⟨hInv2, hPhi2, hs2, hm2⟩
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    rw [hr1, hr2]; dsimp only
    refine ⟨hInv2, hPhi1.trans hPhi2, ?_, ?_⟩
    · have : (rem + 1) * (A + 1) = (A + 1) + rem * (A + 1) := by ring
      omega
    · refine max_le (le_max_of_le_left hcur.le) (max_le ?_ ?_)
      · exact (hm1.trans (hB_mono (by omega : s1 ≤ 1 + s1 + s2))).trans (le_max_right _ _)
      · exact hm2.trans (max_le (le_max_left _ _)
          ((hB_mono (by omega : s2 ≤ 1 + s1 + s2)).trans (le_max_right _ _)))

private def verifyInnerBody : RAMProg := RAMProg.seqList
  [ .assign 13 (.binOp .add (.binOp .mul (.reg 7) (.reg 2)) (.reg 10))
  , .assign 14 (.binOp .add (.binOp .mul (.reg 8) (.reg 2)) (.reg 11))
  , .assign 15 (.binOp .add (.binOp .mul (.reg 9) (.reg 2)) (.reg 12))
  , .ite (.binOp .and (.binOp .lt (.reg 13) (.reg 0))
      (.binOp .and (.binOp .lt (.reg 14) (.reg 0)) (.binOp .lt (.reg 15) (.reg 0))))
      (RAMProg.seqList
        [ .readIn 16 1 (.binOp .add (.binOp .mul (.reg 13) (.reg 0)) (.reg 14))
        , .readIn 17 2 (.binOp .add (.binOp .mul (.reg 14) (.reg 0)) (.reg 15))
        , .ite (.binOp .mul (.reg 16) (.reg 17))
            (.store (.lit 0)
              (.binOp .add (.binOp .mul (.reg 13) (.reg 0)) (.reg 15)) (.lit 1))
            .skip
        ]) .skip
  ]

private def verifyWLoop : RAMProg := .forRange 12 (.reg 2) verifyInnerBody

private def verifyVLoop : RAMProg := .forRange 11 (.reg 2) verifyWLoop

private def verifyBlockOk (I : BMMInst) (b p q r : ℕ)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (uLim vLim wLim : ℕ) (s0 : RAMState) : Prop :=
  (∀ reg, reg < 10 ∨ 18 ≤ reg → s0.regs reg = st.regs reg) ∧
  (∀ bank, bank ≠ 0 → ∀ a, s0.mem bank a = st.mem bank a) ∧
  (∀ a ≥ I.n * I.n, s0.mem 0 a = st.mem 0 a) ∧
  (∀ a < I.n * I.n, s0.mem 0 a = 1 ∨ s0.mem 0 a = st.mem 0 a) ∧
  (∀ a < I.n * I.n, st.mem 0 a ≠ 0 → s0.mem 0 a ≠ 0) ∧
  (∀ i j : Fin I.n,
    (s0.mem 0 (i.val * I.n + j.val) ≠ 0) ↔
      C i j = true ∨
      ∃ (u v w : Fin b) (hv : q * b + v.val < I.n),
        (u.val < uLim ∨ (u.val = uLim ∧ v.val < vLim) ∨
          (u.val = uLim ∧ v.val = vLim ∧ w.val < wLim)) ∧
        i.val = p * b + u.val ∧ j.val = r * b + w.val ∧
        I.A i ⟨q * b + v.val, hv⟩ = true ∧ I.B ⟨q * b + v.val, hv⟩ j = true)

private theorem verifyBlock_inner_step (I : BMMInst) (b s p q r : ℕ)
    (hb : 1 ≤ b) (hpb_le : p * b + b ≤ s * b) (hqb_le : q * b + b ≤ s * b)
    (hrb_le : r * b + b ≤ s * b) (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b)
    (hr7 : st.regs 7 = p) (hr8 : st.regs 8 = q) (hr9 : st.regs 9 = r)
    (u : ℕ) (hu : u < b) (v : ℕ) (hv : v < b) (w : ℕ) (hw : w < b) (s1 : RAMState)
    (hs1 : s1.regs 10 = u ∧ s1.regs 11 = v ∧ verifyBlockOk I b p q r C st u v w s1) :
    let inp := encodeBMM I
    let B := max (I.n * I.n + 20) (s * b + b + 20)
    let r1 := verifyInnerBody.exec inp (s1.setReg 12 w)
    (r1.1.regs 10 = u ∧ r1.1.regs 11 = v ∧ verifyBlockOk I b p q r C st u v (w + 1) r1.1) ∧
    r1.2.1 ≤ 34 ∧ r1.2.2 ≤ B := by
  intro inp B
  rcases hs1 with ⟨hs10, hs11, hreg, hoth, hge, h01, hmono, hcell⟩
  have hr0' : s1.regs 0 = I.n := (hreg 0 (by omega)).trans hr0
  have hr2' : s1.regs 2 = b := (hreg 2 (by omega)).trans hr2
  have hr7' : s1.regs 7 = p := (hreg 7 (by omega)).trans hr7
  have hr8' : s1.regs 8 = q := (hreg 8 (by omega)).trans hr8
  have hr9' : s1.regs 9 = r := (hreg 9 (by omega)).trans hr9
  set gi := p * b + u
  set gj := q * b + v
  set gk := r * b + w
  have hp_le : p ≤ s * b := (Nat.le_mul_of_pos_right p hb).trans (by omega)
  have hq_le : q ≤ s * b := (Nat.le_mul_of_pos_right q hb).trans (by omega)
  have hr_le : r ≤ s * b := (Nat.le_mul_of_pos_right r hb).trans (by omega)
  have hB1 : I.n * I.n + 20 ≤ B := le_max_left _ _
  have hB2 : s * b + b + 20 ≤ B := le_max_right _ _
  have hn_B : I.n ≤ B := (Nat.le_mul_self I.n).trans (by omega)
  have hgi_B : gi ≤ B := by dsimp only [gi]; omega
  have hgj_B : gj ≤ B := by dsimp only [gj]; omega
  have hgk_B : gk ≤ B := by dsimp only [gk]; omega
  dsimp [-ne_eq, verifyInnerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
    hr0', hr2', hr7', hr8', hr9', hs10, hs11]
  by_cases hlt : gi < I.n ∧ gj < I.n ∧ gk < I.n
  · rcases hlt with ⟨hgi, hgj, hgk⟩
    have hreadA : inp.read 1 (gi * I.n + gj) =
        if I.A ⟨gi, hgi⟩ ⟨gj, hgj⟩ then 1 else 0 := encodeBMM_read_A I ⟨gi, hgi⟩ ⟨gj, hgj⟩
    have hreadB : inp.read 2 (gj * I.n + gk) =
        if I.B ⟨gj, hgj⟩ ⟨gk, hgk⟩ then 1 else 0 := encodeBMM_read_B I ⟨gj, hgj⟩ ⟨gk, hgk⟩
    have hgin : gi * I.n ≤ I.n * I.n := Nat.mul_le_mul_right I.n hgi.le
    have hgjn : gj * I.n ≤ I.n * I.n := Nat.mul_le_mul_right I.n hgj.le
    have hgij : gi * I.n + gj < I.n * I.n := by
      calc gi * I.n + gj < gi * I.n + I.n := by omega
        _ = (gi + 1) * I.n := by ring
        _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n hgi
    have hgjkt : gj * I.n + gk < I.n * I.n := by
      calc gj * I.n + gk < gj * I.n + I.n := by omega
        _ = (gj + 1) * I.n := by ring
        _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n hgj
    have hgikt : gi * I.n + gk < I.n * I.n := by
      calc gi * I.n + gk < gi * I.n + I.n := by omega
        _ = (gi + 1) * I.n := by ring
        _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n hgi
    simp only [show p * b + u = gi from rfl, show q * b + v = gj from rfl,
      show r * b + w = gk from rfl, hgi, hgj, hgk, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true, and_self, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 16),
      RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 16),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 14),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 12),
      RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16),
      RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
      hr0', hreadA, hreadB]
    by_cases hAB : I.A ⟨gi, hgi⟩ ⟨gj, hgj⟩ = true ∧ I.B ⟨gj, hgj⟩ ⟨gk, hgk⟩ = true
    · rcases hAB with ⟨hA, hB⟩
      simp only [hA, hB, ↓reduceIte, Nat.mul_one, one_ne_zero, not_false_eq_true,
        RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16),
        hr0']
      refine ⟨⟨by simp [hs10], by simp [hs11],
        fun reg hreg' ↦ by
          simp [RAMState.setMem_regs,
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 17),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 16),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 15),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 14),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 13),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 12), hreg reg hreg'],
        fun bk hbk a ↦ by simp [RAMState.setMem_eq, hbk, hoth bk hbk a],
        fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ gi * I.n + gk by omega, hge a ha],
        fun a ha ↦ by
          by_cases hae : a = gi * I.n + gk
          · left; simp [RAMState.setMem_eq, hae]
          · simp [RAMState.setMem_eq, hae, h01 a ha],
        fun a ha hm ↦ by
          by_cases hae : a = gi * I.n + gk
          · simp [RAMState.setMem_eq, hae]
          · simp [RAMState.setMem_eq, hae, hmono a ha hm],
        fun i j ↦ ?_⟩, by omega, by repeat' first | apply max_le | exact hn_B | omega⟩
      by_cases hij : i.val = gi ∧ j.val = gk
      · rcases hij with ⟨hi', hj'⟩
        have hae : i.val * I.n + j.val = gi * I.n + gk := by rw [hi', hj']
        simp only [RAMState.setMem_eq, true_and, hae, ↓reduceIte, ne_eq, one_ne_zero,
          not_false_eq_true, true_iff]
        have hiEq : i = ⟨gi, hgi⟩ := Fin.ext hi'
        have hjEq : j = ⟨gk, hgk⟩ := Fin.ext hj'
        refine Or.inr ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, hgj,
          Or.inr (Or.inr ⟨rfl, rfl, Nat.lt_succ_self w⟩), hi', hj', ?_, ?_⟩
        · rw [hiEq]; exact hA
        · rw [hjEq]; exact hB
      · have hne : i.val * I.n + j.val ≠ gi * I.n + gk := fun h ↦
          hij (verifyBlock_idx_inj j.isLt hgk h)
        simp only [RAMState.setMem_eq, true_and, hne, ↓reduceIte, RAMState.setReg_mem,
          hcell i j]
        constructor
        · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
          · exact Or.inl hc
          · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩
        · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
          · exact Or.inl hc
          · by_cases hEq : u'.val = u ∧ v'.val = v ∧ w'.val = w
            · exfalso; exact hij ⟨by dsimp only [gi]; omega, by dsimp only [gk]; omega⟩
            · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩
    · have hmul0 : (if I.A ⟨gi, hgi⟩ ⟨gj, hgj⟩ then 1 else 0) *
          (if I.B ⟨gj, hgj⟩ ⟨gk, hgk⟩ then 1 else 0) = 0 := by
        by_cases hA : I.A ⟨gi, hgi⟩ ⟨gj, hgj⟩ = true <;>
          by_cases hB : I.B ⟨gj, hgj⟩ ⟨gk, hgk⟩ = true <;> simp_all
      simp only [hmul0, not_true_eq_false, ↓reduceIte]
      refine ⟨⟨by simp [hs10], by simp [hs11],
        fun reg hreg' ↦ by
          simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ 17),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 16),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 15),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 14),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 13),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 12), hreg reg hreg'],
        fun bk hbk a ↦ by simp [hoth bk hbk a],
        fun a ha ↦ by simp [hge a ha], fun a ha ↦ by simp [h01 a ha],
        fun a ha hm ↦ by simp [hmono a ha hm], fun i j ↦ ?_⟩,
        by omega, by repeat' first | apply max_le | exact hn_B | omega | (split_ifs <;> omega)⟩
      simp only [RAMState.setReg_mem, hcell i j]
      constructor
      · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
        · exact Or.inl hc
        · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩
      · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
        · exact Or.inl hc
        · by_cases hEq : u'.val = u ∧ v'.val = v ∧ w'.val = w
          · exfalso
            rcases hEq with ⟨hu', hv'', hw'⟩
            have hiEq : i = ⟨gi, hgi⟩ := Fin.ext (by dsimp only [gi]; omega)
            have hjEq : j = ⟨gk, hgk⟩ := Fin.ext (by dsimp only [gk]; omega)
            have hvEq : (⟨q * b + v'.val, hv'⟩ : Fin I.n) = ⟨gj, hgj⟩ :=
              Fin.ext (by dsimp only [gj]; omega)
            subst hiEq; subst hjEq; rw [hvEq] at h1 h2
            exact hAB ⟨h1, h2⟩
          · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩
  · have hcond0' :
        (if (if p * b + u < I.n then 1 else 0) ≠ 0 ∧
            (if (if q * b + v < I.n then 1 else 0) ≠ 0 ∧ (if r * b + w < I.n then 1 else 0) ≠ 0
              then 1 else 0) ≠ 0 then 1 else 0) = 0 := by
      by_cases h1 : p * b + u < I.n <;> by_cases h2 : q * b + v < I.n <;>
        by_cases h3 : r * b + w < I.n
      · exact absurd ⟨h1, h2, h3⟩ hlt
      all_goals simp [h1, h2, h3]
    simp only [hcond0', ne_eq, not_true_eq_false, ↓reduceIte]
    refine ⟨⟨by simp [hs10], by simp [hs11],
      fun reg hreg' ↦ by
        simp [RAMState.setReg_regs_ne _ (by omega : reg ≠ 15),
          RAMState.setReg_regs_ne _ (by omega : reg ≠ 14),
          RAMState.setReg_regs_ne _ (by omega : reg ≠ 13),
          RAMState.setReg_regs_ne _ (by omega : reg ≠ 12), hreg reg hreg'],
      fun bk hbk a ↦ by simp [hoth bk hbk a],
      fun a ha ↦ by simp [hge a ha], fun a ha ↦ by simp [h01 a ha],
      fun a ha hm ↦ by simp [hmono a ha hm], fun i j ↦ ?_⟩,
      by omega, by repeat' first | apply max_le | exact hn_B | omega | (split_ifs <;> omega)⟩
    simp only [RAMState.setReg_mem, hcell i j]
    constructor
    · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
      · exact Or.inl hc
      · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩
    · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
      · exact Or.inl hc
      · by_cases hEq : u'.val = u ∧ v'.val = v ∧ w'.val = w
        · exfalso; exact hlt ⟨by dsimp only [gi]; omega, by dsimp only [gj]; omega,
            by dsimp only [gk]; omega⟩
        · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩

private theorem verifyBlock_wLoop_spec (I : BMMInst) (b s p q r : ℕ)
    (hb : 1 ≤ b) (hpb_le : p * b + b ≤ s * b) (hqb_le : q * b + b ≤ s * b)
    (hrb_le : r * b + b ≤ s * b)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b)
    (hr7 : st.regs 7 = p) (hr8 : st.regs 8 = q) (hr9 : st.regs 9 = r)
    (u : ℕ) (hu : u < b) (v : ℕ) (hv : v < b) (s0 : RAMState)
    (h10 : s0.regs 10 = u) (h11 : s0.regs 11 = v) (hok : verifyBlockOk I b p q r C st u v 0 s0) :
    let inp := encodeBMM I
    let B := max (I.n * I.n + 20) (s * b + b + 20)
    let res := verifyWLoop.exec inp s0
    res.1.regs 10 = u ∧ verifyBlockOk I b p q r C st u (v + 1) 0 res.1 ∧
    res.2.1 ≤ 35 * b + 2 ∧ res.2.2 ≤ B := by
  intro inp B
  let InvW : ℕ → RAMState → Prop := fun w s1 ↦
    s1.regs 10 = u ∧ s1.regs 11 = v ∧ verifyBlockOk I b p q r C st u v w s1
  have hIn := RAMProg.execFor_inv 12 (verifyInnerBody.exec inp) b InvW (fun _ ↦ 34) B
    (fun w hw s1 hs1 ↦ verifyBlock_inner_step I b s p q r hb hpb_le hqb_le hrb_le C st
      hr0 hr2 hr7 hr8 hr9 u hu v hv w hw s1 hs1)
    s0 ⟨h10, h11, hok⟩
  rcases hpIn : RAMProg.execFor 12 (verifyInnerBody.exec inp) b 0 s0 with ⟨sF, sS, mS⟩
  rw [hpIn] at hIn; dsimp only at hIn
  rcases hIn with ⟨⟨hF10, _, hF_reg, hF_oth, hF_ge, hF_01, hF_mono, hF_cell⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  have hr2_0 : s0.regs 2 = b := (hok.1 2 (by omega)).trans hr2
  dsimp [-ne_eq, verifyWLoop, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [hr2_0, hpIn]; dsimp only
  have hb_B : b ≤ B := by have : s * b + b + 20 ≤ B := le_max_right _ _; omega
  refine ⟨hF10, ⟨hF_reg, hF_oth, hF_ge, hF_01, hF_mono, fun i j ↦ ?_⟩, by omega,
    max_le (by omega) (hmS.trans (max_le (by omega) le_rfl))⟩
  rw [hF_cell i j]
  constructor
  · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩
  · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨u', v', w', hv', by have := w'.isLt; omega, hi', hj', h1, h2⟩

private theorem verifyBlock_vLoop_spec (I : BMMInst) (b s p q r : ℕ)
    (hb : 1 ≤ b) (hpb_le : p * b + b ≤ s * b) (hqb_le : q * b + b ≤ s * b)
    (hrb_le : r * b + b ≤ s * b)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b)
    (hr7 : st.regs 7 = p) (hr8 : st.regs 8 = q) (hr9 : st.regs 9 = r)
    (u : ℕ) (hu : u < b) (s0 : RAMState)
    (h10 : s0.regs 10 = u) (hok : verifyBlockOk I b p q r C st u 0 0 s0) :
    let inp := encodeBMM I
    let B := max (I.n * I.n + 20) (s * b + b + 20)
    let res := verifyVLoop.exec inp s0
    verifyBlockOk I b p q r C st (u + 1) 0 0 res.1 ∧ res.2.1 ≤ 36 * b * b + 3 * b + 2 ∧
    res.2.2 ≤ B := by
  intro inp B
  let InvV : ℕ → RAMState → Prop := fun v s1 ↦
    s1.regs 10 = u ∧ verifyBlockOk I b p q r C st u v 0 s1
  have hMid := RAMProg.execFor_inv 11 (verifyWLoop.exec inp) b InvV (fun _ ↦ 35 * b + 2) B
    (fun v hv s1 hs1 ↦ by
      have h10' : (s1.setReg 11 v).regs 10 = u := by
        rw [RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 11)]; exact hs1.1
      have hok' : verifyBlockOk I b p q r C st u v 0 (s1.setReg 11 v) :=
        ⟨fun reg hreg' ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hs1.2.1 reg hreg',
          hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2⟩
      have hw := verifyBlock_wLoop_spec I b s p q r hb hpb_le hqb_le hrb_le C st
        hr0 hr2 hr7 hr8 hr9 u hu v hv (s1.setReg 11 v) h10' (by simp) hok'
      exact ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1, hw.2.2.2⟩)
    s0 ⟨h10, hok⟩
  rcases hpM : RAMProg.execFor 11 (verifyWLoop.exec inp) b 0 s0 with ⟨sF, sS, mS⟩
  rw [hpM] at hMid; dsimp only at hMid
  rcases hMid with ⟨⟨_, hF_reg, hF_oth, hF_ge, hF_01, hF_mono, hF_cell⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  have hr2_0 : s0.regs 2 = b := (hok.1 2 (by omega)).trans hr2
  dsimp [-ne_eq, verifyVLoop, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [hr2_0, hpM]; dsimp only
  have hs_eq : 1 + (b + b * (35 * b + 2)) ≤ 36 * b * b + 3 * b + 2 := by
    clear * - hb; nlinarith
  have hb_B : b ≤ B := by have : s * b + b + 20 ≤ B := le_max_right _ _; omega
  refine ⟨⟨hF_reg, hF_oth, hF_ge, hF_01, hF_mono, fun i j ↦ ?_⟩, by omega,
    max_le (by omega) (hmS.trans (max_le (by omega) le_rfl))⟩
  rw [hF_cell i j]
  constructor
  · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨u', v', w', hv', by omega, hi', hj', h1, h2⟩
  · rintro (hc | ⟨u', v', w', hv', hord, hi', hj', h1, h2⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨u', v', w', hv', by have := v'.isLt; omega, hi', hj', h1, h2⟩

/-- Exact specification of `verifyBlockProg`: in `O(b³)` steps, sets `mem 0 (i * n + j) := 1` for
all `(i, j)` with a witness `(p*b+u, q*b+v, r*b+w)` in block `(p, q, r)`, preserving all existing
nonzero entries in bank `0`, all other banks, and all registers `< 10` or `≥ 18`. -/
theorem verifyBlockProg_spec (I : BMMInst) (b s p q r : ℕ)
    (hb : 1 ≤ b) (_hs : s = (I.n + b - 1) / b)
    (hp : p < s) (hq : q < s) (hr : r < s)
    (C : Fin I.n → Fin I.n → Bool) (st : RAMState)
    (hr0 : st.regs 0 = I.n) (hr2 : st.regs 2 = b)
    (hr7 : st.regs 7 = p) (hr8 : st.regs 8 = q) (hr9 : st.regs 9 = r)
    (hC : ∀ i j : Fin I.n, (st.mem 0 (i.val * I.n + j.val) ≠ 0) ↔ C i j = true) :
    let inp := encodeBMM I
    let res := verifyBlockProg.exec inp st
    (∀ reg, reg < 10 ∨ 18 ≤ reg → res.1.regs reg = st.regs reg) ∧
    (∀ bank, bank ≠ 0 → ∀ a, res.1.mem bank a = st.mem bank a) ∧
    (∀ a ≥ I.n * I.n, res.1.mem 0 a = st.mem 0 a) ∧
    (∀ a < I.n * I.n, res.1.mem 0 a = 1 ∨ res.1.mem 0 a = st.mem 0 a) ∧
    (∀ a < I.n * I.n, st.mem 0 a ≠ 0 → res.1.mem 0 a ≠ 0) ∧
    (∀ i j : Fin I.n,
      (res.1.mem 0 (i.val * I.n + j.val) ≠ 0) ↔
        C i j = true ∨
        ∃ (u v w : Fin b) (hv : q * b + v.val < I.n),
          i.val = p * b + u.val ∧ j.val = r * b + w.val ∧
          I.A i ⟨q * b + v.val, hv⟩ = true ∧ I.B ⟨q * b + v.val, hv⟩ j = true) ∧
    res.2.1 ≤ 40 * b * b * b + 10 ∧
    res.2.2 ≤ max (I.n * I.n + 20) (s * b + b + 20) := by
  intro inp
  set B := max (I.n * I.n + 20) (s * b + b + 20)
  have hB2 : s * b + b + 20 ≤ B := le_max_right _ _
  have hpb_le : p * b + b ≤ s * b := by
    have : (p + 1) * b ≤ s * b := Nat.mul_le_mul_right b hp; linarith
  have hqb_le : q * b + b ≤ s * b := by
    have : (q + 1) * b ≤ s * b := Nat.mul_le_mul_right b hq; linarith
  have hrb_le : r * b + b ≤ s * b := by
    have : (r + 1) * b ≤ s * b := Nat.mul_le_mul_right b hr; linarith
  have hInit : verifyBlockOk I b p q r C st 0 0 0 st :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ Or.inr rfl, fun _ _ h ↦ h,
      fun i j ↦ by
        constructor
        · exact fun h ↦ Or.inl ((hC i j).mp h)
        · rintro (hc | ⟨u', v', w', _, hord, _⟩)
          · exact (hC i j).mpr hc
          · omega⟩
  have hOut := RAMProg.execFor_inv 10 (verifyVLoop.exec inp) b
    (fun u s0 ↦ verifyBlockOk I b p q r C st u 0 0 s0) (fun _ ↦ 36 * b * b + 3 * b + 2) B
    (fun u hu s0 hs0 ↦ by
      have hok' : verifyBlockOk I b p q r C st u 0 0 (s0.setReg 10 u) :=
        ⟨fun reg hreg' ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hs0.1 reg hreg',
          hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2⟩
      exact verifyBlock_vLoop_spec I b s p q r hb hpb_le hqb_le hrb_le C st
        hr0 hr2 hr7 hr8 hr9 u hu (s0.setReg 10 u) (by simp) hok')
    st hInit
  rcases hpO : RAMProg.execFor 10 (verifyVLoop.exec inp) b 0 st with ⟨sF, sS, mS⟩
  rw [hpO] at hOut; dsimp only at hOut
  rcases hOut with ⟨⟨hF_reg, hF_oth, hF_ge, hF_01, hF_mono, hF_cell⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  have hprog : verifyBlockProg.exec inp st = (sF, 1 + sS, max b mS) := by
    change (RAMProg.forRange 10 (.reg 2) verifyVLoop).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hr2, hpO]
  rw [hprog]; dsimp only
  have hstep_le : 1 + sS ≤ 40 * b * b * b + 10 := by
    clear * - hb hsS
    have hb2 : b ≤ b * b := Nat.le_mul_self b
    have hb3 : b * b ≤ b * b * b := by
      calc b * b = b * b * 1 := by ring
        _ ≤ b * b * b := Nat.mul_le_mul_left (b * b) hb
    have hcalc : b + b * (36 * b * b + 3 * b + 2) = 36 * b * b * b + 3 * b * b + 3 * b := by ring
    nlinarith
  refine ⟨hF_reg, hF_oth, hF_ge, hF_01, hF_mono, fun i j ↦ ?_, hstep_le,
    max_le (by omega) (hmS.trans (max_le (by omega) le_rfl))⟩
  rw [hF_cell i j]
  constructor
  · rintro (hc | ⟨u', v', w', hv', _, hi', hj', h1, h2⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨u', v', w', hv', hi', hj', h1, h2⟩
  · rintro (hc | ⟨u', v', w', hv', hi', hj', h1, h2⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨u', v', w', hv', Or.inl u'.isLt, hi', hj', h1, h2⟩

/-- Helper lemma: the `whileFuel` loop computing `b = ⌈n^{1/4}⌉` in `bmmOfTriangle`. -/
theorem whileRoot4_spec (inp : RAMInput) (n : ℕ) (st0 : RAMState)
    (hr0 : st0.regs 0 = n) (hr2 : st0.regs 2 = 0) :
    let cond := RAMExpr.binOp .lt
      (.binOp .mul (.binOp .mul (.reg 2) (.reg 2)) (.binOp .mul (.reg 2) (.reg 2))) (.reg 0)
    let body := RAMProg.assign 2 (.binOp .add (.reg 2) (.lit 1))
    let r := (RAMProg.whileFuel (.reg 0) cond body).exec inp st0
    let b := r.1.regs 2
    r.1.regs 0 = n ∧ (∀ reg, reg ≠ 2 → r.1.regs reg = st0.regs reg) ∧ r.1.mem = st0.mem ∧
    (n = 0 → b = 0) ∧
    (0 < n → 1 ≤ b ∧ b ≤ n ∧ (b - 1) ^ 4 < n ∧ n ≤ b ^ 4) ∧
    r.2.1 ≤ 10 * b + 10 ∧ r.2.2 ≤ 16 * n + 20 := by
  intro cond body
  -- Direct induction on fuel `f` starting from state with `regs 2 = cur` and `cur + f = n`
  have hloop : ∀ (f cur : ℕ) (st : RAMState),
      cur + f = n → st.regs 0 = n → st.regs 2 = cur →
      (∀ k < cur, k ^ 4 < n) →
      let r := RAMProg.execWhile cond inp (body.exec inp) f st
      let b := r.1.regs 2
      r.1.regs 0 = n ∧ (∀ reg, reg ≠ 2 → r.1.regs reg = st.regs reg) ∧ r.1.mem = st.mem ∧
      cur ≤ b ∧ b ≤ n ∧ (∀ k < b, k ^ 4 < n) ∧ n ≤ b ^ 4 ∧
      r.2.1 ≤ 10 * (b - cur) + 7 ∧ r.2.2 ≤ 16 * n + 20 := by
    intro f
    induction f with
    | zero =>
      intro cur st hEq h0 h2 hlt
      have hcn : cur = n := by omega
      have hn4 : n ≤ n ^ 4 := by
        rcases eq_or_ne n 0 with rfl | hnp
        · simp
        · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hnp
          have h2' : n ≤ n * n := Nat.le_mul_self n
          have h3 : n * n ≤ n ^ 4 := by
            have : n ^ 4 = (n * n) * (n * n) := by ring
            rw [this]; exact Nat.le_mul_self (n * n)
          omega
      refine ⟨h0, fun _ _ ↦ rfl, rfl, by simp [RAMProg.execWhile_zero, h2],
        by simp [RAMProg.execWhile_zero, h2, hcn],
          by simpa [RAMProg.execWhile_zero,
          RAMProg.execWhile_succ, h2] using hlt,
        by simpa [RAMProg.execWhile_zero, RAMProg.execWhile_succ, h2, hcn] using hn4,
          by simp [RAMProg.execWhile_zero],
        by simp [RAMProg.execWhile_zero]⟩
    | succ f ih =>
      intro cur st hEq h0 h2 hlt
      have hcur_pow : cur * cur * (cur * cur) = cur ^ 4 := by ring
      have heval : cond.eval inp st.regs = if cur ^ 4 < n then 1 else 0 := by
        simp [cond, h0, h2, hcur_pow]
      have hmax_cur : cond.maxVal inp st.regs ≤ 16 * n + 20 := by
        have hc4 : cur ^ 4 ≤ 16 * n + 20 := by
          rcases eq_or_ne cur 0 with rfl | hc0
          · norm_num
          · rcases eq_or_ne cur 1 with rfl | hc1
            · norm_num
            · have hprev := hlt (cur - 1) (by omega)
              have h2c : cur ≤ 2 * (cur - 1) := by omega
              have hpow : cur ^ 4 ≤ (2 * (cur - 1)) ^ 4 := Nat.pow_le_pow_left h2c 4
              have h16 : (2 * (cur - 1)) ^ 4 = 16 * (cur - 1) ^ 4 := by ring
              omega
        have hc2 : cur * cur ≤ cur ^ 4 := by
          have : cur ^ 4 = (cur * cur) * (cur * cur) := by ring
          rw [this]; exact Nat.le_mul_self _
        have hc1 : cur ≤ cur * cur := Nat.le_mul_self cur
        dsimp [-ne_eq, cond]
        rw [h0, h2, hcur_pow]
        repeat' first | apply max_le | omega | (split_ifs <;> omega)
      by_cases hlt4 : cur ^ 4 < n
      · have hstep_body : body.exec inp st =
            (st.setReg 2 (cur + 1), 2, max (cur + 1) (max cur 1)) := by
          simp [body, h2]
        have hnext := ih (cur + 1) (st.setReg 2 (cur + 1)) (by omega)
          (by rw [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2)]; exact h0)
          (by simp)
          (fun k hk ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
            · exact hlt k h1
            · exact hlt4)
        rcases hrN : RAMProg.execWhile cond inp (body.exec inp) f (st.setReg 2 (cur + 1)) with
          ⟨sF, sN, mN⟩
        rw [hrN] at hnext; dsimp only at hnext
        rcases hnext with ⟨hF0, hFreg, hFmem, hFge, hFle, hFlt, hF4, hsN, hmN⟩
        dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
        rw [heval]; simp only [hlt4, ↓reduceIte, one_ne_zero]
        rw [hstep_body]; dsimp only; rw [hrN]; dsimp only
        have hops : cond.ops = 4 := rfl
        refine ⟨hF0, fun reg hreg ↦ (hFreg reg hreg).trans (RAMState.setReg_regs_ne _ hreg _),
          hFmem, by omega, hFle, hFlt, hF4, by omega, ?_⟩
        exact max_le hmax_cur (max_le (max_le (by omega) (max_le (by omega) (by omega))) hmN)
      · dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
        rw [heval]; simp only [hlt4, ↓reduceIte]
        have hops : cond.ops = 4 := rfl
        refine ⟨h0, fun _ _ ↦ trivial, trivial, by rw [h2], by rw [h2]; omega,
          by rw [h2]; exact hlt, by rw [h2]; omega, by omega, hmax_cur⟩
  have h0 := hloop n 0 st0 (Nat.zero_add n) hr0 hr2 (fun _ h ↦ by omega)
  rcases hrW : RAMProg.execWhile cond inp (body.exec inp) n st0 with ⟨sF, sW, mW⟩
  rw [hrW] at h0; dsimp only at h0
  rcases h0 with ⟨hF0, hFreg, hFmem, _, hFle, hFlt, hF4, hsW, hmW⟩
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [hr0, hrW]; dsimp only
  refine ⟨hF0, hFreg, hFmem, fun hn0 ↦ by omega, fun hn ↦ ?_, by omega, max_le (by omega) hmW⟩
  have hpos2 : 1 ≤ sF.regs 2 := by
    rcases eq_or_ne (sF.regs 2) 0 with h0 | hne
    · simp [h0] at hF4; omega
    · omega
  exact ⟨hpos2, hFle, hFlt (sF.regs 2 - 1) (by omega), hF4⟩

end

end Papers.arxiv_2101_01945

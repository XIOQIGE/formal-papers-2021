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

public import Papers.arxiv_2101_01945.WilliamsWilliamsVerify

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Williams–Williams `Triangle → BMM` Main Specification

Proves `bmmOfTriangle_spec`: full correctness, word-boundedness, and amortized running time of
`bmmOfTriangle T` reducing `BMM` to `Triangle`.
-/

namespace Papers.arxiv_2101_01945

public section

private theorem nat_pair_mono_left {a₁ a₂ c : ℕ} (h : a₁ ≤ a₂) :
    Nat.pair a₁ c ≤ Nat.pair a₂ c := by
  unfold Nat.pair
  split_ifs with h1 h2 h2
  · have hsq : a₁ * a₁ ≤ a₂ * a₂ := Nat.mul_le_mul h h
    omega
  · have hsq : c * c ≤ a₂ * a₂ := Nat.mul_le_mul (by omega) (by omega)
    omega
  · omega
  · have hsq : a₁ * a₁ ≤ a₂ * a₂ := Nat.mul_le_mul h h
    omega

private def bmmTriPhi (n : ℕ) (st : RAMState) : ℕ :=
  ((Finset.range (n * n)).filter (fun a ↦ st.mem 0 a ≠ 0)).card

private theorem bmmTriPhi_le (n : ℕ) (st : RAMState) : bmmTriPhi n st ≤ n * n :=
  (Finset.card_filter_le _ _).trans (by simp)

private def bmmTriLenRegFn (bk : ℕ) : ℕ :=
  if bk = 0 then 6 else if bk = 1 then 5 else 18

private def bmmTriInBankRegFn (bk : ℕ) : ℕ :=
  if bk = 0 then 19 else if bk = 1 then 20 else 21

private def bmmTriInBankExprFn (bk : ℕ) : RAMExpr :=
  if bk = 0 then .reg 19 else if bk = 1 then .reg 20 else .reg 21

private theorem bmmTriInBankExprFn_eq :
    bmmTriInBankExprFn = fun bk ↦ .reg (bmmTriInBankRegFn bk) := by
  funext bk; dsimp only [bmmTriInBankExprFn, bmmTriInBankRegFn]; split_ifs <;> rfl

private def bmmTriEmbT (T : WordRAM) : RAMProg :=
  T.prog.embedSub 30 (.reg 22) bmmTriLenRegFn bmmTriInBankExprFn

private def bmmTriRBody (T : WordRAM) : RAMProg :=
  RAMProg.seqList
    [ fillTripartiteProg
    , RAMProg.resetRegs 30 T.prog.regBound
    , bmmTriEmbT T
    , .load 23 (.binOp .pair (.reg 22) (.lit (T.outBank 0))) (.lit 0)
    , .assign 22 (.binOp .add (.reg 22) (.lit 1))
    , .ite (.binOp .eq (.reg 23) (.lit 1)) verifyBlockProg .skip
    ]

private def bmmTriRLoop (T : WordRAM) : RAMProg := .forRange 9 (.reg 3) (bmmTriRBody T)
private def bmmTriQLoop (T : WordRAM) : RAMProg := .forRange 8 (.reg 3) (bmmTriRLoop T)
private def bmmTriPLoop (T : WordRAM) : RAMProg := .forRange 7 (.reg 3) (bmmTriQLoop T)

private def bmmTriOk (I : BMMInst) (b s pLim qLim rLim sliceVal : ℕ) (st : RAMState) : Prop :=
  st.regs 0 = I.n ∧ st.regs 1 = I.n * I.n ∧ st.regs 2 = b ∧ st.regs 3 = s ∧
  st.regs 4 = 3 * b ∧ st.regs 5 = (3 * b) * (3 * b) ∧ st.regs 6 = 1 ∧
  st.regs 18 = 0 ∧ st.regs 19 = 10 ∧ st.regs 20 = 11 ∧ st.regs 21 = 12 ∧
  st.regs 22 = sliceVal ∧
  st.mem 10 0 = 3 * b ∧ (∀ a ≥ 1, st.mem 10 a = 0) ∧
  (∀ a ≥ (3 * b) * (3 * b), st.mem 11 a = 0) ∧
  (∀ a, st.mem 12 a = 0) ∧
  (∀ sl ≥ sliceVal, ∀ bk a, st.mem (Nat.pair sl bk) a = 0) ∧
  (∀ a < I.n * I.n, st.mem 0 a = 0 ∨ st.mem 0 a = 1) ∧
  (∀ i j : Fin I.n,
    (st.mem 0 (i.val * I.n + j.val) ≠ 0 → I.prodProp i j) ∧
    (∀ p' q' r' : ℕ, p' < s → q' < s → r' < s →
      (p' < pLim ∨ (p' = pLim ∧ q' < qLim) ∨ (p' = pLim ∧ q' = qLim ∧ r' < rLim)) →
      ∀ (u v w : Fin b) (hv : q' * b + v.val < I.n),
        i.val = p' * b + u.val → j.val = r' * b + w.val →
        I.A i ⟨q' * b + v.val, hv⟩ = true → I.B ⟨q' * b + v.val, hv⟩ j = true →
        st.mem 0 (i.val * I.n + j.val) ≠ 0))

private def bmmTriBBase (n b s : ℕ) : ℕ :=
  max (n * n + 9 * b * b + 20) (max (s * b + b + 20) (20 + s ^ 3 + 2))

private def bmmTriBAll (T : WordRAM) (n b s t : ℕ) : ℕ :=
  max (bmmTriBBase n b s) (max
    ((max (max (20 + s ^ 3) (((9 * b * b + 3 * b + 4) + t + 2) ^ T.wExp))
      ((9 * b * b + 3 * b + 4) + 1) + 2) ^ 2)
    (max (Nat.pair (20 + s ^ 3) (T.outBank 0))
      (max (30 + T.prog.regBound) (16 * n + 20))))

private theorem bmmTriBAll_mono (T : WordRAM) (n b s : ℕ) :
    Monotone (bmmTriBAll T n b s) := by
  intro t₁ t₂ ht
  dsimp only [bmmTriBAll]
  apply max_le_max le_rfl
  apply max_le_max _ le_rfl
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply max_le_max _ le_rfl
  apply max_le_max le_rfl
  exact Nat.pow_le_pow_left (by omega) T.wExp

private def bmmTriAIter (T : WordRAM) (b Tbound : ℕ) : ℕ :=
  150 * b * b + 2 * T.prog.regBound + 3 * Tbound + 50

private def bmmTriWIter (b : ℕ) : ℕ := 40 * b * b * b + 10

private theorem bmmTri_rStep_iteV (I : BMMInst) (b s p q r sl outBit : ℕ)
    (hb1 : 1 ≤ b) (hs_def : s = (I.n + b - 1) / b)
    (hp : p < s) (hq : q < s) (hr : r < s)
    (st0 stF stE : RAMState)
    (h7 : st0.regs 7 = p) (h8 : st0.regs 8 = q)
    (htri : bmmTriOk I b s p q r sl st0)
    (C : Fin I.n → Fin I.n → Bool)
    (hC_A : ∀ i j : Fin I.n, (st0.mem 0 (i.val * I.n + j.val) ≠ 0) ↔ C i j = true)
    (hF_oth : ∀ bk, bk ≠ 11 → ∀ a, stF.mem bk a = st0.mem bk a)
    (hF_b11ge : ∀ a, (3 * b) * (3 * b) ≤ a → stF.mem 11 a = st0.mem 11 a)
    (stM : RAMState) (hstM_eq : stM = (stE.setReg 23 outBit).setReg 22 (sl + 1))
    (hM_reg_lt : ∀ reg < 10, stM.regs reg = (st0.setReg 9 r).regs reg)
    (hM_reg_mid : ∀ reg, 18 ≤ reg → reg < 22 → stM.regs reg = (st0.setReg 9 r).regs reg)
    (hM_lowMem : ∀ bk < 400, ∀ a, stM.mem bk a = stF.mem bk a)
    (hM_sl : ∀ sl' ≥ sl + 1, ∀ bk a, stM.mem (Nat.pair sl' bk) a = 0)
    (hM_b0 : ∀ a, stM.mem 0 a = st0.mem 0 a)
    (hpair_ge400 : ∀ sl' ≥ sl, ∀ bk', 400 ≤ Nat.pair sl' bk')
    (hT_outVal : (outBit = 1) ↔ (blockTripartiteGraph I C b p q r).HasTriangle) :
    let res := (RAMProg.ite (.binOp .eq (.reg 23) (.lit 1)) verifyBlockProg .skip).exec
      (encodeBMM I) stM
    res.1.regs 7 = p ∧ res.1.regs 8 = q ∧
    bmmTriOk I b s p q (r + 1) (sl + 1) res.1 ∧
    bmmTriPhi I.n st0 ≤ bmmTriPhi I.n res.1 ∧
    res.2.1 + bmmTriWIter b * bmmTriPhi I.n st0 ≤ 2 + bmmTriWIter b * bmmTriPhi I.n res.1 ∧
    res.2.2 ≤ max (bmmTriBBase I.n b s) outBit := by
  rcases htri with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr18, hr19, hr20, hr21, _,
    hm10_0, hm10_ge, hm11_ge, hm12, _, h01, hsound⟩
  set stA := st0.setReg 9 r
  set G := blockTripartiteGraph I C b p q r
  set W_iter := bmmTriWIter b
  set B_base := bmmTriBBase I.n b s
  have hPhi_M : bmmTriPhi I.n stM = bmmTriPhi I.n st0 := by simp only [bmmTriPhi, hM_b0]
  let iteV := RAMProg.ite (.binOp .eq (.reg 23) (.lit 1)) verifyBlockProg .skip
  rcases hpV_eq : iteV.exec (encodeBMM I) stM with ⟨stV, sV, mV⟩
  have hpV : iteV.exec (encodeBMM I) stM = (stV, sV, mV) := hpV_eq
  by_cases hout : outBit ≠ 1
  · have hnoTri : ¬ G.HasTriangle := fun ht ↦ hout (hT_outVal.mpr ht)
    have hite_eq : iteV.exec (encodeBMM I) stM = (stM, 2, max 0 (max outBit 1)) := by
      dsimp [-ne_eq, iteV, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hstM_eq, RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 22),
        RAMState.setReg_regs_self, show ¬(outBit = 1) from hout, ↓reduceIte, ne_eq,
        not_true_eq_false, Nat.max_zero]
    rw [hite_eq] at hpV
    rcases Prod.mk.inj hpV with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    refine ⟨(hM_reg_lt 7 (by omega)).trans (by simp [stA, h7]),
      (hM_reg_lt 8 (by omega)).trans (by simp [stA, h8]),
      ⟨(hM_reg_lt 0 (by omega)).trans (by simp [stA, hr0]),
       (hM_reg_lt 1 (by omega)).trans (by simp [stA, hr1]),
       (hM_reg_lt 2 (by omega)).trans (by simp [stA, hr2]),
       (hM_reg_lt 3 (by omega)).trans (by simp [stA, hr3]),
       (hM_reg_lt 4 (by omega)).trans (by simp [stA, hr4]),
       (hM_reg_lt 5 (by omega)).trans (by simp [stA, hr5]),
       (hM_reg_lt 6 (by omega)).trans (by simp [stA, hr6]),
       (hM_reg_mid 18 (by omega) (by omega)).trans (by simp [stA, hr18]),
       (hM_reg_mid 19 (by omega) (by omega)).trans (by simp [stA, hr19]),
       (hM_reg_mid 20 (by omega) (by omega)).trans (by simp [stA, hr20]),
       (hM_reg_mid 21 (by omega) (by omega)).trans (by simp [stA, hr21]),
       by simp [hstM_eq],
       by rw [hM_lowMem 10 (by omega) 0, hF_oth 10 (by decide) 0]; exact hm10_0,
       fun a ha ↦ by rw [hM_lowMem 10 (by omega) a, hF_oth 10 (by decide) a]; exact hm10_ge a ha,
       fun a ha ↦ by rw [hM_lowMem 11 (by omega) a, hF_b11ge a ha]; exact hm11_ge a ha,
       fun a ↦ by rw [hM_lowMem 12 (by omega) a, hF_oth 12 (by decide) a]; exact hm12 a,
       hM_sl, fun a ha ↦ by rw [hM_b0 a]; exact h01 a ha,
       fun i j ↦ ⟨fun hnz ↦ (hsound i j).1 (by rwa [hM_b0] at hnz),
         fun p' q' r' hp' hq' hr' hord u v w hv hi' hj' hA hB ↦ by
           rw [hM_b0]
           by_cases hEq : p' = p ∧ q' = q ∧ r' = r
           · rcases hEq with ⟨rfl, rfl, rfl⟩
             by_contra h0
             have hCfalse : C i j = false :=
               Bool.eq_false_iff.mpr (fun hct ↦ ((hC_A i j).mpr hct) h0)
             apply hnoTri
             rw [blockTripartiteGraph_hasTriangle_iff]
             refine ⟨u, v, w, by omega, hv, by omega, ?_, ?_, ?_⟩
             · have hiF : (⟨p' * b + u.val, by omega⟩ : Fin I.n) = i := Fin.ext hi'.symm
               rw [hiF]; exact hA
             · have hjF : (⟨r' * b + w.val, by omega⟩ : Fin I.n) = j := Fin.ext hj'.symm
               rw [hjF]; exact hB
             · have hiF : (⟨p' * b + u.val, by omega⟩ : Fin I.n) = i := Fin.ext hi'.symm
               have hjF : (⟨r' * b + w.val, by omega⟩ : Fin I.n) = j := Fin.ext hj'.symm
               rw [hiF, hjF]; exact hCfalse
           · exact (hsound i j).2 p' q' r' hp' hq' hr' (by omega) u v w hv hi' hj' hA hB⟩⟩,
      by rw [hPhi_M], by rw [hPhi_M],
      max_le (Nat.zero_le _) (max_le (le_max_right _ _)
        ((by omega : 1 ≤ I.n * I.n + 9 * b * b + 20).trans
          ((le_max_left _ _).trans (le_max_left _ _))))⟩
  · push Not at hout
    have hTri : G.HasTriangle := hT_outVal.mp hout
    have hC_M : ∀ i j : Fin I.n, (stM.mem 0 (i.val * I.n + j.val) ≠ 0) ↔ C i j = true :=
      fun i j ↦ by rw [hM_b0]; exact hC_A i j
    have hVer := verifyBlockProg_spec I b s p q r hb1 hs_def hp hq hr C stM
      ((hM_reg_lt 0 (by omega)).trans (by simp [stA, hr0]))
      ((hM_reg_lt 2 (by omega)).trans (by simp [stA, hr2]))
      ((hM_reg_lt 7 (by omega)).trans (by simp [stA, h7]))
      ((hM_reg_lt 8 (by omega)).trans (by simp [stA, h8]))
      ((hM_reg_lt 9 (by omega)).trans (by simp [stA])) hC_M
    obtain ⟨stV', sV', mV', hpVer_eq⟩ : ∃ stV' sV' mV',
        verifyBlockProg.exec (encodeBMM I) stM = (stV', sV', mV') := ⟨_, _, _, rfl⟩
    dsimp only at hVer
    rw [hpVer_eq] at hVer; dsimp only at hVer
    rcases hVer with ⟨hV_reg, hV_oth, _, hV_01, hV_mono, hV_cell, hsV', hmV'⟩
    have hite_eq : iteV.exec (encodeBMM I) stM =
        (stV', 2 + sV', max (max 1 (max outBit 1)) mV') := by
      dsimp [-ne_eq, iteV, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hstM_eq, RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 22),
        RAMState.setReg_regs_self, hout, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      rw [show (stE.setReg 23 1).setReg 22 (sl + 1) = stM from by rw [hstM_eq, hout], hpVer_eq]
    rw [hite_eq] at hpV
    rcases Prod.mk.inj hpV with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have hPhi_inc : bmmTriPhi I.n st0 + 1 ≤ bmmTriPhi I.n stV' := by
      rw [← hPhi_M]
      obtain ⟨u0, v0, w0, hu0, hv0, hw0, hA0, hB0, hC0⟩ :=
        (blockTripartiteGraph_hasTriangle_iff I C b p q r).mp hTri
      set idx0 := (p * b + u0.val) * I.n + (r * b + w0.val)
      have hidx0_lt : idx0 < I.n * I.n := by
        calc idx0 < (p * b + u0.val) * I.n + I.n := by omega
          _ = (p * b + u0.val + 1) * I.n := by ring
          _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n hu0
      have hnotMem : idx0 ∉ (Finset.range (I.n * I.n)).filter (fun a ↦ stM.mem 0 a ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not]
        intro _; by_contra hnz
        have := (hC_M ⟨p * b + u0.val, hu0⟩ ⟨r * b + w0.val, hw0⟩).mp hnz
        rw [hC0] at this; simp at this
      have hMem : idx0 ∈ (Finset.range (I.n * I.n)).filter (fun a ↦ stV'.mem 0 a ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hidx0_lt, (hV_cell ⟨p * b + u0.val, hu0⟩ ⟨r * b + w0.val, hw0⟩).mpr
          (Or.inr ⟨u0, v0, w0, hv0, rfl, rfl, hA0, hB0⟩)⟩
      have hsub : (Finset.range (I.n * I.n)).filter (fun a ↦ stM.mem 0 a ≠ 0) ⊂
          (Finset.range (I.n * I.n)).filter (fun a ↦ stV'.mem 0 a ≠ 0) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨idx0, hMem, hnotMem⟩
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
          exact ⟨ha.1, hV_mono a ha.1 ha.2⟩
      exact Finset.card_lt_card hsub
    refine ⟨(hV_reg 7 (Or.inl (by omega))).trans
        ((hM_reg_lt 7 (by omega)).trans (by simp [stA, h7])),
      (hV_reg 8 (Or.inl (by omega))).trans ((hM_reg_lt 8 (by omega)).trans (by simp [stA, h8])),
      ⟨(hV_reg 0 (Or.inl (by omega))).trans ((hM_reg_lt 0 (by omega)).trans (by simp [stA, hr0])),
       (hV_reg 1 (Or.inl (by omega))).trans ((hM_reg_lt 1 (by omega)).trans (by simp [stA, hr1])),
       (hV_reg 2 (Or.inl (by omega))).trans ((hM_reg_lt 2 (by omega)).trans (by simp [stA, hr2])),
       (hV_reg 3 (Or.inl (by omega))).trans ((hM_reg_lt 3 (by omega)).trans (by simp [stA, hr3])),
       (hV_reg 4 (Or.inl (by omega))).trans ((hM_reg_lt 4 (by omega)).trans (by simp [stA, hr4])),
       (hV_reg 5 (Or.inl (by omega))).trans ((hM_reg_lt 5 (by omega)).trans (by simp [stA, hr5])),
       (hV_reg 6 (Or.inl (by omega))).trans ((hM_reg_lt 6 (by omega)).trans (by simp [stA, hr6])),
       (hV_reg 18 (Or.inr le_rfl)).trans
         ((hM_reg_mid 18 le_rfl (by omega)).trans (by simp [stA, hr18])),
       (hV_reg 19 (Or.inr (by omega))).trans
         ((hM_reg_mid 19 (by omega) (by omega)).trans (by simp [stA, hr19])),
       (hV_reg 20 (Or.inr (by omega))).trans
         ((hM_reg_mid 20 (by omega) (by omega)).trans (by simp [stA, hr20])),
       (hV_reg 21 (Or.inr (by omega))).trans
         ((hM_reg_mid 21 (by omega) (by omega)).trans (by simp [stA, hr21])),
       (hV_reg 22 (Or.inr (by omega))).trans (by simp [hstM_eq]),
       by rw [hV_oth 10 (by decide) 0, hM_lowMem 10 (by omega) 0, hF_oth 10 (by decide) 0]
          exact hm10_0,
       fun a ha ↦ by
         rw [hV_oth 10 (by decide) a, hM_lowMem 10 (by omega) a, hF_oth 10 (by decide) a]
         exact hm10_ge a ha,
       fun a ha ↦ by
         rw [hV_oth 11 (by decide) a, hM_lowMem 11 (by omega) a, hF_b11ge a ha]
         exact hm11_ge a ha,
       fun a ↦ by
         rw [hV_oth 12 (by decide) a, hM_lowMem 12 (by omega) a, hF_oth 12 (by decide) a]
         exact hm12 a,
       fun sl' hsl' bk a ↦ by
         have h400 := hpair_ge400 sl' (by omega) bk
         rw [hV_oth _ (by omega) a]; exact hM_sl sl' hsl' bk a,
       fun a ha ↦ by
         rcases hV_01 a ha with h1 | hprev
         · exact Or.inr h1
         · rw [hprev, hM_b0 a]; exact h01 a ha,
       fun i j ↦ ⟨fun hnz ↦ by
         rcases (hV_cell i j).mp hnz with hCtrue | ⟨_, v, _, hv, _, _, hA, hB⟩
         · exact (hsound i j).1 ((hC_A i j).mpr hCtrue)
         · exact ⟨⟨q * b + v.val, hv⟩, hA, hB⟩,
         fun p' q' r' hp' hq' hr' hord u v w hv hi' hj' hA hB ↦ by
           by_cases hEq : p' = p ∧ q' = q ∧ r' = r
           · rcases hEq with ⟨rfl, rfl, rfl⟩
             exact (hV_cell i j).mpr (Or.inr ⟨u, v, w, hv, hi', hj', hA, hB⟩)
           · have hprev := (hsound i j).2 p' q' r' hp' hq' hr' (by omega) u v w hv hi' hj' hA hB
             exact (hV_cell i j).mpr (Or.inl ((hC_A i j).mp hprev))⟩⟩,
      by dsimp only; omega,
      by
        dsimp only
        have hmul : W_iter * (bmmTriPhi I.n st0 + 1) =
            W_iter * bmmTriPhi I.n st0 + W_iter := by ring
        have hle : W_iter * (bmmTriPhi I.n st0 + 1) ≤ W_iter * bmmTriPhi I.n stV' :=
          Nat.mul_le_mul_left W_iter hPhi_inc
        dsimp only [W_iter, bmmTriWIter] at *
        omega,
      max_le (max_le ((by omega : 1 ≤ I.n * I.n + 9 * b * b + 20).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
        (max_le (le_max_right _ _) ((by omega : 1 ≤ I.n * I.n + 9 * b * b + 20).trans
          ((le_max_left _ _).trans (le_max_left _ _)))))
        (hmV'.trans (by
          have hle20 : I.n * I.n + 20 ≤ I.n * I.n + 9 * b * b + 20 := by omega
          exact (max_le (hle20.trans (le_max_left _ _))
            ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_left _ _)))⟩

private theorem bmmTri_rStep (T : WordRAM)
    (hT_dec : T.Decides encodeTriangle TriangleInst.HasTriangle)
    (I : BMMInst) (b s Tbound : ℕ) (hb1 : 1 ≤ b) (hbn : b ≤ I.n)
    (hs_def : s = (I.n + b - 1) / b)
    (hTbound' : ∀ G : TriangleInst, G.n = 3 * b → T.time (encodeTriangle G) ≤ Tbound)
    (p q r : ℕ) (hp : p < s) (hq : q < s) (hr : r < s) (st0 : RAMState)
    (h7 : st0.regs 7 = p) (h8 : st0.regs 8 = q)
    (htri : bmmTriOk I b s p q r (20 + (p * s + q) * s + r) st0) :
    let res := (bmmTriRBody T).exec (encodeBMM I) (st0.setReg 9 r)
    res.1.regs 7 = p ∧ res.1.regs 8 = q ∧
    bmmTriOk I b s p q (r + 1) (20 + (p * s + q) * s + (r + 1)) res.1 ∧
    bmmTriPhi I.n st0 ≤ bmmTriPhi I.n res.1 ∧
    res.2.1 + bmmTriWIter b * bmmTriPhi I.n st0 ≤
      bmmTriAIter T b Tbound + bmmTriWIter b * bmmTriPhi I.n res.1 ∧
    res.2.2 ≤ bmmTriBAll T I.n b s res.2.1 := by
  have htri_save := htri
  rcases htri with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr18, hr19, hr20, hr21, hr22,
    hm10_0, hm10_ge, hm11_ge, hm12, hsl, h01, _⟩
  set sl := 20 + (p * s + q) * s + r
  set B_base := bmmTriBBase I.n b s
  have hsl_lt : sl < 20 + s ^ 3 := by
    have h1 : (p * s + q) * s + r < s ^ 3 := by
      have hq1 : p * s + q < s * s := by
        calc p * s + q < p * s + s := by omega
          _ = (p + 1) * s := by ring
          _ ≤ s * s := Nat.mul_le_mul_right s hp
      calc (p * s + q) * s + r < (p * s + q) * s + s := by omega
        _ = (p * s + q + 1) * s := by ring
        _ ≤ s * s * s := Nat.mul_le_mul_right s hq1
        _ = s ^ 3 := by ring
    omega
  set stA := st0.setReg 9 r
  let C : Fin I.n → Fin I.n → Bool := fun i j ↦ decide (st0.mem 0 (i.val * I.n + j.val) ≠ 0)
  have hC_0 : ∀ i j : Fin I.n, (st0.mem 0 (i.val * I.n + j.val) ≠ 0) ↔ C i j = true := fun i j ↦ by
    simp [C]
  have hC_A : ∀ i j : Fin I.n, (stA.mem 0 (i.val * I.n + j.val) ≠ 0) ↔ C i j = true := fun i j ↦ by
    simp [C, stA]
  have hFill := fillTripartiteProg_spec I b s p q r hb1 hbn hs_def hp hq hr C stA
    (by simp [stA, hr0]) (by simp [stA, hr2]) (by simp [stA, hr4]) (by simp [stA, hr5])
    (by simp [stA, h7]) (by simp [stA, h8]) (by simp [stA]) hC_A
  obtain ⟨stF, sF, mF, hpF_eq⟩ : ∃ stF sF mF,
      fillTripartiteProg.exec (encodeBMM I) stA = (stF, sF, mF) := ⟨_, _, _, rfl⟩
  dsimp only at hFill
  rw [hpF_eq] at hFill; dsimp only at hFill
  rcases hFill with ⟨hF_reg, hF_oth, hF_b11, hF_b11ge, hsF, hmF⟩
  have hmF_B : mF ≤ B_base := by
    have hsup : (Finset.sup (Finset.range (I.n * I.n)) fun a ↦ stA.mem 0 a) ≤ 1 := by
      apply Finset.sup_le; intro a ha
      have := h01 a (Finset.mem_range.mp ha)
      simp only [stA, RAMState.setReg_mem]; omega
    exact hmF.trans (max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((hsup.trans (by omega : 1 ≤ I.n * I.n + 9 * b * b + 20)).trans (le_max_left _ _))))
  have hRes := RAMProg.resetRegs_spec 30 T.prog.regBound (encodeBMM I) stF
  obtain ⟨stR, sR, mR, hpR_eq⟩ : ∃ stR sR mR,
      (RAMProg.resetRegs 30 T.prog.regBound).exec (encodeBMM I) stF = (stR, sR, mR) :=
    ⟨_, _, _, rfl⟩
  rw [hpR_eq] at hRes; dsimp only at hRes
  rcases hRes with ⟨hR_zero, hR_lt, hR_mem, hsR, hmR⟩
  set G := blockTripartiteGraph I C b p q r
  set inpG := encodeTriangle G
  have hinpG_base : inpG.baseBound ≤ 9 * b * b + 3 * b + 4 := by
    have h9 : (3 * b) * (3 * b) = 9 * b * b := by ring
    have htot : inpG.totalWords = 1 + 9 * b * b := by
      dsimp only [RAMInput.totalWords_eq]
      simp only [inpG, encodeTriangle_eq, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, G, blockTripartiteGraph_n, blockTripartiteGraph_adj, ↓reduceIte,
        Nat.one_ne_zero, h9]
    have hmw : inpG.maxWord ≤ 3 * b := by
      dsimp only [RAMInput.maxWord_eq]
      apply Finset.sup_le; intro bk _
      apply Finset.sup_le; intro a _
      have hGn : G.n = 3 * b := blockTripartiteGraph_n I C b p q r
      dsimp only [inpG, encodeTriangle_eq]; split_ifs <;> omega
    dsimp only [RAMInput.baseBound_eq]; exact max_le (by omega) (by omega)
  have hR_reg_lt : ∀ reg < 10, stR.regs reg = stA.regs reg := fun reg hreg ↦
    (hR_lt reg (Or.inl (by omega))).trans (hF_reg reg (Or.inl hreg))
  have hR_reg_mid : ∀ reg, 18 ≤ reg → reg < 30 → stR.regs reg = stA.regs reg := fun reg h1 h2 ↦
    (hR_lt reg (Or.inl h2)).trans (hF_reg reg (Or.inr h1))
  have hR22 : stR.regs 22 = sl :=
    (hR_reg_mid 22 (by omega) (by omega)).trans (by simp [stA, hr22, sl])
  have hpair_ge400 : ∀ sl' ≥ sl, ∀ bk', 400 ≤ Nat.pair sl' bk' := fun sl' hsl' bk' ↦ by
    have hsq := nat_pair_ge_sq_left sl' bk'
    have : 20 * 20 ≤ sl' * sl' := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdisj_sl : ∀ bk bk', stR.regs (bmmTriInBankRegFn bk) ≠ Nat.pair (stR.regs 22) bk' := by
    intro bk bk'; rw [hR22]
    have h400 := hpair_ge400 sl le_rfl bk'
    have hbk_le : stR.regs (bmmTriInBankRegFn bk) ≤ 12 := by
      dsimp only [bmmTriInBankRegFn]; split_ifs
      · rw [hR_reg_mid 19 (by omega) (by omega)]; simp [stA, hr19]
      · rw [hR_reg_mid 20 (by omega) (by omega)]; simp [stA, hr20]
      · rw [hR_reg_mid 21 (by omega) (by omega)]; simp [stA, hr21]
    omega
  have hEmb := RAMProg.exec_embedSub_reset T.prog 30 22 (by omega)
    bmmTriLenRegFn (fun bk ↦ by dsimp only [bmmTriLenRegFn]; split_ifs <;> omega)
    bmmTriInBankRegFn (fun bk ↦ by dsimp only [bmmTriInBankRegFn]; split_ifs <;> omega)
    inpG (encodeBMM I) stR hR_zero
    (fun bk a ↦ by
      rw [hR_mem, hR22]
      have h400 := hpair_ge400 sl le_rfl bk
      rw [hF_oth _ (by omega) a]; exact hsl sl le_rfl bk a)
    (fun bk ↦ by
      rcases eq_or_ne bk 0 with rfl | hbk0
      · simp only [bmmTriLenRegFn, inpG, encodeTriangle_eq, RAMInput.bankLen_eq, ↓reduceIte]
        rw [hR_reg_lt 6 (by omega)]; simp [stA, hr6]
      · rcases eq_or_ne bk 1 with rfl | hbk1
        · simp only [bmmTriLenRegFn, inpG, encodeTriangle_eq, RAMInput.bankLen_eq,
            Nat.one_ne_zero, ↓reduceIte]
          rw [hR_reg_lt 5 (by omega)]; simp [stA, hr5, G, blockTripartiteGraph_n]
        · dsimp only [bmmTriLenRegFn, inpG, encodeTriangle_eq, RAMInput.bankLen_eq]
          simp only [hbk0, hbk1, ↓reduceIte, show ¬(bk < 2) by omega]
          rw [hR_reg_mid 18 (by omega) (by omega)]; simp [stA, hr18])
    (fun bk a ↦ by
      rw [hR_mem]
      rcases eq_or_ne bk 0 with rfl | hbk0
      · simp only [bmmTriInBankRegFn, ↓reduceIte]
        rw [hR_reg_mid 19 (by omega) (by omega)]
        simp only [stA, RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 9), hr19]
        rw [hF_oth 10 (by decide) a]
        by_cases ha0 : a = 0
        · subst ha0; simp [stA, hm10_0, inpG, encodeTriangle_eq, G,
            blockTripartiteGraph_n, blockTripartiteGraph_adj]
        · simp [stA, hm10_ge a (by omega), inpG, encodeTriangle_eq, RAMInput.read_eq, ha0]
      · rcases eq_or_ne bk 1 with rfl | hbk1
        · simp only [bmmTriInBankRegFn, Nat.one_ne_zero, ↓reduceIte]
          rw [hR_reg_mid 20 (by omega) (by omega)]
          simp only [stA, RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 9), hr20]
          by_cases ha : a < (3 * b) * (3 * b)
          · exact hF_b11 a ha
          · have hread0 : inpG.read 1 a = 0 := by
              simp [inpG, encodeTriangle_eq, RAMInput.read_eq, G, blockTripartiteGraph_n,
                blockTripartiteGraph_adj, ha]
            rw [hread0, hF_b11ge a (by omega)]; exact hm11_ge a (by omega)
        · dsimp only [bmmTriInBankRegFn]; simp only [hbk0, hbk1, ↓reduceIte]
          rw [hR_reg_mid 21 (by omega) (by omega)]
          simp only [stA, RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 9), hr21]
          rw [hF_oth 12 (by decide) a]
          simp [stA, hm12, inpG, encodeTriangle_eq, RAMInput.read_eq, show ¬(bk < 2) by omega])
    hdisj_sl
    (fun bk ↦ by
      rw [hR22]; dsimp only [bmmTriInBankRegFn]; split_ifs
      · rw [hR_reg_mid 19 (by omega) (by omega)]; simp [stA, hr19]; omega
      · rw [hR_reg_mid 20 (by omega) (by omega)]; simp [stA, hr20]; omega
      · rw [hR_reg_mid 21 (by omega) (by omega)]; simp [stA, hr21]; omega)
  obtain ⟨stE, sE, mE, hpE_eq⟩ : ∃ stE sE mE,
      (bmmTriEmbT T).exec (encodeBMM I) stR = (stE, sE, mE) := ⟨_, _, _, rfl⟩
  rw [← bmmTriInBankExprFn_eq] at hEmb
  dsimp only [bmmTriEmbT] at hpE_eq
  rw [hpE_eq] at hEmb; dsimp only at hEmb
  rcases hEmb with ⟨_, hE_lt, hE_mem, hE_othMem, hsE_ge, hsE_le, hmE_le⟩
  rw [hR22] at hE_mem hE_othMem hmE_le
  have hT_G := hT_dec G
  rcases hT_G with ⟨hT_wb, hT_len, hT_iff⟩
  have hT_time_le : T.time inpG ≤ Tbound := hTbound' G rfl
  have hT_outVal : (stE.mem (Nat.pair sl (T.outBank 0)) 0 = 1) ↔ G.HasTriangle := by
    rw [hE_mem (T.outBank 0) 0]
    dsimp only [WordRAM.evalRaw_eq, WordRAM.runInit_eq, RAMInput.bankLen_eq] at hT_len
    have hOB : 0 < T.outBanks := by by_contra h0; simp [h0] at hT_len
    have hlen1 : (T.prog.exec inpG .init).1.regs (T.outLenReg 0) = 1 := by simpa [hOB] using hT_len
    have hread0 : (T.evalRaw inpG).read 0 0 = (T.prog.exec inpG .init).1.mem (T.outBank 0) 0 := by
      simp [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hOB, hlen1]
    rw [← hread0]; exact hT_iff
  set outBit := stE.mem (Nat.pair sl (T.outBank 0)) 0
  have houtBit_le : outBit ≤ T.maxWord inpG := by
    rw [show outBit = (T.prog.exec inpG .init).1.mem (T.outBank 0) 0 from hE_mem (T.outBank 0) 0]
    exact WordRAM.mem_le_maxWord T inpG (T.outBank 0) 0
  set stM := (stE.setReg 23 outBit).setReg 22 (sl + 1)
  have hM_reg_lt : ∀ reg < 10, stM.regs reg = stA.regs reg := fun reg hreg ↦ by
    simp [stM, RAMState.setReg_regs_ne _ (by omega : reg ≠ 22),
      RAMState.setReg_regs_ne _ (by omega : reg ≠ 23), hE_lt reg (by omega), hR_reg_lt reg hreg]
  have hM_reg_mid : ∀ reg, 18 ≤ reg → reg < 22 → stM.regs reg = stA.regs reg := fun reg h1 h2 ↦ by
    simp [stM, RAMState.setReg_regs_ne _ (by omega : reg ≠ 22),
      RAMState.setReg_regs_ne _ (by omega : reg ≠ 23), hE_lt reg (by omega),
      hR_reg_mid reg h1 (by omega)]
  have hM_lowMem : ∀ bk < 400, ∀ a, stM.mem bk a = stF.mem bk a := fun bk hbk a ↦ by
    simp only [stM, RAMState.setReg_mem]
    rw [hE_othMem bk a (fun bk' ↦ by have := hpair_ge400 sl le_rfl bk'; omega), hR_mem]
  have hM_sl : ∀ sl' ≥ sl + 1, ∀ bk a, stM.mem (Nat.pair sl' bk) a = 0 := fun sl' hsl' bk a ↦ by
    simp only [stM, RAMState.setReg_mem]
    have hne : ∀ bk', Nat.pair sl' bk ≠ Nat.pair sl bk' := fun bk' h ↦ by
      have := congrArg (fun x ↦ (Nat.unpair x).1) h
      simp only [Nat.unpair_pair] at this; omega
    rw [hE_othMem _ a hne, hR_mem]
    have h400 := hpair_ge400 sl' (by omega) bk
    rw [hF_oth _ (by omega) a]; exact hsl sl' (by omega) bk a
  have hM_b0 : ∀ a, stM.mem 0 a = st0.mem 0 a := fun a ↦ by
    rw [hM_lowMem 0 (by omega) a, hF_oth 0 (by decide) a]; rfl
  have hT_wb' : T.maxWord inpG ≤ ((9 * b * b + 3 * b + 4) + (sE + 1) + 2) ^ T.wExp := by
    have h1 : T.maxWord inpG ≤ (inpG.baseBound + T.time inpG + 2) ^ T.wExp := hT_wb
    have h2 : T.time inpG ≤ sE + 1 := by
      dsimp only [WordRAM.time_eq, WordRAM.runInit_eq]; omega
    exact h1.trans (Nat.pow_le_pow_left (by omega) T.wExp)
  have hiteV := bmmTri_rStep_iteV I b s p q r sl outBit hb1 hs_def hp hq hr st0 stF stE h7 h8
    htri_save C hC_0 (fun bk hbk a ↦ hF_oth bk hbk a) hF_b11ge stM rfl
    hM_reg_lt hM_reg_mid hM_lowMem hM_sl hM_b0 hpair_ge400 hT_outVal
  obtain ⟨stV, sV, mV, hpV_eq⟩ : ∃ stV sV mV,
      (RAMProg.ite (.binOp .eq (.reg 23) (.lit 1)) verifyBlockProg .skip).exec (encodeBMM I) stM =
        (stV, sV, mV) := ⟨_, _, _, rfl⟩
  dsimp only at hiteV
  rw [hpV_eq] at hiteV; dsimp only at hiteV
  rcases hiteV with ⟨hV7, hV8, hVtri, hPhi_leV, hsV_am, hmV_le⟩
  have hrun_r : (bmmTriRBody T).exec (encodeBMM I) stA =
      (stV, sF + sR + sE + 4 + sV,
        max mF (max mR (max mE (max (max (max (max (Nat.pair sl (T.outBank 0))
          (max sl (T.outBank 0))) 0) outBit)
          (max (max (sl + 1) (max sl 1)) mV))))) := by
    dsimp only [bmmTriRBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [RAMProg.exec_seq, hpF_eq]; dsimp only
    rw [RAMProg.exec_seq, hpR_eq]; dsimp only
    dsimp only [bmmTriEmbT]
    rw [RAMProg.exec_seq, hpE_eq]; dsimp only
    have hE22 : stE.regs 22 = sl := (hE_lt 22 (by omega)).trans hR22
    rw [RAMProg.exec_seq]
    have hpLoad : (RAMProg.load 23 (.binOp .pair (.reg 22) (.lit (T.outBank 0))) (.lit 0)).exec
        (encodeBMM I) stE =
        (stE.setReg 23 outBit, 2,
          max (max (max (Nat.pair sl (T.outBank 0)) (max sl (T.outBank 0))) 0) outBit) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hE22, outBit]
    rw [hpLoad]; dsimp only
    rw [RAMProg.exec_seq]
    have hpInc : (RAMProg.assign 22 (.binOp .add (.reg 22) (.lit 1))).exec
        (encodeBMM I) (stE.setReg 23 outBit) = (stM, 2, max (sl + 1) (max sl 1)) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 23), hE22, stM]
    rw [hpInc]; dsimp only
    rw [hpV_eq]; dsimp only
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  rw [hrun_r]; dsimp only
  have hsTot_ge : sE + 1 ≤ sF + sR + sE + 4 + sV := by omega
  have hWT_bound : (max (max sl (T.maxWord inpG)) (inpG.baseBound + 1) + 2) ^ 2 ≤
      bmmTriBAll T I.n b s (sF + sR + sE + 4 + sV) := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    apply Nat.pow_le_pow_left; apply Nat.add_le_add_right
    apply max_le_max _ (by omega)
    apply max_le_max (by omega)
    exact hT_wb'.trans (Nat.pow_le_pow_left (by omega) T.wExp)
  have hout_B : outBit ≤ bmmTriBAll T I.n b s (sF + sR + sE + 4 + sV) := by
    have h1 : outBit ≤ max (max sl (T.maxWord inpG)) (inpG.baseBound + 1) + 2 :=
      houtBit_le.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ 2)))
    have h2 : outBit ≤ (max (max sl (T.maxWord inpG)) (inpG.baseBound + 1) + 2) ^ 2 := by
      calc outBit ≤ max (max sl (T.maxWord inpG)) (inpG.baseBound + 1) + 2 := h1
        _ ≤ _ := by rw [sq]; exact Nat.le_mul_self _
    exact h2.trans hWT_bound
  have hsE_le_T : sE ≤ 3 * Tbound + 20 := by
    have : (T.prog.exec inpG .init).2.1 ≤ Tbound := by
      dsimp only [WordRAM.time_eq, WordRAM.runInit_eq] at hT_time_le; omega
    omega
  refine ⟨hV7, hV8, hVtri, hPhi_leV, by dsimp only [bmmTriAIter]; omega, ?_⟩
  have hB_base_le : ∀ t, B_base ≤ bmmTriBAll T I.n b s t := fun _ ↦ le_max_left _ _
  have hPair_le : ∀ t, Nat.pair (20 + s ^ 3) (T.outBank 0) ≤ bmmTriBAll T I.n b s t := fun _ ↦
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE_pair : Nat.pair sl (T.outBank 0) ≤ Nat.pair (20 + s ^ 3) (T.outBank 0) :=
    nat_pair_mono_left (by omega)
  have hOB_le_pair : T.outBank 0 ≤ Nat.pair (20 + s ^ 3) (T.outBank 0) :=
    Nat.right_le_pair (20 + s ^ 3) (T.outBank 0)
  repeat first
    | apply max_le
    | exact hmF_B.trans (hB_base_le _)
    | exact (hmR.le.trans (Nat.zero_le B_base)).trans (hB_base_le _)
    | exact hmE_le.trans hWT_bound
    | exact hE_pair.trans (hPair_le _)
    | exact hout_B
    | exact hOB_le_pair.trans (hPair_le _)
    | exact hmV_le.trans (max_le (hB_base_le _) hout_B)
    | exact ((by omega : _ ≤ 20 + s ^ 3 + 2).trans
        ((le_max_right _ _).trans (le_max_right _ _))).trans (hB_base_le _)

private theorem bmmTri_rLoop (T : WordRAM)
    (hT_dec : T.Decides encodeTriangle TriangleInst.HasTriangle)
    (I : BMMInst) (b s Tbound : ℕ) (hb1 : 1 ≤ b) (hbn : b ≤ I.n)
    (hs_def : s = (I.n + b - 1) / b)
    (hTbound' : ∀ G : TriangleInst, G.n = 3 * b → T.time (encodeTriangle G) ≤ Tbound)
    (p q : ℕ) (hp : p < s) (hq : q < s) (st0 : RAMState)
    (h7 : st0.regs 7 = p) (h8 : st0.regs 8 = q)
    (htri : bmmTriOk I b s p q 0 (20 + (p * s + q) * s) st0) :
    let res := (bmmTriRLoop T).exec (encodeBMM I) st0
    res.1.regs 7 = p ∧
    bmmTriOk I b s p (q + 1) 0 (20 + (p * s + (q + 1)) * s) res.1 ∧
    bmmTriPhi I.n st0 ≤ bmmTriPhi I.n res.1 ∧
    res.2.1 + bmmTriWIter b * bmmTriPhi I.n st0 ≤
      s * (bmmTriAIter T b Tbound + 1) + 1 + bmmTriWIter b * bmmTriPhi I.n res.1 ∧
    res.2.2 ≤ bmmTriBAll T I.n b s res.2.1 := by
  let InvR : ℕ → RAMState → Prop := fun r st ↦
    st.regs 7 = p ∧ st.regs 8 = q ∧ bmmTriOk I b s p q r (20 + (p * s + q) * s + r) st
  have hR := execFor_inv_amortized_mono 9 ((bmmTriRBody T).exec (encodeBMM I)) s InvR
    (bmmTriPhi I.n) (bmmTriAIter T b Tbound) (bmmTriWIter b) (bmmTriBAll T I.n b s)
    (bmmTriBAll_mono T I.n b s)
    (fun r hr st hst ↦ by
      have hs' := bmmTri_rStep T hT_dec I b s Tbound hb1 hbn hs_def hTbound' p q r hp hq hr st
        hst.1 hst.2.1 hst.2.2
      exact ⟨⟨hs'.1, hs'.2.1, hs'.2.2.1⟩, hs'.2.2.2.1, hs'.2.2.2.2.1, hs'.2.2.2.2.2⟩)
    st0 ⟨h7, h8, htri⟩
  obtain ⟨st1, s1, m1, hpR_eq⟩ : ∃ st1 s1 m1,
      RAMProg.execFor 9 ((bmmTriRBody T).exec (encodeBMM I)) s 0 st0 = (st1, s1, m1) :=
    ⟨_, _, _, rfl⟩
  rw [hpR_eq] at hR; dsimp only at hR
  rcases hR with ⟨⟨h17, _, h1tri⟩, hPhi1, hs1, hm1⟩
  dsimp [-ne_eq, bmmTriRLoop, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [htri.2.2.2.1, hpR_eq]; dsimp only
  have hslice_eq : 20 + (p * s + q) * s + s = 20 + (p * s + (q + 1)) * s := by ring
  have htri' : bmmTriOk I b s p (q + 1) 0 (20 + (p * s + (q + 1)) * s) st1 := by
    rcases h1tri with ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, a22,
      b10, b10g, b11g, b12, bsl, b01, bsd⟩
    refine ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, by omega,
      b10, b10g, b11g, b12, fun sl' hsl' ↦ bsl sl' (by omega), b01, fun i j ↦ ⟨(bsd i j).1,
        fun p' q' r' hp' hq' hr' hord ↦ (bsd i j).2 p' q' r' hp' hq' hr' (by omega)⟩⟩
  have hs_B : s ≤ bmmTriBAll T I.n b s (1 + s1) := by
    have : s ≤ bmmTriBBase I.n b s := by
      have : s ≤ s * b := Nat.le_mul_of_pos_right s hb1
      exact (by omega : s ≤ s * b + b + 20).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact this.trans (le_max_left _ _)
  refine ⟨h17, htri', hPhi1, by omega,
    max_le hs_B (hm1.trans (max_le hs_B (bmmTriBAll_mono T I.n b s (by omega))))⟩

private theorem bmmTri_qLoop (T : WordRAM)
    (hT_dec : T.Decides encodeTriangle TriangleInst.HasTriangle)
    (I : BMMInst) (b s Tbound : ℕ) (hb1 : 1 ≤ b) (hbn : b ≤ I.n)
    (hs_def : s = (I.n + b - 1) / b)
    (hTbound' : ∀ G : TriangleInst, G.n = 3 * b → T.time (encodeTriangle G) ≤ Tbound)
    (p : ℕ) (hp : p < s) (st0 : RAMState)
    (h7 : st0.regs 7 = p) (htri : bmmTriOk I b s p 0 0 (20 + p * s * s) st0) :
    let res := (bmmTriQLoop T).exec (encodeBMM I) st0
    bmmTriOk I b s (p + 1) 0 0 (20 + (p + 1) * s * s) res.1 ∧
    bmmTriPhi I.n st0 ≤ bmmTriPhi I.n res.1 ∧
    res.2.1 + bmmTriWIter b * bmmTriPhi I.n st0 ≤
      s * (s * (bmmTriAIter T b Tbound + 1) + 2) + 1 + bmmTriWIter b * bmmTriPhi I.n res.1 ∧
    res.2.2 ≤ bmmTriBAll T I.n b s res.2.1 := by
  let InvQ : ℕ → RAMState → Prop := fun q st ↦
    st.regs 7 = p ∧ bmmTriOk I b s p q 0 (20 + (p * s + q) * s) st
  have hQ := execFor_inv_amortized_mono 8 ((bmmTriRLoop T).exec (encodeBMM I)) s InvQ
    (bmmTriPhi I.n) (s * (bmmTriAIter T b Tbound + 1) + 1) (bmmTriWIter b) (bmmTriBAll T I.n b s)
    (bmmTriBAll_mono T I.n b s)
    (fun q hq st hst ↦ by
      have hst7 : (st.setReg 8 q).regs 7 = p := by
        rw [RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 8)]; exact hst.1
      have hst_tri : bmmTriOk I b s p q 0 (20 + (p * s + q) * s) (st.setReg 8 q) := by
        rcases hst.2 with ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, a22,
          b10, b10g, b11g, b12, bsl, b01, bsd⟩
        exact ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, a22,
          b10, b10g, b11g, b12, bsl, b01, bsd⟩
      have hr := bmmTri_rLoop T hT_dec I b s Tbound hb1 hbn hs_def hTbound' p q hp hq
        (st.setReg 8 q) hst7 (by simp) hst_tri
      exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩)
    st0 ⟨h7, by simpa [Nat.add_zero] using htri⟩
  obtain ⟨st1, s1, m1, hpQ_eq⟩ : ∃ st1 s1 m1,
      RAMProg.execFor 8 ((bmmTriRLoop T).exec (encodeBMM I)) s 0 st0 = (st1, s1, m1) :=
    ⟨_, _, _, rfl⟩
  rw [hpQ_eq] at hQ; dsimp only at hQ
  rcases hQ with ⟨⟨_, h1tri⟩, hPhi1, hs1, hm1⟩
  dsimp [-ne_eq, bmmTriQLoop, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [htri.2.2.2.1, hpQ_eq]; dsimp only
  have hslice_eq : 20 + (p * s + s) * s = 20 + (p + 1) * s * s := by ring
  have htri' : bmmTriOk I b s (p + 1) 0 0 (20 + (p + 1) * s * s) st1 := by
    rcases h1tri with ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, a22,
      b10, b10g, b11g, b12, bsl, b01, bsd⟩
    refine ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, by omega,
      b10, b10g, b11g, b12, fun sl' hsl' ↦ bsl sl' (by omega), b01, fun i j ↦ ⟨(bsd i j).1,
        fun p' q' r' hp' hq' hr' hord ↦ (bsd i j).2 p' q' r' hp' hq' hr' (by omega)⟩⟩
  have hs_B : s ≤ bmmTriBAll T I.n b s (1 + s1) := by
    have : s ≤ bmmTriBBase I.n b s := by
      have : s ≤ s * b := Nat.le_mul_of_pos_right s hb1
      exact (by omega : s ≤ s * b + b + 20).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact this.trans (le_max_left _ _)
  have hs1_eq : s * (s * (bmmTriAIter T b Tbound + 1) + 1 + 1) =
      s * (s * (bmmTriAIter T b Tbound + 1) + 2) := by ring
  refine ⟨htri', hPhi1, by omega,
    max_le hs_B (hm1.trans (max_le hs_B (bmmTriBAll_mono T I.n b s (by omega))))⟩

private theorem bmmTri_init_ok (I : BMMInst) (b s : ℕ) (stW : RAMState)
    (hW0 : stW.regs 0 = I.n) (hW1 : stW.regs 1 = I.n * I.n)
    (hW2 : stW.regs 2 = b) (hWmem : ∀ bk a, stW.mem bk a = 0) :
    let stSetup :=
      ((((((((((stW.setReg 3 s).setReg 4 (3 * b)).setReg 5 ((3 * b) * (3 * b))).setReg 6
        1).setReg 18 0).setReg 19 10).setReg 20 11).setReg 21 12).setReg 22 20).setMem 10 0
          (3 * b))
    bmmTriOk I b s 0 0 0 (20 + 0 * s * s) stSetup := by
  intro stSetup
  refine ⟨by simp [stSetup, hW0], by simp [stSetup, hW1], by simp [stSetup, hW2],
    by simp [stSetup], by simp [stSetup], by simp [stSetup], by simp [stSetup],
    by simp [stSetup], by simp [stSetup], by simp [stSetup], by simp [stSetup],
    by simp [stSetup], by simp [stSetup, RAMState.setMem_eq],
    fun a ha ↦ by simp [stSetup, RAMState.setMem_eq, show a ≠ 0 by omega, hWmem],
    fun a _ ↦ by simp [stSetup, RAMState.setMem_eq, hWmem],
    fun a ↦ by simp [stSetup, RAMState.setMem_eq, hWmem],
    fun sl' hsl' bk a ↦ by
      have hsq := nat_pair_ge_sq_left sl' bk
      have h400 : 20 * 20 ≤ sl' * sl' := Nat.mul_le_mul (by omega) (by omega)
      simp [stSetup, RAMState.setMem_eq, show Nat.pair sl' bk ≠ 10 by omega, hWmem],
    fun a _ ↦ Or.inl (by simp [stSetup, RAMState.setMem_eq, hWmem]),
    fun i j ↦ ⟨fun h ↦ by simp [stSetup, RAMState.setMem_eq, hWmem] at h,
      fun _ _ _ _ _ _ hord ↦ by omega⟩⟩

private theorem bmmTri_pLoop (T : WordRAM)
    (hT_dec : T.Decides encodeTriangle TriangleInst.HasTriangle)
    (I : BMMInst) (b s Tbound : ℕ) (hb1 : 1 ≤ b) (hbn : b ≤ I.n)
    (hs_def : s = (I.n + b - 1) / b)
    (hTbound' : ∀ G : TriangleInst, G.n = 3 * b → T.time (encodeTriangle G) ≤ Tbound)
    (stSetup : RAMState) (hInit : bmmTriOk I b s 0 0 0 (20 + 0 * s * s) stSetup) :
    let res := RAMProg.execFor 7 ((bmmTriQLoop T).exec (encodeBMM I)) s 0 stSetup
    bmmTriOk I b s s 0 0 (20 + s * s * s) res.1 ∧
    bmmTriPhi I.n stSetup ≤ bmmTriPhi I.n res.1 ∧
    res.2.1 + bmmTriWIter b * bmmTriPhi I.n stSetup ≤
      s * (s * (s * (bmmTriAIter T b Tbound + 1) + 2) + 2) +
        bmmTriWIter b * bmmTriPhi I.n res.1 ∧
    res.2.2 ≤ bmmTriBAll T I.n b s res.2.1 := by
  have hP := execFor_inv_amortized_mono 7 ((bmmTriQLoop T).exec (encodeBMM I)) s
    (fun p st ↦ bmmTriOk I b s p 0 0 (20 + p * s * s) st) (bmmTriPhi I.n)
    (s * (s * (bmmTriAIter T b Tbound + 1) + 2) + 1) (bmmTriWIter b) (bmmTriBAll T I.n b s)
    (bmmTriBAll_mono T I.n b s)
    (fun p hp st hst ↦ by
      have hst_tri : bmmTriOk I b s p 0 0 (20 + p * s * s) (st.setReg 7 p) := by
        rcases hst with ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, a22,
          b10, b10g, b11g, b12, bsl, b01, bsd⟩
        exact ⟨a0, a1, a2, a3, a4, a5, a6, a18, a19, a20, a21, a22,
          b10, b10g, b11g, b12, bsl, b01, bsd⟩
      have hq := bmmTri_qLoop T hT_dec I b s Tbound hb1 hbn hs_def hTbound' p hp
        (st.setReg 7 p) (by simp) hst_tri
      exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩)
    stSetup hInit
  obtain ⟨st1, s1, m1, hpP_eq⟩ : ∃ st1 s1 m1,
      RAMProg.execFor 7 ((bmmTriQLoop T).exec (encodeBMM I)) s 0 stSetup = (st1, s1, m1) :=
    ⟨_, _, _, rfl⟩
  rw [hpP_eq] at hP ⊢; dsimp only at hP ⊢
  have hs_B : s ≤ bmmTriBAll T I.n b s s1 := by
    have : s ≤ bmmTriBBase I.n b s := by
      have : s ≤ s * b := Nat.le_mul_of_pos_right s hb1
      exact (by omega : s ≤ s * b + b + 20).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact this.trans (le_max_left _ _)
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.trans (max_le hs_B le_rfl)⟩

private theorem bmmTri_run_decomp (T : WordRAM) (I : BMMInst) (b s : ℕ)
    (hs_def : s = (I.n + b - 1) / b) (hb_ne0 : b ≠ 0)
    (stW stFinal : RAMState) (sW mW sP mP : ℕ)
    (hW0 : stW.regs 0 = I.n) (hW2 : stW.regs 2 = b)
    (hrW4 : (RAMProg.whileFuel (.reg 0)
      (.binOp .lt (.binOp .mul (.binOp .mul (.reg 2) (.reg 2)) (.binOp .mul (.reg 2) (.reg 2)))
        (.reg 0))
      (.assign 2 (.binOp .add (.reg 2) (.lit 1)))).exec (encodeBMM I)
        (((RAMState.init.setReg 0 I.n).setReg 1 (I.n * I.n)).setReg 2 0) = (stW, sW, mW))
    (hpP : RAMProg.execFor 7 ((bmmTriQLoop T).exec (encodeBMM I)) s 0
      ((((((((((stW.setReg 3 s).setReg 4 (3 * b)).setReg 5 ((3 * b) * (3 * b))).setReg 6
        1).setReg 18 0).setReg 19 10).setReg 20 11).setReg 21 12).setReg 22 20).setMem 10 0
          (3 * b)) = (stFinal, sP, mP)) :
    (bmmOfTriangle T).runInit (encodeBMM I) =
      (stFinal, 21 + sW + sP,
        max (max 0 I.n) (max (max (I.n * I.n) (max I.n I.n)) (max 0 (max mW (max b
          (max (max s (max (max (I.n + b - 1) (max (max (I.n + b) (max I.n b)) 1)) b))
            (max (max (3 * b) (max 3 b)) (max (max ((3 * b) * (3 * b)) (max (3 * b) (3 * b)))
              (max 1 (max 0 (max 10 (max 11 (max 12 (max 20
                (max (max 10 (max 0 (3 * b))) (max s mP)))))))))))))))) := by
  set inp := encodeBMM I
  set n := I.n
  set stInit := ((RAMState.init.setReg 0 n).setReg 1 (n * n)).setReg 2 0
  set stSetup :=
    ((((((((((stW.setReg 3 s).setReg 4 (3 * b)).setReg 5 ((3 * b) * (3 * b))).setReg 6
      1).setReg 18 0).setReg 19 10).setReg 20 11).setReg 21 12).setReg 22 20).setMem 10 0
        (3 * b))
  have hr00 : inp.read 0 0 = n := encodeBMM_read_0 I
  have hseq : ∀ p₁ p₂ st, (RAMProg.seq p₁ p₂).exec inp st =
      let r1 := p₁.exec inp st; let r2 := p₂.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  let cond4 := RAMExpr.binOp .lt
    (.binOp .mul (.binOp .mul (.reg 2) (.reg 2)) (.binOp .mul (.reg 2) (.reg 2))) (.reg 0)
  let body4 := RAMProg.assign 2 (.binOp .add (.reg 2) (.lit 1))
  change (RAMProg.seq (.readIn 0 0 (.lit 0))
    (RAMProg.seq (.assign 1 (.binOp .mul (.reg 0) (.reg 0)))
      (RAMProg.seq (.assign 2 (.lit 0))
        (RAMProg.seq (.whileFuel (.reg 0) cond4 body4)
          (.ite (.reg 2)
            (RAMProg.seq (.assign 3 (.binOp .div
              (.binOp .sub (.binOp .add (.reg 0) (.reg 2)) (.lit 1)) (.reg 2)))
              (RAMProg.seq (.assign 4 (.binOp .mul (.lit 3) (.reg 2)))
                (RAMProg.seq (.assign 5 (.binOp .mul (.reg 4) (.reg 4)))
                  (RAMProg.seq (.assign 6 (.lit 1))
                    (RAMProg.seq (.assign 18 (.lit 0))
                      (RAMProg.seq (.assign 19 (.lit 10))
                        (RAMProg.seq (.assign 20 (.lit 11))
                          (RAMProg.seq (.assign 21 (.lit 12))
                            (RAMProg.seq (.assign 22 (.lit 20))
                              (RAMProg.seq (.store (.lit 10) (.lit 0) (.reg 4))
                                (bmmTriPLoop T)))))))))))
            .skip))))).exec inp .init = _
  rw [hseq]
  have hp0 : (RAMProg.readIn 0 0 (.lit 0)).exec inp .init =
      (RAMState.init.setReg 0 n, 1, max 0 n) := by simp [hr00]
  rw [hp0]; dsimp only
  rw [hseq]
  have hp1 : (RAMProg.assign 1 (.binOp .mul (.reg 0) (.reg 0))).exec inp
      (RAMState.init.setReg 0 n) =
      ((RAMState.init.setReg 0 n).setReg 1 (n * n), 2, max (n * n) (max n n)) := by simp
  rw [hp1]; dsimp only
  rw [hseq]
  have hp2 : (RAMProg.assign 2 (.lit 0)).exec inp
      ((RAMState.init.setReg 0 n).setReg 1 (n * n)) = (stInit, 1, 0) := by simp [stInit]
  rw [hp2]; dsimp only
  rw [hseq, hrW4]; dsimp only
  have hite : (RAMProg.ite (.reg 2)
        (RAMProg.seq (.assign 3 (.binOp .div
          (.binOp .sub (.binOp .add (.reg 0) (.reg 2)) (.lit 1)) (.reg 2)))
          (RAMProg.seq (.assign 4 (.binOp .mul (.lit 3) (.reg 2)))
            (RAMProg.seq (.assign 5 (.binOp .mul (.reg 4) (.reg 4)))
              (RAMProg.seq (.assign 6 (.lit 1))
                (RAMProg.seq (.assign 18 (.lit 0))
                  (RAMProg.seq (.assign 19 (.lit 10))
                    (RAMProg.seq (.assign 20 (.lit 11))
                      (RAMProg.seq (.assign 21 (.lit 12))
                        (RAMProg.seq (.assign 22 (.lit 20))
                          (RAMProg.seq (.store (.lit 10) (.lit 0) (.reg 4))
                            (bmmTriPLoop T)))))))))))
        .skip).exec inp stW =
      (stFinal, 17 + sP,
        max b (max (max s (max (max (n + b - 1) (max (max (n + b) (max n b)) 1)) b))
          (max (max (3 * b) (max 3 b)) (max (max ((3 * b) * (3 * b)) (max (3 * b) (3 * b)))
            (max 1 (max 0 (max 10 (max 11 (max 12 (max 20
              (max (max 10 (max 0 (3 * b))) (max s mP)))))))))))) := by
    have hite_pos : ∀ (c : RAMExpr) (p₁ p₂ : RAMProg) (st : RAMState),
        c.eval inp st.regs ≠ 0 →
        (RAMProg.ite c p₁ p₂).exec inp st =
          let r := p₁.exec inp st
          (r.1, 1 + c.ops + r.2.1, max (c.maxVal inp st.regs) r.2.2) := by
      intro c p₁ p₂ st hc; simp [RAMProg.exec_ite, hc]
    rw [hite_pos (.reg 2) _ .skip stW (by simpa [hW2] using hb_ne0)]
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [hW0, hW2, ← hs_def, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 19),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 22)]
    have hpLoop_eq : (bmmTriPLoop T).exec inp stSetup = (stFinal, 1 + sP, max s mP) := by
      dsimp [-ne_eq, bmmTriPLoop, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      have hr3s : stSetup.regs 3 = s := by simp [stSetup]
      rw [hr3s, hpP]
    rw [show (bmmTriPLoop T).exec inp _ = (stFinal, 1 + sP, max s mP) from hpLoop_eq]
    dsimp only
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
    simp only [max_assoc]
  rw [hite]; dsimp only
  refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
  simp only [max_assoc]

private theorem bmmTri_time_main (T : WordRAM) (I : BMMInst) (b s Tbound sW sP : ℕ)
    (hs_pos : 1 ≤ s) (hsW : sW ≤ 12 * I.n + 30)
    (htime_eq : (bmmOfTriangle T).time (encodeBMM I) = 22 + sW + sP)
    (hsP : sP ≤ s * (s * (s * (bmmTriAIter T b Tbound + 1) + 2) + 2) +
      bmmTriWIter b * (I.n * I.n)) :
    (bmmOfTriangle T).time (encodeBMM I) ≤
      12 * I.n + s ^ 3 * (160 * b ^ 2 + 4 * T.prog.regBound + 4 * Tbound + 60) +
      I.n ^ 2 * (40 * b ^ 3 + 12) + 60 := by
  set n := I.n
  set A_iter := bmmTriAIter T b Tbound
  set W_iter := bmmTriWIter b
  have hsP' : sP ≤ s ^ 3 * (A_iter + 1) + 2 * s ^ 2 + 2 * s + W_iter * (n * n) := by
    have h1 : s * (s * (s * (A_iter + 1) + 2) + 2) =
        s ^ 3 * (A_iter + 1) + 2 * s ^ 2 + 2 * s := by ring
    omega
  have hs2_le : s ^ 2 ≤ s ^ 3 := by
    calc s ^ 2 = s ^ 2 * 1 := by ring
      _ ≤ s ^ 2 * s := Nat.mul_le_mul_left _ hs_pos
      _ = s ^ 3 := by ring
  have hs1_le : s ≤ s ^ 3 := by
    calc s = s * 1 := by ring
      _ ≤ s * s := Nat.mul_le_mul_left s hs_pos
      _ = s ^ 2 := by ring
      _ ≤ s ^ 3 := hs2_le
  have hA_eq : A_iter + 5 ≤ 160 * b ^ 2 + 4 * T.prog.regBound + 4 * Tbound + 60 := by
    dsimp only [A_iter, bmmTriAIter]
    have : 150 * b * b = 150 * b ^ 2 := by ring
    omega
  have hW_eq : W_iter * (n * n) ≤ n ^ 2 * (40 * b ^ 3 + 12) := by
    have : W_iter * (n * n) = n ^ 2 * (40 * b ^ 3 + 10) := by dsimp [W_iter, bmmTriWIter]; ring
    have : n ^ 2 * (40 * b ^ 3 + 10) ≤ n ^ 2 * (40 * b ^ 3 + 12) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hs3_mul : s ^ 3 * (A_iter + 5) ≤
      s ^ 3 * (160 * b ^ 2 + 4 * T.prog.regBound + 4 * Tbound + 60) :=
    Nat.mul_le_mul_left _ hA_eq
  have : s ^ 3 * (A_iter + 1) + 2 * s ^ 2 + 2 * s ≤ s ^ 3 * (A_iter + 5) := by
    have : s ^ 3 * (A_iter + 5) = s ^ 3 * (A_iter + 1) + 4 * s ^ 3 := by ring
    omega
  omega

private theorem bmmTri_wb_main (T : WordRAM) (I : BMMInst) (b s sW mW sP mP : ℕ)
    (stFinal : RAMState) (hn_pos : 0 < I.n) (hb1 : 1 ≤ b) (hbn : b ≤ I.n)
    (hs_le_n : s ≤ I.n) (hsb_le : s * b ≤ I.n + b)
    (hmW : mW ≤ 16 * I.n + 20) (hmP : mP ≤ bmmTriBAll T I.n b s sP)
    (hrun : (bmmOfTriangle T).runInit (encodeBMM I) =
      (stFinal, 21 + sW + sP,
        max (max 0 I.n) (max (max (I.n * I.n) (max I.n I.n)) (max 0 (max mW (max b
          (max (max s (max (max (I.n + b - 1) (max (max (I.n + b) (max I.n b)) 1)) b))
            (max (max (3 * b) (max 3 b)) (max (max ((3 * b) * (3 * b)) (max (3 * b) (3 * b)))
              (max 1 (max 0 (max 10 (max 11 (max 12 (max 20
                (max (max 10 (max 0 (3 * b))) (max s mP))))))))))))))))) :
    (bmmOfTriangle T).WordBounded (encodeBMM I) := by
  set inp := encodeBMM I
  set n := I.n
  set B_base := bmmTriBBase n b s
  set Z := inp.baseBound + (bmmOfTriangle T).time inp + 2
  have hnn_b : n * n ≤ inp.baseBound := by
    have hlen1 : inp.bankLen 1 = n * n := by simp [inp, encodeBMM_eq, n]
    rw [← hlen1]; exact inp.bankLen_le_baseBound 1
  have hn_b : n ≤ inp.baseBound := by
    have hr0 : inp.read 0 0 = n := encodeBMM_read_0 I
    rw [← hr0]; exact inp.read_le_baseBound 0 0
  have hZ4 : 4 ≤ Z := by
    have hnn1 : 1 ≤ n * n := Nat.mul_pos hn_pos hn_pos
    have ht1 : 1 ≤ (bmmOfTriangle T).time inp := by
      rw [WordRAM.time_eq, hrun]; dsimp only; omega
    omega
  have hsP_le_t : sP ≤ (bmmOfTriangle T).time inp := by
    rw [WordRAM.time_eq, hrun]; dsimp only; omega
  have hpow_mono : ∀ a c, a ≤ c → Z ^ a ≤ Z ^ c := fun a c hac ↦
    Nat.pow_le_pow_right (by omega) hac
  have hW1 : 2 * T.wExp * 5 + 12 ≤ (bmmOfTriangle T).wExp := le_max_left _ _
  have hW2 : T.outBank 0 + T.prog.regBound + 12 ≤ (bmmOfTriangle T).wExp := le_max_right _ _
  have hB_all_Z : bmmTriBAll T n b s sP ≤ Z ^ (bmmOfTriangle T).wExp := by
    have hbb : b * b ≤ n * n := Nat.mul_le_mul hbn hbn
    have h9bb_le : 9 * b * b ≤ 9 * (n * n) := by
      have : 9 * b * b = 9 * (b * b) := by ring
      omega
    have h20s3 : 20 + s ^ 3 ≤ Z ^ 4 := by
      have hs3 : s ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h20 : 20 ≤ Z ^ 3 := (by decide : 20 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hZ4 3)
      calc 20 + s ^ 3 ≤ Z ^ 3 + Z ^ 3 := Nat.add_le_add h20 hs3
        _ = 2 * Z ^ 3 := by ring
        _ ≤ Z * Z ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = Z ^ 4 := by rw [← pow_succ']
    have hbase_Z : B_base ≤ Z ^ 5 := by
      have h1 : n * n + 9 * b * b + 20 ≤ 11 * Z + 20 := by omega
      have h2 : s * b + b + 20 ≤ 3 * Z + 20 := by omega
      have h3 : 20 + s ^ 3 + 2 ≤ Z ^ 4 + 2 := by omega
      have h11 : 11 * Z + 20 ≤ Z ^ 4 := by
        have : 11 * Z + 20 ≤ 16 * Z := by omega
        have h16 : 16 ≤ Z ^ 3 := (by decide : 16 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hZ4 3)
        calc 11 * Z + 20 ≤ 16 * Z := this
          _ ≤ Z ^ 3 * Z := Nat.mul_le_mul_right Z h16
          _ = Z ^ 4 := by ring
      have hZ45 : Z ^ 4 + 2 ≤ Z ^ 5 := by
        have h24 : 2 ≤ Z ^ 4 :=
          (by omega : 2 ≤ Z).trans (by simpa using hpow_mono 1 4 (by omega))
        calc Z ^ 4 + 2 ≤ Z ^ 4 + Z ^ 4 := Nat.add_le_add_left h24 _
          _ = 2 * Z ^ 4 := by ring
          _ ≤ Z * Z ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = Z ^ 5 := by rw [← pow_succ']
      have hB4 : B_base ≤ Z ^ 4 + 2 := by
        dsimp only [B_base, bmmTriBBase]; repeat first | apply max_le | omega
      exact hB4.trans hZ45
    have hWT_Z : (max (max (20 + s ^ 3) (((9 * b * b + 3 * b + 4) + sP + 2) ^ T.wExp))
        ((9 * b * b + 3 * b + 4) + 1) + 2) ^ 2 ≤ Z ^ (bmmOfTriangle T).wExp := by
      have harg : (9 * b * b + 3 * b + 4) + sP + 2 ≤ Z ^ 3 := by
        have h1 : (9 * b * b + 3 * b + 4) + sP + 2 ≤ 15 * Z := by omega
        have h15 : 15 ≤ Z ^ 2 := (by decide : 15 ≤ 4 ^ 2).trans (Nat.pow_le_pow_left hZ4 2)
        calc (9 * b * b + 3 * b + 4) + sP + 2 ≤ 15 * Z := h1
          _ ≤ Z ^ 2 * Z := Nat.mul_le_mul_right Z h15
          _ = Z ^ 3 := by ring
      have hpowT : ((9 * b * b + 3 * b + 4) + sP + 2) ^ T.wExp ≤ Z ^ (5 * T.wExp) := by
        calc _ ≤ (Z ^ 3) ^ T.wExp := Nat.pow_le_pow_left harg T.wExp
          _ = Z ^ (3 * T.wExp) := by rw [← pow_mul]
          _ ≤ Z ^ (5 * T.wExp) := hpow_mono _ _ (by omega)
      have hinner : max (max (20 + s ^ 3) (((9 * b * b + 3 * b + 4) + sP + 2) ^ T.wExp))
          ((9 * b * b + 3 * b + 4) + 1) + 2 ≤ Z ^ (5 * T.wExp + 5) := by
        have hE4 : 4 ≤ 5 * T.wExp + 4 := by omega
        have hm1 : max (max (20 + s ^ 3)
            (((9 * b * b + 3 * b + 4) + sP + 2) ^ T.wExp))
            ((9 * b * b + 3 * b + 4) + 1) ≤ Z ^ (5 * T.wExp + 4) := by
          apply max_le
          · apply max_le (h20s3.trans (hpow_mono 4 _ hE4))
              (hpowT.trans (hpow_mono _ _ (by omega)))
          · exact (by omega : (9 * b * b + 3 * b + 4) + 1 ≤
              (9 * b * b + 3 * b + 4) + sP + 2).trans
              (harg.trans (hpow_mono 3 _ (by omega)))
        have h2e : 2 ≤ Z ^ (5 * T.wExp + 4) :=
          (by omega : 2 ≤ Z).trans (by simpa using hpow_mono 1 _ (by omega))
        calc _ ≤ Z ^ (5 * T.wExp + 4) + Z ^ (5 * T.wExp + 4) := Nat.add_le_add hm1 h2e
          _ = 2 * Z ^ (5 * T.wExp + 4) := by ring
          _ ≤ Z * Z ^ (5 * T.wExp + 4) := Nat.mul_le_mul_right _ (by omega)
          _ = Z ^ (5 * T.wExp + 5) := by rw [← pow_succ']
      calc _ ≤ (Z ^ (5 * T.wExp + 5)) ^ 2 := Nat.pow_le_pow_left hinner 2
        _ = Z ^ (2 * T.wExp * 5 + 10) := by rw [← pow_mul]; ring_nf
        _ ≤ Z ^ (bmmOfTriangle T).wExp := hpow_mono _ _ (by omega)
    have hPair_Z : Nat.pair (20 + s ^ 3) (T.outBank 0) ≤ Z ^ (bmmOfTriangle T).wExp := by
      have hpair_le : ∀ a c, Nat.pair a c ≤ (max a c + 1) ^ 2 := fun a c ↦
        Nat.le_of_lt (Nat.pair_lt_max_add_one_sq a c)
      have h2pow : ∀ k : ℕ, k + 1 ≤ 2 ^ (k + 1) := fun k ↦ by
        induction k with
        | zero => norm_num
        | succ k ih =>
          have h2k : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
          omega
      have h1 : (20 + s ^ 3 + 1) ^ 2 ≤ Z ^ (bmmOfTriangle T).wExp := by
        have h21 : 20 + s ^ 3 + 1 ≤ Z ^ 5 := by
          have h1z : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z (by omega)
          calc 20 + s ^ 3 + 1 ≤ Z ^ 4 + Z ^ 4 := Nat.add_le_add h20s3 h1z
            _ = 2 * Z ^ 4 := by ring
            _ ≤ Z * Z ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = Z ^ 5 := by rw [← pow_succ']
        calc (20 + s ^ 3 + 1) ^ 2 ≤ (Z ^ 5) ^ 2 := Nat.pow_le_pow_left h21 2
          _ = Z ^ 10 := by rw [← pow_mul]
          _ ≤ Z ^ (bmmOfTriangle T).wExp := hpow_mono 10 _ (by omega)
      have h2 : (T.outBank 0 + 1) ^ 2 ≤ Z ^ (bmmOfTriangle T).wExp := by
        calc (T.outBank 0 + 1) ^ 2 ≤ (2 ^ (T.outBank 0 + 1)) ^ 2 := Nat.pow_le_pow_left (h2pow _) 2
          _ = 4 ^ (T.outBank 0 + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ Z ^ (T.outBank 0 + 1) := Nat.pow_le_pow_left hZ4 _
          _ ≤ Z ^ (bmmOfTriangle T).wExp := hpow_mono _ _ (by omega)
      refine (hpair_le _ _).trans ?_
      rcases le_total (20 + s ^ 3) (T.outBank 0) with hle | hle
      · rw [max_eq_right hle]; exact h2
      · rw [max_eq_left hle]; exact h1
    have hReg_Z : 30 + T.prog.regBound ≤ Z ^ (bmmOfTriangle T).wExp := by
      have h4k : ∀ k : ℕ, k ≤ 4 ^ (k + 1) := fun k ↦ by
        induction k with
        | zero => norm_num
        | succ k ih =>
          have h4k' : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
          have h4pos : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
          omega
      have h30 : 30 ≤ Z ^ 3 := (by decide : 30 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hZ4 3)
      have hrb : T.prog.regBound ≤ Z ^ (T.prog.regBound + 1) :=
        (h4k _).trans (Nat.pow_le_pow_left hZ4 _)
      have hmax : 30 + T.prog.regBound ≤ 2 * Z ^ (T.prog.regBound + 3) := by
        have h1 := h30.trans (hpow_mono 3 (T.prog.regBound + 3) (by omega))
        have h2 := hrb.trans (hpow_mono _ (T.prog.regBound + 3) (by omega))
        omega
      calc 30 + T.prog.regBound ≤ 2 * Z ^ (T.prog.regBound + 3) := hmax
        _ ≤ Z * Z ^ (T.prog.regBound + 3) := Nat.mul_le_mul_right _ (by omega)
        _ = Z ^ (T.prog.regBound + 4) := by rw [← pow_succ']
        _ ≤ Z ^ (bmmOfTriangle T).wExp := hpow_mono _ _ (by omega)
    have h16n_Z : 16 * n + 20 ≤ Z ^ (bmmOfTriangle T).wExp := by
      have : 16 * n + 20 ≤ Z ^ 4 := by
        have h1 : 16 * n + 20 ≤ 36 * Z := by omega
        have h36 : 36 ≤ Z ^ 3 := (by decide : 36 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hZ4 3)
        calc 16 * n + 20 ≤ 36 * Z := h1
          _ ≤ Z ^ 3 * Z := Nat.mul_le_mul_right Z h36
          _ = Z ^ 4 := by ring
      exact this.trans (hpow_mono 4 _ (by omega))
    dsimp only [bmmTriBAll]
    exact max_le (hbase_Z.trans (hpow_mono 5 _ (by omega)))
      (max_le hWT_Z (max_le hPair_Z (max_le hReg_Z h16n_Z)))
  have hmW_B : mW ≤ bmmTriBAll T n b s sP := hmW.trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hBase_all : B_base ≤ bmmTriBAll T n b s sP := le_max_left _ _
  have hmP_B : mP ≤ bmmTriBAll T n b s sP := hmP
  rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]
  refine (?_ : _ ≤ bmmTriBAll T n b s sP).trans hB_all_Z
  have hn_sq : n ≤ n * n := Nat.le_mul_self n
  have hb_sq : b ≤ b * b := Nat.le_mul_self b
  have h9b : 9 * b * b = 9 * (b * b) := by ring
  have h9bb : (3 * b) * (3 * b) = 9 * b * b := by ring
  have hs_leB : s ≤ B_base := by
    have : s ≤ s * b := Nat.le_mul_of_pos_right s hb1
    exact (by omega : s ≤ s * b + b + 20).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBase1 : n * n + 9 * b * b + 20 ≤ bmmTriBAll T n b s sP := (le_max_left _ _).trans hBase_all
  repeat first
    | apply max_le
    | exact hmW_B
    | exact hmP_B
    | exact hs_leB.trans hBase_all
    | exact (by omega : _ ≤ n * n + 9 * b * b + 20).trans hBase1

private theorem bmmTri_out_main (T : WordRAM) (I : BMMInst) (b s steps maxW : ℕ)
    (stFinal : RAMState) (hb1 : 1 ≤ b) (hnsb : I.n ≤ s * b)
    (hFinal_tri : bmmTriOk I b s s 0 0 (20 + s * s * s) stFinal)
    (hrun : (bmmOfTriangle T).runInit (encodeBMM I) = (stFinal, steps, maxW)) :
    IsBMMOutput I ((bmmOfTriangle T).evalRaw (encodeBMM I)) := by
  set n := I.n
  rw [WordRAM.evalRaw_eq, hrun]
  rcases hFinal_tri with ⟨_, hF1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFsound⟩
  refine ⟨by simp [bmmOfTriangle_outBanks, bmmOfTriangle_outLenReg,
    bmmOfTriangle_outBank, hF1], fun i j ↦ ?_⟩
  have hij : i.val * n + j.val < n * n := by
    calc i.val * n + j.val < i.val * n + n := by omega
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
  simp only [bmmOfTriangle_outBanks, bmmOfTriangle_outLenReg,
    bmmOfTriangle_outBank, RAMInput.read_eq, hF1, Nat.zero_lt_one, n,
    hij, ↓reduceIte, and_self]
  constructor
  · exact (hFsound i j).1
  · rintro ⟨k, hA, hB⟩
    let p' := i.val / b
    let q' := k.val / b
    let r' := j.val / b
    have hp' : p' < s := by
      have : i.val < s * b := lt_of_lt_of_le i.isLt hnsb
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    have hq' : q' < s := by
      have : k.val < s * b := lt_of_lt_of_le k.isLt hnsb
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    have hr' : r' < s := by
      have : j.val < s * b := lt_of_lt_of_le j.isLt hnsb
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    have hu_eq : i.val = p' * b + i.val % b := by
      dsimp only [p']; rw [Nat.mul_comm, Nat.div_add_mod]
    have hv_eq : k.val = q' * b + k.val % b := by
      dsimp only [q']; rw [Nat.mul_comm, Nat.div_add_mod]
    have hw_eq : j.val = r' * b + j.val % b := by
      dsimp only [r']; rw [Nat.mul_comm, Nat.div_add_mod]
    have hv_lt : q' * b + k.val % b < n := hv_eq ▸ k.isLt
    have hk_eq : (⟨q' * b + k.val % b, hv_lt⟩ : Fin n) = k := Fin.ext hv_eq.symm
    exact (hFsound i j).2 p' q' r' hp' hq' hr' (Or.inl hp')
      ⟨i.val % b, Nat.mod_lt _ hb1⟩ ⟨k.val % b, Nat.mod_lt _ hb1⟩
      ⟨j.val % b, Nat.mod_lt _ hb1⟩ hv_lt hu_eq hw_eq
      (by rwa [hk_eq]) (by rwa [hk_eq])

private theorem bmmOfTriangle_main (T : WordRAM)
    (hT_dec : T.Decides encodeTriangle TriangleInst.HasTriangle)
    (I : BMMInst) (Tbound : ℕ)
    (hTbound : ∀ G : TriangleInst, G.n = 3 * (if I.n = 0 then 0 else Nat.find (show ∃ b,
      I.n ≤ b ^ 4 from ⟨I.n, by
        rcases eq_or_ne I.n 0 with h0 | _
        · simp [h0]
        · have h2 : I.n ≤ I.n * I.n := Nat.le_mul_self I.n
          have h3 : I.n * I.n ≤ I.n ^ 4 := by
            have : I.n ^ 4 = (I.n * I.n) * (I.n * I.n) := by ring
            rw [this]; exact Nat.le_mul_self _
          omega⟩)) → T.time (encodeTriangle G) ≤ Tbound) :
    let n := I.n
    let b := if n = 0 then 0 else Nat.find (show ∃ b, n ≤ b ^ 4 from ⟨n, by
      rcases eq_or_ne n 0 with h0 | _
      · simp [h0]
      · have h2 : n ≤ n * n := Nat.le_mul_self n
        have h3 : n * n ≤ n ^ 4 := by
          have : n ^ 4 = (n * n) * (n * n) := by ring
          rw [this]; exact Nat.le_mul_self _
        omega⟩)
    let s := if b = 0 then 0 else (n + b - 1) / b
    (bmmOfTriangle T).WordBounded (encodeBMM I) ∧
    IsBMMOutput I ((bmmOfTriangle T).evalRaw (encodeBMM I)) ∧
    (bmmOfTriangle T).time (encodeBMM I) ≤
      12 * n + s ^ 3 * (160 * b ^ 2 + 4 * T.prog.regBound + 4 * Tbound + 60) +
      n ^ 2 * (40 * b ^ 3 + 12) + 60 := by
  set inp := encodeBMM I
  set n := I.n
  have hr00 : inp.read 0 0 = n := encodeBMM_read_0 I
  let cond4 := RAMExpr.binOp .lt
    (.binOp .mul (.binOp .mul (.reg 2) (.reg 2)) (.binOp .mul (.reg 2) (.reg 2))) (.reg 0)
  let body4 := RAMProg.assign 2 (.binOp .add (.reg 2) (.lit 1))
  set stInit := ((RAMState.init.setReg 0 n).setReg 1 (n * n)).setReg 2 0
  have hw4 := whileRoot4_spec inp n stInit (by simp [stInit]) (by simp [stInit])
  obtain ⟨stW, sW, mW, hrW4⟩ : ∃ stW sW mW,
      (RAMProg.whileFuel (.reg 0) cond4 body4).exec inp stInit = (stW, sW, mW) := ⟨_, _, _, rfl⟩
  dsimp only at hw4
  rw [hrW4] at hw4; dsimp only at hw4
  rcases hw4 with ⟨hW0, hWreg, hWmem, hW_n0, hW_pos, hsW, hmW⟩
  set b := stW.regs 2
  have hb_eq_find : b = if n = 0 then 0 else Nat.find (show ∃ k, n ≤ k ^ 4 from ⟨n, by
      rcases eq_or_ne n 0 with h0 | hnp
      · simp [h0]
      · have h2 : n ≤ n * n := Nat.le_mul_self n
        have h3 : n * n ≤ n ^ 4 := by
          have : n ^ 4 = (n * n) * (n * n) := by ring
          rw [this]; exact Nat.le_mul_self _
        omega⟩) := by
    by_cases hn0 : n = 0
    · simp [hn0, hW_n0 hn0]
    · simp only [hn0, ↓reduceIte]
      have ⟨hb1, _, hprev, hge4⟩ := hW_pos (Nat.pos_of_ne_zero hn0)
      symm; rw [Nat.find_eq_iff]
      refine ⟨hge4, fun k hk ↦ ?_⟩
      have hk_le : k ≤ b - 1 := by omega
      have : k ^ 4 ≤ (b - 1) ^ 4 := Nat.pow_le_pow_left hk_le 4
      omega
  have hseq : ∀ p₁ p₂ st, (RAMProg.seq p₁ p₂).exec inp st =
      let r1 := p₁.exec inp st; let r2 := p₂.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  by_cases hn0 : n = 0
  · have hb0 : b = 0 := hW_n0 hn0
    have hrun0 : (bmmOfTriangle T).runInit inp =
        (stW, 5 + sW, max (max 0 0) (max (max 0 (max 0 0)) (max 0 (max mW 0)))) := by
      change (RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.assign 1 (.binOp .mul (.reg 0) (.reg 0)))
          (RAMProg.seq (.assign 2 (.lit 0))
            (RAMProg.seq (.whileFuel (.reg 0) cond4 body4)
              (.ite (.reg 2) _ .skip))))).exec inp .init = _
      rw [hseq]
      have hp0 : (RAMProg.readIn 0 0 (.lit 0)).exec inp .init =
          (RAMState.init.setReg 0 0, 1, max 0 0) := by simp [hr00, hn0]
      rw [hp0]; dsimp only; rw [hseq]
      have hp1 : (RAMProg.assign 1 (.binOp .mul (.reg 0) (.reg 0))).exec inp
          (RAMState.init.setReg 0 0) =
          ((RAMState.init.setReg 0 0).setReg 1 0, 2, max 0 (max 0 0)) := by simp
      rw [hp1]; dsimp only; rw [hseq]
      have hp2 : (RAMProg.assign 2 (.lit 0)).exec inp ((RAMState.init.setReg 0 0).setReg 1 0) =
          (stInit, 1, 0) := by simp [stInit, hn0]
      rw [hp2]; dsimp only; rw [hseq, hrW4]; dsimp only
      have hp3 : ∀ p₁, (RAMProg.ite (.reg 2) p₁ .skip).exec inp stW = (stW, 1, 0) :=
        fun p₁ ↦ by simp [RAMProg.exec_ite, show stW.regs 2 = 0 from hb0]
      rw [hp3]; dsimp only
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
      simp only [max_assoc]
    have hstW1 : stW.regs 1 = 0 := by rw [hWreg 1 (by decide)]; simp [stInit, hn0]
    refine ⟨?_, ?_, ?_⟩
    · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun0]
      have hZ2 : 2 ≤ inp.baseBound + (bmmOfTriangle T).time inp + 2 := by omega
      have hWexp : 12 ≤ (bmmOfTriangle T).wExp := by
        dsimp only [bmmOfTriangle_wExp, bmmOfTriangle_outBanks, bmmOfTriangle_outLenReg,
          bmmOfTriangle_outBank]; omega
      have hmW20 : mW ≤ 20 := by omega
      have h20 : 20 ≤
        (inp.baseBound + (bmmOfTriangle T).time inp + 2) ^ (bmmOfTriangle T).wExp := by
        calc 20 ≤ 2 ^ 12 := by decide
          _ ≤ (inp.baseBound + (bmmOfTriangle T).time inp + 2) ^ 12 := Nat.pow_le_pow_left hZ2 12
          _ ≤ _ := Nat.pow_le_pow_right (by omega) hWexp
      repeat first | apply max_le | exact hmW20.trans h20 | omega
    · rw [WordRAM.evalRaw_eq, hrun0]
      refine ⟨by dsimp only [bmmOfTriangle_wExp, bmmOfTriangle_outBanks,
        bmmOfTriangle_outLenReg, bmmOfTriangle_outBank,
        RAMInput.bankLen_eq]; simp [hstW1, hn0, n],
        fun i _ ↦ absurd i.isLt (by omega)⟩
    · rw [WordRAM.time_eq, hrun0]; dsimp only; omega
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have ⟨hb1, hbn, _, _⟩ := hW_pos hn_pos
    have hb_ne0 : b ≠ 0 := by omega
    set s := (n + b - 1) / b
    have hs_pos : 1 ≤ s := Nat.div_pos (by omega) (by omega)
    have hs_le_n : s ≤ n := by
      have : n + b - 1 ≤ n * b := by
        have : 1 * (b - 1) ≤ n * (b - 1) := Nat.mul_le_mul_right (b - 1) hn_pos
        have hmul : n * b = n + n * (b - 1) := by
          calc n * b = n * (1 + (b - 1)) := by congr 1; omega
            _ = n + n * (b - 1) := by ring
        omega
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact this)
    have hsb_le : s * b ≤ n + b := by
      have h1 : s * b ≤ n + b - 1 := Nat.div_mul_le_self (n + b - 1) b; omega
    have hnsb : n ≤ s * b := by
      have hdm : b * s + (n + b - 1) % b = n + b - 1 := Nat.div_add_mod (n + b - 1) b
      have hcomm : b * s = s * b := Nat.mul_comm b s
      have hm := Nat.mod_lt (n + b - 1) (by omega : 0 < b); omega
    have hTbound' : ∀ G : TriangleInst, G.n = 3 * b → T.time (encodeTriangle G) ≤ Tbound :=
      fun G hGn ↦ hTbound G (by rw [← hb_eq_find]; exact hGn)
    have hW1 : stW.regs 1 = n * n := by rw [hWreg 1 (by decide)]; simp [stInit]
    set stSetup :=
      ((((((((((stW.setReg 3 s).setReg 4 (3 * b)).setReg 5 ((3 * b) * (3 * b))).setReg 6
        1).setReg 18 0).setReg 19 10).setReg 20 11).setReg 21 12).setReg 22 20).setMem 10 0
          (3 * b))
    have hPhi_init : bmmTriPhi I.n stSetup = 0 := by
      have h0 : ∀ a, stSetup.mem 0 a = 0 := fun a ↦ by
        simp [stSetup, RAMState.setMem_eq, hWmem, stInit, RAMState.init_eq]
      simp [bmmTriPhi, h0]
    have hInit_tri := bmmTri_init_ok I b s stW hW0 hW1 rfl
      (fun bk a ↦ by simp [hWmem, stInit, RAMState.init_eq])
    have hP := bmmTri_pLoop T hT_dec I b s Tbound hb1 hbn rfl hTbound' stSetup hInit_tri
    obtain ⟨stFinal, sP, mP, hpP⟩ : ∃ stFinal sP mP,
        RAMProg.execFor 7 ((bmmTriQLoop T).exec (encodeBMM I)) s 0 stSetup =
          (stFinal, sP, mP) := ⟨_, _, _, rfl⟩
    rw [hpP] at hP; dsimp only at hP
    rcases hP with ⟨hFinal_tri, _, hsP, hmP⟩
    have hrun := bmmTri_run_decomp T I b s rfl hb_ne0 stW stFinal sW mW sP mP hW0 rfl hrW4 hpP
    rw [hPhi_init, Nat.mul_zero, Nat.add_zero] at hsP
    have hsP_bound : sP ≤ s * (s * (s * (bmmTriAIter T b Tbound + 1) + 2) + 2) +
        bmmTriWIter b * (I.n * I.n) := by
      have hPhiF := bmmTriPhi_le I.n stFinal
      have h2 : bmmTriWIter b * bmmTriPhi I.n stFinal ≤ bmmTriWIter b * (I.n * I.n) :=
        Nat.mul_le_mul_left _ hPhiF
      omega
    have htime_eq : (bmmOfTriangle T).time inp = 22 + sW + sP := by
      rw [WordRAM.time_eq, hrun]; dsimp only; omega
    have hsW' : sW ≤ 12 * I.n + 30 := by omega
    have htime_le := bmmTri_time_main T I b s Tbound sW sP hs_pos hsW' htime_eq hsP_bound
    have hwb := bmmTri_wb_main T I b s sW mW sP mP stFinal hn_pos hb1 hbn hs_le_n hsb_le
      hmW hmP hrun
    have hout := bmmTri_out_main T I b s (21 + sW + sP) _ stFinal hb1 hnsb hFinal_tri hrun
    exact ⟨hwb, hout, by
      simpa only [n, ← hb_eq_find, hb_ne0, ↓reduceIte] using htime_le⟩

-- amortized verification, and polynomial word-bound accounting.
/-- **Main Theorem (`Triangle → BMM`)**: Given any Word-RAM `T` deciding `Triangle`,
`bmmOfTriangle T`
correctly solves `BMM` on every instance `I` with `n := I.n`, block size `b = ⌈n^{1/4}⌉`,
`s = ⌈n / b⌉`, and if `T` runs in `≤ Tbound` steps on every `3b`-vertex triangle instance, then
`bmmOfTriangle T` runs in at most
`O(n + s³ · (b² + T.prog.regBound + Tbound) + n² · b³)` steps. -/
theorem bmmOfTriangle_spec (T : WordRAM)
    (hT_dec : T.Decides encodeTriangle TriangleInst.HasTriangle) :
    (∀ I : BMMInst, (bmmOfTriangle T).WordBounded (encodeBMM I) ∧
      IsBMMOutput I ((bmmOfTriangle T).evalRaw (encodeBMM I))) ∧
    (∀ (I : BMMInst) (Tbound : ℕ),
      (∀ G : TriangleInst, G.n = 3 * (if I.n = 0 then 0 else Nat.find (show ∃ b, I.n ≤ b ^ 4 from
        ⟨I.n, by
          rcases eq_or_ne I.n 0 with h0 | _
          · simp [h0]
          · have h2 : I.n ≤ I.n * I.n := Nat.le_mul_self I.n
            have h3 : I.n * I.n ≤ I.n ^ 4 := by
              have : I.n ^ 4 = (I.n * I.n) * (I.n * I.n) := by ring
              rw [this]; exact Nat.le_mul_self _
            omega⟩)) → T.time (encodeTriangle G) ≤ Tbound) →
      let n := I.n
      let b := if n = 0 then 0 else Nat.find (show ∃ b, n ≤ b ^ 4 from ⟨n, by
        rcases eq_or_ne n 0 with h0 | _
        · simp [h0]
        · have h2 : n ≤ n * n := Nat.le_mul_self n
          have h3 : n * n ≤ n ^ 4 := by
            have : n ^ 4 = (n * n) * (n * n) := by ring
            rw [this]; exact Nat.le_mul_self _
          omega⟩)
      let s := if b = 0 then 0 else (n + b - 1) / b
      (bmmOfTriangle T).time (encodeBMM I) ≤
        12 * n + s ^ 3 * (160 * b ^ 2 + 4 * T.prog.regBound + 4 * Tbound + 60) +
        n ^ 2 * (40 * b ^ 3 + 12) + 60) := by
  refine ⟨fun I ↦ ?_, fun I Tbound hT ↦ (bmmOfTriangle_main T hT_dec I Tbound hT).2.2⟩
  -- Existence of a finite uniform Tbound over all 3b-vertex TriangleInsts
  let bI := if I.n = 0 then 0 else Nat.find (show ∃ b, I.n ≤ b ^ 4 from ⟨I.n, by
    rcases eq_or_ne I.n 0 with h0 | hnp
    · simp [h0]
    · have h1 : 1 ≤ I.n := Nat.pos_of_ne_zero hnp
      have h2 : I.n ≤ I.n * I.n := Nat.le_mul_self I.n
      have h3 : I.n * I.n ≤ I.n ^ 4 := by
        have : I.n ^ 4 = (I.n * I.n) * (I.n * I.n) := by ring
        rw [this]; exact Nat.le_mul_self _
      omega⟩)
  let Tmax : ℕ := Finset.univ.sup fun (M : Fin (3 * bI) → Fin (3 * bI) → Bool) ↦
    if h : (∀ i j, M i j = M j i) ∧ (∀ i, M i i = false) then
      T.time (encodeTriangle ⟨3 * bI, M, h.1, h.2⟩)
    else 0
  have hTmax : ∀ G : TriangleInst, G.n = 3 * bI → T.time (encodeTriangle G) ≤ Tmax := by
    rintro ⟨gn, gadj, gsym, girr⟩ hgn
    dsimp only at hgn; subst hgn
    have hmem : gadj ∈ (Finset.univ : Finset (Fin (3 * bI) → Fin (3 * bI) → Bool)) :=
      Finset.mem_univ gadj
    have hle := Finset.le_sup (f := fun (M : Fin (3 * bI) → Fin (3 * bI) → Bool) ↦
      if h : (∀ i j, M i j = M j i) ∧ (∀ i, M i i = false) then
        T.time (encodeTriangle ⟨3 * bI, M, h.1, h.2⟩)
      else 0) hmem
    simpa [gsym, girr] using hle
  exact ⟨(bmmOfTriangle_main T hT_dec I Tmax hTmax).1,
    (bmmOfTriangle_main T hT_dec I Tmax hTmax).2.1⟩

end

end Papers.arxiv_2101_01945


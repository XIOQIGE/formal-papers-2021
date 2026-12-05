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

public import Papers.arxiv_2101_01945.RestrictedRPQSRPQParse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.3 (`SRPQ`): Pruned First-Layer Adjacency Builder and Preprocessing Spec

Completes the `O(|D| + |q|)` preprocessing verification for **Theorem 7.9** (`SRPQTheorem`):
- `srpqBuildAdj1Prog_spec`: builds deduplicated pruned CSR adjacency lists `adj1` (banks `22, 23`),
  the strictly increasing active-vertex array `ActiveV1` (bank `26`), and `Δ_eff ≤ max 1 Δ(D)`.
- `SRPQPrepPost` and `srpqPrepProg_spec`: full postcondition, step bound, and word bound for
  `srpqPrepProg`.
-/

namespace Papers.arxiv_2101_01945

public section

private def srpqInnerBody : RAMProg := RAMProg.seqList
  [ .readIn 19 2 (.binOp .add (.reg 16) (.reg 18))
  , .ite (.reg 3)
      (RAMProg.seqList
        [ .load 22 (.lit 24) (.reg 19)
        , .load 23 (.lit 24) (.binOp .add (.reg 19) (.lit 1))
        , .assign 24 (.binOp .lt (.reg 22) (.reg 23)) ])
      (.assign 24 (.lit 1))
  , .ite (.reg 24)
      (RAMProg.seqList
        [ .load 20 (.lit 27) (.reg 19)
        , .ite (.binOp .eq (.reg 20) (.binOp .add (.reg 12) (.lit 1)))
            .skip
            (RAMProg.seqList
              [ .store (.lit 27) (.reg 19) (.binOp .add (.reg 12) (.lit 1))
              , .store (.lit 23) (.reg 11) (.reg 19)
              , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) ])
      .skip ]

private def srpqMidBody : RAMProg := RAMProg.seqList
  [ .load 14 (.lit 20) (.reg 13)
  , .ite (.reg 14)
      (RAMProg.seqList
        [ .assign 15 (.binOp .add (.binOp .mul (.reg 12) (.reg 1)) (.reg 13))
        , .readIn 16 1 (.reg 15)
        , .readIn 17 1 (.binOp .add (.reg 15) (.lit 1))
        , .forRange 18 (.binOp .sub (.reg 17) (.reg 16)) srpqInnerBody ])
      .skip ]

private theorem srpqBuildAdj1_midLoop {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (S₁ : Finset Sym) (pred : ℕ → Prop)
    (st s : RAMState) (u : ℕ) (hu : u < D.numVerts)
    (h3_le : st.regs 3 ≤ 1)
    (hB1_0 : st.mem 20 0 = 0)
    (hB1 : ∀ a : Sym, st.mem 20 (1 + (Fintype.equivFin Sym a).val) = if a ∈ S₁ then 1 else 0)
    (hpred : ∀ v < D.numVerts,
      (if st.regs 3 ≠ 0 then st.mem 24 v < st.mem 24 (v + 1) else True) ↔ pred v)
    (h24_le : ∀ v ≤ D.numVerts, st.mem 24 v ≤ D.toGraphDB.edges.card)
    (hs0 : s.regs 0 = D.numVerts) (hs1 : s.regs 1 = Fintype.card Sym + 1)
    (hs2 : s.regs 2 = D.toGraphDB.edges.card) (hs3 : s.regs 3 = st.regs 3)
    (hs11_le : s.regs 11 ≤ (encodeDBQuery (D, q)).read 1 (u * (Fintype.card Sym + 1)))
    (hm20 : ∀ a, s.mem 20 a = st.mem 20 a)
    (hm24 : ∀ a, s.mem 24 a = st.mem 24 a)
    (hm25 : ∀ a, s.mem 25 a = st.mem 25 a)
    (hmo : ∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → b ≠ 25 → b ≠ 26 → b ≠ 27 → b ≠ 28 →
      ∀ a, s.mem b a = 0)
    (hst27 : ∀ w, s.mem 27 w ≤ u) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let E := D.toGraphDB.edges.card
    let B := max (max (N * K + 1) (E + 1)) 30
    let cur0 := s.regs 11
    let s0 := ((s.setReg 12 u).setMem 22 u cur0).setReg 21 cur0
    let (sM, sMc, mM) := RAMProg.execFor 13 (srpqMidBody.exec inp) K 0 s0
    (sM.regs 0 = N ∧ sM.regs 1 = K ∧ sM.regs 2 = E ∧ sM.regs 3 = st.regs 3 ∧
      sM.regs 4 = s.regs 4 ∧ sM.regs 5 = s.regs 5 ∧ sM.regs 12 = u ∧ sM.regs 21 = cur0 ∧
      cur0 ≤ sM.regs 11 ∧ sM.regs 11 ≤ cur0 + (inp.read 1 (u * K + K) - inp.read 1 (u * K)) ∧
      (∀ a, sM.mem 20 a = st.mem 20 a) ∧
      (∀ a, sM.mem 22 a = s0.mem 22 a) ∧
      (∀ a < cur0, sM.mem 23 a = s.mem 23 a) ∧
      (∀ a, sM.mem 24 a = st.mem 24 a) ∧
      (∀ a, sM.mem 25 a = st.mem 25 a) ∧
      (∀ a, sM.mem 26 a = s.mem 26 a) ∧
      (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → b ≠ 25 → b ≠ 26 → b ≠ 27 → b ≠ 28 →
        ∀ a, sM.mem b a = 0) ∧
      (∀ w, sM.mem 27 w ≤ u + 1) ∧
      (bankSlice sM 23 cur0 (sM.regs 11)).Nodup ∧
      (∀ w, sM.mem 27 w = u + 1 ↔ w ∈ bankSlice sM 23 cur0 (sM.regs 11)) ∧
      (∀ w, w ∈ bankSlice sM 23 cur0 (sM.regs 11) ↔
        ∃ (hw : w < N) (a : Sym), a ∈ S₁ ∧ 1 + (Fintype.equivFin Sym a).val < K ∧
          (⟨w, hw⟩ : Fin N) ∈ D.adj ⟨u, hu⟩ (some a) ∧ pred w)) ∧
    sMc ≤ K + (Finset.range K).sum
      (fun c ↦ 28 * (inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) + 11) ∧
    mM ≤ max K B := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set B := max (max (N * K + 1) (E + 1)) 30
  set cur0 := s.regs 11
  set s0 := ((s.setReg 12 u).setMem 22 u cur0).setReg 21 cur0
  have hcsr := csr_mono_and_deg D q
  rcases hcsr with ⟨hmono1, htot1, hdeg1⟩
  have hseq : ∀ (p₁ p₂ : RAMProg) (s' : RAMState),
      (p₁.seq p₂).exec inp s' =
        let r₁ := p₁.exec inp s'; let r₂ := p₂.exec inp r₁.1
        (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := fun _ _ _ ↦ rfl
  have hcur0_E : cur0 ≤ E :=
    hs11_le.trans ((hmono1 (u * K) (N * K) (Nat.mul_le_mul_right K (by omega)) le_rfl).trans
      (le_of_eq htot1))
  set innerBody := srpqInnerBody
  set midBody := srpqMidBody
  set MidInv : ℕ → RAMState → Prop := fun c t ↦
    t.regs 0 = N ∧ t.regs 1 = K ∧ t.regs 2 = E ∧ t.regs 3 = st.regs 3 ∧
    t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧ t.regs 12 = u ∧ t.regs 21 = cur0 ∧
    cur0 ≤ t.regs 11 ∧ t.regs 11 ≤ cur0 + (inp.read 1 (u * K + c) - inp.read 1 (u * K)) ∧
    (∀ a, t.mem 20 a = st.mem 20 a) ∧
    (∀ a, t.mem 22 a = s0.mem 22 a) ∧
    (∀ a < cur0, t.mem 23 a = s.mem 23 a) ∧
    (∀ a, t.mem 24 a = st.mem 24 a) ∧
    (∀ a, t.mem 25 a = st.mem 25 a) ∧
    (∀ a, t.mem 26 a = s.mem 26 a) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → b ≠ 25 → b ≠ 26 → b ≠ 27 → b ≠ 28 →
      ∀ a, t.mem b a = 0) ∧
    (∀ w, t.mem 27 w ≤ u + 1) ∧
    (bankSlice t 23 cur0 (t.regs 11)).Nodup ∧
    (∀ w, t.mem 27 w = u + 1 ↔ w ∈ bankSlice t 23 cur0 (t.regs 11)) ∧
    (∀ w, w ∈ bankSlice t 23 cur0 (t.regs 11) ↔
      ∃ (hw : w < N) (a : Sym), a ∈ S₁ ∧ 1 + (Fintype.equivFin Sym a).val < c ∧
        (⟨w, hw⟩ : Fin N) ∈ D.adj ⟨u, hu⟩ (some a) ∧ pred w)
  exact RAMProg.execFor_inv 13 (midBody.exec inp) K MidInv
    (fun c ↦ 28 * (inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) + 11) B
        (fun c hc t ht ↦ by
          rcases ht with ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht12, ht21, ht11_ge, ht11_le, htm20,
            htm22, htm23p, htm24, htm25, htm26, htmo, htst27, hnd, hst_iff, hmem_iff⟩
          have hslot_le : u * K + c + 1 ≤ N * K := by
            have : (u + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
            have : (u + 1) * K = u * K + K := by ring
            omega
          have hsOff_le : inp.read 1 (u * K) ≤ inp.read 1 (u * K + c) :=
            hmono1 _ _ (by omega) (by dsimp only [N, K] at hslot_le ⊢; omega)
          have heOff_ge : inp.read 1 (u * K + c) ≤ inp.read 1 (u * K + c + 1) :=
            hmono1 _ _ (by omega) (by dsimp only [N, K] at hslot_le ⊢; exact hslot_le)
          have heOff_le : inp.read 1 (u * K + c + 1) ≤ E :=
            (hmono1 _ _ (by dsimp only [N, K] at hslot_le ⊢; exact hslot_le) le_rfl).trans
              (le_of_eq htot1)
          by_cases hc0 : c = 0
          · subst hc0
            have hbmp0 : t.mem 20 0 = 0 := by rw [htm20 0, hB1_0]
            dsimp [-ne_eq, midBody, srpqMidBody, RAMProg.exec_ite, RAMProg.exec_forRange,
              RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, hbmp0,
              ne_self_iff_false, ↓reduceIte]
            have hslice_t : bankSlice ((t.setReg 13 0).setReg 14 0) 23 cur0
                (((t.setReg 13 0).setReg 14 0).regs 11) = bankSlice t 23 cur0 (t.regs 11) := by
              simp [bankSlice_eq]
            refine ⟨⟨by simp [ht0], by simp [ht1], by simp [ht2], by simp [ht3], by simp [ht4],
              by simp [ht5], by simp [ht12], by simp [ht21], by simp [ht11_ge],
              by simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
                  RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13)]
                 simp only [Nat.add_zero] at ht11_le heOff_ge; omega,
              htm20, htm22, htm23p, htm24, htm25, htm26, htmo, htst27,
              by rw [hslice_t]; exact hnd,
              fun w ↦ by rw [hslice_t]; exact hst_iff w,
              fun w ↦ ?_⟩, by omega, ?_⟩
            · rw [hslice_t, hmem_iff w]; constructor
              · rintro ⟨hw, a, ha, hlt, hm, hp⟩; exact ⟨hw, a, ha, by omega, hm, hp⟩
              · rintro ⟨hw, a, ha, hlt, hm, hp⟩; omega
            · repeat' first | apply max_le | omega
          · set aSym : Sym := (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩
            have ha_code : 1 + (Fintype.equivFin Sym aSym).val = c := by simp [aSym]; omega
            have hopt_a : optionCode.symm ⟨c, hc⟩ = some aSym := by
              apply optionCode.injective
              rw [Equiv.apply_symm_apply]
              exact Fin.ext (by simp only [optionCode_some]; omega)
            have hbmp_c : t.mem 20 c = if aSym ∈ S₁ then 1 else 0 := by
              rw [htm20 c, ← ha_code, hB1 aSym]
            by_cases ha_mem : aSym ∈ S₁
            · have hbmp1 : t.mem 20 c = 1 := by simp [hbmp_c, ha_mem]
              set sOff := inp.read 1 (u * K + c)
              set eOff := inp.read 1 (u * K + c + 1)
              set tMid := (((((t.setReg 13 c).setReg 14 1).setReg 15 (u * K + c)).setReg
                16 sOff).setReg 17 eOff)
              set InInv : ℕ → RAMState → Prop := fun j z ↦
                z.regs 0 = N ∧ z.regs 1 = K ∧ z.regs 2 = E ∧ z.regs 3 = st.regs 3 ∧
                z.regs 4 = s.regs 4 ∧ z.regs 5 = s.regs 5 ∧ z.regs 12 = u ∧ z.regs 21 = cur0 ∧
                z.regs 16 = sOff ∧ z.regs 17 = eOff ∧
                t.regs 11 ≤ z.regs 11 ∧ z.regs 11 ≤ t.regs 11 + j ∧
                (∀ a, z.mem 20 a = st.mem 20 a) ∧
                (∀ a, z.mem 22 a = s0.mem 22 a) ∧
                (∀ a < cur0, z.mem 23 a = s.mem 23 a) ∧
                (∀ a, z.mem 24 a = st.mem 24 a) ∧
                (∀ a, z.mem 25 a = st.mem 25 a) ∧
                (∀ a, z.mem 26 a = s.mem 26 a) ∧
                (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → b ≠ 25 → b ≠ 26 →
                  b ≠ 27 → b ≠ 28 → ∀ a, z.mem b a = 0) ∧
                (∀ w, z.mem 27 w ≤ u + 1) ∧
                (bankSlice z 23 cur0 (z.regs 11)).Nodup ∧
                (∀ w, z.mem 27 w = u + 1 ↔ w ∈ bankSlice z 23 cur0 (z.regs 11)) ∧
                (∀ w, w ∈ bankSlice z 23 cur0 (z.regs 11) ↔
                  w ∈ bankSlice t 23 cur0 (t.regs 11) ∨
                  ∃ j' < j, inp.read 2 (sOff + j') = w ∧ pred w)
              have hIn := RAMProg.execFor_inv 18 (innerBody.exec inp) (eOff - sOff) InInv
                (fun _ ↦ 27) B
                (fun j hj z hz ↦ by
                  rcases hz with ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz12, hz21, hz16, hz17, hz11_ge,
                    hz11_le, hzm20, hzm22, hzm23p, hzm24, hzm25, hzm26, hzmo, hzst27, hznd,
                    hzst_iff, hzmem_iff⟩
                  set w := inp.read 2 (sOff + j)
                  have hw_lt : w < N :=
                    (((hdeg1 u hu c hc).2 w).mp
                      ⟨sOff + j, by dsimp only [sOff, inp, K]; omega,
                        by dsimp only [sOff, eOff, inp, K] at hj ⊢; omega, rfl⟩).1
                  have hz11_E : z.regs 11 ≤ E := by
                    dsimp only [sOff, eOff] at hz11_le hj; omega
                  have hm24_w : z.mem 24 w ≤ E := by rw [hzm24 w]; exact h24_le w (by omega)
                  have hm24_w1 : z.mem 24 (w + 1) ≤ E := by
                    rw [hzm24 (w + 1)]; exact h24_le (w + 1) (by omega)
                  have hlive_iff : (if st.regs 3 ≠ 0 then
                      (if z.mem 24 w < z.mem 24 (w + 1) then 1 else 0) else 1) ≠ 0 ↔ pred w := by
                    rw [hzm24 w, hzm24 (w + 1), ← hpred w hw_lt]
                    by_cases h3 : st.regs 3 ≠ 0
                    · simp [h3]
                    · simp [h3]
                  set pLive : RAMProg := .ite (.reg 3)
                    (RAMProg.seqList
                      [ .load 22 (.lit 24) (.reg 19)
                      , .load 23 (.lit 24) (.binOp .add (.reg 19) (.lit 1))
                      , .assign 24 (.binOp .lt (.reg 22) (.reg 23)) ])
                    (.assign 24 (.lit 1))
                  set pPush : RAMProg := .ite (.reg 24)
                    (RAMProg.seqList
                      [ .load 20 (.lit 27) (.reg 19)
                      , .ite (.binOp .eq (.reg 20) (.binOp .add (.reg 12) (.lit 1)))
                          .skip
                          (RAMProg.seqList
                            [ .store (.lit 27) (.reg 19) (.binOp .add (.reg 12) (.lit 1))
                            , .store (.lit 23) (.reg 11) (.reg 19)
                            , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) ])
                    .skip
                  set z1 := (z.setReg 18 j).setReg 19 w
                  have hExecLive : ∃ z2 sL mL, pLive.exec inp z1 = (z2, sL, mL) ∧
                      sL ≤ 8 ∧ mL ≤ B ∧
                      (∀ r < 22, z2.regs r = z1.regs r) ∧
                      z2.regs 24 = (if st.regs 3 ≠ 0 then
                        (if z.mem 24 w < z.mem 24 (w + 1) then 1 else 0) else 1) ∧
                      (∀ b a, z2.mem b a = z.mem b a) := by
                    dsimp [-ne_eq, pLive, RAMProg.exec_ite, RAMProg.exec_forRange,
                      RAMProg.exec_whileFuel]
                    simp only [z1, RAMState.setReg_regs_self,
                      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 19),
                      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 18), hz3]
                    by_cases h3 : st.regs 3 ≠ 0
                    · simp only [eq_true h3, ↓reduceIte, RAMState.setReg_regs_self,
                        RAMState.setReg_mem,
                        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 22),
                        RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 23)]
                      refine ⟨_, _, _, rfl, by omega, ?_, fun r hr ↦ by
                          simp [show r ≠ 24 by omega, show r ≠ 23 by omega,
                            show r ≠ 22 by omega],
                        by simp, fun _ _ ↦ rfl⟩
                      have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
                      have hlt_le : (if z.mem 24 w < z.mem 24 (w + 1) then 1 else 0) ≤ 1 := by
                        split_ifs <;> omega
                      repeat' first | apply max_le | omega
                    · simp only [eq_false h3, ↓reduceIte]
                      refine ⟨_, _, _, rfl, by omega, ?_, fun r hr ↦ by
                          simp [show r ≠ 24 by omega], by simp, fun _ _ ↦ rfl⟩
                      repeat' first | apply max_le | omega
                  rcases hExecLive with ⟨z2, sL, mL, hz2_eq, hsL_le, hmL_le, hz2_reg, hz2_24,
                    hz2_mem⟩
                  have hinner_eq : innerBody = RAMProg.seq
                      (.readIn 19 2 (.binOp .add (.reg 16) (.reg 18)))
                      (RAMProg.seq pLive pPush) := rfl
                  dsimp only; rw [hinner_eq]
                  rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
                    RAMProg.exec_whileFuel]
                  simp only [RAMState.setReg_regs_self,
                    RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 18), hz16]
                  rw [show (z.setReg 18 j).setReg 19 w = z1 from rfl, hz2_eq]; dsimp only
                  have hz2_r : ∀ r < 22, r ≠ 18 → r ≠ 19 → z2.regs r = z.regs r :=
                    fun r hr h18 h19 ↦ by rw [hz2_reg r hr]; simp [z1, h18, h19]
                  have hz2_19 : z2.regs 19 = w := by rw [hz2_reg 19 (by omega)]; simp [z1]
                  dsimp [-ne_eq, pPush, RAMProg.exec_ite, RAMProg.exec_forRange,
                    RAMProg.exec_whileFuel]
                  have h24_iff : z2.regs 24 ≠ 0 ↔ pred w := by rw [hz2_24]; exact hlive_iff
                  by_cases hlive : pred w
                  · have h24_ne : z2.regs 24 ≠ 0 := h24_iff.mpr hlive
                    simp only [eq_true h24_ne, ↓reduceIte, hz2_19, hz2_mem,
                      RAMState.setReg_regs_self,
                      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 20),
                      hz2_r 12 (by omega) (by decide) (by decide), hz12]
                    by_cases hseen : z.mem 27 w = u + 1
                    · simp only [hseen, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
                      refine ⟨⟨by simp [hz2_r 0 (by omega) (by decide) (by decide), hz0],
                        by simp [hz2_r 1 (by omega) (by decide) (by decide), hz1],
                        by simp [hz2_r 2 (by omega) (by decide) (by decide), hz2],
                        by simp [hz2_r 3 (by omega) (by decide) (by decide), hz3],
                        by simp [hz2_r 4 (by omega) (by decide) (by decide), hz4],
                        by simp [hz2_r 5 (by omega) (by decide) (by decide), hz5],
                        by simp [hz2_r 12 (by omega) (by decide) (by decide), hz12],
                        by simp [hz2_r 21 (by omega) (by decide) (by decide), hz21],
                        by simp [hz2_r 16 (by omega) (by decide) (by decide), hz16],
                        by simp [hz2_r 17 (by omega) (by decide) (by decide), hz17],
                        by simp [hz2_r 11 (by omega) (by decide) (by decide), hz11_ge],
                        by simp [hz2_r 11 (by omega) (by decide) (by decide)]; omega,
                        fun a ↦ by simp [hz2_mem, hzm20 a],
                        fun a ↦ by simp [hz2_mem, hzm22 a],
                        fun a ha ↦ by simp [hz2_mem, hzm23p a ha],
                        fun a ↦ by simp [hz2_mem, hzm24 a],
                        fun a ↦ by simp [hz2_mem, hzm25 a],
                        fun a ↦ by simp [hz2_mem, hzm26 a],
                        fun b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a ↦ by
                          simp [hz2_mem, hzmo b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a],
                        fun x ↦ by simp [hz2_mem, hzst27 x],
                        by simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 20),
                            hz2_r 11 (by omega) (by decide) (by decide)]
                           rw [bankSlice_eq_of_agree (s₂ := z) fun _ _ ↦ by simp [hz2_mem]]
                           exact hznd,
                        fun x ↦ by
                          simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 20),
                            hz2_r 11 (by omega) (by decide) (by decide), RAMState.setReg_mem,
                            hz2_mem]
                          rw [bankSlice_eq_of_agree (s₂ := z) fun _ _ ↦ by simp [hz2_mem]]
                          exact hzst_iff x,
                        fun x ↦ by
                          simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 20),
                            hz2_r 11 (by omega) (by decide) (by decide)]
                          rw [bankSlice_eq_of_agree (s₂ := z) fun _ _ ↦ by simp [hz2_mem],
                            hzmem_iff x]
                          constructor
                          · rintro (h1 | ⟨j', hj', h2, hp2⟩)
                            · exact Or.inl h1
                            · exact Or.inr ⟨j', by omega, h2, hp2⟩
                          · rintro (h1 | ⟨j', hj', h2, hp2⟩)
                            · exact Or.inl h1
                            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
                              · exact Or.inr ⟨j', hlt, h2, hp2⟩
                              · rw [← h2]; exact (hzmem_iff w).mp ((hzst_iff w).mp hseen)⟩,
                        by omega, ?_⟩
                      have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
                      have h24_le : z2.regs 24 ≤ 1 := by rw [hz2_24]; split_ifs <;> omega
                      have hB_NK : N * K + 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
                      have hB_E : E + 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
                      have hB_30 : 30 ≤ B := le_max_right _ _
                      clear_value B
                      repeat' first | apply max_le | exact hmL_le | omega
                    · simp only [hseen, ↓reduceIte, ne_self_iff_false,
                        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
                        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 20),
                        hz2_19, hz2_r 11 (by omega) (by decide) (by decide)]
                      set z' := (((z2.setReg 20 (z.mem 27 w)).setMem 27 w (u + 1)).setMem
                        23 (z.regs 11) w).setReg 11 (z.regs 11 + 1)
                      have hslice_eq : bankSlice z' 23 cur0 (z.regs 11 + 1) =
                          bankSlice z 23 cur0 (z.regs 11) ++ [w] := by
                        dsimp only [bankSlice_eq]
                        rw [show z.regs 11 + 1 - cur0 = (z.regs 11 - cur0) + 1 by omega,
                          List.range_succ, List.map_append, List.map_singleton]
                        congr 1
                        · refine List.map_congr_left fun p hp ↦ ?_
                          rw [List.mem_range] at hp
                          simp [z', RAMState.setMem_eq, show cur0 + p ≠ z.regs 11 by omega, hz2_mem]
                        · simp [z', RAMState.setMem_eq,
                            show cur0 + (z.regs 11 - cur0) = z.regs 11 by omega]
                      have hw_not_mem : w ∉ bankSlice z 23 cur0 (z.regs 11) := fun h ↦
                        hseen ((hzst_iff w).mpr h)
                      refine ⟨⟨by simp [z', hz2_r 0 (by omega) (by decide) (by decide), hz0],
                        by simp [z', hz2_r 1 (by omega) (by decide) (by decide), hz1],
                        by simp [z', hz2_r 2 (by omega) (by decide) (by decide), hz2],
                        by simp [z', hz2_r 3 (by omega) (by decide) (by decide), hz3],
                        by simp [z', hz2_r 4 (by omega) (by decide) (by decide), hz4],
                        by simp [z', hz2_r 5 (by omega) (by decide) (by decide), hz5],
                        by simp [z', hz2_r 12 (by omega) (by decide) (by decide), hz12],
                        by simp [z', hz2_r 21 (by omega) (by decide) (by decide), hz21],
                        by simp [z', hz2_r 16 (by omega) (by decide) (by decide), hz16],
                        by simp [z', hz2_r 17 (by omega) (by decide) (by decide), hz17],
                        by simp [z']; omega, by simp [z']; omega,
                        fun a ↦ by simp [z', RAMState.setMem_eq, hz2_mem, hzm20 a],
                        fun a ↦ by simp [z', RAMState.setMem_eq, hz2_mem, hzm22 a],
                        fun a ha ↦ by simp [z', RAMState.setMem_eq, show a ≠ z.regs 11 by omega,
                          hz2_mem, hzm23p a ha],
                        fun a ↦ by simp [z', RAMState.setMem_eq, hz2_mem, hzm24 a],
                        fun a ↦ by simp [z', RAMState.setMem_eq, hz2_mem, hzm25 a],
                        fun a ↦ by simp [z', RAMState.setMem_eq, hz2_mem, hzm26 a],
                        fun b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a ↦ by
                          simp [z', RAMState.setMem_eq, hb23, hb27, hz2_mem,
                            hzmo b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a],
                        fun x ↦ by
                          simp only [z', RAMState.setReg_mem, RAMState.setMem_eq,
                            show ¬ (27 : ℕ) = 23 by decide, false_and, ↓reduceIte, true_and,
                            hz2_mem]
                          split_ifs
                          · exact le_rfl
                          · exact hzst27 x,
                        by simp only [z', RAMState.setReg_regs_self]; rw [hslice_eq]
                           exact List.nodup_append.mpr ⟨hznd, List.nodup_singleton _,
                             fun x hx y hy ↦
                             by simp only [List.mem_singleton] at hy; subst hy; rintro rfl
                                exact hw_not_mem hx⟩,
                        fun x ↦ by
                          simp only [z', RAMState.setReg_regs_self]
                          rw [hslice_eq, List.mem_append, List.mem_singleton]
                          simp only [RAMState.setReg_mem, RAMState.setMem_eq,
                            show ¬ (27 : ℕ) = 23 by decide, false_and, ↓reduceIte, true_and,
                            hz2_mem]
                          by_cases hxw : x = w
                          · subst hxw; simp
                          · simp [hxw, hzst_iff x],
                        fun x ↦ by
                          simp only [z', RAMState.setReg_regs_self]
                          rw [hslice_eq, List.mem_append, List.mem_singleton, hzmem_iff x]
                          constructor
                          · rintro ((h1 | ⟨j', hj', h2, hp2⟩) | rfl)
                            · exact Or.inl h1
                            · exact Or.inr ⟨j', by omega, h2, hp2⟩
                            · exact Or.inr ⟨j, by omega, rfl, hlive⟩
                          · rintro (h1 | ⟨j', hj', h2, hp2⟩)
                            · exact Or.inl (Or.inl h1)
                            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
                              · exact Or.inl (Or.inr ⟨j', hlt, h2, hp2⟩)
                              · exact Or.inr h2.symm⟩,
                        by omega, ?_⟩
                      have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
                      have h24_le : z2.regs 24 ≤ 1 := by rw [hz2_24]; split_ifs <;> omega
                      have h27w : z.mem 27 w ≤ u + 1 := hzst27 w
                      have hB_NK : N * K + 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
                      have hB_E : E + 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
                      have hB_30 : 30 ≤ B := le_max_right _ _
                      clear_value B
                      repeat' first | apply max_le | exact hmL_le | omega
                  · have h24_eq : z2.regs 24 = 0 :=
                      Classical.not_not.mp (fun h ↦ hlive (h24_iff.mp h))
                    simp only [h24_eq, ne_self_iff_false, ↓reduceIte]
                    refine ⟨⟨by simp [hz2_r 0 (by omega) (by decide) (by decide), hz0],
                      by simp [hz2_r 1 (by omega) (by decide) (by decide), hz1],
                      by simp [hz2_r 2 (by omega) (by decide) (by decide), hz2],
                      by simp [hz2_r 3 (by omega) (by decide) (by decide), hz3],
                      by simp [hz2_r 4 (by omega) (by decide) (by decide), hz4],
                      by simp [hz2_r 5 (by omega) (by decide) (by decide), hz5],
                      by simp [hz2_r 12 (by omega) (by decide) (by decide), hz12],
                      by simp [hz2_r 21 (by omega) (by decide) (by decide), hz21],
                      by simp [hz2_r 16 (by omega) (by decide) (by decide), hz16],
                      by simp [hz2_r 17 (by omega) (by decide) (by decide), hz17],
                      by simp [hz2_r 11 (by omega) (by decide) (by decide), hz11_ge],
                      by simp [hz2_r 11 (by omega) (by decide) (by decide)]; omega,
                      fun a ↦ by simp [hz2_mem, hzm20 a],
                      fun a ↦ by simp [hz2_mem, hzm22 a],
                      fun a ha ↦ by simp [hz2_mem, hzm23p a ha],
                      fun a ↦ by simp [hz2_mem, hzm24 a],
                      fun a ↦ by simp [hz2_mem, hzm25 a],
                      fun a ↦ by simp [hz2_mem, hzm26 a],
                      fun b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a ↦ by
                        simp [hz2_mem, hzmo b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a],
                      fun x ↦ by simp [hz2_mem, hzst27 x],
                      by rw [hz2_r 11 (by omega) (by decide) (by decide),
                          bankSlice_eq_of_agree fun _ _ ↦ hz2_mem _ _]; exact hznd,
                      fun x ↦ by
                        rw [hz2_r 11 (by omega) (by decide) (by decide), hz2_mem,
                          bankSlice_eq_of_agree fun _ _ ↦ hz2_mem _ _]; exact hzst_iff x,
                      fun x ↦ by
                        rw [hz2_r 11 (by omega) (by decide) (by decide),
                          bankSlice_eq_of_agree fun _ _ ↦ hz2_mem _ _, hzmem_iff x]
                        constructor
                        · rintro (h1 | ⟨j', hj', h2, hp2⟩)
                          · exact Or.inl h1
                          · exact Or.inr ⟨j', by omega, h2, hp2⟩
                        · rintro (h1 | ⟨j', hj', h2, hp2⟩)
                          · exact Or.inl h1
                          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
                            · exact Or.inr ⟨j', hlt, h2, hp2⟩
                            · change w = x at h2; rw [h2] at hlive; exact (hlive hp2).elim⟩,
                      by omega, ?_⟩
                    have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
                    have hB_NK : N * K + 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
                    have hB_E : E + 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
                    have hB_30 : 30 ≤ B := le_max_right _ _
                    clear_value B
                    repeat' first | apply max_le | exact hmL_le | omega)
                tMid ⟨by simp [tMid, ht0], by simp [tMid, ht1], by simp [tMid, ht2],
                  by simp [tMid, ht3], by simp [tMid, ht4], by simp [tMid, ht5],
                  by simp [tMid, ht12], by simp [tMid, ht21], by simp [tMid], by simp [tMid],
                  by simp [tMid], by simp [tMid], htm20, htm22, htm23p, htm24, htm25, htm26,
                  htmo, htst27, by simpa [tMid, bankSlice_eq] using hnd,
                  fun w ↦ by simpa [tMid, bankSlice_eq] using hst_iff w,
                  fun w ↦ by simp [tMid, bankSlice_eq]⟩
              rcases hrIn : RAMProg.execFor 18 (innerBody.exec inp) (eOff - sOff) 0 tMid
                with ⟨tEnd, sIn, mIn⟩
              rw [hrIn] at hIn; dsimp only at hIn
              rcases hIn with ⟨⟨he0, he1, he2, he3, he4, he5, he12, he21, _, _, he11_ge, he11_le,
                hem20, hem22, hem23p, hem24, hem25, hem26, hemo, hest27, hend, hest_iff, hemem_iff⟩,
                hsIn, hmIn⟩
              have hmIn' : mIn ≤ B := hmIn.trans (max_le (by omega) le_rfl)
              have hK_le_NK : K ≤ N * K := Nat.le_mul_of_pos_left K (by omega)
              have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
              have hpeelM : ∃ mM, midBody.exec inp (t.setReg 13 c) = (tEnd, 10 + sIn, mM) ∧
                  mM ≤ B := by
                have hmid_eq : midBody = RAMProg.seq (.load 14 (.lit 20) (.reg 13))
                  (.ite (.reg 14)
                    (RAMProg.seq (.assign 15 (.binOp .add (.binOp .mul (.reg 12) (.reg 1))
                      (.reg 13)))
                    (RAMProg.seq (.readIn 16 1 (.reg 15))
                    (RAMProg.seq (.readIn 17 1 (.binOp .add (.reg 15) (.lit 1)))
                      (.forRange 18 (.binOp .sub (.reg 17) (.reg 16)) innerBody))))
                    .skip) := rfl
                have h1 : (RAMProg.load 14 (.lit 20) (.reg 13)).exec inp (t.setReg 13 c) =
                    ((t.setReg 13 c).setReg 14 1, 1, max (max 20 c) 1) := by
                  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
                  simp only [RAMState.setReg_regs_self, hbmp1]
                have hpre : ∃ mPre, (RAMProg.seq (.assign 15 (.binOp .add (.binOp .mul (.reg 12)
                      (.reg 1)) (.reg 13)))
                    (RAMProg.seq (.readIn 16 1 (.reg 15))
                      (.readIn 17 1 (.binOp .add (.reg 15) (.lit 1))))).exec inp
                      ((t.setReg 13 c).setReg 14 1) = (tMid, 6, mPre) ∧ mPre ≤ B := by
                  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
                  simp only [RAMState.setReg_regs_self,
                    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
                    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
                    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 14),
                    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 13),
                    RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14),
                    RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16), ht12, ht1]
                  refine ⟨_, rfl, ?_⟩
                  repeat' first | apply max_le | omega
                have hfor : (RAMProg.forRange 18 (.binOp .sub (.reg 17) (.reg 16))
                    innerBody).exec inp tMid =
                    (tEnd, 2 + sIn, max (max (eOff - sOff) (max eOff sOff)) mIn) := by
                  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
                  simp only [tMid, RAMState.setReg_regs_self,
                    RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17), hrIn]
                have hite : ∀ (pT : RAMProg), (RAMProg.ite (.reg 14) pT .skip).exec inp
                    ((t.setReg 13 c).setReg 14 1) =
                    let r := pT.exec inp ((t.setReg 13 c).setReg 14 1)
                    (r.1, 1 + r.2.1, max 1 r.2.2) := fun pT ↦ by
                  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
                  simp only [RAMState.setReg_regs_self, ne_eq, one_ne_zero, not_false_eq_true,
                    ↓reduceIte]
                have hass : ∀ (a b c d : RAMProg) (s0 : RAMState),
                    (RAMProg.seq a (RAMProg.seq b (RAMProg.seq c d))).exec inp s0 =
                    (RAMProg.seq (RAMProg.seq a (RAMProg.seq b c)) d).exec inp s0 :=
                  fun _ _ _ _ _ ↦ by
                    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
                    exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
                rcases hpre with ⟨mPre, hpre_eq, hmPre⟩
                rw [hmid_eq, hseq, h1]; dsimp only
                rw [hite]; dsimp only
                rw [hass, hseq, hpre_eq]; dsimp only
                rw [hfor]; dsimp only
                refine ⟨_, Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl), ?_⟩
                dsimp only [sOff, eOff]
                repeat' first | exact hmPre | exact hmIn' | apply max_le | omega
              rcases hpeelM with ⟨mM, hpeelM_eq, hmM⟩
              rw [hpeelM_eq]; dsimp only
              have hsumIn : (Finset.range (eOff - sOff)).sum (fun _ ↦ 27) = 27 * (eOff - sOff) := by
                simp; ring
              rw [hsumIn] at hsIn
              refine ⟨⟨he0, he1, he2, he3, he4, he5, he12, he21, by omega,
                by dsimp only [sOff, eOff] at he11_le
                   rw [show u * K + (c + 1) = u * K + c + 1 by omega]; omega,
                hem20, hem22, hem23p, hem24, hem25, hem26, hemo, hest27, hend, hest_iff,
                fun w ↦ ?_⟩, by omega, hmM⟩
              · rw [hemem_iff w, hmem_iff w]
                constructor
                · rintro (⟨hw, a, ha, hlt, hm, hp⟩ | ⟨j', hj', heq, hp⟩)
                  · exact ⟨hw, a, ha, by omega, hm, hp⟩
                  · rcases ((hdeg1 u hu c hc).2 w).mp
                        ⟨sOff + j', by dsimp only [sOff, inp, K]; omega,
                          by dsimp only [sOff, eOff, inp, K] at hj' ⊢; omega, heq⟩ with ⟨hw, he⟩
                    rw [hopt_a] at he
                    exact ⟨hw, aSym, ha_mem, by omega,
                      (AdjSigmaGraph.mem_toSigmaGraph_edges _ _ _ _).mp he, hp⟩
                · rintro ⟨hw, a, ha, hlt, hm, hp⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_c
                  · exact Or.inl ⟨hw, a, ha, hlt', hm, hp⟩
                  · have ha_eq : a = aSym := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
                    subst ha_eq
                    have he : (⟨u, hu⟩, optionCode.symm ⟨c, hc⟩, ⟨w,
                      hw⟩) ∈ D.toSigmaGraph.edges := by
                      rw [hopt_a]; exact (AdjSigmaGraph.mem_toSigmaGraph_edges _ _ _ _).mpr hm
                    rcases ((hdeg1 u hu c hc).2 w).mpr ⟨hw, he⟩ with ⟨p, hp1, hp2, hpv⟩
                    exact Or.inr ⟨p - sOff, by dsimp only [sOff, eOff, inp, K] at hp1 hp2 ⊢; omega,
                      by rw [show sOff + (p - sOff) = p by
                           dsimp only [sOff, inp, K] at hp1 ⊢; omega]
                         exact hpv, hp⟩
            · have hbmp0 : t.mem 20 c = 0 := by simp [hbmp_c, ha_mem]
              dsimp [-ne_eq, midBody, srpqMidBody, RAMProg.exec_ite, RAMProg.exec_forRange,
                RAMProg.exec_whileFuel]
              simp only [RAMState.setReg_regs_self, hbmp0,
                ne_self_iff_false, ↓reduceIte]
              have hslice_t : bankSlice ((t.setReg 13 c).setReg 14 0) 23 cur0
                  (((t.setReg 13 c).setReg 14 0).regs 11) = bankSlice t 23 cur0 (t.regs 11) := by
                simp [bankSlice_eq]
              have hK_le_NK : K ≤ N * K := Nat.le_mul_of_pos_left K (by omega)
              refine ⟨⟨by simp [ht0], by simp [ht1], by simp [ht2], by simp [ht3], by simp [ht4],
                by simp [ht5], by simp [ht12], by simp [ht21], by simp [ht11_ge],
                by simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
                    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13)]
                   rw [show u * K + (c + 1) = u * K + c + 1 by omega]; omega,
                htm20, htm22, htm23p, htm24, htm25, htm26, htmo, htst27,
                by rw [hslice_t]; exact hnd,
                fun w ↦ by rw [hslice_t]; exact hst_iff w,
                fun w ↦ ?_⟩, by omega, ?_⟩
              · rw [hslice_t, hmem_iff w]; constructor
                · rintro ⟨hw, a, ha, hlt, hm, hp⟩; exact ⟨hw, a, ha, by omega, hm, hp⟩
                · rintro ⟨hw, a, ha, hlt, hm, hp⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_c
                  · exact ⟨hw, a, ha, hlt', hm, hp⟩
                  · have ha_eq : a = aSym := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
                    subst ha_eq; exact (ha_mem ha).elim
              · repeat' first | apply max_le | omega)
        s0 ⟨by simp [s0, hs0], by simp [s0, hs1], by simp [s0, hs2], by simp [s0, hs3],
          by simp [s0], by simp [s0], by simp [s0], by simp [s0], by simp [s0, cur0],
          by simp [s0, cur0], fun a ↦ by simp [s0, RAMState.setMem_eq, hm20 a], fun _ ↦ rfl,
          fun a _ ↦ by simp [s0, RAMState.setMem_eq], fun a ↦ by simp [s0, RAMState.setMem_eq,
            hm24 a],
          fun a ↦ by simp [s0, RAMState.setMem_eq, hm25 a], fun a ↦ by simp [s0,
            RAMState.setMem_eq],
          fun b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a ↦ by
            simp [s0, RAMState.setMem_eq, hb22,
              hmo b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a],
          fun w ↦ by simp only [s0, RAMState.setReg_mem, RAMState.setMem_eq,
            show ¬ (27 : ℕ) =
            22 by decide, false_and, ↓reduceIte]; exact (hst27 w).trans (by omega),
          by simp [s0, bankSlice_eq, cur0],
          fun w ↦ by
            simp [s0, RAMState.setMem_eq, bankSlice_eq, cur0]
            have := hst27 w; omega,
          fun w ↦ by simp [s0, bankSlice_eq, cur0]⟩

-- Verifies the 3-level nested loop of `srpqBuildAdj1Prog` with pruning, `ActiveV1`, and `Δ_eff`.
theorem srpqBuildAdj1Prog_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (S₁ : Finset Sym) (pred : ℕ → Prop) (st : RAMState)
    (h0 : st.regs 0 = D.numVerts) (h1 : st.regs 1 = Fintype.card Sym + 1)
    (h2 : st.regs 2 = D.toGraphDB.edges.card)
    (h3_le : st.regs 3 ≤ 1)
    (hB1_0 : st.mem 20 0 = 0)
    (hB1 : ∀ a : Sym, st.mem 20 (1 + (Fintype.equivFin Sym a).val) = if a ∈ S₁ then 1 else 0)
    (hpred : ∀ v < D.numVerts,
      (if st.regs 3 ≠ 0 then st.mem 24 v < st.mem 24 (v + 1) else True) ↔ pred v)
    (h24_le : ∀ v ≤ D.numVerts, st.mem 24 v ≤ D.toGraphDB.edges.card)
    (hzero : ∀ b, b ≠ 20 → b ≠ 21 → b ≠ 24 → b ≠ 25 → b ≠ 28 → ∀ a, st.mem b a = 0) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let E := D.toGraphDB.edges.card
    let res := srpqBuildAdj1Prog.exec inp st
    let act := bankSlice res.1 26 0 (res.1.regs 5)
    res.1.regs 0 = N ∧ res.1.regs 1 = K ∧ res.1.regs 2 = E ∧ res.1.regs 3 = st.regs 3 ∧
    1 ≤ res.1.regs 4 ∧ res.1.regs 4 ≤ max 1 D.toGraphDB.maxDegree ∧
    res.1.regs 5 ≤ N ∧
    (∀ a, res.1.mem 24 a = st.mem 24 a) ∧
    (∀ a, res.1.mem 25 a = st.mem 25 a) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → b ≠ 25 → b ≠ 26 → b ≠ 27 → b ≠ 28 →
      ∀ a, res.1.mem b a = 0) ∧
    res.1.mem 22 N ≤ E ∧
    (∀ u < N, res.1.mem 22 u ≤ res.1.mem 22 (u + 1) ∧
      res.1.mem 22 (u + 1) ≤ res.1.mem 22 N ∧
      res.1.mem 22 (u + 1) - res.1.mem 22 u ≤ res.1.regs 4 ∧
      (bankSlice res.1 23 (res.1.mem 22 u) (res.1.mem 22 (u + 1))).Nodup ∧
      (∀ v, v ∈ bankSlice res.1 23 (res.1.mem 22 u) (res.1.mem 22 (u + 1)) ↔
        D.hasSymEdge S₁ u v ∧ pred v)) ∧
    act.Pairwise (· < ·) ∧
    (∀ u, u ∈ act ↔ u < N ∧ res.1.mem 22 u < res.1.mem 22 (u + 1)) ∧
    res.2.1 ≤ 28 * E + 12 * N * K + 18 * N + 12 ∧
    res.2.2 ≤ max (max (N * K + 1) (E + 1)) 30 := by
  dsimp only
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set B := max (max (N * K + 1) (E + 1)) 30
  have hcsr := csr_mono_and_deg D q
  rcases hcsr with ⟨hmono1, htot1, hdeg1⟩
  have hseq : ∀ (p₁ p₂ : RAMProg) (s : RAMState),
      (p₁.seq p₂).exec inp s =
        let r₁ := p₁.exec inp s; let r₂ := p₂.exec inp r₁.1
        (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := fun _ _ _ ↦ rfl
  set midBody := srpqMidBody
  set outerBody := RAMProg.seqList
    [ .store (.lit 22) (.reg 12) (.reg 11)
    , .assign 21 (.reg 11)
    , .forRange 13 (.reg 1) midBody
    , .assign 22 (.binOp .sub (.reg 11) (.reg 21))
    , .ite (.reg 22)
        (RAMProg.seqList
          [ .store (.lit 26) (.reg 5) (.reg 12)
          , .assign 5 (.binOp .add (.reg 5) (.lit 1))
          , .ite (.binOp .lt (.reg 4) (.reg 22)) (.assign 4 (.reg 22)) .skip ])
        .skip ]
  set OutInv : ℕ → RAMState → Prop := fun u s ↦
    s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 2 = E ∧ s.regs 3 = st.regs 3 ∧
    1 ≤ s.regs 4 ∧ (s.regs 4 ≤ max 1 D.toGraphDB.maxDegree ∧ s.regs 4 ≤ max 1 E) ∧ s.regs 5 ≤ u ∧
    s.regs 11 ≤ inp.read 1 (u * K) ∧
    (∀ a, s.mem 20 a = st.mem 20 a) ∧
    (∀ a, s.mem 24 a = st.mem 24 a) ∧
    (∀ a, s.mem 25 a = st.mem 25 a) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → b ≠ 25 → b ≠ 26 → b ≠ 27 → b ≠ 28 →
      ∀ a, s.mem b a = 0) ∧
    (∀ w, s.mem 27 w ≤ u) ∧
    (∀ v < u,
      let hi := if v + 1 < u then s.mem 22 (v + 1) else s.regs 11
      s.mem 22 v ≤ hi ∧ hi ≤ s.regs 11 ∧ hi - s.mem 22 v ≤ s.regs 4 ∧
      (bankSlice s 23 (s.mem 22 v) hi).Nodup ∧
      (∀ w, w ∈ bankSlice s 23 (s.mem 22 v) hi ↔ D.hasSymEdge S₁ v w ∧ pred w)) ∧
    (bankSlice s 26 0 (s.regs 5)).Pairwise (· < ·) ∧
    (∀ v, v ∈ bankSlice s 26 0 (s.regs 5) ↔
      v < u ∧ s.mem 22 v < (if v + 1 < u then s.mem 22 (v + 1) else s.regs 11))
  have hOut := RAMProg.execFor_inv 12 (outerBody.exec inp) N OutInv
    (fun u ↦ 28 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) + 12 * K + 17) B
    (fun u hu s hs ↦ by
      rcases hs with ⟨hs0, hs1, hs2, hs3, hs4_ge, hs4_le, hs5_le, hs11_le, hm20, hm24, hm25,
        hmo, hst27, hprev, hact_pw, hact_mem⟩
      set cur0 := s.regs 11
      have hcur0_E : cur0 ≤ E :=
        hs11_le.trans ((hmono1 (u * K) (N * K) (Nat.mul_le_mul_right K (by omega)) le_rfl).trans
          (le_of_eq htot1))
      set s0 := ((s.setReg 12 u).setMem 22 u cur0).setReg 21 cur0
      have hMid := srpqBuildAdj1_midLoop D q S₁ pred st s u hu h3_le hB1_0 hB1 hpred h24_le
        hs0 hs1 hs2 hs3 hs11_le hm20 hm24 hm25 hmo hst27
      rcases hrM : RAMProg.execFor 13 (midBody.exec inp) K 0 s0 with ⟨sM, sMc, mM⟩
      dsimp only at hMid
      have hrM' : RAMProg.execFor 13 (srpqMidBody.exec inp) K 0 s0 = (sM, sMc, mM) := hrM
      rw [hrM'] at hMid; dsimp only at hMid
      rcases hMid with ⟨⟨he0, he1, he2, he3, he4, he5, he12, he21, he11_ge, he11_le, hem20,
        hem22, hem23p, hem24, hem25, hem26, hemo, hest27, hend, _, hemem_iff⟩, hsM, hmM⟩
      change sM.regs 0 = N at he0
      change sM.regs 1 = K at he1
      change sM.regs 2 = E at he2
      change sM.regs 11 ≤ cur0 + (inp.read 1 (u * K + K) - inp.read 1 (u * K)) at he11_le
      change ∀ a, sM.mem 22 a = s0.mem 22 a at hem22
      change sMc ≤ K + (Finset.range K).sum
        (fun c ↦ 28 * (inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) + 11) at hsM
      set deg := sM.regs 11 - cur0
      have hu1K : u * K + K = (u + 1) * K := by ring
      have hmono_u : inp.read 1 (u * K) ≤ inp.read 1 ((u + 1) * K) :=
        hmono1 _ _ (by rw [← hu1K]; omega) (Nat.mul_le_mul_right K (by omega))
      have he11_E : sM.regs 11 ≤ E := by
        rw [hu1K] at he11_le
        have hle := (hmono1 ((u + 1) * K) (N * K) (Nat.mul_le_mul_right K (by omega)) le_rfl).trans
          (le_of_eq htot1)
        dsimp only [inp, N, K, E, cur0] at hs11_le he11_le hmono_u hle ⊢
        omega
      have hdeg_le_maxDeg : deg ≤ D.toGraphDB.maxDegree := by
        have hlen_eq : (bankSlice sM 23 cur0 (sM.regs 11)).length = deg := bankSlice_length _ _ _ _
        rw [← hlen_eq]
        refine nodup_hasSymEdge_length_le_maxDegree D S₁ hu hend fun w hw ↦ ?_
        rcases (hemem_iff w).mp hw with ⟨hwlt, a, ha, _, hm, _⟩
        exact ⟨hu, hwlt, a, ha, hm⟩
      have hsumM : (Finset.range K).sum
          (fun c ↦ 28 * (inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) + 11) =
          28 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) + 11 * K := by
        have htele : ∀ m ≤ K, (Finset.range m).sum
            (fun c ↦ inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) =
            inp.read 1 (u * K + m) - inp.read 1 (u * K) := fun m ↦ by
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [Finset.sum_range_succ, ih (by omega)]
            have hu1K_le : u * K + K ≤ N * K := by
              have : (u + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
              have : (u + 1) * K = u * K + K := by ring
              omega
            have h1 := hmono1 (u * K) (u * K +
              m) (by omega) (by dsimp only [N, K] at hu1K_le ⊢; omega)
            have h2 := hmono1 (u * K + m) (u * K + m + 1) (by omega)
              (by dsimp only [N, K] at hu1K_le ⊢; omega)
            rw [show u * K + (m + 1) = u * K + m + 1 by omega]
            dsimp only [inp, K] at h1 h2 ⊢; omega
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele K le_rfl]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, hu1K]; ring
      rw [hsumM] at hsM
      have hK_le_NK : K ≤ N * K := Nat.le_mul_of_pos_left K (by omega)
      have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
      have hmM' : mM ≤ B := hmM.trans (max_le (by omega) le_rfl)
      set pTail : RAMProg := RAMProg.seqList
        [ .assign 22 (.binOp .sub (.reg 11) (.reg 21))
        , .ite (.reg 22)
            (RAMProg.seqList
              [ .store (.lit 26) (.reg 5) (.reg 12)
              , .assign 5 (.binOp .add (.reg 5) (.lit 1))
              , .ite (.binOp .lt (.reg 4) (.reg 22)) (.assign 4 (.reg 22)) .skip ])
            .skip ]
      have houter_eq : outerBody = RAMProg.seq (.store (.lit 22) (.reg 12) (.reg 11))
        (RAMProg.seq (.assign 21 (.reg 11))
        (RAMProg.seq (.forRange 13 (.reg 1) midBody) pTail)) := rfl
      have hst0_exec : (RAMProg.seq (.store (.lit 22) (.reg 12) (.reg 11))
          (.assign 21 (.reg 11))).exec inp (s.setReg 12 u) =
          (s0, 2, max (max 22 (max u cur0)) cur0) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12)]
        rfl
      have hforM_exec : (RAMProg.forRange 13 (.reg 1) midBody).exec inp s0 =
          (sM, 1 + sMc, max K mM) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [s0, RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 21), RAMState.setMem_regs,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12), hs1, hrM]
      have hassO : ∀ (a b c d : RAMProg) (st' : RAMState),
          (RAMProg.seq a (RAMProg.seq b (RAMProg.seq c d))).exec inp st' =
          (RAMProg.seq (RAMProg.seq a b) (RAMProg.seq c d)).exec inp st' :=
        fun _ _ _ _ _ ↦ by
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          exact Prod.ext rfl (Prod.ext (by dsimp only; omega)
            (by dsimp only; simp only [max_assoc]))
      dsimp only
      rw [houter_eq, hassO, hseq, hst0_exec]; dsimp only
      rw [hseq, hforM_exec]; dsimp only
      dsimp [-ne_eq, pTail, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [he21, RAMState.setReg_regs_self]
      have hcommon_prev : ∀ (sEnd : RAMState),
          sEnd.regs 11 = sM.regs 11 → sEnd.regs 4 ≥ max (s.regs 4) deg →
          (∀ a, sEnd.mem 22 a = s0.mem 22 a) → (∀ a, sEnd.mem 23 a = sM.mem 23 a) →
          ∀ v < u + 1,
            let hi := if v + 1 < u + 1 then sEnd.mem 22 (v + 1) else sEnd.regs 11
            sEnd.mem 22 v ≤ hi ∧ hi ≤ sEnd.regs 11 ∧ hi - sEnd.mem 22 v ≤ sEnd.regs 4 ∧
            (bankSlice sEnd 23 (sEnd.mem 22 v) hi).Nodup ∧
            (∀ w, w ∈ bankSlice sEnd 23 (sEnd.mem 22 v) hi ↔ D.hasSymEdge S₁ v w ∧ pred w) := by
        intro sEnd hE11 hE4 hE22 hE23 v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvu | heq
        · have hpv := hprev v hvu
          have hm22_v : sEnd.mem 22 v = s.mem 22 v := by
            rw [hE22 v]; simp [s0, RAMState.setMem_eq, show v ≠ u by omega]
          have hhi_eq : (if v + 1 < u + 1 then sEnd.mem 22 (v + 1) else sEnd.regs 11) =
              if v + 1 < u then s.mem 22 (v + 1) else cur0 := by
            simp only [show v + 1 < u + 1 by omega, ↓reduceIte, hE22 (v + 1)]
            by_cases hlt' : v + 1 < u
            · simp [hlt', s0, RAMState.setMem_eq, show v + 1 ≠ u by omega]
            · simp [s0, RAMState.setMem_eq, show v + 1 = u by omega]
          have hslice_eq : bankSlice sEnd 23 (sEnd.mem 22 v)
              (if v + 1 < u + 1 then sEnd.mem 22 (v + 1) else sEnd.regs 11) =
              bankSlice s 23 (s.mem 22 v) (if v + 1 < u then s.mem 22 (v + 1) else cur0) := by
            rw [hm22_v, hhi_eq]
            exact bankSlice_eq_of_agree fun p hp ↦ (hE23 _).trans (hem23p _ (by omega))
          dsimp only at hpv ⊢
          rw [hslice_eq, hm22_v, hhi_eq, hE11]
          exact ⟨hpv.1, hpv.2.1.trans he11_ge, hpv.2.2.1.trans (le_trans (le_max_left _ _) hE4),
            hpv.2.2.2.1, hpv.2.2.2.2⟩
        · subst v
          have hm22_u : sEnd.mem 22 u = cur0 := by rw [hE22 u]; simp [s0, RAMState.setMem_eq]
          simp only [lt_self_iff_false, ↓reduceIte, hm22_u, hE11]
          have hslice_eq : bankSlice sEnd 23 cur0 (sM.regs 11) =
            bankSlice sM 23 cur0 (sM.regs 11) :=
            bankSlice_eq_of_agree fun _ _ ↦ hE23 _
          rw [hslice_eq]
          refine ⟨he11_ge, le_rfl, (le_max_right _ _).trans hE4, hend, fun w ↦ ?_⟩
          rw [hemem_iff w]
          constructor
          · rintro ⟨hw, a, ha, _, hm, hp⟩; exact ⟨⟨hu, hw, a, ha, hm⟩, hp⟩
          · rintro ⟨⟨_, hw, a, ha, hm⟩, hp⟩
            have hlt_K : 1 + (Fintype.equivFin Sym a).val < K := by
              have := (Fintype.equivFin Sym a).isLt; omega
            exact ⟨hw, a, ha, hlt_K, hm, hp⟩
      have hdeg_def : sM.regs 11 - s.regs 11 = deg := rfl
      have h4_le_B : s.regs 4 ≤ B := by
        have h4E : s.regs 4 ≤ max 1 E := hs4_le.2
        have : max 1 E ≤ B := max_le (by omega) (by omega)
        omega
      have hdeg_le_B : deg ≤ B := by omega
      simp only [hdeg_def]
      by_cases hdeg0 : deg ≠ 0
      · simp only [eq_true hdeg0, ↓reduceIte, RAMState.setMem_regs, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 22),
          RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 22),
          RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
          RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 22),
          RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 5), he5, he12, he4]
        set sA := (((sM.setReg 22 deg).setMem 26 (s.regs 5) u).setReg 5 (s.regs 5 + 1))
        set sEnd := if s.regs 4 < deg then sA.setReg 4 deg else sA
        have hsEnd_mem : ∀ b a, sEnd.mem b a = sA.mem b a := fun b a ↦ by
          dsimp only [sEnd]; split_ifs <;> rfl
        have hsEnd_reg : ∀ r ≠ 4, sEnd.regs r = sA.regs r := fun r hr ↦ by
          dsimp only [sEnd]; split_ifs with h <;> simp [hr]
        have hsEnd_4 : sEnd.regs 4 = max (s.regs 4) deg := by
          dsimp only [sEnd]; split_ifs with h
          · simp [max_eq_right h.le]
          · simp [sA, he4, max_eq_left (Nat.le_of_not_lt h)]
        have hact_eq : bankSlice sEnd 26 0 (sEnd.regs 5) =
            bankSlice s 26 0 (s.regs 5) ++ [u] := by
          rw [hsEnd_reg 5 (by decide)]
          simp only [sA, RAMState.setReg_regs_self]
          dsimp only [bankSlice_eq]
          rw [Nat.sub_zero, Nat.sub_zero, List.range_succ, List.map_append, List.map_singleton]
          congr 1
          · refine List.map_congr_left fun p hp ↦ ?_
            rw [List.mem_range] at hp
            rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, show p ≠ s.regs 5 by omega, hem26]
          · rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq]
        have hEnd_goal : OutInv (u + 1) sEnd := by
          refine ⟨by rw [hsEnd_reg 0 (by decide)]; simp [sA, he0],
            by rw [hsEnd_reg 1 (by decide)]; simp [sA, he1],
            by rw [hsEnd_reg 2 (by decide)]; simp [sA, he2],
            by rw [hsEnd_reg 3 (by decide)]; simp [sA, he3],
            by rw [hsEnd_4]; exact hs4_ge.trans (le_max_left _ _),
            ⟨by rw [hsEnd_4]; exact max_le hs4_le.1 (hdeg_le_maxDeg.trans (le_max_right _ _)),
             by rw [hsEnd_4]
                exact max_le hs4_le.2 ((show deg ≤ E by omega).trans (le_max_right _ _))⟩,
            by rw [hsEnd_reg 5 (by decide)]; simp [sA]; omega,
            by rw [hsEnd_reg 11 (by decide)]; simp [sA]; rw [hu1K] at he11_le; omega,
            fun a ↦ by rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, hem20 a],
            fun a ↦ by rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, hem24 a],
            fun a ↦ by rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, hem25 a],
            fun b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a ↦ by
              rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, hb26,
                hemo b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a],
            fun w ↦ by rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, hest27 w],
            hcommon_prev sEnd (by rw [hsEnd_reg 11 (by decide)]; simp [sA])
              (by rw [hsEnd_4])
              (fun a ↦ by rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, hem22 a])
              (fun a ↦ by rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq]),
            ?_, fun v ↦ ?_⟩
          · rw [hact_eq, List.pairwise_append]
            refine ⟨hact_pw, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
            simp only [List.mem_singleton] at hy; subst hy
            exact ((hact_mem x).mp hx).1
          · rw [hact_eq, List.mem_append, List.mem_singleton, hact_mem v]
            have hE11 : sEnd.regs 11 = sM.regs 11 := by rw [hsEnd_reg 11 (by decide)]; simp [sA]
            have hE22 : ∀ a, sEnd.mem 22 a = s0.mem 22 a := fun a ↦ by
              rw [hsEnd_mem]; simp [sA, RAMState.setMem_eq, hem22 a]
            constructor
            · rintro (⟨hvu, hlt⟩ | heq)
              · refine ⟨by omega, ?_⟩
                simp only [show v + 1 < u + 1 by omega, ↓reduceIte, hE22 v, hE22 (v + 1)]
                by_cases hlt' : v + 1 < u
                · simpa [hlt', s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 ≠
                  u by omega] using hlt
                · simpa [s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 =
                  u by omega] using hlt
              · subst v
                refine ⟨by omega, ?_⟩
                simp [hE22 u, hE11, s0, RAMState.setMem_eq]
                omega
            · rintro ⟨hv_lt, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv_lt with hvu | heq
              · left; refine ⟨hvu, ?_⟩
                simp only [show v + 1 < u + 1 by omega, ↓reduceIte, hE22 v, hE22 (v + 1)] at hlt
                by_cases hlt' : v + 1 < u
                · simpa [hlt', s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 ≠
                  u by omega] using hlt
                · simpa [s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 =
                  u by omega] using hlt
              · exact Or.inr heq
        have hB_NK : N * K + 1 ≤ B := by omega
        have hB_E : E ≤ B := by omega
        have hB_30 : 30 ≤ B := by omega
        have hB_s5 : s.regs 5 + 1 ≤ B := by omega
        have hB_u : u + 1 ≤ B := by omega
        have hB_c0 : cur0 ≤ B := by omega
        have hB_s11 : sM.regs 11 ≤ B := by omega
        clear_value B
        by_cases hlt4 : s.regs 4 < deg
        · simp only [hlt4, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          have hEq : sA.setReg 4 deg = sEnd := by simp [sEnd, hlt4]
          rw [hEq]
          refine ⟨hEnd_goal, by omega, ?_⟩
          repeat' first | apply max_le | exact hmM' | exact h4_le_B | exact hdeg_le_B | omega
        · simp only [hlt4, ↓reduceIte, ne_self_iff_false]
          have hEq : sA = sEnd := by simp [sEnd, hlt4]
          rw [hEq]
          refine ⟨hEnd_goal, by omega, ?_⟩
          repeat' first | apply max_le | exact hmM' | exact h4_le_B | exact hdeg_le_B | omega
      · have hdeg_eq0 : deg = 0 := Classical.not_not.mp hdeg0
        simp only [eq_false hdeg0, ↓reduceIte]
        set sEnd := sM.setReg 22 deg
        have hact_eq : bankSlice sEnd 26 0 (sEnd.regs 5) = bankSlice s 26 0 (s.regs 5) := by
          simp only [sEnd, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 22), he5]
          exact bankSlice_eq_of_agree fun _ _ ↦ hem26 _
        refine ⟨⟨by simp [sEnd, he0], by simp [sEnd, he1], by simp [sEnd, he2],
          by simp [sEnd, he3], by simp [sEnd, he4, hs4_ge],
          ⟨by simp [sEnd, he4, hs4_le.1], by simp [sEnd, he4, hs4_le.2]⟩,
          by simp [sEnd, he5]; omega, by simp [sEnd]; rw [hu1K] at he11_le; omega,
          hem20, hem24, hem25, hemo, hest27,
          hcommon_prev sEnd (by simp [sEnd]) (by simp [sEnd, he4, hdeg_eq0]) hem22
            (fun _ ↦ rfl),
          by rw [hact_eq]; exact hact_pw, fun v ↦ ?_⟩, by omega, ?_⟩
        · rw [hact_eq, hact_mem v]
          constructor
          · rintro ⟨hvu, hlt⟩
            refine ⟨by omega, ?_⟩
            simp only [sEnd, RAMState.setReg_mem, show v + 1 < u + 1 by omega, ↓reduceIte,
              hem22 v, hem22 (v + 1)]
            by_cases hlt' : v + 1 < u
            · simpa [hlt', s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 ≠
              u by omega] using hlt
            · simpa [s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 = u by omega] using hlt
          · rintro ⟨hv_lt, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv_lt with hvu | heq
            · refine ⟨hvu, ?_⟩
              simp only [sEnd, RAMState.setReg_mem, show v + 1 < u + 1 by omega, ↓reduceIte,
                hem22 v, hem22 (v + 1)] at hlt
              by_cases hlt' : v + 1 < u
              · simpa [hlt', s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 ≠
                u by omega] using hlt
              · simpa [s0, RAMState.setMem_eq, show v ≠ u by omega, show v + 1 =
                u by omega] using hlt
            · subst v
              simp [sEnd, hem22 u, s0, RAMState.setMem_eq] at hlt
              omega
        · have hB_30 : 30 ≤ B := by omega
          have hB_K : K ≤ B := by omega
          have hB_u : u + 1 ≤ B := by omega
          have hB_c0 : cur0 ≤ B := by omega
          have hB_s11 : sM.regs 11 ≤ B := by omega
          clear_value B
          repeat' first | apply max_le | exact hmM' | exact hdeg_le_B | omega)
    (((st.setReg 11 0).setReg 5 0).setReg 4 1)
    ⟨by simp [h0], by simp [h1], by simp [h2], by simp, by simp,
      ⟨by simp, by simp⟩, by simp, by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun b hb20 hb21 _ _ hb24 hb25 _ _ hb28 a ↦ hzero b hb20 hb21 hb24 hb25 hb28 a,
      fun w ↦ by simp [hzero 27 (by decide) (by decide) (by decide) (by decide) (by decide) w],
      fun _ hv ↦ (Nat.not_lt_zero _ hv).elim, by simp [bankSlice_eq],
        fun _ ↦ by simp [bankSlice_eq]⟩
  rcases hrO : RAMProg.execFor 12 (outerBody.exec inp) N 0
      (((st.setReg 11 0).setReg 5 0).setReg 4 1) with ⟨stO, sO, mO⟩
  rw [hrO] at hOut; dsimp only at hOut
  rcases hOut with ⟨⟨hO0, hO1, hO2, hO3, hO4_ge, hO4_le, hO5_le, hO11_le, _, hOm24, hOm25, hOmo, _,
    hOprev, hOact_pw, hOact_mem⟩, hsO, hmO⟩
  rw [htot1] at hO11_le
  set stF := stO.setMem 22 N (stO.regs 11)
  have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
  have hmO' : mO ≤ B := hmO.trans (max_le (by omega) le_rfl)
  have hExec : ∃ mF, srpqBuildAdj1Prog.exec inp st = (stF, 5 + sO, mF) ∧ mF ≤ B := by
    have hprog : srpqBuildAdj1Prog = RAMProg.seq (.assign 11 (.lit 0))
      (RAMProg.seq (.assign 5 (.lit 0))
      (RAMProg.seq (.assign 4 (.lit 1))
      (RAMProg.seq (.forRange 12 (.reg 0) outerBody)
        (.store (.lit 22) (.reg 0) (.reg 11))))) := rfl
    have hpre3 : (RAMProg.seq (.assign 11 (.lit 0))
        (RAMProg.seq (.assign 5 (.lit 0)) (.assign 4 (.lit 1)))).exec inp st =
        (((st.setReg 11 0).setReg 5 0).setReg 4 1, 3, max 0 (max 0 1)) := rfl
    have hforO : (RAMProg.forRange 12 (.reg 0) outerBody).exec inp
        (((st.setReg 11 0).setReg 5 0).setReg 4 1) = (stO, 1 + sO, max N mO) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 5),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11), h0, hrO]
    have htail : (RAMProg.store (.lit 22) (.reg 0) (.reg 11)).exec inp stO =
        (stF, 1, max 22 (max N (stO.regs 11))) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hO0]
    have hass5 : ∀ (a b c d e : RAMProg) (s0 : RAMState),
        (RAMProg.seq a (RAMProg.seq b (RAMProg.seq c (RAMProg.seq d e)))).exec inp s0 =
        (RAMProg.seq (RAMProg.seq a (RAMProg.seq b c)) (RAMProg.seq d e)).exec inp s0 :=
      fun _ _ _ _ _ _ ↦ by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; simp only [max_assoc]))
    rw [hprog, hass5, hseq, hpre3]; dsimp only
    rw [hseq, hforO]; dsimp only
    rw [htail]; dsimp only
    refine ⟨_, Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl), ?_⟩
    repeat' first | exact hmO' | apply max_le | omega
  rcases hExec with ⟨mF, hExec_eq, hmF_le⟩
  rw [hExec_eq]; dsimp only
  have hsumO : (Finset.range N).sum
      (fun u ↦ 28 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) + 12 * K + 17) =
      28 * E + 12 * N * K + 17 * N := by
    have htele : ∀ m ≤ N, (Finset.range m).sum
        (fun u ↦ inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) =
        inp.read 1 (m * K) - inp.read 1 0 := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        have h1 := hmono1 0 (m * K) (Nat.zero_le _) (Nat.mul_le_mul_right K (by omega))
        have h2 := hmono1 (m * K) ((m + 1) * K) (Nat.mul_le_mul_right K (by omega))
          (Nat.mul_le_mul_right K (by omega))
        dsimp only [inp, K] at h1 h2 ⊢; omega
    have h0_read : inp.read 1 0 = 0 := by
      have := (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.2.2.2.2.1
      dsimp only [RAMInput.read_eq] at this ⊢; simpa [inp, encodeDBQuery_eq,
        encodeAdjGraph_eq] using this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htele N le_rfl,
      htot1, h0_read, Nat.sub_zero]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  rw [hsumO] at hsO
  have hact_F : bankSlice stF 26 0 (stF.regs 5) = bankSlice stO 26 0 (stO.regs 5) :=
    bankSlice_eq_of_agree fun _ _ ↦ by simp [stF, RAMState.setMem_eq]
  refine ⟨by simpa [stF] using hO0, by simp [stF, hO1], by simp [stF, hO2], by simp [stF, hO3],
    by simp [stF, hO4_ge], by simp [stF, hO4_le.1], by simpa [stF] using hO5_le,
    fun a ↦ by simp [stF, RAMState.setMem_eq, hOm24 a],
    fun a ↦ by simp [stF, RAMState.setMem_eq, hOm25 a],
    fun b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a ↦ by
      simp [stF, RAMState.setMem_eq, hb22, hOmo b hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 a],
    by simpa [stF, RAMState.setMem_eq, N] using hO11_le, fun u hu ↦ ?_,
    by rw [hact_F]; exact hOact_pw, fun u ↦ ?_, by dsimp only [N, K, E] at hsO ⊢; omega, hmF_le⟩
  · have hpu := hOprev u hu
    have hm22_u : stF.mem 22 u = stO.mem 22 u := by
      simp [stF, RAMState.setMem_eq, show u ≠ N by omega]
    have hm22_N : stF.mem 22 N = stO.regs 11 := by simp [stF, RAMState.setMem_eq]
    have hm22_u1 : stF.mem 22 (u + 1) =
        if u + 1 < N then stO.mem 22 (u + 1) else stO.regs 11 := by
      by_cases hlt' : u + 1 < N
      · simp [stF, RAMState.setMem_eq, hlt', show u + 1 ≠ N by omega]
      · simp [stF, RAMState.setMem_eq, show u + 1 = N by omega]
    have hslice_eq : bankSlice stF 23 (stF.mem 22 u) (stF.mem 22 (u + 1)) =
        bankSlice stO 23 (stO.mem 22 u) (if u + 1 < N then stO.mem 22 (u +
          1) else stO.regs 11) := by
      rw [hm22_u, hm22_u1]
      exact bankSlice_eq_of_agree fun p _ ↦ by simp [stF, RAMState.setMem_eq]
    dsimp only at hpu
    rw [hslice_eq, hm22_u, hm22_N, hm22_u1]
    exact hpu
  · rw [hact_F, hOact_mem u]
    constructor
    · rintro ⟨hu, hlt⟩
      refine ⟨hu, ?_⟩
      have hm22_u : stF.mem 22 u = stO.mem 22 u := by
        simp [stF, RAMState.setMem_eq, show u ≠ N by omega]
      have hm22_u1 : stF.mem 22 (u + 1) =
          if u + 1 < N then stO.mem 22 (u + 1) else stO.regs 11 := by
        by_cases hlt' : u + 1 < N
        · simp [stF, RAMState.setMem_eq, hlt', show u + 1 ≠ N by omega]
        · simp [stF, RAMState.setMem_eq, show u + 1 = N by omega]
      rw [hm22_u, hm22_u1]; exact hlt
    · rintro ⟨hu, hlt⟩
      refine ⟨hu, ?_⟩
      have hm22_u : stF.mem 22 u = stO.mem 22 u := by
        simp [stF, RAMState.setMem_eq, show u ≠ N by omega]
      have hm22_u1 : stF.mem 22 (u + 1) =
          if u + 1 < N then stO.mem 22 (u + 1) else stO.regs 11 := by
        by_cases hlt' : u + 1 < N
        · simp [stF, RAMState.setMem_eq, hlt', show u + 1 ≠ N by omega]
        · simp [stF, RAMState.setMem_eq, show u + 1 = N by omega]
      rw [hm22_u, hm22_u1] at hlt; exact hlt

/-! ### 5. Combined `srpqPrepProg_spec` -/

/-- Exact postcondition of `srpqPrepProg` on any `(D, q)` with `q ∈ SRPQ`. -/
@[expose] def SRPQPrepPost {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (st : RAMState) : Prop :=
  let N := D.numVerts
  let E := D.toGraphDB.edges.card
  let act := bankSlice st 26 0 (st.regs 5)
  st.regs 0 = N ∧ st.regs 1 = Fintype.card Sym + 1 ∧ st.regs 2 = E ∧
  st.regs 3 ≤ 1 ∧ 1 ≤ st.regs 4 ∧ st.regs 4 ≤ max 1 D.toGraphDB.maxDegree ∧
  st.regs 5 ≤ N ∧ st.regs 6 = 0 ∧ st.regs 7 = 0 ∧ st.regs 8 = 0 ∧
  st.regs 9 = 0 ∧ st.regs 10 = 0 ∧
  (∀ a, st.mem 29 a = 0) ∧ (∀ a, st.mem 30 a = 0) ∧
  st.mem 22 N ≤ E ∧
  act.Pairwise (· < ·) ∧
  (∀ u, u ∈ act ↔ u < N ∧ st.mem 22 u < st.mem 22 (u + 1)) ∧
  (st.regs 3 = 0 →
    ∀ u < N,
      st.mem 22 u ≤ st.mem 22 (u + 1) ∧ st.mem 22 (u + 1) ≤ st.mem 22 N ∧
      st.mem 22 (u + 1) - st.mem 22 u ≤ st.regs 4 ∧
      (bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1))).Nodup ∧
      (∀ w, w ∈ bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1)) ↔ (u, w) ∈ D.rpqEvalNat q)) ∧
  (st.regs 3 = 1 →
    ∃ r₁ r₂ : RE Sym, IsSymAlt r₁ ∧ IsSymAlt r₂ ∧ q = .concat r₁ r₂ ∧
      st.mem 24 N ≤ E ∧
      (∀ v < N,
        st.mem 24 v ≤ st.mem 24 (v + 1) ∧ st.mem 24 (v + 1) ≤ st.mem 24 N ∧
        (bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1))).Nodup ∧
        (∀ w, w ∈ bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1)) ↔
          D.hasSymEdge r₂.symSet v w)) ∧
      (∀ u < N,
        st.mem 22 u ≤ st.mem 22 (u + 1) ∧ st.mem 22 (u + 1) ≤ st.mem 22 N ∧
        st.mem 22 (u + 1) - st.mem 22 u ≤ st.regs 4 ∧
        (bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1))).Nodup ∧
        (∀ v, v ∈ bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1)) ↔
          D.hasSymEdge r₁.symSet u v ∧ ∃ w, D.hasSymEdge r₂.symSet v w)))

/-- Full specification of `srpqPrepProg` on any `q ∈ SRPQ`: establishes `SRPQPrepPost` in
`O(|D| + |q|)` steps with polynomial word bound. -/
theorem srpqPrepProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (hq : q ∈ SRPQ) :
    let inp := encodeDBQuery (D, q)
    let r := srpqPrepProg.exec inp .init
    SRPQPrepPost D q r.1 ∧
    r.2.1 ≤ 46 * D.toGraphDB.edges.card + 24 * D.numVerts * (Fintype.card Sym + 1) +
      24 * D.numVerts + 12 * q.toPrefixTokens.length + 45 ∧
    r.2.2 ≤ max (max (D.numVerts * (Fintype.card Sym + 1) + 1) (D.toGraphDB.edges.card + 1))
      (max (q.toPrefixTokens.length + 1) (Fintype.card Sym + 31)) := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set L := q.toPrefixTokens.length
  have hseq : ∀ (p₁ p₂ : RAMProg) (s : RAMState),
      (p₁.seq p₂).exec inp s =
        let r₁ := p₁.exec inp s; let r₂ := p₂.exec inp r₁.1
        (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := fun _ _ _ ↦ rfl
  have hP := srpqParseProg_spec D q hq
  rcases hrP : srpqParseProg.exec inp .init with ⟨st1, s1, m1⟩
  dsimp only at hP; rw [hrP] at hP; dsimp only at hP
  rcases hP with ⟨h1_0, h1_1, h1_2, h1_o, _, _, h1_20_0, h1_21_0, h1_q, hs1, hm1⟩
  have hN_le_NK : N ≤ N * K := by
    have : 1 ≤ K := by omega
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * K := Nat.mul_le_mul_left N this
  rcases hq with hsa | ⟨r₁, r₂, h₁, h₂, rfl⟩
  · -- Case `IsSymAlt q`
    have h1_q' : st1.regs 3 = 0 ∧
        (∀ a : Sym, st1.mem 20 (1 + (Fintype.equivFin Sym a).val) =
          if a ∈ q.symSet then 1 else 0) ∧
        (∀ c, st1.mem 21 c = 0) := by
      cases hsa with
      | sym a => exact h1_q
      | alt _ _ => exact h1_q
    have hB2_exec : srpqBuildAdj2Prog.exec inp st1 = (st1, 1, 0) := by
      dsimp [-ne_eq, srpqBuildAdj2Prog_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp [h1_q'.1]
    have hA1 := srpqBuildAdj1Prog_spec D q q.symSet (fun _ ↦ True) st1 h1_0 h1_1 h1_2
      (by omega) h1_20_0 h1_q'.2.1 (fun _ _ ↦ by simp [h1_q'.1])
      (fun v _ ↦ by simp [h1_o 24 (by decide) (by decide) v])
      (fun b hb20 hb21 _ _ _ a ↦ h1_o b hb20 hb21 a)
    rcases hrA1 : srpqBuildAdj1Prog.exec inp st1 with ⟨st3, s3, m3⟩
    dsimp only at hA1; rw [hrA1] at hA1; dsimp only at hA1
    rcases hA1 with ⟨h3_0, h3_1, h3_2, h3_3, h3_4ge, h3_4le, h3_5le, _, _, h3_o, h3_22N,
      h3_u, h3_act_pw, h3_act_mem, hs3, hm3⟩
    have hExec : srpqPrepProg.exec inp .init =
        ((((((st3.setReg 6 0).setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0),
          s1 + (1 + (s3 + 5)), max m1 (max 0 (max m3 0))) := by
      dsimp only [srpqPrepProg_eq, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hseq, hrP]; dsimp only
      rw [hseq, hB2_exec]; dsimp only
      rw [hseq, hrA1]; dsimp only
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rfl
    dsimp only; rw [hExec]; dsimp only
    set stF := ((((st3.setReg 6 0).setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0
    have hmemF : ∀ b a, stF.mem b a = st3.mem b a := fun _ _ ↦ rfl
    refine ⟨⟨by simp [stF, h3_0], by simp [stF, h3_1], by simp [stF, h3_2],
      by simp [stF, h3_3, h1_q'.1], by simp [stF, h3_4ge], by simp [stF, h3_4le],
      by simp [stF, h3_5le], by simp [stF], by simp [stF], by simp [stF], by simp [stF],
      by simp [stF],
      fun a ↦ h3_o 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) a,
      fun a ↦ h3_o 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) a,
      h3_22N, by simpa [stF, bankSlice_eq] using h3_act_pw,
      fun u ↦ by simpa [stF, bankSlice_eq] using h3_act_mem u,
      fun _ u hu ↦ by
        rcases h3_u u hu with ⟨a1, a2, a3, a4, a5⟩
        refine ⟨a1, a2, by simpa [stF] using a3, a4, fun w ↦ ?_⟩
        change w ∈ bankSlice st3 23 (st3.mem 22 u) (st3.mem 22 (u + 1)) ↔ _
        rw [a5 w, rpqEvalNat_isSymAlt D hsa u w]; simp,
      fun h31 ↦ by simp [stF, h3_3, h1_q'.1] at h31⟩,
      by have h24 : 24 * D.numVerts * K =
             12 * D.numVerts * (Fintype.card Sym + 1) +
               12 * D.numVerts * (Fintype.card Sym + 1) := by dsimp only [K]; ring
         omega, ?_⟩
    set M := max (max (D.numVerts * K + 1) (E + 1)) (max (L + 1) (Fintype.card Sym + 31))
    have hM1 : D.numVerts * K + 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hM2 : E + 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hM3 : L + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM4 : Fintype.card Sym + 31 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [N, K, E, L] at hN_le_NK hM1 hM2 hM3
    clear_value M
    exact max_le (hm1.trans (by repeat' first | apply max_le | omega))
      (max_le (Nat.zero_le _) (max_le (hm3.trans (by repeat' first | apply max_le | omega))
        (Nat.zero_le _)))
  · -- Case `q = .concat r₁ r₂`
    rcases h1_q with ⟨h1_3, h1_B1, h1_B2⟩
    have hA2 := srpqBuildAdj2Prog_spec D r₁ r₂ st1 h1_0 h1_1 h1_2 h1_3 h1_21_0 h1_B2 h1_o
    rcases hrA2 : srpqBuildAdj2Prog.exec inp st1 with ⟨st2, s2, m2⟩
    dsimp only at hA2; rw [hrA2] at hA2; dsimp only at hA2
    rcases hA2 with ⟨h2_0, h2_1, h2_2, h2_3, h2_m20, h2_o, h2_24N, h2_u, hs2, hm2⟩
    have hpred : ∀ v < N,
        (if st2.regs 3 ≠ 0 then st2.mem 24 v < st2.mem 24 (v + 1) else True) ↔
          ∃ w, D.hasSymEdge r₂.symSet v w := fun v hv ↦ by
      simp only [h2_3, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      rcases h2_u v hv with ⟨hle, _, _, hw_iff⟩
      constructor
      · intro hlt
        have hne : bankSlice st2 25 (st2.mem 24 v) (st2.mem 24 (v + 1)) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          rw [bankSlice_length, List.length_nil] at this; omega
        rcases List.exists_mem_of_ne_nil _ hne with ⟨w, hw⟩
        exact ⟨w, (hw_iff w).mp hw⟩
      · rintro ⟨w, hw⟩
        have hm := (hw_iff w).mpr hw
        rw [mem_bankSlice_iff] at hm
        rcases hm with ⟨p, hp, _⟩; omega
    have h24_le : ∀ v ≤ N, st2.mem 24 v ≤ E := fun v hv ↦ by
      rcases Nat.lt_or_eq_of_le hv with hlt | rfl
      · have := h2_u v hlt; omega
      · exact h2_24N
    have hA1 := srpqBuildAdj1Prog_spec D (.concat r₁ r₂) r₁.symSet
      (fun v ↦ ∃ w, D.hasSymEdge r₂.symSet v w) st2 h2_0 h2_1 h2_2 (by omega)
      (by rw [h2_m20 0]; exact h1_20_0)
      (fun a ↦ by rw [h2_m20]; exact h1_B1 a) hpred h24_le h2_o
    rcases hrA1 : srpqBuildAdj1Prog.exec inp st2 with ⟨st3, s3, m3⟩
    dsimp only at hA1; rw [hrA1] at hA1; dsimp only at hA1
    rcases hA1 with ⟨h3_0, h3_1, h3_2, h3_3, h3_4ge, h3_4le, h3_5le, h3_m24, h3_m25, h3_o,
      h3_22N, h3_u, h3_act_pw, h3_act_mem, hs3, hm3⟩
    have hExec : srpqPrepProg.exec inp .init =
        ((((((st3.setReg 6 0).setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0),
          s1 + (s2 + (s3 + 5)), max m1 (max m2 (max m3 0))) := by
      dsimp only [srpqPrepProg_eq, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hseq, hrP]; dsimp only
      rw [hseq, hrA2]; dsimp only
      rw [hseq, hrA1]; dsimp only
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rfl
    dsimp only; rw [hExec]; dsimp only
    set stF := ((((st3.setReg 6 0).setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0
    refine ⟨⟨by simp [stF, h3_0], by simp [stF, h3_1], by simp [stF, h3_2],
      by simp [stF, h3_3, h2_3], by simp [stF, h3_4ge], by simp [stF, h3_4le],
      by simp [stF, h3_5le], by simp [stF], by simp [stF], by simp [stF], by simp [stF],
      by simp [stF],
      fun a ↦ h3_o 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) a,
      fun a ↦ h3_o 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) a,
      h3_22N, by simpa [stF, bankSlice_eq] using h3_act_pw,
      fun u ↦ by simpa [stF, bankSlice_eq] using h3_act_mem u,
      fun h30 ↦ by simp [stF, h3_3, h2_3] at h30,
      fun _ ↦ ⟨r₁, r₂, h₁, h₂, rfl, by rw [show stF.mem 24 N =
        st3.mem 24 N from rfl, h3_m24]; exact h2_24N,
        fun v hv ↦ by
          rcases h2_u v hv with ⟨a1, a2, a3, a4⟩
          have hs_eq : bankSlice stF 25 (stF.mem 24 v) (stF.mem 24 (v + 1)) =
              bankSlice st2 25 (st2.mem 24 v) (st2.mem 24 (v + 1)) := by
            change bankSlice st3 25 (st3.mem 24 v) (st3.mem 24 (v + 1)) = _
            rw [h3_m24, h3_m24]
            exact bankSlice_eq_of_agree fun _ _ ↦ h3_m25 _
          refine ⟨by change st3.mem 24 v ≤ st3.mem 24 (v + 1); rw [h3_m24, h3_m24]; exact a1,
            by change st3.mem 24 (v + 1) ≤ st3.mem 24 N; rw [h3_m24, h3_m24]; exact a2,
            by rw [hs_eq]; exact a3, fun w ↦ by rw [hs_eq]; exact a4 w⟩,
        fun u hu ↦ by
          rcases h3_u u hu with ⟨a1, a2, a3, a4, a5⟩
          exact ⟨a1, a2, by simpa [stF] using a3, a4, a5⟩⟩⟩,
      by have h24 : 24 * D.numVerts * K =
             12 * D.numVerts * (Fintype.card Sym + 1) +
               12 * D.numVerts * (Fintype.card Sym + 1) := by dsimp only [K]; ring
         omega, ?_⟩
    set M := max (max (D.numVerts * K + 1) (E + 1)) (max (L + 1) (Fintype.card Sym + 31))
    have hM1 : D.numVerts * K + 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hM2 : E + 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hM3 : L + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM4 : Fintype.card Sym + 31 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [N, K, E, L] at hN_le_NK hM1 hM2 hM3
    clear_value M
    exact max_le (hm1.trans (by repeat' first | apply max_le | omega))
      (max_le (hm2.trans (by repeat' first | apply max_le | omega))
        (max_le (hm3.trans (by repeat' first | apply max_le | omega)) (Nat.zero_le _)))

end

end Papers.arxiv_2101_01945

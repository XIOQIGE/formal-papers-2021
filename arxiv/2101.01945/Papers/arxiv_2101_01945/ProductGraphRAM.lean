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

public import Papers.arxiv_2101_01945.ThompsonRAMSpec
public import Papers.arxiv_2101_01945.WellFormedRAM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 3.2 (`crossProductSizeLemma`): Linear-Time Word-RAM Product Graph Kernel

Constructs the unlabeled CSR of the cross-product graph `G_⊠(D, thompsonNFA q)` directly from
`encodeDBQuery (D, q)` in `O(|D||q|)` Word-RAM time, and establishes exact reachability equivalence
with `rpqEval D.toGraphDB q` via Lemma 3.3 (`reduceEvalToSTTCLemma`).
-/

public section

namespace Papers.arxiv_2101_01945

/-- Helper subroutine emitting all product-graph outgoing edges induced by one NFA transition
`(rLbl, rDstP)` out of database vertex `rU` (with `Q = 2 * L` in `rQ`, `K = |Σ| + 1` in `rK`),
appending target vertices to `prodDstB[rCur++]`. Uses scratch registers `rS, rE, rIdx, rV`. -/
@[expose] def emitOneProdEdge (rU rK rQ rCur rLbl rDstP rS rE rIdx rV prodDstB : ℕ) : RAMProg :=
  .ite (.binOp .eq (.reg rLbl) (.lit 0))
    (RAMProg.seqList
      [ .store (.lit prodDstB) (.reg rCur)
          (.binOp .add (.binOp .mul (.reg rU) (.reg rQ)) (.reg rDstP))
      , .assign rCur (.binOp .add (.reg rCur) (.lit 1))
      ])
    (RAMProg.seqList
      [ .readIn rS 1 (.binOp .add (.binOp .mul (.reg rU) (.reg rK)) (.reg rLbl))
      , .readIn rE 1 (.binOp .add (.binOp .add (.binOp .mul (.reg rU) (.reg rK)) (.reg rLbl))
          (.lit 1))
      , .forRange rIdx (.binOp .sub (.reg rE) (.reg rS))
          (RAMProg.seqList
            [ .readIn rV 2 (.binOp .add (.reg rS) (.reg rIdx))
            , .store (.lit prodDstB) (.reg rCur)
                (.binOp .add (.binOp .mul (.reg rV) (.reg rQ)) (.reg rDstP))
            , .assign rCur (.binOp .add (.reg rCur) (.lit 1))
            ])
      ])

/-- Exact specification of `emitOneProdEdge`: emits all outgoing product targets for one NFA
transition `(lbl, dstP)` from database vertex `u`, updating `rCur` and `prodDstB` in place. -/
theorem emitOneProdEdge_spec (rU rK rQ rCur rLbl rDstP rS rE rIdx rV prodDstB : ℕ)
    (hreg_disj : [rU, rK, rQ, rCur, rLbl, rDstP, rS, rE, rIdx, rV].Nodup)
    (inp : RAMInput) (st : RAMState) (N K Q M B : ℕ)
    (hU : st.regs rU < N)
    (hK : st.regs rK = K)
    (hQ : st.regs rQ = Q)
    (hLbl : st.regs rLbl < K)
    (hDstP : st.regs rDstP < Q)
    (hmono : ∀ idx < N * K, inp.read 1 idx ≤ inp.read 1 (idx + 1))
    (hM_end : inp.read 1 (N * K) = M)
    (hdst_lt : ∀ p < M, inp.read 2 p < N)
    (hB_base : max (N * Q + 1) (max (N * K + 1) (max (M + 1) (max prodDstB 2))) ≤ B)
    (hB_cur : st.regs rCur + (if st.regs rLbl = 0 then 1 else
      inp.read 1 (st.regs rU * K + st.regs rLbl + 1) -
      inp.read 1 (st.regs rU * K + st.regs rLbl)) ≤ B) :
    let u := st.regs rU
    let lbl := st.regs rLbl
    let dstP := st.regs rDstP
    let cur0 := st.regs rCur
    let delta := if lbl = 0 then 1 else
      inp.read 1 (u * K + lbl + 1) - inp.read 1 (u * K + lbl)
    let (st', steps, maxW) :=
      (emitOneProdEdge rU rK rQ rCur rLbl rDstP rS rE rIdx rV prodDstB).exec inp st
    st'.regs rCur = cur0 + delta ∧
    (∀ r, r ≠ rCur → r ≠ rS → r ≠ rE → r ≠ rIdx → r ≠ rV → st'.regs r = st.regs r) ∧
    (∀ b ≠ prodDstB, ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a < cur0, st'.mem prodDstB a = st.mem prodDstB a) ∧
    (∀ k, cur0 ≤ k → k < cur0 + delta → st'.mem prodDstB k < N * Q) ∧
    (∀ target : ℕ,
      (∃ k, cur0 ≤ k ∧ k < cur0 + delta ∧ st'.mem prodDstB k = target) ↔
        if lbl = 0 then target = u * Q + dstP
        else ∃ p, inp.read 1 (u * K + lbl) ≤ p ∧ p < inp.read 1 (u * K + lbl + 1) ∧
          target = inp.read 2 p * Q + dstP) ∧
    steps ≤ 11 * delta + 15 ∧
    maxW ≤ B := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hreg_disj
  rcases hreg_disj with ⟨⟨hUK, hUQ, hUCur, hULbl, hUDst, hUS, hUE, hUIdx, hUV⟩,
    ⟨hKQ, hKCur, hKLbl, hKDst, hKS, hKE, hKIdx, hKV⟩,
    ⟨hQCur, hQLbl, hQDst, hQS, hQE, hQIdx, hQV⟩,
    ⟨hCurLbl, hCurDst, hCurS, hCurE, hCurIdx, hCurV⟩,
    ⟨hLblDst, hLblS, hLblE, hLblIdx, hLblV⟩,
    ⟨hDstS, hDstE, hDstIdx, hDstV⟩,
    ⟨hSE, hSIdx, hSV⟩, ⟨hEIdx, hEV⟩, hIdxV⟩
  set u := st.regs rU
  set lbl := st.regs rLbl
  set dstP := st.regs rDstP
  set cur0 := st.regs rCur
  have huQ_lt : u * Q + dstP < N * Q := by
    calc u * Q + dstP < u * Q + Q := by omega
      _ = (u + 1) * Q := by ring
      _ ≤ N * Q := Nat.mul_le_mul_right Q hU
  have huK_lt : u * K + lbl < N * K := by
    calc u * K + lbl < u * K + K := by omega
      _ = (u + 1) * K := by ring
      _ ≤ N * K := Nat.mul_le_mul_right K hU
  have hmono_le : ∀ a b, a ≤ b → b ≤ N * K → inp.read 1 a ≤ inp.read 1 b := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hmono b (by omega))
  by_cases hlbl0 : lbl = 0
  · -- ε-transition branch
    set stF := (st.setMem prodDstB cur0 (u * Q + dstP)).setReg rCur (cur0 + 1)
    have hexec : (emitOneProdEdge rU rK rQ rCur rLbl rDstP rS rE rIdx rV prodDstB).exec inp st =
        (stF, 7,
          max (max 1 (max 0 0))
            (max (max prodDstB (max cur0 (max (u * Q + dstP) (max (max (u * Q) (max u Q)) dstP))))
              (max (cur0 + 1) (max cur0 1)))) := by
      change (RAMProg.ite (.binOp .eq (.reg rLbl) (.lit 0)) _ _).exec inp st = _
      rw [RAMProg.exec_ite]
      rw [show (RAMExpr.binOp .eq (.reg rLbl) (.lit 0)).eval inp st.regs = 1 by
        simp [show st.regs rLbl = 0 from hlbl0]]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hQ, show st.regs rLbl = 0 from hlbl0, ↓reduceIte,
        Nat.zero_max, stF]
      rfl
    dsimp only
    rw [hexec]
    dsimp only
    simp only [hlbl0, ↓reduceIte] at hB_cur ⊢
    refine ⟨by simp [stF], fun r hr1 _ _ _ _ ↦ by simp [stF, RAMState.setMem_regs, hr1],
      fun b hb a ↦ by simp [stF, RAMState.setMem_eq, hb],
      fun a ha ↦ by simp [stF, RAMState.setMem_eq, show a ≠ cur0 by omega],
      fun k hk1 hk2 ↦ by
        have hk : k = cur0 := by omega
        subst hk; simp [stF, RAMState.setMem_eq, huQ_lt],
      fun target ↦ ?_, by omega, ?_⟩
    · constructor
      · rintro ⟨k, hk1, hk2, hmk⟩
        have hk : k = cur0 := by omega
        subst hk
        simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq] at hmk
        exact hmk.symm
      · intro ht
        refine ⟨cur0, le_rfl, by omega, ?_⟩
        simp [stF, RAMState.setMem_eq, ht]
    · have hB_NQ : N * Q + 1 ≤ B := (le_max_left _ _).trans hB_base
      have hB_pd : prodDstB ≤ B :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))).trans hB_base
      have hB_2 : 2 ≤ B :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))).trans hB_base
      have hN_le : N ≤ N * Q + 1 := by
        rcases eq_or_ne Q 0 with rfl | hQ0
        · omega
        · have : N * 1 ≤ N * Q := Nat.mul_le_mul_left N (by omega); omega
      have hQ_le : Q ≤ N * Q + 1 := by
        rcases eq_or_ne N 0 with rfl | hN0
        · omega
        · have : 1 * Q ≤ N * Q := Nat.mul_le_mul_right Q (by omega); omega
      have huQ_B : u * Q ≤ B := by
        have : u * Q ≤ N * Q := Nat.mul_le_mul_right Q (by omega); omega
      have hcur_le : cur0 + 1 ≤ B := hB_cur
      repeat (first
        | apply max_le
        | exact huQ_B
        | exact hB_pd
        | exact hcur_le
        | exact (by clear * - hB_NQ hB_2 hN_le hQ_le huQ_lt hU hDstP hcur_le; omega))
  · -- Symbol-labeled transition branch
    set sIdx := inp.read 1 (u * K + lbl)
    set eIdx := inp.read 1 (u * K + lbl + 1)
    have hs_le_e : sIdx ≤ eIdx := hmono (u * K + lbl) huK_lt
    have he_le_M : eIdx ≤ M := by
      have := hmono_le (u * K + lbl + 1) (N * K) (by omega) le_rfl
      omega
    set delta := eIdx - sIdx
    set st1 := (st.setReg rS sIdx).setReg rE eIdx
    have hst1_rQ : st1.regs rQ = Q := by
      simp [st1, RAMState.setReg_regs_ne _ hQE, RAMState.setReg_regs_ne _ hQS, hQ]
    have hst1_rDst : st1.regs rDstP = dstP := by
      simp [st1, RAMState.setReg_regs_ne _ hDstE, RAMState.setReg_regs_ne _ hDstS, dstP]
    have hst1_rCur : st1.regs rCur = cur0 := by
      simp [st1, RAMState.setReg_regs_ne _ hCurE, RAMState.setReg_regs_ne _ hCurS, cur0]
    have hst1_rS : st1.regs rS = sIdx := by
      simp [st1, RAMState.setReg_regs_ne _ hSE]
    have hst1_rE : st1.regs rE = eIdx := by simp [st1]
    have hB_NQ : N * Q + 1 ≤ B := (le_max_left _ _).trans hB_base
    have hB_NK : N * K + 1 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB_base
    have hB_M : M + 1 ≤ B :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB_base
    have hB_pd : prodDstB ≤ B :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans hB_base
    have hB_2 : 2 ≤ B :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans hB_base
    have hN_le : N ≤ N * Q + 1 := by
      rcases eq_or_ne Q 0 with rfl | hQ0
      · omega
      · have : N * 1 ≤ N * Q := Nat.mul_le_mul_left N (by omega); omega
    have hQ_le : Q ≤ N * Q + 1 := by
      rcases eq_or_ne N 0 with rfl | hN0
      · omega
      · have : 1 * Q ≤ N * Q := Nat.mul_le_mul_right Q (by omega); omega
    have hK_le : K ≤ N * K + 1 := by
      rcases eq_or_ne N 0 with rfl | hN0
      · omega
      · have : 1 * K ≤ N * K := Nat.mul_le_mul_right K (by omega); omega
    have huK_B : u * K ≤ B := by
      have : u * K ≤ N * K := Nat.mul_le_mul_right K (by omega); omega
    have hcur_B : cur0 + delta ≤ B := by
      simpa [hlbl0, delta, sIdx, eIdx] using hB_cur
    let loopBody := RAMProg.seqList
      [ .readIn rV 2 (.binOp .add (.reg rS) (.reg rIdx))
      , .store (.lit prodDstB) (.reg rCur)
          (.binOp .add (.binOp .mul (.reg rV) (.reg rQ)) (.reg rDstP))
      , .assign rCur (.binOp .add (.reg rCur) (.lit 1))
      ]
    have hloop := RAMProg.execFor_inv rIdx (loopBody.exec inp) delta
      (fun j s ↦
        s.regs rCur = cur0 + j ∧
        s.regs rS = sIdx ∧
        s.regs rQ = Q ∧
        s.regs rDstP = dstP ∧
        (∀ r, r ≠ rCur → r ≠ rS → r ≠ rE → r ≠ rIdx → r ≠ rV → s.regs r = st.regs r) ∧
        (∀ b ≠ prodDstB, ∀ a, s.mem b a = st.mem b a) ∧
        (∀ a < cur0, s.mem prodDstB a = st.mem prodDstB a) ∧
        (∀ i < j, s.mem prodDstB (cur0 + i) = inp.read 2 (sIdx + i) * Q + dstP))
      (fun _ ↦ 7) B
      (fun j hj s ⟨hcur_j, hrS_j, hrQ_j, hrDst_j, hoth_r, hoth_b, hprev, hfill⟩ ↦ by
        set v := inp.read 2 (sIdx + j)
        have hv_lt : v < N := hdst_lt (sIdx + j) (by omega)
        have hvQ_lt : v * Q + dstP < N * Q := by
          calc v * Q + dstP < v * Q + Q := by omega
            _ = (v + 1) * Q := by ring
            _ ≤ N * Q := Nat.mul_le_mul_right Q hv_lt
        have hvQ_B : v * Q ≤ B := by
          have : v * Q ≤ N * Q := Nat.mul_le_mul_right Q (by omega); omega
        set sA := (s.setReg rIdx j).setReg rV v
        set sB := (sA.setMem prodDstB (cur0 + j) (v * Q + dstP)).setReg rCur (cur0 + j + 1)
        have hstep : loopBody.exec inp (s.setReg rIdx j) =
            (sB, 7,
              max (max (max (sIdx + j) (max sIdx j)) v)
                (max (max prodDstB (max (cur0 + j)
                  (max (v * Q + dstP) (max (max (v * Q) (max v Q)) dstP))))
                  (max (cur0 + j + 1) (max (cur0 + j) 1)))) := by
          dsimp [-ne_eq, loopBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ hSIdx, RAMState.setReg_regs_ne _ hCurV,
            RAMState.setReg_regs_ne _ hCurIdx, RAMState.setReg_regs_ne _ hQV,
            RAMState.setReg_regs_ne _ hQIdx, RAMState.setReg_regs_ne _ hDstV,
            RAMState.setReg_regs_ne _ hDstIdx,
            hrS_j, hcur_j, hrQ_j, hrDst_j, sB, sA, v]
        rw [hstep]
        refine ⟨⟨by simp [sB]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
        · simp [sB, sA, RAMState.setMem_regs, RAMState.setReg_regs_ne _ hCurS.symm,
            RAMState.setReg_regs_ne _ hSV, RAMState.setReg_regs_ne _ hSIdx, hrS_j]
        · simp [sB, sA, RAMState.setMem_regs, RAMState.setReg_regs_ne _ hQCur,
            RAMState.setReg_regs_ne _ hQV, RAMState.setReg_regs_ne _ hQIdx, hrQ_j]
        · simp [sB, sA, RAMState.setMem_regs, RAMState.setReg_regs_ne _ hCurDst.symm,
            RAMState.setReg_regs_ne _ hDstV, RAMState.setReg_regs_ne _ hDstIdx, hrDst_j]
        · intro r h1 h2 h3 h4 h5
          simp [sB, sA, RAMState.setMem_regs, RAMState.setReg_regs_ne _ h1,
            RAMState.setReg_regs_ne _ h5, RAMState.setReg_regs_ne _ h4, hoth_r r h1 h2 h3 h4 h5]
        · intro b hb a
          simp [sB, sA, RAMState.setMem_eq, hb, hoth_b b hb a]
        · intro a ha
          simp [sB, sA, RAMState.setMem_eq, show a ≠ cur0 + j by omega, hprev a ha]
        · intro i hi
          by_cases hij : i = j
          · subst hij; simp [sB, RAMState.setMem_eq, v]
          · simp [sB, sA, RAMState.setMem_eq, hij, hfill i (by omega)]
        · have hmax_loc : ∀ x,
              x ≤ max (cur0 + j + 1) (max (sIdx + j) (max (v * Q + dstP) (max v (max Q 1)))) →
              x ≤ B := fun x hx ↦ by omega
          repeat (first | apply max_le | exact hvQ_B | exact hB_pd | exact hmax_loc _ (by omega)))
      st1
      ⟨hst1_rCur, hst1_rS, hst1_rQ, hst1_rDst,
        fun r _ h2 h3 _ _ ↦ by
          simp [st1, RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h2],
        fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ by omega⟩
    rcases hpL : RAMProg.execFor rIdx (loopBody.exec inp) delta 0 st1 with ⟨stF, sL, mL⟩
    rw [hpL] at hloop; dsimp only at hloop
    rcases hloop with ⟨⟨hF_cur, _, _, _, hF_othR, hF_othB, hF_prev, hF_fill⟩, hsL, hmL⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsL
    have hmL' : mL ≤ B := hmL.trans (max_le (by clear * - hB_M hs_le_e he_le_M; omega) le_rfl)
    have hexec : (emitOneProdEdge rU rK rQ rCur rLbl rDstP rS rE rIdx rV prodDstB).exec inp st =
        (stF, 11 + sL,
          max (max 0 (max lbl 0))
            (max (max (max (u * K + lbl) (max (max (u * K) (max u K)) lbl)) sIdx)
              (max (max (max (u * K + lbl + 1)
                (max (max (u * K + lbl) (max (max (u * K) (max u K)) lbl)) 1)) eIdx)
                (max (max delta (max eIdx sIdx)) mL)))) := by
      change (RAMProg.ite (.binOp .eq (.reg rLbl) (.lit 0)) _
        (RAMProg.seq (.readIn rS 1 (.binOp .add (.binOp .mul (.reg rU) (.reg rK)) (.reg rLbl)))
          (RAMProg.seq (.readIn rE 1 (.binOp .add (.binOp .add (.binOp .mul (.reg rU) (.reg rK))
            (.reg rLbl)) (.lit 1)))
            (.forRange rIdx (.binOp .sub (.reg rE) (.reg rS)) loopBody)))).exec inp st = _
      rw [RAMProg.exec_ite]
      rw [show (RAMExpr.binOp .eq (.reg rLbl) (.lit 0)).eval inp st.regs = 0 by
        simp [show st.regs rLbl ≠ 0 from hlbl0]]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [show st.regs rLbl ≠ 0 from hlbl0, ↓reduceIte,
        RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ hUS,
        RAMState.setReg_regs_ne _ hKS, RAMState.setReg_regs_ne _ hLblS,
        RAMState.setReg_regs_ne _ hSE, hK, Nat.zero_max]
      change (let r := RAMProg.execFor rIdx (loopBody.exec inp) (eIdx - sIdx) 0 st1;
        (r.1, _, _)) = _
      rw [hpL]; dsimp only
      refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; omega
    dsimp only; rw [hexec]; dsimp only; simp only [hlbl0, ↓reduceIte]
    refine ⟨hF_cur, hF_othR, hF_othB, hF_prev, ?_, ?_, by omega, ?_⟩
    · intro k hk1 hk2
      have hmk := hF_fill (k - cur0) (by omega)
      rw [show cur0 + (k - cur0) = k by omega] at hmk; rw [hmk]
      have hv_lt := hdst_lt (sIdx + (k - cur0)) (by omega)
      calc inp.read 2 (sIdx + (k - cur0)) * Q + dstP
          < inp.read 2 (sIdx + (k - cur0)) * Q + Q := by omega
        _ = (inp.read 2 (sIdx + (k - cur0)) + 1) * Q := by ring
        _ ≤ N * Q := Nat.mul_le_mul_right Q hv_lt
    · intro target
      constructor
      · rintro ⟨k, hk1, hk2, hmk⟩
        have hfi := hF_fill (k - cur0) (by omega)
        rw [show cur0 + (k - cur0) = k by omega] at hfi
        exact ⟨sIdx + (k - cur0), by omega, by omega, hmk.symm.trans hfi⟩
      · rintro ⟨p, hp1, hp2, htp⟩
        refine ⟨cur0 + (p - sIdx), by omega, by omega, ?_⟩
        rw [hF_fill (p - sIdx) (by omega), show sIdx + (p - sIdx) = p by omega]; exact htp.symm
    · have hmax_ex : ∀ x, x ≤ max (u * K + lbl + 1) (max eIdx (max u (max K 1))) → x ≤ B :=
        fun x hx ↦ by omega
      repeat (first | apply max_le | exact hmL' | exact huK_B | exact hmax_ex _ (by omega))

/-- Complete `O(|D||q|)` Word-RAM kernel building the unlabeled CSR of `G_⊠(D, thompsonNFA q)`
directly from `encodeDBQuery (D, q)` (input banks `0..3`) into output banks `(prodOffB, prodDstB)`.
Stores `N = |V_D|` in `rN`, `Q = 2 * q.nodeCount` in `rQ`, `N * Q` in `rNQ`, and `M_prod` in
`rCur`. Uses scratch banks `(degB, lbl1B, dst1B, lbl2B, dst2B, stkB)` and scratch registers
`rOff..rOff+9`. -/
@[expose] def buildProductCSRProg (rN rK rL rQ rNQ rCur rOff
    degB lbl1B dst1B lbl2B dst2B stkB prodOffB prodDstB : ℕ) : RAMProg :=
  let rU := rOff
  let rP := rOff + 1
  let rW := rOff + 2
  let rDeg := rOff + 3
  let rLbl := rOff + 4
  let rDstP := rOff + 5
  let rS := rOff + 6
  let rE := rOff + 7
  let rIdx := rOff + 8
  let rV := rOff + 9
  let emit := emitOneProdEdge rU rK rQ rCur rLbl rDstP rS rE rIdx rV prodDstB
  RAMProg.seqList
    [ .readIn rN 0 (.lit 0)
    , .readIn rK 0 (.lit 1)
    , .assign rL (.inLen 3)
    , .assign rQ (.binOp .mul (.lit 2) (.reg rL))
    , .assign rNQ (.binOp .mul (.reg rN) (.reg rQ))
    , .assign rCur (.lit 0)
    , .ite (.reg rN)
        (RAMProg.seq
          (buildThompsonProg 3 rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB)
          (.forRange rU (.reg rN)
            (.forRange rP (.reg rQ)
              (RAMProg.seqList
                [ .assign rW (.binOp .add (.binOp .mul (.reg rU) (.reg rQ)) (.reg rP))
                , .store (.lit prodOffB) (.reg rW) (.reg rCur)
                , .load rDeg (.lit degB) (.reg rP)
                , .ite (.binOp .le (.lit 1) (.reg rDeg))
                    (RAMProg.seqList
                      [ .load rLbl (.lit lbl1B) (.reg rP)
                      , .load rDstP (.lit dst1B) (.reg rP)
                      , emit
                      ])
                    .skip
                , .ite (.binOp .le (.lit 2) (.reg rDeg))
                    (RAMProg.seqList
                      [ .load rLbl (.lit lbl2B) (.reg rP)
                      , .load rDstP (.lit dst2B) (.reg rP)
                      , emit
                      ])
                    .skip
                ]))))
        .skip
    , .store (.lit prodOffB) (.reg rNQ) (.reg rCur)
    ]

private theorem read_encodeDBQuery_lt3 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (b : ℕ) (hb : b < 3) (i : ℕ) :
    (encodeDBQuery (D, q)).read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i := by
  simp [encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]

private theorem len_encodeDBQuery_3 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    (encodeDBQuery (D, q)).bankLen 3 = q.nodeCount := by
  simp [encodeDBQuery_eq, RE.length_toPrefixTokens]

private theorem read_encodeDBQuery_3 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (i : ℕ) (hi : i < q.nodeCount) :
    (encodeDBQuery (D, q)).read 3 i = q.toPrefixTokens.getD i 0 := by
  simp [encodeDBQuery_eq, RE.length_toPrefixTokens, hi]

private theorem div_mod_unique_prod {Q u v p p' : ℕ} (hp : p < Q) (hp' : p' < Q)
    (h : u * Q + p = v * Q + p') : u = v ∧ p = p' := by
  have h1 : (u * Q + p) / Q = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < Q), Nat.div_eq_of_lt hp,
      Nat.zero_add]
  have h2 : (v * Q + p') / Q = v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < Q), Nat.div_eq_of_lt hp',
      Nat.zero_add]
  have huv : u = v := by rw [← h1, h, h2]
  exact ⟨huv, by subst huv; omega⟩

private theorem sum_range_sub_mono' (f : ℕ → ℕ) :
    ∀ n, (∀ i < n, f i ≤ f (i + 1)) →
      f 0 ≤ f n ∧ ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0
  | 0, _ => by simp
  | n + 1, hm => by
    have ⟨h0n, hsum⟩ := sum_range_sub_mono' f n (fun i hi ↦ hm i (by omega))
    have hnn := hm n (by omega)
    refine ⟨h0n.trans hnn, ?_⟩
    rw [Finset.sum_range_succ, hsum]
    omega

private theorem emitCondEdge_spec
    (rK rQ rCur rOff lblB dstB prodDstB thresh : ℕ)
    (hrK_lt : rK < rOff) (hrQ_lt : rQ < rOff) (hrCur_lt : rCur < rOff)
    (hKQ : rK ≠ rQ) (hKCur : rK ≠ rCur) (hQCur : rQ ≠ rCur)
    (inp : RAMInput) (sIn : RAMState) (N K Q M B u p degP curIn degU : ℕ)
    (hu : u < N) (hdegP_le : degP ≤ 2)
    (hs_rU : sIn.regs rOff = u) (hs_rP : sIn.regs (rOff + 1) = p)
    (hs_rDeg : sIn.regs (rOff + 3) = degP)
    (hs_rK : sIn.regs rK = K) (hs_rQ : sIn.regs rQ = Q) (hs_rCur : sIn.regs rCur = curIn)
    (hBnds : thresh ≤ degP → sIn.mem lblB p < K ∧ sIn.mem dstB p < Q)
    (hread1mono : ∀ i < N * K, inp.read 1 i ≤ inp.read 1 (i + 1))
    (hread1end : inp.read 1 (N * K) = M)
    (hread2lt : ∀ pos < M, inp.read 2 pos < N)
    (hdel_le : ∀ lbl < K,
      (if lbl = 0 then 1 else inp.read 1 (u * K + lbl + 1) - inp.read 1 (u * K + lbl)) ≤ 1 + degU)
    (hB_emit : max (N * Q + 1) (max (N * K + 1) (max (M + 1) (max prodDstB 2))) ≤ B)
    (hB_extra : lblB ≤ B ∧ dstB ≤ B ∧ thresh ≤ B ∧ p ≤ B ∧ K ≤ B ∧ Q ≤ B)
    (hcur_B : thresh ≤ degP → curIn + (if sIn.mem lblB p = 0 then 1 else
      inp.read 1 (u * K + sIn.mem lblB p + 1) - inp.read 1 (u * K + sIn.mem lblB p)) ≤ B) :
    let emit := emitOneProdEdge rOff rK rQ rCur (rOff + 4) (rOff + 5) (rOff + 6)
      (rOff + 7) (rOff + 8) (rOff + 9) prodDstB
    let iteP := RAMProg.ite (.binOp .le (.lit thresh) (.reg (rOff + 3)))
      (RAMProg.seqList
        [ .load (rOff + 4) (.lit lblB) (.reg (rOff + 1))
        , .load (rOff + 5) (.lit dstB) (.reg (rOff + 1))
        , emit
        ]) .skip
    let delta := if thresh ≤ degP then
      (if sIn.mem lblB p = 0 then 1 else
        inp.read 1 (u * K + sIn.mem lblB p + 1) - inp.read 1 (u * K + sIn.mem lblB p))
      else 0
    let r := iteP.exec inp sIn
    r.1.regs rCur = curIn + delta ∧
    r.1.regs rOff = u ∧ r.1.regs (rOff + 1) = p ∧ r.1.regs (rOff + 3) = degP ∧
    r.1.regs rK = K ∧ r.1.regs rQ = Q ∧
    (∀ reg < rOff, reg ≠ rCur → r.1.regs reg = sIn.regs reg) ∧
    (∀ b ≠ prodDstB, ∀ a, r.1.mem b a = sIn.mem b a) ∧
    (∀ a < curIn, r.1.mem prodDstB a = sIn.mem prodDstB a) ∧
    (∀ k, curIn ≤ k → k < curIn + delta → r.1.mem prodDstB k < N * Q) ∧
    (∀ target : ℕ,
      (∃ k, curIn ≤ k ∧ k < curIn + delta ∧ r.1.mem prodDstB k = target) ↔
        thresh ≤ degP ∧
        if sIn.mem lblB p = 0 then target = u * Q + sIn.mem dstB p
        else ∃ pos, inp.read 1 (u * K + sIn.mem lblB p) ≤ pos ∧
          pos < inp.read 1 (u * K + sIn.mem lblB p + 1) ∧
          target = inp.read 2 pos * Q + sIn.mem dstB p) ∧
    r.2.1 ≤ 11 * (1 + degU) + 25 ∧ r.2.2 ≤ B := by
  intro emit iteP delta
  have hB2 : 2 ≤ B :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hB_emit
  have hEmitDisj : [rOff, rK, rQ, rCur, rOff + 4, rOff + 5, rOff + 6, rOff + 7, rOff + 8,
      rOff + 9].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega⟩,
      ⟨hKQ, hKCur, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨hQCur, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  by_cases ht : thresh ≤ degP
  · have ⟨hlbl, hdst⟩ := hBnds ht
    have hdl := hdel_le (sIn.mem lblB p) hlbl
    have hcurB := hcur_B ht
    set s1 := (sIn.setReg (rOff + 4) (sIn.mem lblB p)).setReg (rOff + 5) (sIn.mem dstB p)
    have hs1_rU : s1.regs rOff = u := by simp [s1, hs_rU]
    have hs1_rK : s1.regs rK = K := by
      simp [s1, RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 5),
        RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 4), hs_rK]
    have hs1_rQ : s1.regs rQ = Q := by
      simp [s1, RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff + 5),
        RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff + 4), hs_rQ]
    have hs1_rLbl : s1.regs (rOff + 4) = sIn.mem lblB p := by simp [s1]
    have hs1_rDst : s1.regs (rOff + 5) = sIn.mem dstB p := by simp [s1]
    have hs1_rCur : s1.regs rCur = curIn := by
      simp [s1, RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff + 5),
        RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff + 4), hs_rCur]
    have he := emitOneProdEdge_spec rOff rK rQ rCur (rOff + 4) (rOff + 5) (rOff + 6)
      (rOff + 7) (rOff + 8) (rOff + 9) prodDstB hEmitDisj inp s1 N K Q M B
      (hs1_rU.symm ▸ hu) hs1_rK hs1_rQ (hs1_rLbl.symm ▸ hlbl) (hs1_rDst.symm ▸ hdst)
      hread1mono hread1end hread2lt hB_emit (by rw [hs1_rCur, hs1_rLbl, hs1_rU]; exact hcurB)
    rcases hpe : emit.exec inp s1 with ⟨sE, se, me⟩
    rw [show (emitOneProdEdge rOff rK rQ rCur (rOff + 4) (rOff + 5) (rOff + 6) (rOff + 7)
      (rOff + 8) (rOff + 9) prodDstB).exec inp s1 = (sE, se, me) from hpe] at he
    dsimp only at he
    rw [hs1_rCur, hs1_rLbl, hs1_rU, hs1_rDst] at he
    rcases he with ⟨he_cur, he_r, he_ob, he_prev, he_lt, he_tgt, hse, hme⟩
    have hite_eq : iteP.exec inp sIn =
        (sE, 4 + se,
          max (max 1 (max thresh degP))
            (max (max (max lblB p) (sIn.mem lblB p))
              (max (max (max dstB p) (sIn.mem dstB p)) me))) := by
      dsimp [-ne_eq, iteP, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hs_rDeg, ht, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, hs_rP,
        RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 4)]
      rw [show (sIn.setReg (rOff + 4) (sIn.mem lblB p)).setReg (rOff + 5) (sIn.mem dstB p) = s1
        from rfl, hpe]
      dsimp only
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only; omega
    dsimp only; rw [hite_eq]; dsimp only
    have hdl_eq : delta = (if sIn.mem lblB p = 0 then 1 else
        inp.read 1 (u * K + sIn.mem lblB p + 1) - inp.read 1 (u * K + sIn.mem lblB p)) := by
      simp [delta, ht]
    refine ⟨by rw [hdl_eq]; exact he_cur,
      (he_r rOff (by omega) (by omega) (by omega) (by omega) (by omega)).trans hs1_rU,
      (he_r (rOff + 1) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (by simp [s1, hs_rP]),
      (he_r (rOff + 3) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (by simp [s1, hs_rDeg]),
      (he_r rK hKCur (by omega) (by omega) (by omega) (by omega)).trans hs1_rK,
      (he_r rQ hQCur (by omega) (by omega) (by omega) (by omega)).trans hs1_rQ,
      fun reg hreg hrc ↦ (he_r reg hrc (by omega) (by omega) (by omega) (by omega)).trans
        (by simp [s1, RAMState.setReg_regs_ne _ (by omega : reg ≠ rOff + 5),
          RAMState.setReg_regs_ne _ (by omega : reg ≠ rOff + 4)]),
      fun b hb a ↦ (he_ob b hb a).trans (by simp [s1]),
      fun a ha ↦ (he_prev a ha).trans (by simp [s1]),
      fun k hk1 hk2 ↦ he_lt k hk1 (by rw [← hdl_eq]; exact hk2),
      fun target ↦ by rw [hdl_eq, he_tgt target]; simp [ht],
      by omega, ?_⟩
    repeat first | apply max_le | exact hme | omega
  · have hite_eq : iteP.exec inp sIn = (sIn, 2, max 0 (max thresh degP)) := by
      dsimp [-ne_eq, iteP, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hs_rDeg, ht, ↓reduceIte, ne_eq, not_true_eq_false, Nat.add_zero, Nat.max_zero]
    dsimp only; rw [hite_eq]; dsimp only
    have hdl_0 : delta = 0 := by simp [delta, ht]
    refine ⟨by simp [hdl_0, hs_rCur], hs_rU, hs_rP, hs_rDeg, hs_rK, hs_rQ,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ hk1 hk2 ↦ by omega,
      fun _ ↦ by
        simp only [hdl_0, ht, false_and, iff_false, not_exists, not_and]
        intro k hk1 hk2; omega,
      by omega, by repeat first | apply max_le | omega⟩

private def prodInnerBody (rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB : ℕ) :
    RAMProg :=
  let emit := emitOneProdEdge rOff rK rQ rCur (rOff + 4) (rOff + 5) (rOff + 6) (rOff + 7)
    (rOff + 8) (rOff + 9) prodDstB
  RAMProg.seqList
    [ .assign (rOff + 2) (.binOp .add (.binOp .mul (.reg rOff) (.reg rQ)) (.reg (rOff + 1)))
    , .store (.lit prodOffB) (.reg (rOff + 2)) (.reg rCur)
    , .load (rOff + 3) (.lit degB) (.reg (rOff + 1))
    , .ite (.binOp .le (.lit 1) (.reg (rOff + 3))) (RAMProg.seqList
        [ .load (rOff + 4) (.lit lbl1B) (.reg (rOff + 1))
        , .load (rOff + 5) (.lit dst1B) (.reg (rOff + 1)), emit ]) .skip
    , .ite (.binOp .le (.lit 2) (.reg (rOff + 3))) (RAMProg.seqList
        [ .load (rOff + 4) (.lit lbl2B) (.reg (rOff + 1))
        , .load (rOff + 5) (.lit dst2B) (.reg (rOff + 1)), emit ]) .skip ]

private def prodEdgeRangeOk (degB lbl1B dst1B lbl2B dst2B prodDstB : ℕ) (inp : RAMInput)
    (stT : RAMState) (K Q : ℕ) (s : RAMState) (u p lo hi : ℕ) : Prop :=
  lo ≤ hi ∧
  (∀ target : ℕ, (∃ k, lo ≤ k ∧ k < hi ∧ s.mem prodDstB k = target) ↔
    ∃ (lbl dstP : ℕ), hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stT p lbl dstP ∧
      if lbl = 0 then target = u * Q + dstP
      else ∃ pos, inp.read 1 (u * K + lbl) ≤ pos ∧ pos < inp.read 1 (u * K + lbl + 1) ∧
        target = inp.read 2 pos * Q + dstP)

private theorem prodEdgeRangeOk_congr {degB lbl1B dst1B lbl2B dst2B prodDstB : ℕ}
    {inp : RAMInput} {stT sPrev sNew : RAMState} {K Q u p lo hi : ℕ}
    (hPrev : prodEdgeRangeOk degB lbl1B dst1B lbl2B dst2B prodDstB inp stT K Q sPrev u p lo hi)
    (hdst : ∀ a < hi, sNew.mem prodDstB a = sPrev.mem prodDstB a) :
    prodEdgeRangeOk degB lbl1B dst1B lbl2B dst2B prodDstB inp stT K Q sNew u p lo hi := by
  refine ⟨hPrev.1, fun target ↦ ?_⟩
  rw [← hPrev.2 target]
  exact ⟨fun ⟨k, hk1, hk2, hmk⟩ ↦ ⟨k, hk1, hk2, (hdst k hk2).symm.trans hmk⟩,
    fun ⟨k, hk1, hk2, hmk⟩ ↦ ⟨k, hk1, hk2, (hdst k hk2).trans hmk⟩⟩

private theorem prod_walk_mono {offB rCur : ℕ} {s : RAMState} {lim : ℕ}
    (hmono : ∀ w < lim, s.mem offB w ≤ if w + 1 = lim then s.regs rCur else s.mem offB (w + 1))
    {lo : ℕ} (hle : lo ≤ lim) :
    (if lo = lim then s.regs rCur else s.mem offB lo) ≤ s.regs rCur := by
  split_ifs with heq
  · exact le_rfl
  · have hwalk : ∀ d, lo + d ≤ lim →
        s.mem offB lo ≤ if lo + d = lim then s.regs rCur else s.mem offB (lo + d) := by
      intro d; induction d with
      | zero => intro _; simp [heq]
      | succ d ih =>
        intro hd; have h1 := ih (by omega)
        simp only [show lo + d ≠ lim by omega, ↓reduceIte] at h1
        exact h1.trans (hmono (lo + d) (by omega))
    simpa [show lo + (lim - lo) = lim by omega] using hwalk (lim - lo) (by omega)

private def prodOuterInv (rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B
    prodOffB prodDstB : ℕ) (inp : RAMInput) (stT : RAMState) (N K L Q : ℕ)
    (u : ℕ) (s : RAMState) : Prop :=
  s.regs rN = N ∧ s.regs rK = K ∧ s.regs rL = L ∧ s.regs rQ = Q ∧ s.regs rNQ = N * Q ∧
  s.regs rCur ≤ 2 * Q * (u + inp.read 1 (u * K)) ∧ (0 < u → s.mem prodOffB 0 = 0) ∧
  (∀ w < u * Q, s.mem prodOffB w ≤
    if w + 1 = u * Q then s.regs rCur else s.mem prodOffB (w + 1)) ∧
  (∀ k < s.regs rCur, s.mem prodDstB k < N * Q) ∧
  (∀ u' < u, ∀ p' < Q, prodEdgeRangeOk degB lbl1B dst1B lbl2B dst2B prodDstB inp stT K Q s u' p'
    (s.mem prodOffB (u' * Q + p'))
    (if u' * Q + p' + 1 = u * Q then s.regs rCur else s.mem prodOffB (u' * Q + p' + 1))) ∧
  (∀ b, b ≠ prodOffB → b ≠ prodDstB → ∀ a, s.mem b a = stT.mem b a) ∧
  (∀ r < rOff, r ≠ rCur → s.regs r = stT.regs r)

private def prodInnerInv (rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB : ℕ)
    (inp : RAMInput) (stT : RAMState) (N K Q u curU degU : ℕ) (p : ℕ) (s : RAMState) : Prop :=
  s.regs rOff = u ∧ s.regs rK = K ∧ s.regs rQ = Q ∧
  curU ≤ s.regs rCur ∧ s.regs rCur ≤ curU + 2 * p * (1 + degU) ∧
  (0 < u * Q + p → s.mem prodOffB 0 = 0) ∧
  (∀ w < u * Q + p, s.mem prodOffB w ≤
    if w + 1 = u * Q + p then s.regs rCur else s.mem prodOffB (w + 1)) ∧
  (∀ k < s.regs rCur, s.mem prodDstB k < N * Q) ∧
  (∀ u' < u, ∀ p' < Q, prodEdgeRangeOk degB lbl1B dst1B lbl2B dst2B prodDstB inp stT K Q s u' p'
    (s.mem prodOffB (u' * Q + p'))
    (if u' * Q + p' + 1 = u * Q + p then s.regs rCur else s.mem prodOffB (u' * Q + p' + 1))) ∧
  (∀ p' < p, prodEdgeRangeOk degB lbl1B dst1B lbl2B dst2B prodDstB inp stT K Q s u p'
    (s.mem prodOffB (u * Q + p'))
    (if p' + 1 = p then s.regs rCur else s.mem prodOffB (u * Q + p' + 1))) ∧
  (∀ b, b ≠ prodOffB → b ≠ prodDstB → ∀ a, s.mem b a = stT.mem b a) ∧
  (∀ r < rOff, r ≠ rCur → s.regs r = stT.regs r)

private theorem buildProductCSR_inner_step
    (rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB : ℕ)
    (hrK_lt : rK < rOff) (hrQ_lt : rQ < rOff) (hrCur_lt : rCur < rOff)
    (hKQ : rK ≠ rQ) (hKCur : rK ≠ rCur) (hQCur : rQ ≠ rCur)
    (hdPO : degB ≠ prodOffB) (hdPD : degB ≠ prodDstB)
    (hl1PO : lbl1B ≠ prodOffB) (hl1PD : lbl1B ≠ prodDstB)
    (hd1PO : dst1B ≠ prodOffB) (hd1PD : dst1B ≠ prodDstB)
    (hl2PO : lbl2B ≠ prodOffB) (hl2PD : lbl2B ≠ prodDstB)
    (hd2PO : dst2B ≠ prodOffB) (hd2PD : dst2B ≠ prodDstB) (hPOPD : prodOffB ≠ prodDstB)
    (inp : RAMInput) (stT : RAMState) (N K Q M B u curU degU : ℕ)
    (hu : u < N) (hQ_pos : 0 < Q) (hB_main : 2 * Q * (N + M) + Q + 2 ≤ B) (hNQ_B : N * Q + 1 ≤ B)
    (hB_deg : degB ≤ B) (hB_l1 : lbl1B ≤ B) (hB_d1 : dst1B ≤ B)
    (hB_l2 : lbl2B ≤ B) (hB_d2 : dst2B ≤ B) (hB_po : prodOffB ≤ B) (hB_2 : 2 ≤ B)
    (hN_B : N ≤ B) (hQ_B : Q ≤ B) (hK_B : K ≤ B)
    (hB_emit : max (N * Q + 1) (max (N * K + 1) (max (M + 1) (max prodDstB 2))) ≤ B)
    (hread10 : inp.read 1 0 = 0) (hread1end : inp.read 1 (N * K) = M)
    (hread1mono : ∀ idx < N * K, inp.read 1 idx ≤ inp.read 1 (idx + 1))
    (_hmono_le : ∀ a b, a ≤ b → b ≤ N * K → inp.read 1 a ≤ inp.read 1 b)
    (hread2lt : ∀ p < M, inp.read 2 p < N) (hT_deg2 : ∀ p < Q, stT.mem degB p ≤ 2)
    (hT_bnds : ∀ p < Q,
      (1 ≤ stT.mem degB p → stT.mem lbl1B p < K ∧ stT.mem dst1B p < Q) ∧
      (2 ≤ stT.mem degB p → stT.mem lbl2B p < K ∧ stT.mem dst2B p < Q))
    (hU_curLe : curU ≤ 2 * Q * (u + inp.read 1 (u * K)))
    (hcurU_bound : curU + 2 * Q * (1 + degU) ≤ 2 * Q * (u + 1 + inp.read 1 ((u + 1) * K)))
    (hcurU_B : 2 * Q * (u + 1 + inp.read 1 ((u + 1) * K)) ≤ 2 * Q * (N + M))
    (hdel_le : ∀ lbl < K, (if lbl = 0 then 1 else
      inp.read 1 (u * K + lbl + 1) - inp.read 1 (u * K + lbl)) ≤ 1 + degU)
    (p : ℕ) (hp : p < Q) (sI : RAMState)
    (hInvI : prodInnerInv rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB
      inp stT N K Q u curU degU p sI) :
    match (prodInnerBody rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB).exec inp
        (sI.setReg (rOff + 1) p) with
    | (s', s, m) =>
      prodInnerInv rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB
        inp stT N K Q u curU degU (p + 1) s' ∧ s ≤ 100 * (1 + degU) ∧ m ≤ B := by
  rcases hInvI with ⟨hI_rU, hI_rK, hI_rQ, hI_curGe, hI_curLe, hI_off0, hI_mono, hI_dstLt,
    hI_edgeU, hI_edgeP, hI_othB, hI_othR⟩
  set curP := sI.regs rCur
  set degP := stT.mem degB p
  have hdegP_le2 : degP ≤ 2 := hT_deg2 p hp
  have hI_degB : sI.mem degB p = degP := hI_othB degB hdPO hdPD p
  have huQp_lt : u * Q + p < N * Q := by
    calc u * Q + p < u * Q + Q := by omega
      _ = (u + 1) * Q := by ring
      _ ≤ N * Q := Nat.mul_le_mul_right Q hu
  have huQ_B : u * Q ≤ B := by
    have : u * Q ≤ N * Q := Nat.mul_le_mul_right Q (by omega); omega
  set sA := ((((sI.setReg (rOff + 1) p).setReg (rOff + 2) (u * Q + p)).setMem
    prodOffB (u * Q + p) curP).setReg (rOff + 3) degP)
  have hA_rU : sA.regs rOff = u := by simp [sA, RAMState.setMem_regs, hI_rU]
  have hA_rP : sA.regs (rOff + 1) = p := by simp [sA, RAMState.setMem_regs]
  have hA_rK : sA.regs rK = K := by
    simp [sA, RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff + 1), hI_rK]
  have hA_rQ : sA.regs rQ = Q := by
    simp [sA, RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff + 1), hI_rQ]
  have hA_rCur : sA.regs rCur = curP := by
    simp [sA, curP, RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff + 1)]
  have hA_rDeg : sA.regs (rOff + 3) = degP := by simp [sA]
  have hA_othR : ∀ r < rOff, r ≠ rCur → sA.regs r = stT.regs r := fun r hr hrc ↦ by
    simp [sA, RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 1), hI_othR r hr hrc]
  have hA_othB : ∀ b, b ≠ prodOffB → b ≠ prodDstB → ∀ a, sA.mem b a = stT.mem b a :=
    fun b hb1 hb2 a ↦ by simp [sA, RAMState.setMem_eq, hb1, hI_othB b hb1 hb2 a]
  have hA_prodDst : ∀ a, sA.mem prodDstB a = sI.mem prodDstB a := fun a ↦ by
    simp [sA, RAMState.setMem_eq, hPOPD.symm]
  let emit := emitOneProdEdge rOff rK rQ rCur (rOff + 4) (rOff + 5) (rOff + 6) (rOff + 7)
    (rOff + 8) (rOff + 9) prodDstB
  let ite1 := RAMProg.ite (.binOp .le (.lit 1) (.reg (rOff + 3))) (RAMProg.seqList
    [ .load (rOff + 4) (.lit lbl1B) (.reg (rOff + 1))
    , .load (rOff + 5) (.lit dst1B) (.reg (rOff + 1)), emit ]) .skip
  have hA_lbl1 : sA.mem lbl1B p = stT.mem lbl1B p := hA_othB lbl1B hl1PO hl1PD p
  have hA_dst1 : sA.mem dst1B p = stT.mem dst1B p := hA_othB dst1B hd1PO hd1PD p
  let delta1 := if 1 ≤ degP then (if stT.mem lbl1B p = 0 then 1 else
    inp.read 1 (u * K + stT.mem lbl1B p + 1) - inp.read 1 (u * K + stT.mem lbl1B p)) else 0
  have hdel1_le : delta1 ≤ 1 + degU := by
    dsimp only [delta1]; by_cases h1 : 1 ≤ degP
    · simp only [h1, ↓reduceIte]; exact hdel_le (stT.mem lbl1B p) ((hT_bnds p hp).1 h1).1
    · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
  have hite1_raw := emitCondEdge_spec rK rQ rCur rOff lbl1B dst1B prodDstB 1
    hrK_lt hrQ_lt hrCur_lt hKQ hKCur hQCur inp sA N K Q M B u p degP curP degU
    hu hdegP_le2 hA_rU hA_rP hA_rDeg hA_rK hA_rQ hA_rCur
    (fun h1 ↦ by rw [hA_lbl1, hA_dst1]; exact (hT_bnds p hp).1 h1)
    hread1mono hread1end hread2lt hdel_le hB_emit
    ⟨hB_l1, hB_d1, by omega, by omega, hK_B, hQ_B⟩
    (fun h1 ↦ by
      rw [hA_lbl1]; have hdl := hdel_le (stT.mem lbl1B p) ((hT_bnds p hp).1 h1).1
      have hp1_le : 2 * p * (1 + degU) + (1 + degU) ≤ 2 * Q * (1 + degU) := by
        calc 2 * p * (1 + degU) + (1 + degU) = (2 * p + 1) * (1 + degU) := by ring
          _ ≤ 2 * Q * (1 + degU) := Nat.mul_le_mul_right _ (by omega)
      omega)
  rcases hp1 : ite1.exec inp sA with ⟨sB, s1, m1⟩
  dsimp only at hite1_raw
  rw [show (RAMProg.ite (.binOp .le (.lit 1) (.reg (rOff + 3))) (RAMProg.seqList
    [.load (rOff + 4) (.lit lbl1B) (.reg (rOff + 1)),
     .load (rOff + 5) (.lit dst1B) (.reg (rOff + 1)), emit]) .skip).exec inp sA =
    (sB, s1, m1) from hp1] at hite1_raw
  dsimp only at hite1_raw; rw [hA_lbl1, hA_dst1] at hite1_raw
  rcases hite1_raw with ⟨hB_cur, hB_rU, hB_rP, hB_rDeg, hB_rK, hB_rQ, hB_othR_A, hB_othB,
    hB_prev_A, hB_lt, hB_tgt, hs1, hm1⟩
  have hB_othR : ∀ r < rOff, r ≠ rCur → sB.regs r = stT.regs r := fun r hr hrc ↦
    (hB_othR_A r hr hrc).trans (hA_othR r hr hrc)
  have hB_prev : ∀ a < curP, sB.mem prodDstB a = sI.mem prodDstB a := fun a ha ↦
    (hB_prev_A a ha).trans (hA_prodDst a)
  let ite2 := RAMProg.ite (.binOp .le (.lit 2) (.reg (rOff + 3))) (RAMProg.seqList
    [ .load (rOff + 4) (.lit lbl2B) (.reg (rOff + 1))
    , .load (rOff + 5) (.lit dst2B) (.reg (rOff + 1)), emit ]) .skip
  have hB_lbl2 : sB.mem lbl2B p = stT.mem lbl2B p :=
    (hB_othB lbl2B hl2PD p).trans (hA_othB lbl2B hl2PO hl2PD p)
  have hB_dst2 : sB.mem dst2B p = stT.mem dst2B p :=
    (hB_othB dst2B hd2PD p).trans (hA_othB dst2B hd2PO hd2PD p)
  let delta2 := if 2 ≤ degP then (if stT.mem lbl2B p = 0 then 1 else
    inp.read 1 (u * K + stT.mem lbl2B p + 1) - inp.read 1 (u * K + stT.mem lbl2B p)) else 0
  have hdel2_le : delta2 ≤ 1 + degU := by
    dsimp only [delta2]; by_cases h2 : 2 ≤ degP
    · simp only [h2, ↓reduceIte]; exact hdel_le (stT.mem lbl2B p) ((hT_bnds p hp).2 h2).1
    · simp only [h2, ↓reduceIte]; exact Nat.zero_le _
  have hite2_raw := emitCondEdge_spec rK rQ rCur rOff lbl2B dst2B prodDstB 2
    hrK_lt hrQ_lt hrCur_lt hKQ hKCur hQCur inp sB N K Q M B u p degP (curP + delta1) degU
    hu hdegP_le2 hB_rU hB_rP hB_rDeg hB_rK hB_rQ hB_cur
    (fun h2 ↦ by rw [hB_lbl2, hB_dst2]; exact (hT_bnds p hp).2 h2)
    hread1mono hread1end hread2lt hdel_le hB_emit ⟨hB_l2, hB_d2, hB_2, by omega, hK_B, hQ_B⟩
    (fun h2 ↦ by
      rw [hB_lbl2]; have hdl := hdel_le (stT.mem lbl2B p) ((hT_bnds p hp).2 h2).1
      have hp2_le : 2 * p * (1 + degU) + 2 * (1 + degU) ≤ 2 * Q * (1 + degU) := by
        calc 2 * p * (1 + degU) + 2 * (1 + degU) = 2 * (p + 1) * (1 + degU) := by ring
          _ ≤ 2 * Q * (1 + degU) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp)
      omega)
  rcases hp2 : ite2.exec inp sB with ⟨sC, s2, m2⟩
  dsimp only at hite2_raw
  rw [show (RAMProg.ite (.binOp .le (.lit 2) (.reg (rOff + 3))) (RAMProg.seqList
    [.load (rOff + 4) (.lit lbl2B) (.reg (rOff + 1)),
     .load (rOff + 5) (.lit dst2B) (.reg (rOff + 1)), emit]) .skip).exec inp sB =
    (sC, s2, m2) from hp2] at hite2_raw
  dsimp only at hite2_raw; rw [hB_lbl2, hB_dst2] at hite2_raw
  rcases hite2_raw with ⟨hC_cur, hC_rU, _, _, hC_rK, hC_rQ, hC_othR_B, hC_othB_B,
    hC_prev, hC_lt, hC_tgt, hs2, hm2⟩
  have hC_othR : ∀ r < rOff, r ≠ rCur → sC.regs r = stT.regs r := fun r hr hrc ↦
    (hC_othR_B r hr hrc).trans (hB_othR r hr hrc)
  have hC_othB : ∀ b ≠ prodDstB, ∀ a, sC.mem b a = sA.mem b a := fun b hb a ↦
    (hC_othB_B b hb a).trans (hB_othB b hb a)
  have hstep : (prodInnerBody rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB
      prodDstB).exec inp (sI.setReg (rOff + 1) p) = (sC, 5 + (s1 + s2),
      max (max (u * Q + p) (max (max (u * Q) (max u Q)) p))
        (max (max prodOffB (max (u * Q + p) curP))
          (max (max (max degB p) degP) (max m1 m2)))) := by
    change (RAMProg.seq (.assign (rOff + 2) (.binOp .add (.binOp .mul (.reg rOff) (.reg rQ))
        (.reg (rOff + 1)))) (RAMProg.seq (.store (.lit prodOffB) (.reg (rOff + 2)) (.reg rCur))
      (RAMProg.seq (.load (rOff + 3) (.lit degB) (.reg (rOff + 1))) (RAMProg.seq ite1 ite2)))).exec
      inp (sI.setReg (rOff + 1) p) = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 1),
      RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff + 1),
      RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff + 1),
      RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 2),
      hI_rU, hI_rQ, RAMState.setReg_mem, RAMState.setMem_mem_of_ne_bank _ hdPO, hI_degB]
    rw [show ((((sI.setReg (rOff + 1) p).setReg (rOff + 2) (u * Q + p)).setMem prodOffB
      (u * Q + p) curP).setReg (rOff + 3) degP) = sA from rfl, hp1]; dsimp only
    rw [hp2]; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; clear * -; omega
  rw [hstep]
  have hC_off : ∀ w, sC.mem prodOffB w = if w = u * Q + p then curP else sI.mem prodOffB w :=
    fun w ↦ by rw [hC_othB prodOffB hPOPD w]; by_cases hw : w = u * Q + p <;>
      simp [sA, RAMState.setMem_eq, hw]
  have hC_dstOld : ∀ a < curP, sC.mem prodDstB a = sI.mem prodDstB a := fun a ha ↦
    (hC_prev a (by omega)).trans (hB_prev a ha)
  have hC_cur_le : sC.regs rCur ≤ curU + 2 * (p + 1) * (1 + degU) := by
    have hmul : 2 * (p + 1) * (1 + degU) = 2 * p * (1 + degU) + 2 * (1 + degU) := by ring
    clear * - hC_cur hI_curLe hdel1_le hdel2_le hmul; omega
  refine ⟨⟨hC_rU, hC_rK, hC_rQ, by clear * - hC_cur hI_curGe; omega, hC_cur_le, ?_, ?_, ?_,
    ?_, ?_, ?_, hC_othR⟩, by clear * - hs1 hs2; omega, ?_⟩
  · intro hpos; rw [hC_off 0]; split_ifs with h0
    · have hu0 : u = 0 := by
        rcases eq_or_ne u 0 with rfl | hu0
        · rfl
        · have hqle : Q ≤ u * Q := Nat.le_mul_of_pos_left Q (Nat.pos_of_ne_zero hu0)
          clear * - h0 hqle hQ_pos; omega
      subst hu0; have hp0 : p = 0 := by clear * - h0; omega
      subst hp0; have hcurU0 : curU = 0 := by
        have h0' := hU_curLe; simp only [Nat.zero_mul, hread10, Nat.add_zero, Nat.mul_zero] at h0'
        clear * - h0'; omega
      clear * - hI_curLe hcurU0; omega
    · exact hI_off0 (by clear * - hpos h0; omega)
  · intro w hw; rw [hC_off w]; by_cases hwp : w = u * Q + p
    · subst hwp; simp only [Nat.add_assoc, ↓reduceIte, hC_cur]; clear * -; omega
    · simp only [hwp, ↓reduceIte]; have hw' : w < u * Q + p := by clear * - hw hwp; omega
      have hmon := hI_mono w hw'
      simp only [show w + 1 ≠ u * Q + (p + 1) by clear * - hw'; omega, ↓reduceIte, hC_off (w + 1)]
      by_cases hw1 : w + 1 = u * Q + p <;> simp only [hw1, ↓reduceIte] at hmon ⊢ <;> exact hmon
  · intro k hk; rw [hC_cur] at hk
    by_cases hk1 : k < curP
    · rw [hC_dstOld k hk1]; exact hI_dstLt k hk1
    · by_cases hk2 : k < curP + delta1
      · rw [hC_prev k hk2]; exact hB_lt k (by omega) hk2
      · exact hC_lt k (by omega) hk
  · intro u' hu' p' hp'
    have hu'p'_lt : u' * Q + p' < u * Q + p := by
      calc u' * Q + p' < u' * Q + Q := by omega
        _ = (u' + 1) * Q := by ring
        _ ≤ u * Q := Nat.mul_le_mul_right Q hu'
        _ ≤ u * Q + p := by omega
    have hhi_le := prod_walk_mono hI_mono (show u' * Q + p' + 1 ≤ u * Q + p by omega)
    rw [show sC.mem prodOffB (u' * Q + p') = sI.mem prodOffB (u' * Q + p') by
        simp only [hC_off, show u' * Q + p' ≠ u * Q + p by omega, ↓reduceIte],
      show (if u' * Q + p' + 1 = u * Q + (p + 1) then sC.regs rCur
          else sC.mem prodOffB (u' * Q + p' + 1)) =
        (if u' * Q + p' + 1 = u * Q + p then curP else sI.mem prodOffB (u' * Q + p' + 1)) by
        simp only [show u' * Q + p' + 1 ≠ u * Q + (p + 1) by omega, ↓reduceIte, hC_off]]
    exact prodEdgeRangeOk_congr (hI_edgeU u' hu' p' hp')
      (fun a ha ↦ hC_dstOld a (lt_of_lt_of_le ha hhi_le))
  · intro p' hp'; by_cases hpp : p' = p
    · rcases hpp with rfl; simp only [↓reduceIte, hC_off, hC_cur]
      refine ⟨by clear * -; omega, fun target ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨k, hk1, hk2, hmk⟩; by_cases hk_mid : k < curP + delta1
        · have h1 := (hB_tgt target).mp ⟨k, hk1, hk_mid, (hC_prev k hk_mid).symm.trans hmk⟩
          exact ⟨stT.mem lbl1B p', stT.mem dst1B p', Or.inl ⟨h1.1, rfl, rfl⟩, h1.2⟩
        · have h2 := (hC_tgt target).mp ⟨k, by omega, hk2, hmk⟩
          exact ⟨stT.mem lbl2B p', stT.mem dst2B p', Or.inr ⟨h2.1, rfl, rfl⟩, h2.2⟩
      · rintro ⟨lbl, dstP, (⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩), ht⟩
        · obtain ⟨k, hk1, hk2, hmk⟩ := (hB_tgt target).mpr ⟨h1, ht⟩
          exact ⟨k, hk1, by omega, (hC_prev k hk2).trans hmk⟩
        · obtain ⟨k, hk1, hk2, hmk⟩ := (hC_tgt target).mpr ⟨h2, ht⟩; exact ⟨k, by omega, hk2, hmk⟩
    · have hp'_lt : p' < p := by omega
      have hhi_le := prod_walk_mono hI_mono (show u * Q + p' + 1 ≤ u * Q + p by omega)
      have hlo_eq : sC.mem prodOffB (u * Q + p') = sI.mem prodOffB (u * Q + p') := by
        simp only [hC_off, show u * Q + p' ≠ u * Q + p by omega, ↓reduceIte]
      have hhi_eq : (if p' + 1 = p + 1 then sC.regs rCur else sC.mem prodOffB (u * Q + p' + 1)) =
          (if p' + 1 = p then curP else sI.mem prodOffB (u * Q + p' + 1)) := by
        simp only [show p' + 1 ≠ p + 1 by omega, ↓reduceIte, hC_off]
        by_cases hpp1 : p' + 1 = p <;>
          simp [hpp1, show u * Q + p' + 1 = u * Q + p ↔ p' + 1 = p by omega]
      rw [hlo_eq, hhi_eq]
      exact prodEdgeRangeOk_congr (hI_edgeP p' hp'_lt)
        (fun a ha ↦ hC_dstOld a (lt_of_lt_of_le ha (by
          simpa [show u * Q + p' + 1 = u * Q + p ↔ p' + 1 = p by omega] using hhi_le)))
  · intro b hb1 hb2 a; rw [hC_othB b hb2 a, hA_othB b hb1 hb2 a]
  · have hcurP_B : curP ≤ B := by
      have hmul : 2 * p * (1 + degU) ≤ 2 * Q * (1 + degU) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp.le)
      clear * - hI_curLe hcurU_bound hcurU_B hB_main hmul; omega
    have huQp_B : u * Q + p ≤ B := by clear * - huQp_lt hNQ_B; omega
    have hu_B : u ≤ B := by clear * - hu hN_B; omega
    have hp_B : p ≤ B := by clear * - hp hQ_B; omega
    have hdegP_B : degP ≤ B := by clear * - hdegP_le2 hB_2; omega
    clear * - hm1 hm2 huQp_B huQ_B hu_B hQ_B hp_B hB_po hcurP_B hB_deg hdegP_B
    repeat'
      first
      | apply max_le
      | exact hm1 | exact hm2 | exact huQp_B | exact huQ_B | exact hu_B | exact hQ_B
      | exact hp_B | exact hB_po | exact hcurP_B | exact hB_deg | exact hdegP_B

private theorem buildProductCSR_outer_step
    (rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB : ℕ)
    (hrN_lt : rN < rOff) (hrK_lt : rK < rOff) (hrL_lt : rL < rOff)
    (hrQ_lt : rQ < rOff) (hrNQ_lt : rNQ < rOff) (hrCur_lt : rCur < rOff)
    (hNCur : rN ≠ rCur) (hKCur : rK ≠ rCur) (hLCur : rL ≠ rCur) (hQCur : rQ ≠ rCur)
    (hNQCur : rNQ ≠ rCur) (hKQ : rK ≠ rQ)
    (hdPO : degB ≠ prodOffB) (hdPD : degB ≠ prodDstB)
    (hl1PO : lbl1B ≠ prodOffB) (hl1PD : lbl1B ≠ prodDstB)
    (hd1PO : dst1B ≠ prodOffB) (hd1PD : dst1B ≠ prodDstB)
    (hl2PO : lbl2B ≠ prodOffB) (hl2PD : lbl2B ≠ prodDstB)
    (hd2PO : dst2B ≠ prodOffB) (hd2PD : dst2B ≠ prodDstB) (hPOPD : prodOffB ≠ prodDstB)
    (inp : RAMInput) (st0 stT : RAMState) (N K L Q M B : ℕ)
    (hQ_pos : 0 < Q) (hB_main : 2 * Q * (N + M) + Q + 2 ≤ B) (hNQ_B : N * Q + 1 ≤ B)
    (hB_deg : degB ≤ B) (hB_l1 : lbl1B ≤ B) (hB_d1 : dst1B ≤ B)
    (hB_l2 : lbl2B ≤ B) (hB_d2 : dst2B ≤ B) (hB_po : prodOffB ≤ B) (hB_2 : 2 ≤ B)
    (hN_B : N ≤ B) (hQ_B : Q ≤ B) (hK_B : K ≤ B)
    (hB_emit : max (N * Q + 1) (max (N * K + 1) (max (M + 1) (max prodDstB 2))) ≤ B)
    (hread10 : inp.read 1 0 = 0) (hread1end : inp.read 1 (N * K) = M)
    (hread1mono : ∀ idx < N * K, inp.read 1 idx ≤ inp.read 1 (idx + 1))
    (hmono_le : ∀ a b, a ≤ b → b ≤ N * K → inp.read 1 a ≤ inp.read 1 b)
    (hread2lt : ∀ p < M, inp.read 2 p < N)
    (hT_deg2 : ∀ p < Q, stT.mem degB p ≤ 2)
    (hT_bnds : ∀ p < Q,
      (1 ≤ stT.mem degB p → stT.mem lbl1B p < K ∧ stT.mem dst1B p < Q) ∧
      (2 ≤ stT.mem degB p → stT.mem lbl2B p < K ∧ stT.mem dst2B p < Q))
    (hT_reg : ∀ r < rOff, stT.regs r = st0.regs r)
    (h0_rN : st0.regs rN = N) (h0_rL : st0.regs rL = L) (h0_rNQ : st0.regs rNQ = N * Q)
    (u : ℕ) (hu : u < N) (stU : RAMState)
    (hInvU : prodOuterInv rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB
      prodDstB inp stT N K L Q u stU) :
    let outerBody := RAMProg.forRange (rOff + 1) (.reg rQ)
      (prodInnerBody rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB)
    match outerBody.exec inp (stU.setReg rOff u) with
    | (s', s, m) =>
      prodOuterInv rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB
        inp stT N K L Q (u + 1) s' ∧
      s ≤ 120 * Q * (1 + (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K))) + 5 ∧ m ≤ B := by
  rcases hInvU with ⟨hU_rN, hU_rK, hU_rL, hU_rQ, hU_rNQ, hU_curLe, hU_off0, hU_mono,
    hU_dstLt, hU_edge, hU_othB, hU_othR⟩
  set degU := inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)
  set curU := stU.regs rCur
  have huK_le : inp.read 1 (u * K) ≤ inp.read 1 ((u + 1) * K) :=
    hmono_le (u * K) ((u + 1) * K) (Nat.mul_le_mul_right K (by omega)) (Nat.mul_le_mul_right K hu)
  have huK1_le_M : inp.read 1 ((u + 1) * K) ≤ M := by
    rw [← hread1end]; exact hmono_le ((u + 1) * K) (N * K) (Nat.mul_le_mul_right K hu) le_rfl
  have hcurU_bound : curU + 2 * Q * (1 + degU) ≤ 2 * Q * (u + 1 + inp.read 1 ((u + 1) * K)) := by
    have h1 : (u + inp.read 1 (u * K)) + (1 + degU) = u + 1 + inp.read 1 ((u + 1) * K) := by omega
    calc curU + 2 * Q * (1 + degU) ≤ 2 * Q * (u + inp.read 1 (u * K)) + 2 * Q * (1 + degU) :=
        Nat.add_le_add_right hU_curLe _
      _ = 2 * Q * ((u + inp.read 1 (u * K)) + (1 + degU)) := (Nat.mul_add _ _ _).symm
      _ = 2 * Q * (u + 1 + inp.read 1 ((u + 1) * K)) := by rw [h1]
  have hcurU_B : 2 * Q * (u + 1 + inp.read 1 ((u + 1) * K)) ≤ 2 * Q * (N + M) :=
    Nat.mul_le_mul_left (2 * Q) (by omega)
  have hdel_le : ∀ lbl < K, (if lbl = 0 then 1 else
      inp.read 1 (u * K + lbl + 1) - inp.read 1 (u * K + lbl)) ≤ 1 + degU := by
    intro lbl hlbl; split_ifs with hz
    · omega
    · have h1 := hmono_le (u * K) (u * K + lbl) (by omega) (by
        calc u * K + lbl ≤ u * K + K := by omega
          _ = (u + 1) * K := by ring
          _ ≤ N * K := Nat.mul_le_mul_right K hu)
      have h2 := hmono_le (u * K + lbl + 1) ((u + 1) * K) (by
        calc u * K + lbl + 1 ≤ u * K + K := by omega
          _ = (u + 1) * K := by ring) (Nat.mul_le_mul_right K hu)
      omega
  have hInner := RAMProg.execFor_inv (rOff + 1)
    ((prodInnerBody rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB).exec inp) Q
    (prodInnerInv rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB
      inp stT N K Q u curU degU) (fun _ ↦ 100 * (1 + degU)) B
    (fun p hp sI hInvI ↦ buildProductCSR_inner_step rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B
      prodOffB prodDstB hrK_lt hrQ_lt hrCur_lt hKQ hKCur hQCur hdPO hdPD hl1PO hl1PD hd1PO hd1PD
      hl2PO hl2PD hd2PO hd2PD hPOPD inp stT N K Q M B u curU degU hu hQ_pos hB_main hNQ_B hB_deg
      hB_l1 hB_d1 hB_l2 hB_d2 hB_po hB_2 hN_B hQ_B hK_B hB_emit hread10 hread1end hread1mono
      hmono_le hread2lt hT_deg2 hT_bnds hU_curLe hcurU_bound hcurU_B hdel_le p hp sI hInvI)
    (stU.setReg rOff u)
    ⟨by simp, by simp [RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff), hU_rK],
      by simp [RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff), hU_rQ],
      by simp [RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff), curU],
      by simp [RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff), curU],
      fun _ ↦ hU_off0 (by rcases eq_or_ne u 0 with rfl | hne <;> omega),
      fun w hw ↦ by
        simp only [RAMState.setReg_mem, RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff),
          Nat.add_zero]
        exact hU_mono w (by omega),
      fun k hk ↦ by
        rw [RAMState.setReg_mem]
        exact hU_dstLt k (by rwa [RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff)] at hk),
      fun u' hu' p' hp' ↦ by
        simp only [prodEdgeRangeOk, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by omega : rCur ≠ rOff)]
        exact hU_edge u' hu' p' hp',
      fun _ hp' ↦ by omega, fun b hb1 hb2 a ↦ by simp [RAMState.setReg_mem, hU_othB b hb1 hb2 a],
      fun r hr hrc ↦ by simp [RAMState.setReg_regs_ne _ (by omega : r ≠ rOff), hU_othR r hr hrc]⟩
  rcases hpI : RAMProg.execFor (rOff + 1)
    ((prodInnerBody rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB).exec inp) Q 0
    (stU.setReg rOff u) with ⟨stU', sU, mU⟩
  rw [hpI] at hInner; dsimp only at hInner
  rcases hInner with ⟨⟨_, hI_rK, hI_rQ, _, hI_curLe, hI_off0, hI_mono, hI_dstLt,
    hI_edgeU, hI_edgeP, hI_othB, hI_othR⟩, hsU, hmU⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsU
  have hmU' : mU ≤ B := hmU.trans (max_le hQ_B le_rfl)
  have houter_eq : (RAMProg.forRange (rOff + 1) (.reg rQ)
      (prodInnerBody rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB)).exec inp
      (stU.setReg rOff u) = (stU', 1 + sU, max Q mU) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [RAMState.setReg_regs_ne _ (by omega : rQ ≠ rOff), hU_rQ, hpI]
  dsimp only; rw [houter_eq]; dsimp only
  have hu1Q : (u + 1) * Q = u * Q + Q := by ring
  refine ⟨⟨(hI_othR rN hrN_lt hNCur).trans ((hT_reg rN hrN_lt).trans h0_rN),
    hI_rK, (hI_othR rL hrL_lt hLCur).trans ((hT_reg rL hrL_lt).trans h0_rL), hI_rQ,
    (hI_othR rNQ hrNQ_lt hNQCur).trans ((hT_reg rNQ hrNQ_lt).trans h0_rNQ),
    hI_curLe.trans hcurU_bound, fun _ ↦ hI_off0 (by omega),
    fun w hw ↦ by rw [hu1Q] at hw ⊢; exact hI_mono w hw, hI_dstLt,
    fun u' hu' p' hp' ↦ by
      by_cases huu : u' = u
      · subst u'
        simpa [show (u * Q + p' + 1 = (u + 1) * Q) ↔ (p' + 1 = Q) by omega] using hI_edgeP p' hp'
      · rw [hu1Q]; exact hI_edgeU u' (by omega) p' hp',
    hI_othB, hI_othR⟩, ?_, max_le hQ_B hmU'⟩
  have h1 : Q + Q * (100 * (1 + degU)) ≤ 120 * Q * (1 + degU) := by
    calc Q + Q * (100 * (1 + degU)) = Q * (100 * (1 + degU) + 1) := by ring
      _ ≤ Q * (120 * (1 + degU)) := Nat.mul_le_mul_left Q (by omega)
      _ = 120 * Q * (1 + degU) := by ring
  clear * - hsU h1; omega

/-- Full specification of `buildProductCSRProg`: constructs the exact unlabeled CSR of
`G_⊠(D, thompsonNFA q)` in `O((|V_D| + |E_D|) * |q|)` Word-RAM steps with `M_prod ≤
  2 * Q * (N + M)`. -/
theorem buildProductCSRProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B stkB prodOffB prodDstB : ℕ)
    (hr_disj : [rN, rK, rL, rQ, rNQ, rCur].Nodup)
    (hr_lt : rN < rOff ∧ rK < rOff ∧ rL < rOff ∧ rQ < rOff ∧ rNQ < rOff ∧ rCur < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB, prodOffB, prodDstB].Nodup)
    (D : AdjGraphDB Sym) (q : RE Sym) (st : RAMState) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let L := q.nodeCount
    let Q := 2 * L
    let M := D.toGraphDB.edges.card
    let B := max (2 * Q * (N + M) + Q + 2)
      (max (N * K + 1) (max (K + 3)
        (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB
          (max prodOffB (max prodDstB 2))))))))))
    let (st', steps, maxW) :=
      (buildProductCSRProg rN rK rL rQ rNQ rCur rOff
        degB lbl1B dst1B lbl2B dst2B stkB prodOffB prodDstB).exec inp st
    let Mprod := st'.regs rCur
    st'.regs rN = N ∧
    st'.regs rK = K ∧
    st'.regs rL = L ∧
    st'.regs rQ = Q ∧
    st'.regs rNQ = N * Q ∧
    Mprod ≤ 2 * Q * (N + M) ∧
    st'.mem prodOffB 0 = 0 ∧
    st'.mem prodOffB (N * Q) = Mprod ∧
    (∀ w < N * Q, st'.mem prodOffB w ≤ st'.mem prodOffB (w + 1)) ∧
    (∀ k < Mprod, st'.mem prodDstB k < N * Q) ∧
    (∀ (u v : Fin N) (p p' : Fin (ThompsonRaw.ofRE q).numStates),
      (∃ k, st'.mem prodOffB (u.val * Q + p.val) ≤ k ∧
            k < st'.mem prodOffB (u.val * Q + p.val + 1) ∧
            st'.mem prodDstB k = v.val * Q + p'.val) ↔
        ∃ x : Option Sym,
          ((u, p), x, (v, p')) ∈ (productSigmaGraph D.toGraphDB (thompsonNFA q)).edges) ∧
    (∀ b, b ≠ degB → b ≠ lbl1B → b ≠ dst1B → b ≠ lbl2B → b ≠ dst2B → b ≠ stkB →
      b ≠ prodOffB → b ≠ prodDstB → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ r < rOff, r ≠ rN → r ≠ rK → r ≠ rL → r ≠ rQ → r ≠ rNQ → r ≠ rCur →
      st'.regs r = st.regs r) ∧
    steps ≤ 210 * Q * (N + M) + 55 ∧
    maxW ≤ B := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hr_disj hb_disj
  rcases hr_disj with ⟨⟨hNK, hNL, hNQ, hNNQ, hNCur⟩, ⟨hKL, hKQ, hKNQ, hKCur⟩,
    ⟨hLQ, hLNQ, hLCur⟩, ⟨hQNQ, hQCur⟩, hNQCur⟩
  rcases hr_lt with ⟨hrN_lt, hrK_lt, hrL_lt, hrQ_lt, hrNQ_lt, hrCur_lt⟩
  have hb6 : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
      List.nodup_nil, not_false_eq_true, and_true]
    tauto
  rcases hb_disj with ⟨⟨_, _, _, _, _, hdPO, hdPD⟩, ⟨_, _, _, _, hl1PO, hl1PD⟩,
    ⟨_, _, _, hd1PO, hd1PD⟩, ⟨_, _, hl2PO, hl2PD⟩, ⟨_, hd2PO, hd2PD⟩, ⟨hsPO, hsPD⟩, hPOPD⟩
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set Q := 2 * L
  set M := D.toGraphDB.edges.card
  set B := max (2 * Q * (N + M) + Q + 2)
    (max (N * K + 1) (max (K + 3)
      (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB
        (max prodOffB (max prodDstB 2))))))))))
  have hB_main : 2 * Q * (N + M) + Q + 2 ≤ B := le_max_left _ _
  have hB1 : max (N * K + 1) (max (K + 3) (max degB (max lbl1B (max dst1B
      (max lbl2B (max dst2B (max stkB (max prodOffB (max prodDstB 2))))))))) ≤ B := le_max_right _ _
  have hB_NK : N * K + 1 ≤ B := (le_max_left _ _).trans hB1
  have hB2 := (le_max_right _ _).trans hB1; have hB_K3 : K + 3 ≤ B := (le_max_left _ _).trans hB2
  have hB3 := (le_max_right _ _).trans hB2; have hB_deg : degB ≤ B := (le_max_left _ _).trans hB3
  have hB4 := (le_max_right _ _).trans hB3; have hB_l1 : lbl1B ≤ B := (le_max_left _ _).trans hB4
  have hB5 := (le_max_right _ _).trans hB4; have hB_d1 : dst1B ≤ B := (le_max_left _ _).trans hB5
  have hB6 := (le_max_right _ _).trans hB5; have hB_l2 : lbl2B ≤ B := (le_max_left _ _).trans hB6
  have hB7 := (le_max_right _ _).trans hB6; have hB_d2 : dst2B ≤ B := (le_max_left _ _).trans hB7
  have hB8 := (le_max_right _ _).trans hB7; have hB_stk : stkB ≤ B := (le_max_left _ _).trans hB8
  have hB9 := (le_max_right _ _).trans hB8; have hB_po : prodOffB ≤ B := (le_max_left _ _).trans hB9
  have hB10 := (le_max_right _ _).trans hB9; have hB_pd : prodDstB ≤ B :=
    (le_max_left _ _).trans hB10
  have hB_2 : 2 ≤ B := (le_max_right _ _).trans hB10
  have hQ_pos : 0 < Q := by have := q.one_le_nodeCount; omega
  have hM_eq : D.toAdjSigmaGraph.toSigmaGraph.edges.card = M := rfl
  have hadj := encodeAdjGraph_spec D.toAdjSigmaGraph
  dsimp only at hadj
  rw [hM_eq] at hadj
  rcases hadj with ⟨_, _, _, h00, h01, _, h10, h1end, h1mono, h2lt, _, h2edge, _, _, _⟩
  have hread00 : inp.read 0 0 = N := (read_encodeDBQuery_lt3 D q 0 (by omega) 0).trans h00
  have hread01 : inp.read 0 1 = K := (read_encodeDBQuery_lt3 D q 0 (by omega) 1).trans h01
  have hread10 : inp.read 1 0 = 0 := (read_encodeDBQuery_lt3 D q 1 (by omega) 0).trans h10
  have hread1end : inp.read 1 (N * K) = M :=
    (read_encodeDBQuery_lt3 D q 1 (by omega) (N * K)).trans h1end
  have hlen3 : inp.bankLen 3 = L := len_encodeDBQuery_3 D q
  have hread1mono : ∀ idx < N * K, inp.read 1 idx ≤ inp.read 1 (idx + 1) := fun idx hi ↦ by
    rw [read_encodeDBQuery_lt3 D q 1 (by omega), read_encodeDBQuery_lt3 D q 1 (by omega)]
    exact h1mono idx hi
  have hread2lt : ∀ p < M, inp.read 2 p < N := fun p hp ↦ by
    rw [read_encodeDBQuery_lt3 D q 2 (by omega)]
    exact h2lt p hp
  have hmono_le : ∀ a b, a ≤ b → b ≤ N * K → inp.read 1 a ≤ inp.read 1 b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hread1mono b (by omega))
  -- Setup initial registers before buildThompsonProg
  set st0 := (((((st.setReg rN N).setReg rK K).setReg rL L).setReg rQ Q).setReg rNQ (N * Q)).setReg
    rCur 0
  have h0_rN : st0.regs rN = N := by
    simp [st0, RAMState.setReg_regs_ne _ hNCur, RAMState.setReg_regs_ne _ hNNQ,
      RAMState.setReg_regs_ne _ hNQ, RAMState.setReg_regs_ne _ hNL, RAMState.setReg_regs_ne _ hNK]
  have h0_rK : st0.regs rK = K := by
    simp [st0, RAMState.setReg_regs_ne _ hKCur, RAMState.setReg_regs_ne _ hKNQ,
      RAMState.setReg_regs_ne _ hKQ, RAMState.setReg_regs_ne _ hKL]
  have h0_rL : st0.regs rL = L := by
    simp [st0, RAMState.setReg_regs_ne _ hLCur, RAMState.setReg_regs_ne _ hLNQ,
      RAMState.setReg_regs_ne _ hLQ]
  have h0_rQ : st0.regs rQ = Q := by
    simp [st0, RAMState.setReg_regs_ne _ hQCur, RAMState.setReg_regs_ne _ hQNQ]
  have h0_rNQ : st0.regs rNQ = N * Q := by simp [st0, RAMState.setReg_regs_ne _ hNQCur]
  have h0_rCur : st0.regs rCur = 0 := by simp [st0]
  have hN_B : N ≤ B := by
    have h1 : N ≤ N * Q := Nat.le_mul_of_pos_right N hQ_pos
    have h2 : N * Q ≤ 2 * Q * (N + M) := by
      rw [Nat.mul_comm N Q]; exact Nat.mul_le_mul (by omega) (by omega)
    clear * - h1 h2 hB_main; omega
  have hQ_B : Q ≤ B := by clear * - hB_main; omega
  have hL_B : L ≤ B := by clear * - hQ_B; omega
  have hK_B : K ≤ B := by clear * - hB_K3; omega
  by_cases hN0 : N = 0
  · set stF0 := st0.setMem prodOffB 0 0
    have hrun0 : (buildProductCSRProg rN rK rL rQ rNQ rCur rOff
        degB lbl1B dst1B lbl2B dst2B stkB prodOffB prodDstB).exec inp st =
        (stF0, 10,
          max (max 1 K)
            (max L (max (max Q (max 2 L)) (max Q prodOffB)))) := by
      change (RAMProg.seq (.readIn rN 0 (.lit 0))
        (RAMProg.seq (.readIn rK 0 (.lit 1))
          (RAMProg.seq (.assign rL (.inLen 3))
            (RAMProg.seq (.assign rQ (.binOp .mul (.lit 2) (.reg rL)))
              (RAMProg.seq (.assign rNQ (.binOp .mul (.reg rN) (.reg rQ)))
                (RAMProg.seq (.assign rCur (.lit 0))
                  (RAMProg.seq (.ite (.reg rN) _ .skip)
                    (.store (.lit prodOffB) (.reg rNQ) (.reg rCur))))))))).exec inp st = _
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hread00, hread01, hlen3, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ hNK, RAMState.setReg_regs_ne _ hNL,
        RAMState.setReg_regs_ne _ hNQ, RAMState.setReg_regs_ne _ hNCur,
        RAMState.setReg_regs_ne _ hNNQ, RAMState.setReg_regs_ne _ hNQCur,
        hN0, Nat.zero_mul, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero, Nat.zero_max,
        Nat.max_zero]
      have hst0_eq : (((((st.setReg rN 0).setReg rK K).setReg rL L).setReg rQ Q).setReg rNQ
          0).setReg rCur 0 = st0 := by simp [st0, hN0]
      rw [hst0_eq]
    dsimp only; rw [hrun0]; dsimp only
    have hNQ0 : N * Q = 0 := by rw [hN0, Nat.zero_mul]
    refine ⟨by simp [stF0, h0_rN, N], by simp [stF0, h0_rK, K], by simp [stF0, h0_rL, L],
      by simp [stF0, h0_rQ, Q], by simp [stF0, h0_rNQ, N, Q], by simp [stF0, h0_rCur],
      by simp [stF0, RAMState.setMem_eq],
      by simp [stF0, h0_rCur, hNQ0, N, Q, RAMState.setMem_eq],
      fun w hw ↦ by rw [show D.numVerts * (2 * q.nodeCount) = 0 from hNQ0] at hw; omega,
      fun k hk ↦ by simp [stF0, h0_rCur] at hk,
      fun u _ _ _ ↦ Fin.elim0 (hN0 ▸ u),
      fun b _ _ _ _ _ _ h7 _ a ↦ by simp [stF0, st0, RAMState.setMem_eq, h7],
      fun r _ h1 h2 h3 h4 h5 h6 ↦ by
        simp [stF0, st0, RAMState.setMem_regs, RAMState.setReg_regs_ne _ h6,
          RAMState.setReg_regs_ne _ h5, RAMState.setReg_regs_ne _ h4,
          RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h2,
          RAMState.setReg_regs_ne _ h1],
      by omega, ?_⟩
    repeat (first
      | apply max_le | exact hK_B | exact hL_B | exact hQ_B | exact hB_po | exact hB_2
      | exact (by clear * - hB_2; omega))
  -- Stage 1: buildThompsonProg (N ≠ 0)
  have hbt := buildThompsonProg_spec 3 rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    hrK_lt hrL_lt hb6 q inp st0 (fun i hi ↦ read_encodeDBQuery_3 D q i hi) h0_rK h0_rL
  rcases hpT : (buildThompsonProg 3 rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st0 with
    ⟨stT, sT, mT⟩
  rw [hpT] at hbt; dsimp only at hbt
  rcases hbt with ⟨hT_deg2, hT_edge, hT_bnds, hT_othB, hT_reg, hsT, hmT⟩
  -- Useful B inequalities
  have hNQ_B : N * Q + 1 ≤ B := by
    have : N * Q ≤ 2 * Q * (N + M) := by
      rw [Nat.mul_comm N Q]; exact Nat.mul_le_mul (by omega) (by omega)
    clear * - this hB_main; omega
  have hM_B : M + 1 ≤ B := by
    have h1 : M ≤ M * Q := Nat.le_mul_of_pos_right M hQ_pos
    have h2 : M * Q ≤ 2 * Q * (N + M) := by
      rw [Nat.mul_comm M Q]; exact Nat.mul_le_mul (by omega) (by omega)
    clear * - h1 h2 hB_main; omega
  have hB_emit : max (N * Q + 1) (max (N * K + 1) (max (M + 1) (max prodDstB 2))) ≤ B :=
    max_le hNQ_B (max_le hB_NK (max_le hM_B (max_le hB_pd hB_2)))
  have hmT_B : mT ≤ B := hmT.trans (max_le (max_le hQ_B hB_K3)
    (max_le hB_deg (max_le hB_l1 (max_le hB_d1 (max_le hB_l2 (max_le hB_d2
      (max_le hB_stk hB_2)))))))
  -- Outer loop invariant and execution via factored helper
  let outerBody := RAMProg.forRange (rOff + 1) (.reg rQ)
    (prodInnerBody rK rQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB)
  have hT_init : prodOuterInv rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB
      prodDstB inp stT N K L Q 0 stT := by
    refine ⟨(hT_reg rN hrN_lt).trans h0_rN, (hT_reg rK hrK_lt).trans h0_rK,
      (hT_reg rL hrL_lt).trans h0_rL, (hT_reg rQ hrQ_lt).trans h0_rQ,
      (hT_reg rNQ hrNQ_lt).trans h0_rNQ, ?_, fun h ↦ by omega, fun w hw ↦ by omega,
      fun k hk ↦ by rw [(hT_reg rCur hrCur_lt).trans h0_rCur] at hk; omega,
      fun u' hu' ↦ by omega, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    rw [(hT_reg rCur hrCur_lt).trans h0_rCur]; exact Nat.zero_le _
  have hOuter := RAMProg.execFor_inv rOff (outerBody.exec inp) N
    (prodOuterInv rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB
      inp stT N K L Q)
    (fun u ↦ 120 * Q * (1 + (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K))) + 5) B
    (fun u hu stU hInvU ↦ buildProductCSR_outer_step
      rN rK rL rQ rNQ rCur rOff degB lbl1B dst1B lbl2B dst2B prodOffB prodDstB
      hrN_lt hrK_lt hrL_lt hrQ_lt hrNQ_lt hrCur_lt hNCur hKCur hLCur hQCur hNQCur hKQ
      hdPO hdPD hl1PO hl1PD hd1PO hd1PD hl2PO hl2PD hd2PO hd2PD hPOPD
      inp st0 stT N K L Q M B hQ_pos hB_main hNQ_B
      hB_deg hB_l1 hB_d1 hB_l2 hB_d2 hB_po hB_2 hN_B hQ_B hK_B hB_emit
      hread10 hread1end hread1mono hmono_le hread2lt hT_deg2 hT_bnds hT_reg
      h0_rN h0_rL h0_rNQ u hu stU hInvU)
    stT hT_init
  rcases hpO : RAMProg.execFor rOff (outerBody.exec inp) N 0 stT with ⟨stO, sO, mO⟩
  rw [hpO] at hOuter; dsimp only at hOuter
  rcases hOuter with ⟨⟨hO_rN, hO_rK, hO_rL, hO_rQ, hO_rNQ, hO_curLe, hO_off0, hO_mono,
    hO_dstLt, hO_edge, hO_othB, hO_othR⟩, hsO, hmO⟩
  have hmO' : mO ≤ B := hmO.trans (max_le hN_B le_rfl)
  -- Final store: prodOffB[N * Q] = cur
  set Mprod := stO.regs rCur
  set stF := stO.setMem prodOffB (N * Q) Mprod
  have hMprod_le : Mprod ≤ 2 * Q * (N + M) := by simpa [hread1end] using hO_curLe
  -- Bound total steps of outer loop using telescoping sum
  have htele := sum_range_sub_mono' (fun u ↦ inp.read 1 (u * K)) N (fun u hu ↦
    hmono_le (u * K) ((u + 1) * K) (Nat.mul_le_mul_right K (by omega))
      (Nat.mul_le_mul_right K hu))
  have hsO_bound : sO ≤ 125 * Q * (N + M) + 6 * N := by
    have hsum_eq : ∑ u ∈ Finset.range N,
        (120 * Q * (1 + (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K))) + 5) =
        120 * Q * (N + (inp.read 1 (N * K) - inp.read 1 (0 * K))) + 5 * N := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, htele.2]
      ring
    rw [hsum_eq, hread1end, Nat.zero_mul, hread10, Nat.sub_zero] at hsO
    have hmul : 120 * Q * (N + M) ≤ 125 * Q * (N + M) :=
      Nat.mul_le_mul_right (N + M) (Nat.mul_le_mul_right Q (by omega))
    clear * - hsO hmul; omega
  -- Assemble full execution of buildProductCSRProg (N ≠ 0)
  have hrun : (buildProductCSRProg rN rK rL rQ rNQ rCur rOff
      degB lbl1B dst1B lbl2B dst2B stkB prodOffB prodDstB).exec inp st =
      (stF, 11 + sT + sO,
        max (max 0 N) (max (max 1 K) (max L (max (max Q (max 2 L))
          (max (max (N * Q) (max N Q)) (max 0
            (max (max N (max mT (max N mO)))
              (max prodOffB (max (N * Q) Mprod))))))))) := by
    change (RAMProg.seq (.readIn rN 0 (.lit 0))
      (RAMProg.seq (.readIn rK 0 (.lit 1))
        (RAMProg.seq (.assign rL (.inLen 3))
          (RAMProg.seq (.assign rQ (.binOp .mul (.lit 2) (.reg rL)))
            (RAMProg.seq (.assign rNQ (.binOp .mul (.reg rN) (.reg rQ)))
              (RAMProg.seq (.assign rCur (.lit 0))
                (RAMProg.seq (.ite (.reg rN)
                  (RAMProg.seq (buildThompsonProg 3 rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB)
                    (.forRange rOff (.reg rN) outerBody)) .skip)
                  (.store (.lit prodOffB) (.reg rNQ) (.reg rCur))))))))).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    have hlen3 : inp.bankLen 3 = L := len_encodeDBQuery_3 D q
    simp only [hread00, hread01, hlen3, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ hNK, RAMState.setReg_regs_ne _ hNL, RAMState.setReg_regs_ne _ hNQ,
      RAMState.setReg_regs_ne _ hNNQ, RAMState.setReg_regs_ne _ hNCur, Nat.zero_max]
    rw [show (((((st.setReg rN N).setReg rK K).setReg rL L).setReg rQ Q).setReg rNQ (N * Q)).setReg
      rCur 0 = st0 from rfl, hpT]
    dsimp only
    rw [show stT.regs rN = N from (hT_reg rN hrN_lt).trans h0_rN, hpO]
    dsimp only
    simp only [ne_eq, hN0, not_false_eq_true, ↓reduceIte]
    rw [hO_rNQ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; clear * -; omega
    · rfl
  dsimp only
  rw [hrun]
  dsimp only
  have hF_off : ∀ w, stF.mem prodOffB w = if w = N * Q then Mprod else stO.mem prodOffB w := by
    intro w
    by_cases hw : w = N * Q
    · subst hw; simp [stF, RAMState.setMem_eq]
    · simp [stF, RAMState.setMem_eq, hw]
  refine ⟨hO_rN, hO_rK, hO_rL, hO_rQ, hO_rNQ, hMprod_le, ?_,
    by simp [stF, RAMState.setMem_eq, N, Q, Mprod],
    ?_, fun k hk ↦ by simpa [stF, RAMState.setMem_eq, hPOPD.symm] using hO_dstLt k hk, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- prodOffB[0] = 0
    have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hNQpos : 0 < N * Q := Nat.mul_pos hNpos hQ_pos
    simp only [hF_off 0, show (0 : ℕ) ≠ N * Q by clear * - hNQpos; omega, ↓reduceIte]
    exact hO_off0 hNpos
  · -- monotonicity
    intro w hw
    have hw_lt : w < N * Q := hw
    rw [hF_off w, hF_off (w + 1)]
    simp only [show w ≠ N * Q by clear * - hw_lt; omega, ↓reduceIte]
    exact hO_mono w hw_lt
  · -- exact product graph edge equivalence
    intro u v p p'
    have hnum : (ThompsonRaw.ofRE q).numStates = Q := ThompsonRaw.ofRE_numStates q
    have hp_lt : p.val < Q := hnum ▸ p.isLt
    have hp'_lt : p'.val < Q := hnum ▸ p'.isLt
    have huQp_lt : u.val * Q + p.val < N * Q := by
      calc u.val * Q + p.val < u.val * Q + Q := by clear * - hp_lt; omega
        _ = (u.val + 1) * Q := by ring
        _ ≤ N * Q := Nat.mul_le_mul_right Q u.isLt
    have hok := hO_edge u.val u.isLt p.val hp_lt
    change (∃ k, stF.mem prodOffB (u.val * Q + p.val) ≤ k ∧
      k < stF.mem prodOffB (u.val * Q + p.val + 1) ∧
      stF.mem prodDstB k = v.val * Q + p'.val) ↔ _
    simp only [hF_off (u.val * Q + p.val),
      show u.val * Q + p.val ≠ N * Q by clear * - huQp_lt; omega, ↓reduceIte,
      hF_off (u.val * Q + p.val + 1)]
    have hdst_eq : ∀ k, stF.mem prodDstB k = stO.mem prodDstB k := fun k ↦ by
      simp [stF, RAMState.setMem_eq, hPOPD.symm]
    simp_rw [hdst_eq]
    rw [hok.2 (v.val * Q + p'.val)]
    constructor
    · rintro ⟨lbl, dstP, hte, hcond⟩
      have hlbl_lt : lbl < K ∧ dstP < Q := by
        rcases hte with ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
        · exact (hT_bnds p.val hp_lt).1 h1
        · exact (hT_bnds p.val hp_lt).2 h2
      let c : Option Sym := optionCode.symm ⟨lbl, hlbl_lt.1⟩
      have hc_val : (optionCode c).val = lbl := by simp [c]
      let q' : Fin (ThompsonRaw.ofRE q).numStates := ⟨dstP, hnum.symm ▸ hlbl_lt.2⟩
      have hM_edge : (p, c, q') ∈ (thompsonNFA q).graph.edges := by
        rw [← hc_val] at hte
        have hm := (hT_edge p.val hp_lt c dstP).mp hte
        simpa [thompsonNFA_eq, ThompsonRaw.toNFA_eq, SigmaNFA.single_eq,
          ThompsonRaw.mem_toSigmaGraph_edges] using hm.2
      by_cases hlbl0 : lbl = 0
      · simp only [hlbl0, ↓reduceIte] at hcond
        have ⟨hvu, hp'q⟩ := div_mod_unique_prod hp'_lt hlbl_lt.2 hcond
        have hvu' : u = v := Fin.ext hvu.symm
        have hp'eq : p' = q' := Fin.ext hp'q
        have hc_none : c = none := by
          apply optionCode.injective
          apply Fin.ext
          rw [hc_val, hlbl0]; simp
        rw [hc_none] at hM_edge
        subst hvu' hp'eq
        exact ⟨none, (mem_productSigmaGraph_edges D.toGraphDB (thompsonNFA q) u u p q' none).mpr
          (Or.inr ⟨rfl, rfl, Finset.mem_univ u, hM_edge⟩)⟩
      · simp only [hlbl0, ↓reduceIte] at hcond
        rcases hcond with ⟨pos, hpos1, hpos2, hveq⟩
        have hpos_lt : pos < M := by
          have huK : u.val * K + lbl + 1 ≤ N * K := by
            calc u.val * K + lbl + 1 ≤ u.val * K + K := by omega
              _ = (u.val + 1) * K := by ring
              _ ≤ N * K := Nat.mul_le_mul_right K u.isLt
          have := hmono_le (u.val * K + lbl + 1) (N * K) huK le_rfl
          omega
        have hw_lt : inp.read 2 pos < N := hread2lt pos hpos_lt
        have ⟨hvw, hp'q⟩ := div_mod_unique_prod hp'_lt hlbl_lt.2 hveq
        have hp'eq : q' = p' := Fin.ext hp'q.symm
        have hD_edge : (u, c, v) ∈ D.toGraphDB.edges := by
          have he := (h2edge u ⟨lbl, hlbl_lt.1⟩ v).mpr ⟨pos, by
            simpa [inp, K, read_encodeDBQuery_lt3 D q 1 (by omega)] using hpos1, by
            simpa [inp, K, read_encodeDBQuery_lt3 D q 1 (by omega)] using hpos2, by
            simpa [inp, read_encodeDBQuery_lt3 D q 2 (by omega)] using hvw.symm⟩
          exact he
        have hc_some : c.isSome := by
          cases hc : c with
          | none =>
            have : (optionCode c).val = 0 := by simp [hc]
            omega
          | some _ => rfl
        rw [hp'eq] at hM_edge
        exact ⟨c, (mem_productSigmaGraph_edges D.toGraphDB (thompsonNFA q) u v p p' c).mpr
          (Or.inl ⟨hc_some, hD_edge, hM_edge⟩)⟩
    · rintro ⟨x, hx⟩
      rcases (mem_productSigmaGraph_edges D.toGraphDB (thompsonNFA q) u v p p' x).mp hx with
        ⟨hsome, hD_edge, hM_edge⟩ | ⟨rfl, rfl, _, hM_edge⟩
      · have hte : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stT p.val (optionCode x).val
            p'.val := (hT_edge p.val hp_lt x p'.val).mpr ⟨hp'_lt, by
          simpa [thompsonNFA_eq, ThompsonRaw.toNFA_eq, SigmaNFA.single_eq,
            ThompsonRaw.mem_toSigmaGraph_edges] using hM_edge⟩
        have hx_ne : (optionCode x).val ≠ 0 := by
          cases x with
          | none => simp at hsome
          | some a => simp
        refine ⟨(optionCode x).val, p'.val, hte, ?_⟩
        simp only [hx_ne, ↓reduceIte]
        have he := (h2edge u (optionCode x) v).mp (by
          simpa using (AdjSigmaGraph.mem_toSigmaGraph_edges D.toAdjSigmaGraph u x v).mp hD_edge)
        rcases he with ⟨pos, hp1, hp2, hpv⟩
        exact ⟨pos, by simpa [inp, K, read_encodeDBQuery_lt3 D q 1 (by omega)] using hp1,
          by simpa [inp, K, read_encodeDBQuery_lt3 D q 1 (by omega)] using hp2,
          by rw [show inp.read 2 pos = (encodeAdjGraph D.toAdjSigmaGraph).read 2 pos from
            read_encodeDBQuery_lt3 D q 2 (by omega) pos, hpv]⟩
      · have hte : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stT p.val 0 p'.val := by
          have := (hT_edge p.val hp_lt none p'.val).mpr ⟨hp'_lt, by
            simpa [thompsonNFA_eq, ThompsonRaw.toNFA_eq, SigmaNFA.single_eq,
              ThompsonRaw.mem_toSigmaGraph_edges] using hM_edge⟩
          simpa using this
        exact ⟨0, p'.val, hte, by simp⟩
  · -- untouched banks
    intro b h1 h2 h3 h4 h5 h6 h7 h8 a
    simp only [stF, RAMState.setMem_eq, h7]
    rw [hO_othB b h7 h8 a, hT_othB b h1 h2 h3 h4 h5 h6 a]
    simp [st0]
  · -- untouched registers
    intro r hr h1 h2 h3 h4 h5 h6
    dsimp only [stF, RAMState.setMem_eq]
    rw [hO_othR r hr h6, hT_reg r hr]
    simp [st0, RAMState.setReg_regs_ne _ h6, RAMState.setReg_regs_ne _ h5,
      RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h3,
      RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1]
  · -- step bound
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_le : 6 * N ≤ 25 * Q * (N + M) := by
      calc 6 * N ≤ 25 * 1 * N := by omega
        _ ≤ 25 * Q * (N + M) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 25 hQ_pos) (Nat.le_add_right N M)
    have hL_le : 120 * L ≤ 60 * Q * (N + M) := by
      calc 120 * L = 60 * Q * 1 := by dsimp only [Q]; ring
        _ ≤ 60 * Q * (N + M) := Nat.mul_le_mul_left _ (by omega)
    have htot : 125 * Q * (N + M) + 25 * Q * (N + M) + 60 * Q * (N + M) =
        210 * (2 * L) * (D.numVerts + M) := by dsimp only [N, Q]; ring
    clear * - hsT hsO_bound hN_le hL_le htot
    omega
  · -- maxWord ≤ B
    have hNQ_le_B : N * Q ≤ B := by clear * - hNQ_B; omega
    have hMp_le_B : Mprod ≤ B := by clear * - hMprod_le hB_main; omega
    have h1_le_B : 1 ≤ B := by clear * - hB_2; omega
    repeat (first
      | apply max_le | exact Nat.zero_le _ | exact h1_le_B | exact hmT_B | exact hmO'
      | exact hN_B | exact hQ_B | exact hK_B | exact hL_B | exact hB_po | exact hB_2
      | exact hNQ_le_B | exact hMp_le_B)

end Papers.arxiv_2101_01945

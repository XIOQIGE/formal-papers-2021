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

public import Papers.arxiv_2101_01945.NonEnumCheckPrepBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Phases 2 & 3 CSR Construction Specs for `wrapHashPrep`)
Decomposes Phases 2 (`u = N`) and 3 (`u = N + 1`, sentinel & CSR uniqueness) of `wrapHashPrep`
into standalone sub-specifications and `wrapHashPrep_phase23_spec`.
-/
namespace Papers.arxiv_2101_01945
public section
/-! ### 4. Phases 2 & 3 Specification (Vertices `N`, `N + 1`, Sentinel & CSR Uniqueness) -/
private theorem wrapHashPrep_phase2a_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (st1 : RAMState)
    (h1Base : wrapHashBaseInv isBTC D q u₀ v₀ st1)
    (h1cur_E : st1.regs 5 ≤ D.toGraphDB.edges.card + D.numVerts)
    (h1blk : wrapHashBlocksOk isBTC D u₀ v₀ (D.numVerts * (Fintype.card Sym + 2)) st1) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let K' := K + 1
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let (st2a, s2a, m2a) := RAMProg.execFor 23 (wrapHashFillNBody.exec inp₁) K 0 st1
    wrapHashBaseInv isBTC D q u₀ v₀ st2a ∧
    st2a.regs 5 = st1.regs 5 ∧
    wrapHashBlocksOk isBTC D u₀ v₀ (N * K' + K) st2a ∧
    s2a ≤ 6 * K ∧
    m2a ≤ B := by
  set inp₁ := wrapHashInput isBTC D q u₀ v₀; set N := D.numVerts; set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card; set K' := K + 1; set B := wrapHashWordBound isBTC D q u₀ v₀
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  obtain ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  rcases h1Base with ⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_6, h1_7, h1_8, h1_r30, h1_mo⟩
  let InvN : ℕ → RAMState → Prop := fun c s ↦
    wrapHashBaseInv isBTC D q u₀ v₀ s ∧ s.regs 5 = st1.regs 5 ∧
    wrapHashBlocksOk isBTC D u₀ v₀ (N * K' + c) s
  have hP2a := RAMProg.execFor_inv 23 (wrapHashFillNBody.exec inp₁) K InvN (fun _ ↦ 5) B
    (fun c hc s hs ↦ by
      rcases hs with ⟨hBase_s, a5, ablk⟩
      rw [wrapHashBaseInv_eq] at hBase_s
      rcases hBase_s with ⟨a0, a1, a2, a3, a4, a6, a7, a8, ar30, amo⟩
      have hidx_lt : N * K' + c < (N + 2) * K' := by
        calc N * K' + c < N * K' + K' := by omega
          _ = (N + 1) * K' := by ring
          _ ≤ (N + 2) * K' := Nat.mul_le_mul_right K' (by omega)
      have hN_le_B : D.numVerts ≤ B := by
        have h1 : N * 2 ≤ (N + 2) * K' := Nat.mul_le_mul (by omega) (by omega)
        change N ≤ B; omega
      have hK'_le_B : Fintype.card Sym + 1 + 1 ≤ B := by change K' ≤ B; omega
      have hNK'_B : D.numVerts * (Fintype.card Sym + 1 + 1) ≤ B :=
        (Nat.mul_le_mul_right _ (by omega : D.numVerts ≤ D.numVerts + 2)).trans (by omega)
      have hidx_B : N * K' + c ≤ B := by
        have h1 : N * K' + c < (N + 2) * K' := hidx_lt
        have h2 : (N + 2) * K' ≤ B := by
          change (D.numVerts + 2) * (Fintype.card Sym + 1 + 1) ≤ B; omega
        omega
      have hc_B : c ≤ B := by omega
      have h5_B : st1.regs 5 ≤ B := by omega
      rw [wrapHashFillNBody_eq]
      dsimp [-ne_eq, InvN, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [wrapHashBaseInv_eq]
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 23),
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 23),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 23), a0, a4, a5]
      rw [show D.numVerts * (Fintype.card Sym + 1 + 1) + c = N * K' + c from rfl]
      refine ⟨⟨⟨trivial,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a1,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a2,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a3, trivial,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a6,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a7,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a8,
        fun r hr ↦ by rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 23)]; exact ar30 r hr,
        fun b hb1 hb2 a ↦ by simp [RAMState.setReg_mem, RAMState.setMem_eq, hb1, amo b hb1 hb2 a]⟩,
        trivial, ?_⟩, by omega, ?_⟩
      · have hsucc : N * K' + (c + 1) = (N * K' + c) + 1 := by omega
        rw [hsucc]
        refine ⟨fun _ ↦ ?_, fun idx hidx ↦ ?_,
          fun a ha ↦ by
            simp [RAMState.setReg_mem, RAMState.setMem_eq, show a ≠ N * K' + c by omega,
              ablk.2.2.1 a (by omega)],
          fun a ha ↦ by
            rw [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide), a5] at ha
            simp [RAMState.setReg_mem, RAMState.setMem_eq, ablk.2.2.2 a (by omega)]⟩
        · by_cases h0z : N * K' + c = 0
          · have hNc : N = 0 ∧ c = 0 := by
              have hmul : N * K' = 0 := by omega
              rcases Nat.mul_eq_zero.mp hmul with hN0 | h'
              · exact ⟨hN0, by omega⟩
              · omega
            rcases hNc with ⟨hN0, _⟩
            have hE0 : E = 0 := by
              have h1 := hspecD.2.2.2.2.2.2.1
              have h2 := hspecD.2.2.2.2.2.2.2.1
              have h2' : (encodeAdjGraph D.toAdjSigmaGraph).read 1 0 = E := by
                rw [← Nat.zero_mul (Fintype.card Sym + 1), ← hN0]
                exact h2
              exact h2'.symm.trans h1
            have hcur0 : st1.regs 5 = 0 := by omega
            simp [RAMState.setReg_mem, RAMState.setMem_eq, h0z, hcur0]
          · simp [RAMState.setReg_mem, RAMState.setMem_eq, Ne.symm h0z, ablk.1 (by omega)]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
          · have hprev := ablk.2.1 idx hlt
            dsimp only at hprev ⊢
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, show idx ≠ N * K' + c by omega,
              ↓reduceIte, show ¬ idx + 1 = N * K' + c + 1 by omega,
              show ¬ (12 : ℕ) = 11 by decide, false_and, true_and]
            rw [a5] at hprev; exact hprev
          · dsimp only
            simp only [↓reduceIte, RAMState.setReg_mem, RAMState.setMem_eq,
              RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 23), a5]
            have hdiv : (N * K' + c) / K' = N := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < K'),
                Nat.div_eq_of_lt (by omega : c < K'), Nat.zero_add]
            have hmod : (N * K' + c) % K' = c := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : c < K')]
            have hlst : wrapHashBlkList isBTC D u₀ v₀ ((N * K' + c) / K')
                ((N * K' + c) % K') = [] := by
              rw [hdiv, hmod, wrapHashBlkList_eq]; dsimp only
              simp only [show N < (wrapHashTargetDB isBTC D u₀ v₀).numVerts by
                  rw [wrapHashTargetDB_numVerts]; omega,
                show c < Fintype.card (Option Sym) + 1 by rw [Fintype.card_option]; omega,
                ↓reduceDIte]
              have hw := wrapHash_adj_map_val isBTC D u₀ v₀ ⟨N, by omega⟩
                ⟨c, by rw [Fintype.card_option]; omega⟩
              dsimp only at hw
              simp only [show c < Fintype.card Sym + 1 from hc,
                show ¬ N < D.numVerts by omega, ↓reduceDIte] at hw
              exact hw
            have hlst' : wrapHashBlkList isBTC D u₀ v₀
                ((N * K' + c) / (Fintype.card Sym + 2))
                ((N * K' + c) % (Fintype.card Sym + 2)) = [] := hlst
            rw [hlst']; simp
      · clear * - hN_le_B hK'_le_B hNK'_B hidx_B hc_B h5_B hB_30
        repeat'
          first
          | apply max_le | exact hidx_B | exact hNK'_B | exact hN_le_B | exact hK'_le_B
          | exact hc_B | exact h5_B | omega)
    st1 ⟨⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_6, h1_7, h1_8, h1_r30, h1_mo⟩, rfl, by simpa using h1blk⟩
  dsimp only
  rcases hrP2a : RAMProg.execFor 23 (wrapHashFillNBody.exec inp₁) K 0 st1 with ⟨st2a, s2a, m2a⟩
  rw [hrP2a] at hP2a
  dsimp only at hP2a ⊢
  rcases hP2a with ⟨⟨h2aBase, h2a5, h2ablk⟩, hs2a, hm2a⟩
  refine ⟨h2aBase, h2a5, h2ablk, ?_, hm2a.trans (max_le (by omega) le_rfl)⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs2a; omega

private theorem wrapHashPrep_phase2c_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (st2a : RAMState)
    (h2aBase : wrapHashBaseInv isBTC D q u₀ v₀ st2a)
    (h2a5_le : st2a.regs 5 ≤ D.toGraphDB.edges.card + D.numVerts)
    (h2ablk : wrapHashBlocksOk isBTC D u₀ v₀
      (D.numVerts * (Fintype.card Sym + 2) + (Fintype.card Sym + 1)) st2a) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let K' := K + 1
    let E := D.toGraphDB.edges.card
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let st2b := st2a.setMem 11 (N * K' + K) (st2a.regs 5)
    let (st2c, s2c, m2c) := (wrapHashEmitSrcProg isBTC).exec inp₁ st2b
    wrapHashBaseInv isBTC D q u₀ v₀ st2c ∧
    st2c.regs 5 ≤ E + 2 * N + 1 ∧
    wrapHashBlocksOk isBTC D u₀ v₀ ((N + 1) * K') st2c ∧
    s2c ≤ 6 * N + 8 ∧
    m2c ≤ B := by
  set inp₁ := wrapHashInput isBTC D q u₀ v₀; set N := D.numVerts; set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card; set K' := K + 1; set B := wrapHashWordBound isBTC D q u₀ v₀
  obtain ⟨hB_off, hB_E, _, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  rcases h2aBase with ⟨h2a0, h2a1, h2a2, h2a3, h2a4, h2a6, h2a7, h2a8, h2ar30, h2amo⟩
  set idxNH := N * K' + K
  set curNH := st2a.regs 5
  have hidxNH_eq : idxNH + 1 = (N + 1) * K' := by dsimp only [idxNH, K']; ring
  set st2b := st2a.setMem 11 idxNH curNH
  rcases hrP2c : (wrapHashEmitSrcProg isBTC).exec inp₁ st2b with ⟨st2c, s2c, m2c⟩
  have h2b_m11 : ∀ a, st2b.mem 11 a = if a = idxNH then curNH else st2a.mem 11 a :=
    fun a ↦ by simp [st2b, RAMState.setMem_eq]
  have h2b_m12 : ∀ a, st2b.mem 12 a = st2a.mem 12 a := fun a ↦ by simp [st2b, RAMState.setMem_eq]
  have hprev_ok : ∀ idx < idxNH,
      (if idx + 1 = idxNH then curNH else st2a.mem 11 (idx + 1)) =
        st2a.mem 11 idx + (wrapHashBlkList isBTC D u₀ v₀ (idx / K') (idx % K')).length ∧
      ∀ k (hk : k < (wrapHashBlkList isBTC D u₀ v₀ (idx / K') (idx % K')).length),
        st2a.mem 12 (st2a.mem 11 idx + k) =
          (wrapHashBlkList isBTC D u₀ v₀ (idx / K') (idx % K'))[k] ∧
        st2a.mem 11 idx + k < curNH := by
    intro idx hidx
    have hp := h2ablk.2.1 idx hidx
    dsimp only at hp
    refine ⟨hp.1, fun k hk ↦ ⟨hp.2 k hk, ?_⟩⟩
    have hle : (if idx + 1 = idxNH then st2a.regs 5 else st2a.mem 11 (idx + 1)) ≤ st2a.regs 5 :=
      wrapHashBlocksOk_off_le h2ablk (show idx + 1 ≤ idxNH by omega)
    have hle' : (if idx + 1 = idxNH then curNH else st2a.mem 11 (idx + 1)) ≤ curNH := hle
    have hp1 := hp.1
    have hk' : k < (wrapHashBlkList isBTC D u₀ v₀
        (idx / (Fintype.card Sym + 2)) (idx % (Fintype.card Sym + 2))).length := hk
    omega
  have hdivNH : idxNH / K' = N := by
    dsimp only [idxNH]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < K'),
      Nat.div_eq_of_lt (by omega : K < K'), Nat.zero_add]
  have hmodNH : idxNH % K' = K := by
    dsimp only [idxNH]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : K < K')]
  dsimp only
  rw [hrP2c]; dsimp only
  cases hbtc : isBTC
  · have hlstNH : wrapHashBlkList false D u₀ v₀ (idxNH / K') (idxNH % K') =
        if u₀ < N ∧ v₀ < N then [u₀] else [] := by
      rw [hdivNH, hmodNH, wrapHashBlkList_eq]; dsimp only
      simp only [show N < (wrapHashTargetDB false D u₀ v₀).numVerts by
          rw [wrapHashTargetDB_numVerts]; omega,
        show K < Fintype.card (Option Sym) + 1 by rw [Fintype.card_option]; omega, ↓reduceDIte]
      have hw := wrapHash_adj_map_val false D u₀ v₀ ⟨N, by omega⟩
        ⟨K, by rw [Fintype.card_option]; omega⟩
      dsimp only at hw
      simp only [show ¬ K < Fintype.card Sym + 1 by omega, show N = D.numVerts from rfl,
        Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hw
      exact hw
    rw [wrapHashEmitSrcProg_eq] at hrP2c
    simp only [hbtc, Bool.false_eq_true, ↓reduceIte, RAMProg.exec_skip,
      RAMProg.exec_assign, RAMProg.exec_store, RAMProg.exec_seq, RAMProg.exec_ite,
      RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
      RAMBinOp.eval_def, RAMProg.seqList_singleton, RAMProg.seqList_cons_cons, st2b,
      RAMState.setMem_regs, h2a8, h2a6] at hrP2c
    by_cases huv : u₀ < N ∧ v₀ < N
    · have huvD : u₀ < D.numVerts ∧ v₀ < D.numVerts := huv
      simp only [huvD.1, huvD.2, and_self, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true] at hrP2c
      rcases Prod.mk.inj hrP2c with ⟨rfl, hsm⟩
      rcases Prod.mk.inj hsm with ⟨rfl, rfl⟩
      have hu₀_B : u₀ ≤ B := by
        have h1 : (if isBTC then 0 else u₀) ≤ B :=
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)
        simpa [hbtc] using h1
      have hcur1_B : curNH + 1 ≤ B := by dsimp only [curNH] at h2a5_le ⊢; omega
      refine ⟨?_, by simp only [RAMState.setReg_regs_self]; omega, ?_, by omega, ?_⟩
      · rw [wrapHashBaseInv_eq]
        exact ⟨by simp [h2a0], by simp [h2a1], by simp [h2a2], by simp [h2a3], by simp [h2a4],
          by simp [h2a6, hbtc], by simp [h2a7, hbtc], by simp [h2a8, hbtc],
          fun r hr ↦ by
            rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 5), RAMState.setMem_regs,
              RAMState.setMem_regs]
            exact h2ar30 r hr,
          fun b hb1 hb2 a ↦ by simp [RAMState.setReg_mem, RAMState.setMem_eq, hb1, hb2,
            h2amo b hb1 hb2 a]⟩
      · rw [← hidxNH_eq]
        refine ⟨fun _ ↦ by
          simp only [RAMState.setReg_mem, RAMState.setMem_eq, show ¬ (11 : ℕ) = 12 by decide,
            false_and, ↓reduceIte, show (0 : ℕ) ≠ idxNH by omega]
          exact h2ablk.1 (by omega),
          fun idx hidx ↦ ?_,
          fun a ha ↦ by
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, show ¬ (11 : ℕ) = 12 by decide,
              false_and, ↓reduceIte, show a ≠ idxNH by omega]
            exact h2ablk.2.2.1 a (by omega),
          fun a ha ↦ by
            simp only [RAMState.setReg_regs_self] at ha
            simp only [RAMState.setReg_mem, RAMState.setMem_eq,
              show a ≠ st2a.regs 5 by omega, ↓reduceIte,
              show ¬ (12 : ℕ) = 11 by decide, false_and]
            exact h2ablk.2.2.2 a (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · obtain ⟨h1p, h2p⟩ := hprev_ok idx hlt
          dsimp only
          simp only [RAMState.setReg_mem, RAMState.setMem_eq, show ¬ (11 : ℕ) = 12 by decide,
            false_and, ↓reduceIte, show idx ≠ idxNH by omega,
            show ¬ idx + 1 = idxNH + 1 by omega, true_and]
          refine ⟨by simpa [hbtc] using h1p, fun k hk ↦ ?_⟩
          obtain ⟨hv, hlt_c⟩ := h2p k (by simpa [hbtc] using hk)
          dsimp only [curNH] at hlt_c
          simp only [show st2a.mem 11 idx + k ≠ st2a.regs 5 by omega, ↓reduceIte,
            show ¬ (12 : ℕ) = 11 by decide, false_and]
          simpa [hbtc] using hv
        · dsimp only
          have hlstNH' : wrapHashBlkList false D u₀ v₀
              (idxNH / (Fintype.card Sym + 2)) (idxNH % (Fintype.card Sym + 2)) =
              if u₀ < N ∧ v₀ < N then [u₀] else [] := hlstNH
          simp only [↓reduceIte, hlstNH', huv.1, huv.2, and_self, RAMState.setReg_regs_self,
            RAMState.setReg_mem, RAMState.setMem_eq, curNH, show ¬ (11 : ℕ) = 12 by decide,
            false_and, List.length_singleton]
          refine ⟨trivial, fun k hk ↦ ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0; simp
      · clear * - hu₀_B hcur1_B hB_30
        dsimp only [curNH] at hcur1_B
        repeat first | apply max_le | exact hu₀_B | omega
    · have huvD : ¬ (u₀ < D.numVerts ∧ v₀ < D.numVerts) := huv
      simp only [huvD, ↓reduceIte, ne_eq, not_true_eq_false] at hrP2c
      rcases Prod.mk.inj hrP2c with ⟨rfl, hsm⟩
      rcases Prod.mk.inj hsm with ⟨rfl, rfl⟩
      refine ⟨?_, by change curNH ≤ _; omega, ?_, by omega, by omega⟩
      · rw [wrapHashBaseInv_eq]
        exact ⟨by simp [h2a0], by simp [h2a1], by simp [h2a2], by simp [h2a3], by simp [h2a4],
          by simp [h2a6, hbtc], by simp [h2a7, hbtc], by simp [h2a8, hbtc],
          fun r hr ↦ h2ar30 r hr,
          fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, h2amo b hb1 hb2 a]⟩
      · rw [← hidxNH_eq]
        refine ⟨fun _ ↦ by
          simp only [RAMState.setMem_eq, show (0 : ℕ) ≠ idxNH by omega, and_false, ↓reduceIte]
          exact h2ablk.1 (by omega),
          fun idx hidx ↦ ?_,
          fun a ha ↦ by
            simp only [RAMState.setMem_eq, show a ≠ idxNH by omega, and_false, ↓reduceIte]
            exact h2ablk.2.2.1 a (by omega),
          fun a ha ↦ by
            simp only [RAMState.setMem_regs] at ha
            simp only [RAMState.setMem_eq, show ¬ (12 : ℕ) = 11 by decide, false_and, ↓reduceIte]
            exact h2ablk.2.2.2 a (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · obtain ⟨h1p, h2p⟩ := hprev_ok idx hlt
          dsimp only
          simp only [RAMState.setMem_eq, show idx ≠ idxNH by omega, and_false, ↓reduceIte,
            show ¬ idx + 1 = idxNH + 1 by omega, show ¬ (12 : ℕ) = 11 by decide, false_and,
            true_and]
          exact ⟨by simpa [hbtc] using h1p,
            fun k hk ↦ by simpa [hbtc] using (h2p k (by simpa [hbtc] using hk)).1⟩
        · dsimp only
          have hlstNH' : wrapHashBlkList false D u₀ v₀
              (idxNH / (Fintype.card Sym + 2)) (idxNH % (Fintype.card Sym + 2)) =
              if u₀ < N ∧ v₀ < N then [u₀] else [] := hlstNH
          simp only [↓reduceIte, hlstNH', huv, RAMState.setMem_eq, curNH,
            List.length_nil, add_zero]
          exact ⟨rfl, fun _ h ↦ by omega⟩
  · have hlstNH : wrapHashBlkList true D u₀ v₀ (idxNH / K') (idxNH % K') = List.range N := by
      rw [hdivNH, hmodNH, wrapHashBlkList_eq]; dsimp only
      simp only [show N < (wrapHashTargetDB true D u₀ v₀).numVerts by
          rw [wrapHashTargetDB_numVerts]; omega,
        show K < Fintype.card (Option Sym) + 1 by rw [Fintype.card_option]; omega, ↓reduceDIte]
      have hw := wrapHash_adj_map_val true D u₀ v₀ ⟨N, by omega⟩
        ⟨K, by rw [Fintype.card_option]; omega⟩
      dsimp only at hw
      simp only [show ¬ K < Fintype.card Sym + 1 by omega, show N = D.numVerts from rfl,
        Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte] at hw
      exact hw
    let srcBody : RAMProg := RAMProg.seqList
      [ .store (.lit 12) (.reg 5) (.reg 28)
      , .assign 5 (.binOp .add (.reg 5) (.lit 1))
      ]
    let SrcInv : ℕ → RAMState → Prop := fun k s ↦
      wrapHashBaseInv true D q u₀ v₀ s ∧ s.regs 5 = curNH + k ∧
      (∀ a, s.mem 11 a = st2b.mem 11 a) ∧
      (∀ a < curNH, s.mem 12 a = st2a.mem 12 a) ∧
      (∀ j < k, s.mem 12 (curNH + j) = j) ∧
      (∀ a ≥ curNH + k, s.mem 12 a = 0)
    have hSrc := RAMProg.execFor_inv 28 (srcBody.exec inp₁) N SrcInv (fun _ ↦ 5) B
      (fun k hk s hs ↦ by
        rcases hs with ⟨hBase_s, a5, am11, am12p, am12j, am12z⟩
        rw [wrapHashBaseInv_eq] at hBase_s
        rcases hBase_s with ⟨a0, a1, a2, a3, a4, a6, a7, a8, ar30, amo⟩
        have hk_B : k ≤ B := by
          have : N ≤ E + 2 * N + 2 := by omega
          omega
        have hck1_B : curNH + k + 1 ≤ B := by
          have h := h2a5_le; dsimp only [curNH] at h; omega
        dsimp [-ne_eq, SrcInv, srcBody, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        rw [wrapHashBaseInv_eq]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 28), a5]
        refine ⟨⟨⟨by simp [a0], by simp [a1], by simp [a2], by simp [a3], by simp [a4],
          by simp [a6], by simp [a7], by simp [a8],
          fun r hr ↦ by
            simp [RAMState.setReg_eq, show r ≠ 5 by omega, show r ≠ 28 by omega, ar30 r hr],
          fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb2, amo b hb1 hb2 a]⟩,
          by omega, fun a ↦ by simp [RAMState.setMem_eq, am11 a],
          fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ curNH + k by omega, am12p a ha],
          fun j hj ↦ ?_,
          fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ curNH + k by omega,
            am12z a (by omega)]⟩,
          by omega, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · simp [RAMState.setMem_eq, show j ≠ k by omega, am12j j hlt]
          · simp [RAMState.setMem_eq]
        · clear * - hk_B hck1_B hB_30
          repeat first | apply max_le | exact hk_B | omega)
      st2b ⟨by
        rw [wrapHashBaseInv_eq]
        exact ⟨by simp [st2b, h2a0], by simp [st2b, h2a1], by simp [st2b, h2a2],
          by simp [st2b, h2a3], by simp [st2b, h2a4], by simp [st2b, h2a6, hbtc],
          by simp [st2b, h2a7, hbtc], by simp [st2b, h2a8, hbtc],
          fun r hr ↦ h2ar30 r hr,
          fun b hb1 hb2 a ↦ by simp [st2b, RAMState.setMem_eq, hb1, h2amo b hb1 hb2 a]⟩,
        by simp [st2b, curNH], fun _ ↦ rfl, fun a _ ↦ h2b_m12 a,
        fun _ hj ↦ by omega, fun a ha ↦ by rw [h2b_m12 a]; exact h2ablk.2.2.2 a (by omega)⟩
    rcases hrSrc : RAMProg.execFor 28 (srcBody.exec inp₁) N 0 st2b with ⟨sS, scS, mcS⟩
    rw [hrSrc] at hSrc; dsimp only at hSrc
    rcases hSrc with ⟨⟨hSBase, hS5, hSm11, hSm12p, hSm12j, hSm12z⟩, hscS, hmcS⟩
    have hrunS : (wrapHashEmitSrcProg true).exec inp₁ st2b = (sS, 1 + scS, max N mcS) := by
      rw [wrapHashEmitSrcProg_eq]
      simp only [↓reduceIte, RAMProg.exec_forRange, RAMExpr.eval_reg,
        RAMExpr.ops_reg, RAMExpr.maxVal_reg, st2b, RAMState.setMem_regs, h2a0]
      rw [hrSrc]
    rw [hbtc, hrunS] at hrP2c
    rcases Prod.mk.inj hrP2c with ⟨rfl, hsm⟩
    rcases Prod.mk.inj hsm with ⟨rfl, rfl⟩
    have hscS_le : scS ≤ 6 * N := by
      have : (Finset.range N).sum (fun _ ↦ 5) = 5 * N := by simp; ring
      omega
    refine ⟨hSBase, by omega, ?_, by omega,
      max_le (by omega) (hmcS.trans (max_le (by omega) le_rfl))⟩
    rw [← hidxNH_eq]
    refine ⟨fun _ ↦ by
      rw [hSm11 0, h2b_m11 0]; simp only [show (0 : ℕ) ≠ idxNH by omega, ↓reduceIte]
      exact h2ablk.1 (by omega),
      fun idx hidx ↦ ?_,
      fun a ha ↦ by
        rw [hSm11 a, h2b_m11 a]; simp only [show a ≠ idxNH by omega, ↓reduceIte]
        exact h2ablk.2.2.1 a (by omega),
      fun a ha ↦ hSm12z a (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
    · obtain ⟨h1p, h2p⟩ := hprev_ok idx hlt
      dsimp only
      rw [hSm11 idx, h2b_m11 idx]
      simp only [show idx ≠ idxNH by omega, show idx + 1 ≠ idxNH + 1 by omega, ↓reduceIte,
        hSm11 (idx + 1), h2b_m11 (idx + 1)]
      refine ⟨by simpa [hbtc] using h1p, fun k hk ↦ ?_⟩
      obtain ⟨hv, hlt_c⟩ := h2p k (by simpa [hbtc] using hk)
      rw [hSm12p _ hlt_c]; simpa [hbtc] using hv
    · dsimp only
      have hlstNH' : wrapHashBlkList true D u₀ v₀
          (idxNH / (Fintype.card Sym + 2)) (idxNH % (Fintype.card Sym + 2)) =
          List.range N := hlstNH
      simp only [↓reduceIte, hSm11 idxNH, h2b_m11 idxNH, hS5, hlstNH', List.length_range,
        true_and]
      intro k hk
      rw [hSm12j k hk, List.getElem_range]

private theorem wrapHashPrep_phase3_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (st2c : RAMState)
    (h2cBase : wrapHashBaseInv isBTC D q u₀ v₀ st2c)
    (h2c5_le : st2c.regs 5 ≤ D.toGraphDB.edges.card + 2 * D.numVerts + 1)
    (h2cblk : wrapHashBlocksOk isBTC D u₀ v₀
      ((D.numVerts + 1) * (Fintype.card Sym + 2)) st2c) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let K' := K + 1
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let (st3, s3, m3) := RAMProg.execFor 23 (wrapHashFillSinkBody.exec inp₁) K' 0 st2c
    wrapHashBaseInv isBTC D q u₀ v₀ st3 ∧
    st3.regs 5 = st2c.regs 5 ∧
    wrapHashBlocksOk isBTC D u₀ v₀ ((N + 2) * K') st3 ∧
    s3 ≤ 7 * K' ∧
    m3 ≤ B := by
  set inp₁ := wrapHashInput isBTC D q u₀ v₀; set N := D.numVerts; set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card; set K' := K + 1; set B := wrapHashWordBound isBTC D q u₀ v₀
  obtain ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  rcases h2cBase with ⟨h2c0, h2c1, h2c2, h2c3, h2c4, h2c6, h2c7, h2c8, h2cr30, h2cmo⟩
  let InvSink : ℕ → RAMState → Prop := fun c s ↦
    wrapHashBaseInv isBTC D q u₀ v₀ s ∧ s.regs 5 = st2c.regs 5 ∧
    wrapHashBlocksOk isBTC D u₀ v₀ ((N + 1) * K' + c) s
  have hP3 := RAMProg.execFor_inv 23 (wrapHashFillSinkBody.exec inp₁) K' InvSink (fun _ ↦ 6) B
    (fun c hc s hs ↦ by
      rcases hs with ⟨hBase_s, a5, ablk⟩
      rw [wrapHashBaseInv_eq] at hBase_s
      rcases hBase_s with ⟨a0, a1, a2, a3, a4, a6, a7, a8, ar30, amo⟩
      have hidx_lt : (N + 1) * K' + c < (N + 2) * K' := by
        calc (N + 1) * K' + c < (N + 1) * K' + K' := by omega
          _ = (N + 2) * K' := by ring
      have hN_le_B : D.numVerts ≤ B := by
        have h1 : N * 2 ≤ (N + 2) * K' := Nat.mul_le_mul (by omega) (by omega)
        change N ≤ B; omega
      have hN1_le_B : D.numVerts + 1 ≤ B := by
        have h1 : (N + 1) * 2 ≤ (N + 2) * K' := Nat.mul_le_mul (by omega) (by omega)
        change N + 1 ≤ B; omega
      have hK'_le_B : Fintype.card Sym + 1 + 1 ≤ B := by change K' ≤ B; omega
      have hN1K'_B : (D.numVerts + 1) * (Fintype.card Sym + 1 + 1) ≤ B :=
        (Nat.mul_le_mul_right _ (by omega : D.numVerts + 1 ≤ D.numVerts + 2)).trans (by omega)
      have hidx_B : (N + 1) * K' + c ≤ B := by
        have h1 := hidx_lt
        have h2 : (N + 2) * K' ≤ B := by
          change (D.numVerts + 2) * (Fintype.card Sym + 1 + 1) ≤ B; omega
        omega
      have hc_B : c ≤ B := by omega
      have h5_B : st2c.regs 5 ≤ B := by omega
      rw [wrapHashFillSinkBody_eq]
      dsimp [-ne_eq, InvSink, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [wrapHashBaseInv_eq]
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 23),
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 23),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 23), a0, a4, a5]
      rw [show (D.numVerts + 1) * (Fintype.card Sym + 1 + 1) + c = (N + 1) * K' + c from rfl]
      refine ⟨⟨⟨trivial,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a1,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a2,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a3, trivial,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a6,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a7,
        by rw [RAMState.setReg_regs_ne _ (by decide)]; exact a8,
        fun r hr ↦ by rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 23)]; exact ar30 r hr,
        fun b hb1 hb2 a ↦ by simp [RAMState.setReg_mem, RAMState.setMem_eq, hb1, amo b hb1 hb2 a]⟩,
        trivial, ?_⟩, by omega, ?_⟩
      · have hsucc : (N + 1) * K' + (c + 1) = ((N + 1) * K' + c) + 1 := by omega
        rw [hsucc]
        refine ⟨fun _ ↦ by
          have hpos : 0 < (N + 1) * K' := Nat.mul_pos (by omega) (by omega)
          simp [RAMState.setReg_mem, RAMState.setMem_eq, show (0 : ℕ) ≠ (N + 1) * K' + c by omega,
            ablk.1 (by omega)],
          fun idx hidx ↦ ?_,
          fun a ha ↦ by
            simp [RAMState.setReg_mem, RAMState.setMem_eq, show a ≠ (N + 1) * K' + c by omega,
              ablk.2.2.1 a (by omega)],
          fun a ha ↦ by
            rw [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide), a5] at ha
            simp [RAMState.setReg_mem, RAMState.setMem_eq, ablk.2.2.2 a (by omega)]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · have hprev := ablk.2.1 idx hlt
          dsimp only at hprev ⊢
          simp only [RAMState.setReg_mem, RAMState.setMem_eq,
            show idx ≠ (N + 1) * K' + c by omega, ↓reduceIte,
            show ¬ idx + 1 = (N + 1) * K' + c + 1 by omega,
            show ¬ (12 : ℕ) = 11 by decide, false_and, true_and]
          rw [a5] at hprev; exact hprev
        · dsimp only
          simp only [↓reduceIte, RAMState.setReg_mem, RAMState.setMem_eq,
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 23), a5]
          have hdiv : ((N + 1) * K' + c) / K' = N + 1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < K'),
              Nat.div_eq_of_lt (by omega : c < K'), Nat.zero_add]
          have hmod : ((N + 1) * K' + c) % K' = c := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : c < K')]
          have hlst : wrapHashBlkList isBTC D u₀ v₀ (((N + 1) * K' + c) / K')
              (((N + 1) * K' + c) % K') = [] := by
            rw [hdiv, hmod, wrapHashBlkList_eq]; dsimp only
            simp only [show N + 1 < (wrapHashTargetDB isBTC D u₀ v₀).numVerts by
                rw [wrapHashTargetDB_numVerts]; omega,
              show c < Fintype.card (Option Sym) + 1 by rw [Fintype.card_option]; omega,
              ↓reduceDIte]
            have hw := wrapHash_adj_map_val isBTC D u₀ v₀ ⟨N + 1, by omega⟩
              ⟨c, by rw [Fintype.card_option]; omega⟩
            dsimp only at hw
            simp only [show ¬ N + 1 < D.numVerts by omega, show N + 1 ≠ D.numVerts by omega,
              ↓reduceDIte, ↓reduceIte] at hw
            split_ifs at hw <;> exact hw
          rw [show wrapHashBlkList isBTC D u₀ v₀
              (((N + 1) * K' + c) / (Fintype.card Sym + 2))
              (((N + 1) * K' + c) % (Fintype.card Sym + 2)) = [] from hlst]; simp
      · clear * - hN_le_B hN1_le_B hK'_le_B hN1K'_B hidx_B hc_B h5_B hB_30
        repeat'
          first
          | apply max_le | exact hidx_B | exact hN1K'_B | exact hN1_le_B | exact hN_le_B
          | exact hK'_le_B | exact hc_B | exact h5_B | omega)
    st2c ⟨⟨h2c0, h2c1, h2c2, h2c3, h2c4, h2c6, h2c7, h2c8, h2cr30, h2cmo⟩, rfl,
      by simpa using h2cblk⟩
  dsimp only
  rcases hrP3 : RAMProg.execFor 23 (wrapHashFillSinkBody.exec inp₁) K' 0 st2c with ⟨st3, s3, m3⟩
  rw [hrP3] at hP3
  dsimp only at hP3 ⊢
  rcases hP3 with ⟨⟨h3Base, h3_5, h3blk⟩, hs3, hm3⟩
  rw [show (N + 1) * K' + K' = (N + 2) * K' by ring] at h3blk
  refine ⟨h3Base, h3_5, h3blk, ?_, hm3.trans (max_le (by omega) le_rfl)⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs3; omega

theorem wrapHashPrep_phase23_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (st1 : RAMState)
    (h1Base : wrapHashBaseInv isBTC D q u₀ v₀ st1)
    (h1cur_E : st1.regs 5 ≤ D.toGraphDB.edges.card + D.numVerts)
    (h1blk : wrapHashBlocksOk isBTC D u₀ v₀ (D.numVerts * (Fintype.card Sym + 2)) st1) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let D' := wrapHashTargetDB isBTC D u₀ v₀
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let K' := K + 1
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let prog23 := RAMProg.seqList
      [ .forRange 23 (.reg 1) wrapHashFillNBody
      , .store (.lit 11) (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 1)) (.reg 5)
      , wrapHashEmitSrcProg isBTC
      , .forRange 23 (.reg 4) wrapHashFillSinkBody
      , .store (.lit 11) (.binOp .mul (.binOp .add (.reg 0) (.lit 2)) (.reg 4)) (.reg 5)
      , .store (.lit 10) (.lit 0) (.binOp .add (.reg 0) (.lit 2))
      , .store (.lit 10) (.lit 1) (.reg 4)
      , .store (.lit 10) (.lit 2) (.reg 5)
      ]
    let (st3s, s23, m23) := prog23.exec inp₁ st1
    st3s.regs 0 = N ∧ st3s.regs 1 = K ∧ st3s.regs 3 = q.nodeCount ∧ st3s.regs 4 = K' ∧
    st3s.regs 5 = D'.toGraphDB.edges.card ∧
    (∀ r ≥ 30, st3s.regs r = 0) ∧
    (∀ a, st3s.mem 10 a = if a = 0 then N + 2 else if a = 1 then K'
      else if a = 2 then D'.toGraphDB.edges.card else 0) ∧
    (∀ a, st3s.mem 11 a =
      if a ≤ (N + 2) * K' then (encodeAdjGraph D'.toAdjSigmaGraph).read 1 a else 0) ∧
    (∀ a, st3s.mem 12 a =
      if a < D'.toGraphDB.edges.card then (encodeAdjGraph D'.toAdjSigmaGraph).read 2 a else 0) ∧
    (∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → ∀ a, st3s.mem b a = 0) ∧
    s23 ≤ 6 * N + 15 * K + 35 ∧
    m23 ≤ B := by
  set inp₁ := wrapHashInput isBTC D q u₀ v₀; set D' := wrapHashTargetDB isBTC D u₀ v₀
  set N := D.numVerts; set K := Fintype.card Sym + 1; set E := D.toGraphDB.edges.card
  set K' := K + 1; set B := wrapHashWordBound isBTC D q u₀ v₀
  have hK'_eq : Fintype.card (Option Sym) + 1 = K' := by simp [K', K, Fintype.card_option]
  have hD'_N : D'.numVerts = N + 2 := wrapHashTargetDB_numVerts isBTC D u₀ v₀
  have hspecD' := encodeAdjGraph_spec D'.toAdjSigmaGraph
  obtain ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  have hseq : ∀ (p q : RAMProg) (s : RAMState),
      (RAMProg.seq p q).exec inp₁ s =
        let r1 := p.exec inp₁ s
        let r2 := q.exec inp₁ r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hP2a := wrapHashPrep_phase2a_spec isBTC D q u₀ v₀ st1 h1Base h1cur_E h1blk
  dsimp only at hP2a
  rcases hrP2a : RAMProg.execFor 23 (wrapHashFillNBody.exec inp₁) K 0 st1 with ⟨st2a, s2a, m2a⟩
  rw [hrP2a] at hP2a; dsimp only at hP2a
  rcases hP2a with ⟨h2aBase, h2a5, h2ablk, hs2a_le, hm2a_le⟩
  have h2a5_le : st2a.regs 5 ≤ E + N := by rw [h2a5]; exact h1cur_E
  have hP2c := wrapHashPrep_phase2c_spec isBTC D q u₀ v₀ st2a h2aBase h2a5_le h2ablk
  dsimp only at hP2c
  set idxNH := N * K' + K
  set curNH := st2a.regs 5
  set st2b := st2a.setMem 11 idxNH curNH
  rcases hrP2c : (wrapHashEmitSrcProg isBTC).exec inp₁ st2b with ⟨st2c, s2c, m2c⟩
  rw [hrP2c] at hP2c; dsimp only at hP2c
  rcases hP2c with ⟨h2cBase, h2c5_le, h2cblk, hs2c_le, hm2c_le⟩
  have hP3 := wrapHashPrep_phase3_spec isBTC D q u₀ v₀ st2c h2cBase h2c5_le h2cblk
  dsimp only at hP3
  rcases hrP3 : RAMProg.execFor 23 (wrapHashFillSinkBody.exec inp₁) K' 0 st2c with ⟨st3, s3, m3⟩
  rw [hrP3] at hP3; dsimp only at hP3
  rcases hP3 with ⟨⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_6, h3_7, h3_8, h3_r30, h3_mo⟩,
    h3_5, h3blk, hs3_le, hm3_le⟩
  have h1_1 := h1Base.2.1
  have ⟨h2a0, h2a1, _, _, h2a4, _⟩ := h2aBase
  have ⟨_, _, _, _, h2c4, _⟩ := h2cBase
  set curF := st2c.regs 5
  set st3s := ((((st3.setMem 11 ((N + 2) * K') curF).setMem 10 0 (N + 2)).setMem 10 1 K').setMem
    10 2 curF)
  have hCSR :
      (∀ i ≤ (N + 2) * K', st3s.mem 11 i = (encodeAdjGraph D'.toAdjSigmaGraph).read 1 i) ∧
      (∀ p < D'.toGraphDB.edges.card,
        st3s.mem 12 p = (encodeAdjGraph D'.toAdjSigmaGraph).read 2 p) ∧
      curF = D'.toGraphDB.edges.card := by
    have h11 : ∀ i, st3s.mem 11 i = if i = (N + 2) * K' then curF else st3.mem 11 i :=
      fun i ↦ by simp [st3s, RAMState.setMem_eq]
    have h12 : ∀ p, st3s.mem 12 p = st3.mem 12 p := fun p ↦ by simp [st3s, RAMState.setMem_eq]
    have h0' : st3s.mem 11 0 = 0 := by
      have hpos : 0 < (N + 2) * K' := Nat.mul_pos (by omega) (by omega)
      rw [h11 0]; simp only [show (0 : ℕ) ≠ (N + 2) * K' by omega, ↓reduceIte]
      exact h3blk.1 hpos
    have hstep' : ∀ (u : Fin D'.numVerts) (c : Fin (Fintype.card (Option Sym) + 1)),
        let K_o := Fintype.card (Option Sym) + 1
        let lst := (D'.adj u (optionCode.symm c)).map Fin.val
        st3s.mem 11 (u.val * K_o + c.val + 1) = st3s.mem 11 (u.val * K_o + c.val) + lst.length ∧
        ∀ k (hk : k < lst.length),
          st3s.mem 12 (st3s.mem 11 (u.val * K_o + c.val) + k) = lst[k] := by
      intro u c
      have hu_lt : u.val < N + 2 := by rw [← hD'_N]; exact u.isLt
      have hc_lt : c.val < K' := by rw [← hK'_eq]; exact c.isLt
      have hidx_lt : u.val * K' + c.val < (N + 2) * K' := by
        calc u.val * K' + c.val < u.val * K' + K' := by omega
          _ = (u.val + 1) * K' := by ring
          _ ≤ (N + 2) * K' := Nat.mul_le_mul_right K' hu_lt
      have hp := h3blk.2.1 (u.val * K' + c.val) hidx_lt
      dsimp only at hp; rw [h3_5] at hp
      have hK'_pos : 0 < K' := Nat.succ_pos _
      have hdiv : (u.val * K' + c.val) / K' = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hK'_pos, Nat.div_eq_of_lt hc_lt, Nat.add_zero]
      have hmod : (u.val * K' + c.val) % K' = c.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
      have hlst : wrapHashBlkList isBTC D u₀ v₀
          ((u.val * K' + c.val) / (Fintype.card Sym + 2))
          ((u.val * K' + c.val) % (Fintype.card Sym + 2)) =
          (D'.adj u (optionCode.symm c)).map Fin.val := by
        rw [show (u.val * K' + c.val) / (Fintype.card Sym + 2) = u.val from hdiv,
          show (u.val * K' + c.val) % (Fintype.card Sym + 2) = c.val from hmod,
          wrapHashBlkList_eq]
        dsimp only
        have hu' : u.val < (wrapHashTargetDB isBTC D u₀ v₀).numVerts := u.isLt
        simp only [hu', c.isLt, ↓reduceDIte]; rfl
      rw [hlst] at hp
      simp only [hK'_eq, h11, h12, show u.val * K' + c.val ≠ (N + 2) * K' by omega, ↓reduceIte]
      exact hp
    have hres := csrLists_eq_of_blocks D'.toAdjSigmaGraph (st3s.mem 11) (st3s.mem 12) h0' hstep'
    have hcur_eq : curF = D'.toGraphDB.edges.card := by
      have h1 := hres.1 (D'.numVerts * (Fintype.card (Option Sym) + 1)) le_rfl
      rw [hD'_N, hK'_eq, h11] at h1; simp only [↓reduceIte] at h1
      have h2 := hspecD'.2.2.2.2.2.2.2.1
      rw [show D'.numVerts * (Fintype.card (Option Sym) + 1) = (N + 2) * K' by rw [hD'_N, hK'_eq]]
        at h2
      exact h1.trans h2
    refine ⟨fun i hi ↦ hres.1 i (by rw [hD'_N, hK'_eq]; exact hi), hres.2, hcur_eq⟩
  have hrun23 : ∃ s m, (RAMProg.seqList
      [ .forRange 23 (.reg 1) wrapHashFillNBody
      , .store (.lit 11) (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 1)) (.reg 5)
      , wrapHashEmitSrcProg isBTC, .forRange 23 (.reg 4) wrapHashFillSinkBody
      , .store (.lit 11) (.binOp .mul (.binOp .add (.reg 0) (.lit 2)) (.reg 4)) (.reg 5)
      , .store (.lit 10) (.lit 0) (.binOp .add (.reg 0) (.lit 2))
      , .store (.lit 10) (.lit 1) (.reg 4), .store (.lit 10) (.lit 2) (.reg 5)
      ]).exec inp₁ st1 = (st3s, s, m) ∧ s ≤ s2a + s2c + s3 + 15 ∧ m ≤ B := by
    simp only [RAMProg.seqList_singleton, RAMProg.seqList_cons_cons]; rw [hseq]
    have hf1 : (RAMProg.forRange 23 (.reg 1) wrapHashFillNBody).exec inp₁ st1 =
        (st2a, 1 + s2a, max K m2a) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]; rw [h1_1,
        hrP2a]
    rw [hf1]; dsimp only; rw [hseq]
    have hstN : (RAMProg.store (.lit 11)
        (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 1)) (.reg 5)).exec inp₁ st2a =
        (st2b, 3, max 11 (max (max idxNH (max (max (N * K') (max N K')) K)) curNH)) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [h2a0, h2a4, h2a1]
    rw [hstN]; dsimp only; rw [hseq, hrP2c]; dsimp only; rw [hseq]
    have hf2 : (RAMProg.forRange 23 (.reg 4) wrapHashFillSinkBody).exec inp₁ st2c =
        (st3, 1 + s3, max K' m3) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]; rw [h2c4,
        hrP3]
    rw [hf2]; dsimp only
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [h3_0, h3_4, h3_5]
    rw [show (D.numVerts + 2) * (Fintype.card Sym + 1 + 1) = (N + 2) * K' from rfl]
    have hNK_lt : N * K' + K < (N + 2) * K' := by
      have h1 : (N + 1) * K' ≤ (N + 2) * K' := Nat.mul_le_mul_right K' (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hN2_B : D.numVerts + 2 ≤ B := by
      have : (N + 2) * 2 ≤ (N + 2) * K' := Nat.mul_le_mul_left _ (by omega); omega
    have hN2K'_B : (N + 2) * K' ≤ B := by
      have h := hB_off; dsimp only [N, K, K', B] at h ⊢; omega
    have hidxNH_B : idxNH ≤ B := by dsimp only [idxNH]; omega
    have hNK'_B : N * K' ≤ B := by
      have h1 : N * K' ≤ (N + 2) * K' := Nat.mul_le_mul_right K' (by omega); omega
    refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
    clear * - hm2a_le hm2c_le hm3_le hN2_B hNK_lt h2a5_le h2c5_le hB_off hB_E hB_K hB_30
      hN2K'_B hidxNH_B hNK'_B
    repeat' first | apply max_le | exact hm2a_le | exact hm2c_le | exact hm3_le |
      exact hN2_B | exact hN2K'_B | exact hidxNH_B | exact hNK'_B |
      exact (show D.numVerts ≤ B by omega) |
      exact (show Fintype.card Sym + 1 + 1 ≤ B from by change K' ≤ B; omega) |
      exact (show curF ≤ B by omega) | omega
  rcases hrun23 with ⟨s23, m23, hrun23_eq, hs23_le, hm23_le⟩
  dsimp only; rw [hrun23_eq]; dsimp only
  refine ⟨by simp [st3s, h3_0, N], by simp [st3s, h3_1, K], by simp [st3s, h3_3],
    by simp [st3s, h3_4, K', K], by simp [st3s, h3_5, curF, hCSR.2.2],
    fun r hr ↦ by simpa [st3s] using h3_r30 r hr,
    fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun b hb10 hb11 hb12 a ↦ ?_, by omega, hm23_le⟩
  · simp only [st3s, RAMState.setMem_eq, show ¬ (10 : ℕ) = 11 by decide, false_and, ↓reduceIte]
    rcases a with _ | _ | _ | a' <;> simp [K', hCSR.2.2, h3_mo 10 (by decide) (by decide)]
  · change _ = if a ≤ (N + 2) * K' then _ else _
    by_cases ha : a ≤ (N + 2) * K'
    · simp only [ha, ↓reduceIte]; exact hCSR.1 a ha
    · simp only [ha, ↓reduceIte, st3s, RAMState.setMem_eq, show ¬ (11 : ℕ) = 10 by decide,
        false_and, show a ≠ (N + 2) * K' by omega]
      exact h3blk.2.2.1 a (by dsimp only [N, K, K'] at ha ⊢; omega)
  · by_cases ha : a < D'.toGraphDB.edges.card
    · simp only [ha, ↓reduceIte]; exact hCSR.2.1 a ha
    · simp only [ha, ↓reduceIte, st3s, RAMState.setMem_eq, show ¬ (12 : ℕ) = 10 by decide,
        show ¬ (12 : ℕ) = 11 by decide, false_and]
      exact h3blk.2.2.2 a (by rw [h3_5, hCSR.2.2]; omega)
  · simp only [st3s, RAMState.setMem_eq, hb10, hb11, false_and,
      ↓reduceIte]; exact h3_mo b hb11 hb12 a
end
end Papers.arxiv_2101_01945

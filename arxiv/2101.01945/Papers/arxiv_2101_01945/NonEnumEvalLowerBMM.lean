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

public import Papers.arxiv_2101_01945.NonEnumEvalLowerPrep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Full Evaluation & Counting Lower Bounds: BMM & OV — Lem 5.9, Thm 5.10, Thm 5.13)

- `bmmOfRPQEval` & `bmmOfRPQEval_spec`: `BMM → RPQ-Eval` reduction.
- **Lemma 5.9 (`bmmLowerBoundEvalLemma`)**: `O(|V_D|^ω f(|q|))` for `RPQ-Eval` (`ω ≥ 2`) implies
  `O(n^ω)` for `BMM`.
- **Theorem 5.10 (`bmmLowerBoundEvalTheorem`)**: combinatorial `O((|V_D||D|)^{1-ε} f(|q|))` for
  `RPQ-Eval` refutes `ComBMMHypothesis`.
- `ovOfRPQCount` & `ovOfRPQCount_spec` & **Theorem 5.13 (`ovLowerBoundCountTheorem`)**:
  `O(|D|^{2-ε} f(|q|))` for `RPQ-Count` refutes `OVHypothesis`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 3. `BMM → RPQ-Eval` Reduction: Lemma 5.9 & Theorem 5.10 -/

/-- Three-layer `Fin 1` database for a `BMMInst`. -/
@[expose] def bmmDB (I : BMMInst) : AdjGraphDB (Fin 1) :=
  threeLayerDB I.n I.n I.A I.B

theorem bmmDB_eq (I : BMMInst) :
    bmmDB I = threeLayerDB I.n I.n I.A I.B := rfl

/-- Word-RAM reduction from `BMM` to `RPQ-Eval` (`bmmOfRPQEval M`):
1. Runs `threeLayerPrep false` building `encodeDBQuery (bmmDB I, qTwoA)` in banks `10..13`.
2. Executes `M.prog` embedded in slice `20` above register `40`.
3. Scans `M`'s pair-list output `(u, v)` and writes `1` into bank `0` at `u * n + (v - 2*n)`. -/
@[expose] def bmmOfRPQEval (M : WordRAM) : WordRAM where
  wExp := 2 * M.wExp * 4 + 2 * M.outBank 0 + 2 * M.outBank 1 + 50
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 28
  outBank := fun _ ↦ 0
  prog := RAMProg.seqList
    [ threeLayerPrep false
    , .assign 29 (.lit 20)
    , M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b))
    , .assign 28 (.binOp .mul (.reg 0) (.reg 0))
    , .assign 25 (if 0 < M.outBanks then .reg (40 + M.outLenReg 0) else .lit 0)
    , .forRange 24 (.reg 25)
        (RAMProg.seqList
          [ .load 26 (.lit (Nat.pair 20 (M.outBank 0))) (.reg 24)
          , .load 27 (.lit (Nat.pair 20 (M.outBank 1))) (.reg 24)
          , .store (.lit 0)
              (.binOp .add (.binOp .mul (.reg 26) (.reg 0))
                (.binOp .sub (.reg 27) (.binOp .mul (.lit 2) (.reg 0))))
              (.lit 1)
          ])
    ]

theorem bmmOfRPQEval_spec_on (M : WordRAM)
    (hM : ∀ I : BMMInst,
      M.WordBounded (encodeDBQuery (bmmDB I, qTwoA)) ∧
      IsRPQEvalOutput (bmmDB I, qTwoA) (M.evalRaw (encodeDBQuery (bmmDB I, qTwoA)))) :
    (bmmOfRPQEval M).Computes encodeBMM IsBMMOutput ∧
    ∀ I : BMMInst,
      (bmmOfRPQEval M).time (encodeBMM I) ≤
        3 * M.time (encodeDBQuery (bmmDB I, qTwoA)) + 45 * I.n * I.n + 55 * I.n + 80 := by
  have hcore : ∀ I : BMMInst,
      (bmmOfRPQEval M).WordBounded (encodeBMM I) ∧
      IsBMMOutput I ((bmmOfRPQEval M).evalRaw (encodeBMM I)) ∧
      (bmmOfRPQEval M).time (encodeBMM I) ≤
        3 * M.time (encodeDBQuery (bmmDB I, qTwoA)) + 45 * I.n * I.n + 55 * I.n + 80 := by
    intro I
    set inp₁ := encodeBMM I
    set D := bmmDB I
    set inp₂ := encodeDBQuery (D, qTwoA)
    set n := I.n
    have hn_bd : n ≤ inp₁.baseBound := by
      dsimp only [n]; rw [← encodeBMM_read_0 I]; exact inp₁.read_le_baseBound 0 0
    have hnn_bd : n * n ≤ inp₁.baseBound := by
      have hlen1 : inp₁.bankLen 1 = n * n := by simp [inp₁, encodeBMM_eq, n]
      rw [← hlen1]; exact inp₁.bankLen_le_baseBound 1
    have hprep := threeLayerPrep_spec false n n I.A I.B inp₁ (encodeBMM_read_0 I)
      (fun h ↦ by cases h) (fun _ ↦ rfl) (encodeBMM_read_A I)
      (fun c j ↦ by simpa using encodeBMM_read_B I c j) hn_bd hn_bd hnn_bd
    rcases hpP : (threeLayerPrep false).exec inp₁ .init with ⟨stP, sP, mP⟩
    rw [hpP] at hprep; dsimp only at hprep
    rcases hprep with ⟨hP0, _, _, hP40, hPm0, hPm400, hPlen, hPdat, hPblt, hPbbd, hsP, hmP, hbd2⟩
    have hMinst := hM I
    obtain ⟨hM_wb, hM_out⟩ := hMinst
    set stS := stP.setReg 29 20
    have hsim := RAMProg.exec_embedSub M.prog 40 29 (by omega) tlLenReg
      (fun b ↦ by dsimp only [tlLenReg_eq]; split_ifs <;> omega) tlBankReg
      (fun b ↦ by dsimp only [tlBankReg_eq]; split_ifs <;> omega)
      inp₂ inp₁ .init stS
      (fun r ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hP40 r)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_regs_self, RAMState.setReg_mem]
        exact hPm400 (Nat.pair 20 b) a (by have := nat_pair_ge_sq_left 20 b; omega))
      (fun b ↦ by
        simp only [stS]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlLenReg_eq]; split_ifs <;> omega)]
        exact hPlen b)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_mem]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPdat b a)
      (fun b b' ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact nat_pair_ne_of_lt_sq (hPblt b))
      (fun b ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPbbd b)
    have hge := RAMProg.embedSub_steps_ge M.prog 40 29 (by omega) tlLenReg
      (fun b ↦ by dsimp only [tlLenReg_eq]; split_ifs <;> omega) tlBankReg
      (fun b ↦ by dsimp only [tlBankReg_eq]; split_ifs <;> omega)
      inp₂ inp₁ .init stS
      (fun r ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hP40 r)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_regs_self, RAMState.setReg_mem]
        exact hPm400 (Nat.pair 20 b) a (by have := nat_pair_ge_sq_left 20 b; omega))
      (fun b ↦ by
        simp only [stS]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlLenReg_eq]; split_ifs <;> omega)]
        exact hPlen b)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_mem]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPdat b a)
      (fun b b' ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact nat_pair_ne_of_lt_sq (hPblt b))
      (fun b ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPbbd b)
    rcases hpM : M.prog.exec inp₂ .init with ⟨stM, sM, mM⟩
    rcases hpE : (M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b))).exec inp₁
        stS with ⟨stE, sE, mE⟩
    dsimp only at hsim hge
    rw [hpM, hpE, show stS.regs 29 = 20 from by simp [stS]] at hsim
    rw [hpM, hpE] at hge
    dsimp only at hsim hge
    rcases hsim with ⟨hE_regs, hE_othR, hE_mem, hE_othM, hsE_le, hmE_le⟩
    have hE0 : stE.regs 0 = n := (hE_othR 0 (by omega)).trans (by simp [stS, hP0])
    have hEm0 : ∀ a, stE.mem 0 a = 0 := fun a ↦
      (hE_othM 0 a (fun b ↦ nat_pair_ne_of_lt_sq (by omega))).trans (by simp [stS, hPm0])
    set L := (D.rpqEvalNat qTwoA).card
    have hL_eq : (if 0 < M.outBanks then stE.regs (40 + M.outLenReg 0) else 0) = L := by
      have hlen0 := hM_out.1
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM, RAMInput.bankLen_eq] at hlen0
      dsimp only at hlen0
      by_cases h0 : 0 < M.outBanks
      · simp only [h0, ↓reduceIte] at hlen0 ⊢
        rw [hE_regs (M.outLenReg 0)]; exact hlen0
      · simp only [h0, ↓reduceIte] at hlen0 ⊢; exact hlen0
    have hL_le_nn : L ≤ n * n := by
      have hsub2 : D.rpqEvalNat qTwoA ⊆
          (Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ (p.1.val, n + n + p.2.val)) := by
        intro ⟨u, v⟩ hmem
        dsimp only [D, bmmDB] at hmem
        rw [threeLayerDB_rpqEvalNat] at hmem
        rcases hmem with ⟨i, j, rfl, rfl, _⟩
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans (by simp))
    have hpair_mem : ∀ k < L,
        (stE.mem (Nat.pair 20 (M.outBank 0)) k, stE.mem (Nat.pair 20 (M.outBank 1)) k) ∈
          D.rpqEvalNat qTwoA := by
      intro k hk
      have hlen0 : (M.evalRaw inp₂).bankLen 0 = L := hM_out.1
      have hlen1 : (M.evalRaw inp₂).bankLen 1 = L := hM_out.2.1
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hlen0 hlen1
      have h0pos : 0 < M.outBanks := by
        by_contra h0; simp [RAMInput.bankLen_eq, h0] at hlen0; omega
      have h1pos : 1 < M.outBanks := by
        by_contra h1; simp [RAMInput.bankLen_eq, h1] at hlen1; omega
      have hk0 : k < stM.regs (M.outLenReg 0) := by
        simpa [RAMInput.bankLen_eq, h0pos] using hk.trans_eq hlen0.symm
      have hk1 : k < stM.regs (M.outLenReg 1) := by
        simpa [RAMInput.bankLen_eq, h1pos] using hk.trans_eq hlen1.symm
      have hmem := (hM_out.2.2.2
        ((M.evalRaw inp₂).read 0 k, (M.evalRaw inp₂).read 1 k)).mpr ⟨k, hk, rfl⟩
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hmem
      rw [hE_mem (M.outBank 0) k, hE_mem (M.outBank 1) k]
      simpa [RAMInput.read_eq, h0pos, h1pos, hk0, hk1] using hmem
    have hpair_cov : ∀ i j : Fin n, I.prodProp i j →
        ∃ k < L, stE.mem (Nat.pair 20 (M.outBank 0)) k = i.val ∧
          stE.mem (Nat.pair 20 (M.outBank 1)) k = 2 * n + j.val := by
      intro i j hij
      have hin : (i.val, 2 * n + j.val) ∈ D.rpqEvalNat qTwoA := by
        dsimp only [D, bmmDB]; rw [threeLayerDB_rpqEvalNat]
        exact ⟨i, j, rfl, by omega, hij⟩
      obtain ⟨k, hk, hpair⟩ := (hM_out.2.2.2 (i.val, 2 * n + j.val)).mp hin
      have hlen0 : (M.evalRaw inp₂).bankLen 0 = L := hM_out.1
      have hlen1 : (M.evalRaw inp₂).bankLen 1 = L := hM_out.2.1
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hpair hlen0 hlen1
      have hkL : k < L := hk
      have h0pos : 0 < M.outBanks := by
        by_contra h0
        suffices h0L : 0 = L by omega
        simpa [RAMInput.bankLen_eq, h0] using hlen0
      have h1pos : 1 < M.outBanks := by
        by_contra h1
        suffices h0L : 0 = L by omega
        simpa [RAMInput.bankLen_eq, h1] using hlen1
      have hk0 : k < stM.regs (M.outLenReg 0) := by
        simpa [RAMInput.bankLen_eq, h0pos] using hk.trans_eq hlen0.symm
      have hk1 : k < stM.regs (M.outLenReg 1) := by
        simpa [RAMInput.bankLen_eq, h1pos] using hk.trans_eq hlen1.symm
      simp only [RAMInput.read_eq, h0pos, h1pos, hk0, hk1, Prod.mk.injEq] at hpair
      refine ⟨k, hk, ?_, ?_⟩
      · rw [hE_mem (M.outBank 0) k]; exact hpair.1
      · rw [hE_mem (M.outBank 1) k]; exact hpair.2
    -- Post-pass scatter loop
    let b0 := Nat.pair 20 (M.outBank 0)
    let b1 := Nat.pair 20 (M.outBank 1)
    have hb0_ne : b0 ≠ 0 := (nat_pair_ne_of_lt_sq (by omega : 0 < 20 * 20)).symm
    have hb1_ne : b1 ≠ 0 := (nat_pair_ne_of_lt_sq (by omega : 0 < 20 * 20)).symm
    let postBody : RAMProg := RAMProg.seqList
      [ .load 26 (.lit b0) (.reg 24)
      , .load 27 (.lit b1) (.reg 24)
      , .store (.lit 0)
          (.binOp .add (.binOp .mul (.reg 26) (.reg 0))
            (.binOp .sub (.reg 27) (.binOp .mul (.lit 2) (.reg 0))))
          (.lit 1)
      ]
    set stPost0 : RAMState := (stE.setReg 28 (n * n)).setReg 25 L
    set WPost := max (max b0 b1) (max (n * n + 2) (3 * n + 2))
    let PostInv : ℕ → RAMState → Prop := fun t s ↦
      s.regs 0 = n ∧ s.regs 28 = n * n ∧
      (∀ k, s.mem b0 k = stE.mem b0 k) ∧ (∀ k, s.mem b1 k = stE.mem b1 k) ∧
      (∀ i j : Fin n, s.mem 0 (i.val * n + j.val) ≠ 0 ↔
        ∃ k < t, stE.mem b0 k = i.val ∧ stE.mem b1 k = 2 * n + j.val)
    have hPost := RAMProg.execFor_inv 24 (postBody.exec inp₁) L PostInv (fun _ ↦ 12) WPost
      (fun k hk s hs ↦ by
        rcases hs with ⟨hr0, hr28, hm0, hm1, hdone⟩
        have hpm := hpair_mem k hk
        dsimp only [D, bmmDB] at hpm
        rw [threeLayerDB_rpqEvalNat] at hpm
        rcases hpm with ⟨i0, j0, hu0, hv0, _⟩
        change stE.mem b0 k = i0.val at hu0
        change stE.mem b1 k = n + n + j0.val at hv0
        have hv0' : stE.mem b1 k = 2 * n + j0.val := by omega
        have h2n : 2 * n + j0.val - 2 * n = j0.val := by omega
        have hi0n : i0.val * n ≤ n * n := Nat.mul_le_mul_right n i0.isLt.le
        have hi0j0 : i0.val * n + j0.val < n * n := by
          calc i0.val * n + j0.val < i0.val * n + n := by omega
            _ = (i0.val + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n i0.isLt
        dsimp [-ne_eq, postBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 24),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 26),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 27),
          RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 26),
          RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 27),
          hr0, hm0, hm1, hu0, hv0', h2n]
        refine ⟨⟨by simp [hr0], by simp [hr28],
          fun a ↦ by simp [RAMState.setMem_eq, hb0_ne, hm0],
          fun a ↦ by simp [RAMState.setMem_eq, hb1_ne, hm1], fun i j ↦ ?_⟩,
          by omega, by repeat' first | apply max_le | omega⟩
        simp only [RAMState.setMem_eq, true_and]
        by_cases heq : i.val * n + j.val = i0.val * n + j0.val
        · have hij_eq : i = i0 ∧ j = j0 := by
            have hn_pos : 0 < n := Nat.zero_lt_of_lt i.isLt
            have hdiv : (i.val * n + j.val) / n = i.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.isLt,
                Nat.zero_add]
            have hdiv0 : (i0.val * n + j0.val) / n = i0.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j0.isLt,
                Nat.zero_add]
            have hmod : (i.val * n + j.val) % n = j.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
            have hmod0 : (i0.val * n + j0.val) % n = j0.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j0.isLt]
            exact ⟨Fin.ext (by rw [← hdiv, heq, hdiv0]), Fin.ext (by rw [← hmod, heq, hmod0])⟩
          rcases hij_eq with ⟨rfl, rfl⟩
          simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
          exact ⟨k, by omega, hu0, hv0'⟩
        · simp only [heq, ↓reduceIte, RAMState.setReg_mem, hdone i j]
          constructor
          · rintro ⟨k', hk', h1, h2⟩; exact ⟨k', by omega, h1, h2⟩
          · rintro ⟨k', hk', h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
            · exact ⟨k', hlt, h1, h2⟩
            · exfalso; apply heq; rw [← h1, hu0]; omega)
      stPost0 ⟨by simp [stPost0, hE0], by simp [stPost0], fun _ ↦ rfl, fun _ ↦ rfl,
        fun i j ↦ by simp [stPost0, hEm0]⟩
    rcases hpPost : RAMProg.execFor 24 (postBody.exec inp₁) L 0 stPost0 with ⟨stF, sPost, mPost⟩
    rw [hpPost] at hPost; dsimp only at hPost
    rcases hPost with ⟨⟨_, hF28, _, _, hFdone⟩, hsPost, hmPost⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsPost
    -- Full run equation
    have hrun : (bmmOfRPQEval M).runInit inp₁ =
        (stF, sP + 1 + sE + 3 + 1 + sPost,
          max mP (max 20 (max mE (max (max (n * n) (max n n)) (max L (max L mPost)))))) := by
      change (RAMProg.seq (threeLayerPrep false)
        (RAMProg.seq (.assign 29 (.lit 20))
          (RAMProg.seq (M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b)))
            (RAMProg.seq (.assign 28 (.binOp .mul (.reg 0) (.reg 0)))
              (RAMProg.seq (.assign 25 (if 0 < M.outBanks then .reg (40 + M.outLenReg 0)
                  else .lit 0))
                (.forRange 24 (.reg 25) postBody)))))).exec inp₁ .init = _
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hpP]; dsimp only
      rw [show stP.setReg 29 20 = stS from rfl, hpE]; dsimp only
      rw [hE0]
      have h25_ev : (if 0 < M.outBanks then RAMExpr.reg (40 + M.outLenReg 0) else .lit 0).eval
          inp₁ (stE.setReg 28 (n * n)).regs = L := by
        by_cases h0 : 0 < M.outBanks
        · simp only [h0, ↓reduceIte, RAMExpr.eval_reg,
            RAMState.setReg_regs_ne _ (by omega :
            40 + M.outLenReg 0 ≠ 28)]
          simpa [h0] using hL_eq
        · simp only [h0, ↓reduceIte, RAMExpr.eval_lit]
          simpa [h0] using hL_eq
      have h25_ops : (if 0 < M.outBanks then RAMExpr.reg (40 + M.outLenReg 0) else .lit 0).ops =
          0 := by split_ifs <;> rfl
      have h25_mv : (if 0 < M.outBanks then RAMExpr.reg (40 + M.outLenReg 0) else .lit 0).maxVal
          inp₁ (stE.setReg 28 (n * n)).regs = L := by
        by_cases h0 : 0 < M.outBanks
        · simp only [h0, ↓reduceIte, RAMExpr.maxVal_reg,
            RAMState.setReg_regs_ne _ (by omega :
            40 + M.outLenReg 0 ≠ 28)]
          simpa [h0] using hL_eq
        · simp only [h0, ↓reduceIte, RAMExpr.maxVal_lit]
          simpa [h0] using hL_eq
      rw [h25_ev, h25_ops, h25_mv]
      rw [show (stE.setReg 28 (n * n)).setReg 25 L = stPost0 from rfl]
      rw [show stPost0.regs 25 = L from by simp [stPost0], hpPost]; dsimp only
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only; omega
      · simp only [max_assoc]
    have hMtime_eq : M.time inp₂ = 1 + sM := by rw [WordRAM.time_eq, WordRAM.runInit_eq, hpM]
    have htime_le : (bmmOfRPQEval M).time inp₁ ≤ 3 * M.time inp₂ + 45 * n * n + 55 * n + 80 := by
      rw [WordRAM.time_eq, hrun]; dsimp only
      have hsPost_le : sPost ≤ 13 * (n * n) := by nlinarith
      have h30 : 30 * n * n = 30 * (n * n) := by ring
      have h45 : 45 * n * n = 45 * (n * n) := by ring
      omega
    refine ⟨?_, ?_, htime_le⟩
    · -- WordBounded
      set R := bmmOfRPQEval M
      set Z := inp₁.baseBound + R.time inp₁ + 2
      have hZ4 : 4 ≤ Z := by have := inp₁.two_le_baseBound; have := R.one_le_time inp₁; omega
      have hZ_geP : inp₁.baseBound + sP + 2 ≤ Z := by
        dsimp only [Z, R]; rw [WordRAM.time_eq, hrun]; dsimp only; omega
      have hZ_pow_mono : ∀ a b, a ≤ b → Z ^ a ≤ Z ^ b := fun a b hab ↦
        Nat.pow_le_pow_right (by omega) hab
      have hMtime_le_Z : M.time inp₂ ≤ Z := by
        dsimp only [Z, R]; rw [hMtime_eq, WordRAM.time_eq, hrun]; dsimp only; omega
      have hM_arg : inp₂.baseBound + M.time inp₂ + 2 ≤ Z ^ 3 := by
        have h1 : inp₂.baseBound + 2 ≤ Z ^ 2 := hbd2.trans (Nat.pow_le_pow_left hZ_geP 2)
        have h2 : M.time inp₂ ≤ Z ^ 2 :=
          hMtime_le_Z.trans (by simpa using hZ_pow_mono 1 2 (by omega))
        calc inp₂.baseBound + M.time inp₂ + 2 = (inp₂.baseBound + 2) + M.time inp₂ := by omega
          _ ≤ Z ^ 2 + Z ^ 2 := Nat.add_le_add h1 h2
          _ = 2 * Z ^ 2 := by ring
          _ ≤ Z * Z ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = Z ^ 3 := by ring
      have hmM_le : mM ≤ Z ^ (M.wExp * 3) := by
        have hwb : mM ≤ (inp₂.baseBound + M.time inp₂ + 2) ^ M.wExp := by
          have hM_wb' : M.WordBounded inp₂ := hM_wb
          simpa [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq,
            WordRAM.runInit_eq, hpM]
            using hM_wb'
        calc mM ≤ (inp₂.baseBound + M.time inp₂ + 2) ^ M.wExp := hwb
          _ ≤ (Z ^ 3) ^ M.wExp := Nat.pow_le_pow_left hM_arg _
          _ = Z ^ (M.wExp * 3) := by rw [← pow_mul, Nat.mul_comm]
      have hinner : max (max 20 mM) (inp₂.baseBound + 1) + 2 ≤ Z ^ (M.wExp * 3 + 3) := by
        have h20 : 20 ≤ Z ^ (M.wExp * 3 + 2) :=
          (by decide : 20 ≤ 4 ^ 3).trans
            ((Nat.pow_le_pow_left hZ4 3).trans (hZ_pow_mono 3 _ (by have := M.hwExp; omega)))
        have hmM' : mM ≤ Z ^ (M.wExp * 3 + 2) := hmM_le.trans (hZ_pow_mono _ _ (by omega))
        have hbd' : inp₂.baseBound + 1 ≤ Z ^ (M.wExp * 3 + 2) :=
          (by omega : inp₂.baseBound + 1 ≤ inp₂.baseBound + 2).trans
            (hbd2.trans ((Nat.pow_le_pow_left hZ_geP 2).trans (hZ_pow_mono 2 _ (by omega))))
        have h2 : 2 ≤ Z ^ (M.wExp * 3 + 2) :=
          (by omega : 2 ≤ Z).trans (by simpa using hZ_pow_mono 1 _ (by omega))
        have hmax : max (max 20 mM) (inp₂.baseBound + 1) ≤ Z ^ (M.wExp * 3 + 2) :=
          max_le (max_le h20 hmM') hbd'
        calc max (max 20 mM) (inp₂.baseBound + 1) + 2
            ≤ Z ^ (M.wExp * 3 + 2) + Z ^ (M.wExp * 3 + 2) := Nat.add_le_add hmax h2
          _ = 2 * Z ^ (M.wExp * 3 + 2) := by ring
          _ ≤ Z * Z ^ (M.wExp * 3 + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = Z ^ (M.wExp * 3 + 3) := by rw [← pow_succ']
      have hmE_Z : mE ≤ Z ^ R.wExp := by
        calc mE ≤ (max (max 20 mM) (inp₂.baseBound + 1) + 2) ^ 2 := hmE_le
          _ ≤ (Z ^ (M.wExp * 3 + 3)) ^ 2 := Nat.pow_le_pow_left hinner 2
          _ = Z ^ (6 * M.wExp + 6) := by rw [← pow_mul]; ring_nf
          _ ≤ Z ^ R.wExp := hZ_pow_mono _ _ (by dsimp [R, bmmOfRPQEval]; omega)
      have hmP_Z : mP ≤ Z ^ R.wExp :=
        hmP.trans ((Nat.pow_le_pow_left hZ_geP 2).trans
          (hZ_pow_mono 2 _ (by dsimp [R, bmmOfRPQEval]; omega)))
      have hb0_Z : b0 ≤ Z ^ R.wExp :=
        (nat_pair_20_le_pow (M.outBank 0) Z hZ4).trans
          (hZ_pow_mono _ _ (by dsimp [R, bmmOfRPQEval]; omega))
      have hb1_Z : b1 ≤ Z ^ R.wExp :=
        (nat_pair_20_le_pow (M.outBank 1) Z hZ4).trans
          (hZ_pow_mono _ _ (by dsimp [R, bmmOfRPQEval]; omega))
      have hZ2_Z : Z ^ 2 ≤ Z ^ R.wExp := hZ_pow_mono 2 _ (by dsimp [R, bmmOfRPQEval]; omega)
      have h4Z_Z2 : 4 * Z ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z hZ4
      have hWPost_Z : WPost ≤ Z ^ R.wExp := by
        repeat' first
          | apply max_le | exact hb0_Z | exact hb1_Z
          | exact (by omega : n * n + 2 ≤ Z ^ 2).trans hZ2_Z
          | exact (by omega : 3 * n + 2 ≤ Z ^ 2).trans hZ2_Z
      have hmPost_Z : mPost ≤ Z ^ R.wExp :=
        hmPost.trans (max_le ((by omega : L ≤ Z ^ 2).trans hZ2_Z) hWPost_Z)
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]; dsimp only
      repeat' first
        | apply max_le | exact hmP_Z | exact hmE_Z | exact hmPost_Z
        | exact (by decide : 20 ≤ 4 ^ 3).trans ((Nat.pow_le_pow_left hZ4 3).trans
            (hZ_pow_mono 3 _ (by dsimp [R, bmmOfRPQEval]; omega)))
        | exact (by omega : _ ≤ Z ^ 2).trans hZ2_Z
    · -- IsBMMOutput
      rw [IsBMMOutput_iff, WordRAM.evalRaw_eq, hrun]
      refine ⟨by simp [bmmOfRPQEval, hF28, n], fun i j ↦ ?_⟩
      have hij : i.val * n + j.val < n * n := by
        calc i.val * n + j.val < i.val * n + n := by omega
          _ = (i.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
      simp only [bmmOfRPQEval, RAMInput.read_eq, hF28, Nat.zero_lt_one, true_and, n, hij,
        ↓reduceIte]
      rw [hFdone i j]
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        have hpm := hpair_mem k hk
        dsimp only [D, bmmDB] at hpm
        rw [h1, h2, threeLayerDB_rpqEvalNat] at hpm
        rcases hpm with ⟨i', j', hi', hj', c, hAc, hBc⟩
        have hi_eq : i' = i := Fin.ext hi'.symm
        have hj_eq : j' = j := Fin.ext (by omega)
        subst hi_eq; subst hj_eq
        exact ⟨c, hAc, hBc⟩
      · exact hpair_cov i j
  exact ⟨fun I ↦ ⟨(hcore I).1, (hcore I).2.1⟩, fun I ↦ (hcore I).2.2⟩

theorem bmmOfRPQEval_spec (M : WordRAM)
    (hM : M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQEvalOutput) :
    (bmmOfRPQEval M).Computes encodeBMM IsBMMOutput ∧
    ∀ I : BMMInst,
      (bmmOfRPQEval M).time (encodeBMM I) ≤
        3 * M.time (encodeDBQuery (bmmDB I, qTwoA)) + 45 * I.n * I.n + 55 * I.n + 80 :=
  bmmOfRPQEval_spec_on M fun I ↦ hM (bmmDB I, qTwoA)

/-- **Lemma 5.9** (`BMMLowerBoundEvalLemma`): If `RPQ-Eval` can be solved in time
`O(|V_D|^ω f(|q|))` for some `f : ℕ → ℝ` and `ω ≥ 2`, then `BMM` can be solved in time
`O(n^ω)` (by `bmmOfRPQEval M`). -/
theorem bmmLowerBoundEvalLemma (M : WordRAM) (ω : ℝ) (hω : 2 ≤ ω) (f : ℕ → ℝ)
    (hM : M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQEvalOutput)
    (hTime : M.RunsInTime (encodeDBQuery (Sym := Fin 1))
      (fun p ↦ (p.1.numVerts : ℝ) ^ ω * f p.2.size)) :
    (bmmOfRPQEval M).Computes encodeBMM IsBMMOutput ∧
    (bmmOfRPQEval M).RunsInTime encodeBMM (fun I ↦ (I.n : ℝ) ^ ω) := by
  obtain ⟨hComp, hStep⟩ := bmmOfRPQEval_spec M hM
  obtain ⟨C, hC_pos, hC⟩ := hTime
  refine ⟨hComp, 3 * C * (3 : ℝ) ^ ω * max 1 (f qTwoA.size) + 180, by positivity, fun I ↦ ?_⟩
  have h1 : ((bmmOfRPQEval M).time (encodeBMM I) : ℝ) ≤
      3 * (M.time (encodeDBQuery (bmmDB I, qTwoA)) : ℝ) +
        45 * (I.n : ℝ) * (I.n : ℝ) + 55 * (I.n : ℝ) + 80 := by
    exact_mod_cast hStep I
  have hM' := hC (bmmDB I, qTwoA)
  dsimp only at hM'
  have hN_eq : ((bmmDB I).numVerts : ℝ) = 3 * (I.n : ℝ) := by
    have : (bmmDB I).numVerts = 3 * I.n := by
      dsimp [bmmDB, threeLayerDB_numVerts]; omega
    exact_mod_cast this
  rw [hN_eq] at hM'
  set S : ℝ := max 1 ((I.n : ℝ) ^ ω)
  have h1S : 1 ≤ S := le_max_left _ _
  have hn_pow_S : (I.n : ℝ) ^ ω ≤ S := le_max_right _ _
  have h3w_ge : (1 : ℝ) ≤ (3 : ℝ) ^ ω := Real.one_le_rpow (by norm_num) (by linarith)
  have hf_ge : (1 : ℝ) ≤ max 1 (f qTwoA.size) := le_max_left _ _
  have hM_bound : max 1 ((3 * (I.n : ℝ)) ^ ω * f qTwoA.size) ≤
      (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * S := by
    apply max_le
    · nlinarith [mul_le_mul h3w_ge hf_ge (by positivity) (by positivity)]
    · rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg I.n)]
      have hfn : f qTwoA.size ≤ max 1 (f qTwoA.size) := le_max_right _ _
      calc (3 : ℝ) ^ ω * (I.n : ℝ) ^ ω * f qTwoA.size
          ≤ (3 : ℝ) ^ ω * (I.n : ℝ) ^ ω * max 1 (f qTwoA.size) :=
            mul_le_mul_of_nonneg_left hfn (by positivity)
        _ = (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * (I.n : ℝ) ^ ω := by ring
        _ ≤ (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * S :=
            mul_le_mul_of_nonneg_left hn_pow_S (by positivity)
  have hnsq_S : (I.n : ℝ) * (I.n : ℝ) ≤ S := by
    by_cases hn0 : I.n = 0
    · simp [hn0]; linarith
    · have hn1 : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      calc (I.n : ℝ) * (I.n : ℝ) = (I.n : ℝ) ^ (2 : ℝ) := by norm_cast; ring
        _ ≤ (I.n : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hn1 hω
        _ ≤ S := hn_pow_S
  have hn_S : (I.n : ℝ) ≤ S := by
    by_cases hn0 : I.n = 0
    · simp [hn0]; linarith
    · have hn1 : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      nlinarith
  have h3C : 3 * (M.time (encodeDBQuery (bmmDB I, qTwoA)) : ℝ) ≤
      3 * C * (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * S := by
    have := mul_le_mul_of_nonneg_left hM_bound (by positivity : (0 : ℝ) ≤ 3 * C)
    nlinarith
  nlinarith

/-- **Theorem 5.10** (`BMMLowerBoundEvalTheorem`): If `RPQ-Eval` can be solved in time
`O((|V_D| |D|)^{1 - ε} f(|q|))` for some `f : ℕ → ℝ` and `ε > 0` by an algorithm in a
combinatorial class `𝒞` closed under `bmmOfRPQEval`, then `ComBMMHypothesis 𝒞` fails. -/
theorem bmmLowerBoundEvalTheorem (𝒞 : Set WordRAM)
    (hClosed : ∀ M ∈ 𝒞, bmmOfRPQEval M ∈ 𝒞)
    (ε : ℝ) (hε : 0 < ε) (f : ℕ → ℝ)
    (hAlg : ∃ M ∈ 𝒞,
      M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQEvalOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Fin 1))
        (fun p ↦ ((p.1.numVerts : ℝ) * (p.1.toGraphDB.graph.size : ℝ)) ^ (1 - ε) *
          f p.2.size)) :
    ¬ ComBMMHypothesis 𝒞 := by
  intro hHyp
  rcases hAlg with ⟨M, hM_mem, hM_comp, C, hC_pos, hC⟩
  let δ : ℝ := min (1 / 3) ε
  have hδ_pos : 0 < δ := lt_min (by norm_num) hε
  have hδ_le_third : δ ≤ 1 / 3 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε := min_le_right _ _
  have hω_ge2 : (2 : ℝ) ≤ 3 - 3 * δ := by linarith
  have h3δ_pos : 0 < 3 * δ := by linarith
  apply hHyp (3 * δ) h3δ_pos
  obtain ⟨hComp, hStep⟩ := bmmOfRPQEval_spec M hM_comp
  refine ⟨bmmOfRPQEval M, hClosed M hM_mem, hComp,
    3 * C * 15 * max 1 (f qTwoA.size) + 180, by positivity, fun I ↦ ?_⟩
  have h1 : ((bmmOfRPQEval M).time (encodeBMM I) : ℝ) ≤
      3 * (M.time (encodeDBQuery (bmmDB I, qTwoA)) : ℝ) +
        45 * (I.n : ℝ) * (I.n : ℝ) + 55 * (I.n : ℝ) + 80 := by
    exact_mod_cast hStep I
  have hM' := hC (bmmDB I, qTwoA)
  set S : ℝ := max 1 ((I.n : ℝ) ^ (3 - 3 * δ))
  have h1S : 1 ≤ S := le_max_left _ _
  have hpowS : (I.n : ℝ) ^ (3 - 3 * δ) ≤ S := le_max_right _ _
  have hf_ge : (1 : ℝ) ≤ max 1 (f qTwoA.size) := le_max_left _ _
  have hM_bound : max 1 (((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ)) ^
      (1 - ε) * f qTwoA.size ≤ 15 * max 1 (f qTwoA.size) * S := by
    -- Helper unused; bound the actual RHS directly below.
    have : (0 : ℝ) ≤ 15 * max 1 (f qTwoA.size) * S := by positivity
    by_cases hn0 : I.n = 0
    · have hN0 : (bmmDB I).numVerts = 0 := by
        dsimp [bmmDB, threeLayerDB_numVerts]; omega
      simp [hN0, Real.one_rpow]
      nlinarith [le_max_right (1 : ℝ) (f qTwoA.size)]
    · have hn1 : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hN_eq : (bmmDB I).numVerts = 3 * I.n := by dsimp [bmmDB, threeLayerDB_numVerts]; omega
      have hsz_le : (bmmDB I).toGraphDB.graph.size ≤ 5 * I.n * I.n := by
        have hsz : (bmmDB I).toGraphDB.graph.size ≤ 2 * I.n + I.n + 2 * I.n * I.n :=
          threeLayerDB_size_le I.n I.n I.A I.B
        have h1n : I.n ≤ I.n * I.n := Nat.le_mul_self I.n
        nlinarith
      have hprod_le : ((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ) ≤
          15 * (I.n : ℝ) ^ (3 : ℕ) := by
        have hN_r : ((bmmDB I).numVerts : ℝ) = 3 * (I.n : ℝ) := by exact_mod_cast hN_eq
        have hsz_r : ((bmmDB I).toGraphDB.graph.size : ℝ) ≤ 5 * (I.n : ℝ) * (I.n : ℝ) := by
          exact_mod_cast hsz_le
        rw [hN_r]; nlinarith
      have h1_le_15n3 : (1 : ℝ) ≤ 15 * (I.n : ℝ) ^ (3 : ℕ) := by
        have : (1 : ℝ) ≤ (I.n : ℝ) ^ (3 : ℕ) := one_le_pow₀ hn1
        linarith
      have hpow_le : (max 1 (((bmmDB I).numVerts : ℝ) *
          ((bmmDB I).toGraphDB.graph.size : ℝ))) ^ (1 - ε) ≤ 15 * (I.n : ℝ) ^ (3 - 3 * δ) := by
        calc (max 1 (((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ))) ^ (1 - ε)
            ≤ (max 1 (((bmmDB I).numVerts : ℝ) *
                ((bmmDB I).toGraphDB.graph.size : ℝ))) ^ (1 - δ) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
          _ ≤ (15 * (I.n : ℝ) ^ (3 : ℕ)) ^ (1 - δ) :=
              Real.rpow_le_rpow (by positivity) (max_le h1_le_15n3 hprod_le) (by linarith)
          _ = (15 : ℝ) ^ (1 - δ) * ((I.n : ℝ) ^ (3 : ℕ)) ^ (1 - δ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ 15 * (I.n : ℝ) ^ (3 - 3 * δ) := by
              have h15 : (15 : ℝ) ^ (1 - δ) ≤ 15 := by
                calc (15 : ℝ) ^ (1 - δ) ≤ (15 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                  _ = 15 := Real.rpow_one 15
              have hn3 : ((I.n : ℝ) ^ (3 : ℕ)) ^ (1 - δ) = (I.n : ℝ) ^ (3 - 3 * δ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg I.n)]
                congr 1; push_cast; ring
              rw [hn3]
              exact mul_le_mul_of_nonneg_right h15 (by positivity)
      calc (max 1 (((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ))) ^ (1 - ε) *
            f qTwoA.size
          ≤ (max 1 (((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ))) ^ (1 - ε) *
              max 1 (f qTwoA.size) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ ≤ 15 * (I.n : ℝ) ^ (3 - 3 * δ) * max 1 (f qTwoA.size) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = 15 * max 1 (f qTwoA.size) * (I.n : ℝ) ^ (3 - 3 * δ) := by ring
        _ ≤ 15 * max 1 (f qTwoA.size) * S :=
            mul_le_mul_of_nonneg_left hpowS (by positivity)
  have hM_rhs : max 1 ((((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ)) ^ (1 - ε) *
      f qTwoA.size) ≤ 15 * max 1 (f qTwoA.size) * S := by
    apply max_le
    · nlinarith
    · by_cases hzero : ((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ) = 0
      · rw [hzero]
        by_cases h1e : 1 - ε = 0
        · rw [h1e, Real.rpow_zero, one_mul]
          nlinarith [le_max_right (1 : ℝ) (f qTwoA.size)]
        · rw [Real.zero_rpow h1e, zero_mul]; positivity
      · have hpos : (1 : ℝ) ≤ ((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ) := by
          have hnat : 1 ≤ (bmmDB I).numVerts * (bmmDB I).toGraphDB.graph.size := by
            by_contra hlt
            have h0 : (bmmDB I).numVerts * (bmmDB I).toGraphDB.graph.size = 0 := by omega
            exact hzero (by exact_mod_cast h0)
          exact_mod_cast hnat
        have hmax_eq : max 1 (((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ)) =
            ((bmmDB I).numVerts : ℝ) * ((bmmDB I).toGraphDB.graph.size : ℝ) := max_eq_right hpos
        rwa [← hmax_eq]
  have hnsq_S : (I.n : ℝ) * (I.n : ℝ) ≤ S := by
    by_cases hn0 : I.n = 0
    · simp [hn0]; linarith
    · have hn1 : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      calc (I.n : ℝ) * (I.n : ℝ) = (I.n : ℝ) ^ (2 : ℝ) := by norm_cast; ring
        _ ≤ (I.n : ℝ) ^ (3 - 3 * δ) := Real.rpow_le_rpow_of_exponent_le hn1 hω_ge2
        _ ≤ S := hpowS
  have hn_S : (I.n : ℝ) ≤ S := by
    by_cases hn0 : I.n = 0
    · simp [hn0]; linarith
    · have hn1 : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      nlinarith
  have h3C : 3 * (M.time (encodeDBQuery (bmmDB I, qTwoA)) : ℝ) ≤
      3 * C * 15 * max 1 (f qTwoA.size) * S := by
    have := mul_le_mul_of_nonneg_left hM_rhs (by positivity : (0 : ℝ) ≤ 3 * C)
    nlinarith
  nlinarith

/-! ### 4. `OV → RPQ-Count` Reduction: Theorem 5.13 -/

/-- Three-layer `Fin 1` database for an `OVInst`: layer 0 (`n` vertices), layer 1 (`d` vertices),
layer 2 (`n` vertices), with `B` transposed so `(i, n+d+j) ∈ qTwoA(D)` iff `⟨a_i, b_j⟩ ≠ 0`. -/
@[expose] def ovCountDB (I : OVInst) : AdjGraphDB (Fin 1) :=
  threeLayerDB I.n I.d I.A (fun c j ↦ I.B j c)

theorem ovCountDB_card_lt_iff (I : OVInst) :
    ((ovCountDB I).rpqEvalNat qTwoA).card < I.n * I.n ↔ I.HasOrthogonalPair := by
  let S : Finset (Fin I.n × Fin I.n) :=
    Finset.univ.filter fun p ↦ ∃ c : Fin I.d, I.A p.1 c = true ∧ I.B p.2 c = true
  have himg : (ovCountDB I).rpqEvalNat qTwoA =
      S.image (fun p ↦ (p.1.val, I.n + I.d + p.2.val)) := by
    ext ⟨u, v⟩
    simp only [ovCountDB, threeLayerDB_rpqEvalNat, Finset.mem_image, S, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, j, rfl, rfl, c, hA, hB⟩; exact ⟨(i, j), ⟨c, hA, hB⟩, rfl, rfl⟩
    · rintro ⟨⟨i, j⟩, ⟨c, hA, hB⟩, rfl, rfl⟩; exact ⟨i, j, rfl, rfl, c, hA, hB⟩
  have hcard : ((ovCountDB I).rpqEvalNat qTwoA).card = S.card := by
    rw [himg, Finset.card_image_of_injective]
    intro p₁ p₂ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))
  rw [hcard]
  have huniv : (Finset.univ : Finset (Fin I.n × Fin I.n)).card = I.n * I.n := by simp
  rw [← huniv]
  constructor
  · intro hlt
    have hne : S ≠ Finset.univ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
    have hss : S ⊂ Finset.univ := ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hne⟩
    obtain ⟨⟨i, j⟩, _, hnot⟩ := Finset.exists_of_ssubset hss
    refine ⟨i, j, fun c ↦ ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hnot
    cases hA : I.A i c with
    | false => simp
    | true =>
      cases hB : I.B j c with
      | false => simp
      | true => exact absurd hB (hnot c hA)
  · rintro ⟨i, j, horth⟩
    refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq ↦ ?_⟩)
    have hmem : (i, j) ∈ S := by rw [heq]; exact Finset.mem_univ _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨c, hA, hB⟩
    have := horth c
    simp [hA, hB] at this

/-- Word-RAM reduction from `OV` to `RPQ-Count` (`ovOfRPQCount M`):
1. Runs `threeLayerPrep true` building `encodeDBQuery (ovCountDB I, qTwoA)` in banks `10..13`.
2. Executes `M.prog` embedded in slice `20` above register `40`.
3. Reads count `cnt = mem (Nat.pair 20 (M.outBank 0)) 0` and outputs `1` iff `cnt < n * n`. -/
@[expose] def ovOfRPQCount (M : WordRAM) : WordRAM where
  wExp := 2 * M.wExp * 4 + 2 * M.outBank 0 + 50
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 28
  outBank := fun _ ↦ 0
  prog := RAMProg.seqList
    [ threeLayerPrep true
    , .assign 29 (.lit 20)
    , M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b))
    , .load 25 (.lit (Nat.pair 20 (M.outBank 0))) (.lit 0)
    , .assign 26 (.binOp .lt (.reg 25) (.binOp .mul (.reg 0) (.reg 0)))
    , .store (.lit 0) (.lit 0) (.reg 26)
    , .assign 28 (.lit 1)
    ]

theorem ovOfRPQCount_spec (M : WordRAM)
    (hM : M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQCountOutput) :
    (ovOfRPQCount M).Decides encodeOV OVInst.HasOrthogonalPair ∧
    ∀ I : OVInst,
      (ovOfRPQCount M).time (encodeOV I) ≤
        3 * M.time (encodeDBQuery (ovCountDB I, qTwoA)) + 30 * I.n * I.d + 35 * I.n +
          20 * I.d + 80 := by
  have hcore : ∀ I : OVInst,
      (ovOfRPQCount M).WordBounded (encodeOV I) ∧
      ((ovOfRPQCount M).evalRaw (encodeOV I)).bankLen 0 = 1 ∧
      (((ovOfRPQCount M).evalRaw (encodeOV I)).read 0 0 = 1 ↔ I.HasOrthogonalPair) ∧
      (ovOfRPQCount M).time (encodeOV I) ≤
        3 * M.time (encodeDBQuery (ovCountDB I, qTwoA)) + 30 * I.n * I.d + 35 * I.n +
          20 * I.d + 80 := by
    intro I
    set inp₁ := encodeOV I
    set D := ovCountDB I
    set inp₂ := encodeDBQuery (D, qTwoA)
    set n := I.n
    set d := I.d
    have hn_bd : n ≤ inp₁.baseBound := by
      dsimp only [n]; rw [← encodeOV_read_0_0 I]; exact inp₁.read_le_baseBound 0 0
    have hd_bd : d ≤ inp₁.baseBound := by
      dsimp only [d]; rw [← encodeOV_read_0_1 I]; exact inp₁.read_le_baseBound 0 1
    have hnd_bd : n * d ≤ inp₁.baseBound := by
      have hlen1 : inp₁.bankLen 1 = n * d := by simp [inp₁, encodeOV_eq, n, d]
      rw [← hlen1]; exact inp₁.bankLen_le_baseBound 1
    have hprep := threeLayerPrep_spec true n d I.A (fun c j ↦ I.B j c) inp₁
      (encodeOV_read_0_0 I) (fun _ ↦ encodeOV_read_0_1 I) (fun h ↦ by cases h)
      (encodeOV_read_A I) (fun c j ↦ by simpa using encodeOV_read_B I j c) hn_bd hd_bd hnd_bd
    rcases hpP : (threeLayerPrep true).exec inp₁ .init with ⟨stP, sP, mP⟩
    rw [hpP] at hprep; dsimp only at hprep
    rcases hprep with ⟨hP0, _, _, hP40, _, hPm400, hPlen, hPdat, hPblt, hPbbd, hsP, hmP, hbd2⟩
    obtain ⟨hM_wb, hM_len, hM_cnt⟩ := hM (D, qTwoA)
    set stS := stP.setReg 29 20
    have hsim := RAMProg.exec_embedSub M.prog 40 29 (by omega) tlLenReg
      (fun b ↦ by dsimp only [tlLenReg_eq]; split_ifs <;> omega) tlBankReg
      (fun b ↦ by dsimp only [tlBankReg_eq]; split_ifs <;> omega)
      inp₂ inp₁ .init stS
      (fun r ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hP40 r)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_regs_self, RAMState.setReg_mem]
        exact hPm400 (Nat.pair 20 b) a (by have := nat_pair_ge_sq_left 20 b; omega))
      (fun b ↦ by
        simp only [stS]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlLenReg_eq]; split_ifs <;> omega)]
        exact hPlen b)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_mem]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPdat b a)
      (fun b b' ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact nat_pair_ne_of_lt_sq (hPblt b))
      (fun b ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPbbd b)
    have hge := RAMProg.embedSub_steps_ge M.prog 40 29 (by omega) tlLenReg
      (fun b ↦ by dsimp only [tlLenReg_eq]; split_ifs <;> omega) tlBankReg
      (fun b ↦ by dsimp only [tlBankReg_eq]; split_ifs <;> omega)
      inp₂ inp₁ .init stS
      (fun r ↦ by rw [RAMState.setReg_regs_ne _ (by omega)]; exact hP40 r)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_regs_self, RAMState.setReg_mem]
        exact hPm400 (Nat.pair 20 b) a (by have := nat_pair_ge_sq_left 20 b; omega))
      (fun b ↦ by
        simp only [stS]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlLenReg_eq]; split_ifs <;> omega)]
        exact hPlen b)
      (fun b a ↦ by
        simp only [stS, RAMState.setReg_mem]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPdat b a)
      (fun b b' ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact nat_pair_ne_of_lt_sq (hPblt b))
      (fun b ↦ by
        simp only [stS, RAMState.setReg_regs_self]
        rw [RAMState.setReg_regs_ne _ (by dsimp [tlBankReg_eq]; split_ifs <;> omega)]
        exact hPbbd b)
    rcases hpM : M.prog.exec inp₂ .init with ⟨stM, sM, mM⟩
    rcases hpE : (M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b))).exec inp₁
        stS with ⟨stE, sE, mE⟩
    dsimp only at hsim hge
    rw [hpM, hpE, show stS.regs 29 = 20 from by simp [stS]] at hsim
    rw [hpM, hpE] at hge
    dsimp only at hsim hge
    rcases hsim with ⟨_, hE_othR, hE_mem, _, hsE_le, hmE_le⟩
    have hE0 : stE.regs 0 = n := (hE_othR 0 (by omega)).trans (by simp [stS, hP0])
    set b0 := Nat.pair 20 (M.outBank 0)
    set cnt := (D.rpqEvalNat qTwoA).card
    have hcnt_eq : stE.mem b0 0 = cnt := by
      rw [hE_mem (M.outBank 0) 0]
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hM_len hM_cnt
      have h0pos : 0 < M.outBanks := by
        by_contra h0; simp [RAMInput.bankLen_eq, h0] at hM_len
      have hlen0 : stM.regs (M.outLenReg 0) = 1 := by
        simpa [RAMInput.bankLen_eq, h0pos] using hM_len
      simpa [RAMInput.read_eq, h0pos, hlen0] using hM_cnt
    have hcnt_le : cnt ≤ n * n := by
      have hsub : D.rpqEvalNat qTwoA ⊆
          (Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ (p.1.val, n + d + p.2.val)) := by
        intro ⟨u, v⟩ hmem
        dsimp only [D, ovCountDB] at hmem
        rw [threeLayerDB_rpqEvalNat] at hmem
        rcases hmem with ⟨i, j, rfl, rfl, _⟩
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    set ans : ℕ := if cnt < n * n then 1 else 0
    set stF : RAMState :=
      (((stE.setReg 25 cnt).setReg 26 ans).setMem 0 0 ans).setReg 28 1
    have hrun : ∃ mF, (ovOfRPQCount M).runInit inp₁ = (stF, sP + 1 + sE + 6, mF) ∧
        mF ≤ max mP (max 20 (max mE (max (max b0 cnt) (max (max ans (max (n * n) n)) 1)))) := by
      change ∃ mF, (RAMProg.seq (threeLayerPrep true)
        (RAMProg.seq (.assign 29 (.lit 20))
          (RAMProg.seq (M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b)))
            (RAMProg.seq (.load 25 (.lit b0) (.lit 0))
              (RAMProg.seq (.assign 26 (.binOp .lt (.reg 25) (.binOp .mul (.reg 0) (.reg 0))))
                (RAMProg.seq (.store (.lit 0) (.lit 0) (.reg 26))
                  (.assign 28 (.lit 1)))))))).exec inp₁ .init = _ ∧ _
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hpP]; dsimp only
      rw [show stP.setReg 29 20 = stS from rfl, hpE]; dsimp only
      rw [hcnt_eq]
      simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 25),
        hE0]
      refine ⟨_, Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl), ?_⟩
      repeat' first | apply max_le | omega
    rcases hrun with ⟨mF, hrun, hmF_le⟩
    have hMtime_eq : M.time inp₂ = 1 + sM := by rw [WordRAM.time_eq, WordRAM.runInit_eq, hpM]
    have htime_le : (ovOfRPQCount M).time inp₁ ≤
        3 * M.time inp₂ + 30 * n * d + 35 * n + 20 * d + 80 := by
      rw [WordRAM.time_eq, hrun]; dsimp only; omega
    refine ⟨?_, ?_, ?_, htime_le⟩
    · -- WordBounded
      set R := ovOfRPQCount M
      set Z := inp₁.baseBound + R.time inp₁ + 2
      have hZ4 : 4 ≤ Z := by have := inp₁.two_le_baseBound; have := R.one_le_time inp₁; omega
      have hZ_geP : inp₁.baseBound + sP + 2 ≤ Z := by
        dsimp only [Z, R]; rw [WordRAM.time_eq, hrun]; dsimp only; omega
      have hZ_pow_mono : ∀ a b, a ≤ b → Z ^ a ≤ Z ^ b := fun a b hab ↦
        Nat.pow_le_pow_right (by omega) hab
      have hMtime_le_Z : M.time inp₂ ≤ Z := by
        dsimp only [Z, R]; rw [hMtime_eq, WordRAM.time_eq, hrun]; dsimp only; omega
      have hM_arg : inp₂.baseBound + M.time inp₂ + 2 ≤ Z ^ 3 := by
        have h1 : inp₂.baseBound + 2 ≤ Z ^ 2 := hbd2.trans (Nat.pow_le_pow_left hZ_geP 2)
        have h2 : M.time inp₂ ≤ Z ^ 2 :=
          hMtime_le_Z.trans (by simpa using hZ_pow_mono 1 2 (by omega))
        calc inp₂.baseBound + M.time inp₂ + 2 = (inp₂.baseBound + 2) + M.time inp₂ := by omega
          _ ≤ Z ^ 2 + Z ^ 2 := Nat.add_le_add h1 h2
          _ = 2 * Z ^ 2 := by ring
          _ ≤ Z * Z ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = Z ^ 3 := by ring
      have hmM_le : mM ≤ Z ^ (M.wExp * 3) := by
        have hwb : mM ≤ (inp₂.baseBound + M.time inp₂ + 2) ^ M.wExp := by
          have hM_wb' : M.WordBounded inp₂ := hM_wb
          simpa [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq,
            WordRAM.runInit_eq, hpM]
            using hM_wb'
        calc mM ≤ (inp₂.baseBound + M.time inp₂ + 2) ^ M.wExp := hwb
          _ ≤ (Z ^ 3) ^ M.wExp := Nat.pow_le_pow_left hM_arg _
          _ = Z ^ (M.wExp * 3) := by rw [← pow_mul, Nat.mul_comm]
      have hinner : max (max 20 mM) (inp₂.baseBound + 1) + 2 ≤ Z ^ (M.wExp * 3 + 3) := by
        have h20 : 20 ≤ Z ^ (M.wExp * 3 + 2) :=
          (by decide : 20 ≤ 4 ^ 3).trans
            ((Nat.pow_le_pow_left hZ4 3).trans (hZ_pow_mono 3 _ (by have := M.hwExp; omega)))
        have hmM' : mM ≤ Z ^ (M.wExp * 3 + 2) := hmM_le.trans (hZ_pow_mono _ _ (by omega))
        have hbd' : inp₂.baseBound + 1 ≤ Z ^ (M.wExp * 3 + 2) :=
          (by omega : inp₂.baseBound + 1 ≤ inp₂.baseBound + 2).trans
            (hbd2.trans ((Nat.pow_le_pow_left hZ_geP 2).trans (hZ_pow_mono 2 _ (by omega))))
        have h2 : 2 ≤ Z ^ (M.wExp * 3 + 2) :=
          (by omega : 2 ≤ Z).trans (by simpa using hZ_pow_mono 1 _ (by omega))
        have hmax : max (max 20 mM) (inp₂.baseBound + 1) ≤ Z ^ (M.wExp * 3 + 2) :=
          max_le (max_le h20 hmM') hbd'
        calc max (max 20 mM) (inp₂.baseBound + 1) + 2
            ≤ Z ^ (M.wExp * 3 + 2) + Z ^ (M.wExp * 3 + 2) := Nat.add_le_add hmax h2
          _ = 2 * Z ^ (M.wExp * 3 + 2) := by ring
          _ ≤ Z * Z ^ (M.wExp * 3 + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = Z ^ (M.wExp * 3 + 3) := by rw [← pow_succ']
      have hmE_Z : mE ≤ Z ^ R.wExp := by
        calc mE ≤ (max (max 20 mM) (inp₂.baseBound + 1) + 2) ^ 2 := hmE_le
          _ ≤ (Z ^ (M.wExp * 3 + 3)) ^ 2 := Nat.pow_le_pow_left hinner 2
          _ = Z ^ (6 * M.wExp + 6) := by rw [← pow_mul]; ring_nf
          _ ≤ Z ^ R.wExp := hZ_pow_mono _ _ (by dsimp [R, ovOfRPQCount]; omega)
      have hmP_Z : mP ≤ Z ^ R.wExp :=
        hmP.trans ((Nat.pow_le_pow_left hZ_geP 2).trans
          (hZ_pow_mono 2 _ (by dsimp [R, ovOfRPQCount]; omega)))
      have hb0_Z : b0 ≤ Z ^ R.wExp :=
        (nat_pair_20_le_pow (M.outBank 0) Z hZ4).trans
          (hZ_pow_mono _ _ (by dsimp [R, ovOfRPQCount]; omega))
      have hZ2_Z : Z ^ 2 ≤ Z ^ R.wExp := hZ_pow_mono 2 _ (by dsimp [R, ovOfRPQCount]; omega)
      have hnn_Z2 : n * n ≤ Z ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hans_le : ans ≤ 1 := by dsimp only [ans]; split_ifs <;> omega
      have h1_Z2 : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z (by omega)
      have hn_Z2 : n ≤ Z ^ 2 := (by omega : n ≤ Z).trans (by rw [sq]; exact Nat.le_mul_self Z)
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]; dsimp only
      refine hmF_le.trans ?_
      repeat' first
        | apply max_le | exact hmP_Z | exact hmE_Z | exact hb0_Z
        | exact (by decide : 20 ≤ 4 ^ 3).trans ((Nat.pow_le_pow_left hZ4 3).trans
            (hZ_pow_mono 3 _ (by dsimp [R, ovOfRPQCount]; omega)))
        | exact hnn_Z2.trans hZ2_Z
        | exact (hcnt_le.trans hnn_Z2).trans hZ2_Z
        | exact hn_Z2.trans hZ2_Z
        | exact (hans_le.trans h1_Z2).trans hZ2_Z
        | exact h1_Z2.trans hZ2_Z
    · rw [WordRAM.evalRaw_eq, hrun]; simp [ovOfRPQCount, stF]
    · rw [WordRAM.evalRaw_eq, hrun]
      simp only [ovOfRPQCount, RAMInput.read_eq, stF, RAMState.setReg_regs_self,
        RAMState.setReg_mem, RAMState.setMem_eq, Nat.zero_lt_one, ↓reduceIte, and_self]
      rw [← ovCountDB_card_lt_iff I]
      dsimp only [ans, cnt, D, n]; split_ifs with h <;> simp [h]
  exact ⟨fun I ↦ ⟨(hcore I).1, (hcore I).2.1, (hcore I).2.2.1⟩, fun I ↦ (hcore I).2.2.2⟩

/-- **Theorem 5.13** (`OVLowerBoundCountTheorem`): If `RPQ-Count` can be solved in time
`O(|D|^{2 - ε} f(|q|))` for some `f : ℕ → ℝ` and `ε > 0`, then `OVHypothesis` fails. -/
theorem ovLowerBoundCountTheorem (ε : ℝ) (hε : 0 < ε) (f : ℕ → ℝ)
    (hAlg : ∃ M : WordRAM,
      M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQCountOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Fin 1))
        (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) ^ (2 - ε) * f p.2.size)) :
    ¬ OVHypothesis := by
  intro hHyp
  rcases hAlg with ⟨M, hM_comp, C, hC_pos, hC⟩
  let δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε := min_le_right _ _
  apply hHyp δ hδ_pos 2
  obtain ⟨hDec, hStep⟩ := ovOfRPQCount_spec M hM_comp
  refine ⟨ovOfRPQCount M, hDec, 3 * C * 25 * max 1 (f qTwoA.size) + 165, by positivity, fun I ↦ ?_⟩
  have h1 : ((ovOfRPQCount M).time (encodeOV I) : ℝ) ≤
      3 * (M.time (encodeDBQuery (ovCountDB I, qTwoA)) : ℝ) +
        30 * (I.n : ℝ) * (I.d : ℝ) + 35 * (I.n : ℝ) + 20 * (I.d : ℝ) + 80 := by
    exact_mod_cast hStep I
  have hM' := hC (ovCountDB I, qTwoA)
  set N1 : ℝ := max 1 (I.n : ℝ)
  set D1 : ℝ := max 1 (I.d : ℝ)
  have hN1_ge : 1 ≤ N1 := le_max_left _ _
  have hD1_ge : 1 ≤ D1 := le_max_left _ _
  set T : ℝ := N1 ^ (2 - δ) * D1 ^ (2 : ℕ)
  have h1_le_T : 1 ≤ T := by
    have h1 : (1 : ℝ) ≤ N1 ^ (2 - δ) := Real.one_le_rpow hN1_ge (by linarith)
    have h2 : (1 : ℝ) ≤ D1 ^ (2 : ℕ) := one_le_pow₀ hD1_ge
    nlinarith
  have hS_eq : max 1 T = T := max_eq_right h1_le_T
  rw [hS_eq]
  have hsz_le : ((ovCountDB I).toGraphDB.graph.size : ℝ) ≤ 5 * N1 * D1 := by
    have hsz : ((ovCountDB I).toGraphDB.graph.size : ℝ) ≤
        2 * (I.n : ℝ) + (I.d : ℝ) + 2 * (I.n : ℝ) * (I.d : ℝ) := by
      exact_mod_cast threeLayerDB_size_le I.n I.d I.A (fun c j ↦ I.B j c)
    have hnN : (I.n : ℝ) ≤ N1 := le_max_right _ _
    have hdD : (I.d : ℝ) ≤ D1 := le_max_right _ _
    nlinarith [mul_le_mul hnN hdD (Nat.cast_nonneg I.d) (by linarith)]
  have h5ND_ge : (1 : ℝ) ≤ 5 * N1 * D1 := by nlinarith
  have hpow_le : (max 1 ((ovCountDB I).toGraphDB.graph.size : ℝ)) ^ (2 - ε) ≤ 25 * T := by
    calc (max 1 ((ovCountDB I).toGraphDB.graph.size : ℝ)) ^ (2 - ε)
        ≤ (max 1 ((ovCountDB I).toGraphDB.graph.size : ℝ)) ^ (2 - δ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
      _ ≤ (5 * N1 * D1) ^ (2 - δ) :=
          Real.rpow_le_rpow (by positivity) (max_le h5ND_ge hsz_le) (by linarith)
      _ = (5 * N1) ^ (2 - δ) * D1 ^ (2 - δ) := Real.mul_rpow (by positivity) (by positivity)
      _ = (5 : ℝ) ^ (2 - δ) * N1 ^ (2 - δ) * D1 ^ (2 - δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ 25 * N1 ^ (2 - δ) * D1 ^ (2 : ℕ) := by
          have h5 : (5 : ℝ) ^ (2 - δ) ≤ 25 := by
            calc (5 : ℝ) ^ (2 - δ) ≤ (5 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 25 := by norm_num
          have hD : D1 ^ (2 - δ) ≤ D1 ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hD1_ge (by push_cast; linarith)
          have h1' : (5 : ℝ) ^ (2 - δ) * N1 ^ (2 - δ) ≤ 25 * N1 ^ (2 - δ) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
          exact mul_le_mul h1' hD (by positivity) (by positivity)
      _ = 25 * T := by ring
  have hf_ge : (1 : ℝ) ≤ max 1 (f qTwoA.size) := le_max_left _ _
  have hM_rhs : max 1 (((ovCountDB I).toGraphDB.graph.size : ℝ) ^ (2 - ε) * f qTwoA.size) ≤
      25 * max 1 (f qTwoA.size) * T := by
    apply max_le
    · nlinarith
    · by_cases hsz0 : (ovCountDB I).toGraphDB.graph.size = 0
      · rw [hsz0, Nat.cast_zero]
        by_cases h2e : 2 - ε = 0
        · rw [h2e, Real.rpow_zero, one_mul]
          nlinarith [le_max_right (1 : ℝ) (f qTwoA.size)]
        · rw [Real.zero_rpow h2e, zero_mul]; positivity
      · have hpos : (1 : ℝ) ≤ ((ovCountDB I).toGraphDB.graph.size : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hsz0
        have hmax_eq : max 1 ((ovCountDB I).toGraphDB.graph.size : ℝ) =
            ((ovCountDB I).toGraphDB.graph.size : ℝ) := max_eq_right hpos
        calc ((ovCountDB I).toGraphDB.graph.size : ℝ) ^ (2 - ε) * f qTwoA.size
            ≤ ((ovCountDB I).toGraphDB.graph.size : ℝ) ^ (2 - ε) * max 1 (f qTwoA.size) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          _ = (max 1 ((ovCountDB I).toGraphDB.graph.size : ℝ)) ^ (2 - ε) *
                max 1 (f qTwoA.size) := by rw [hmax_eq]
          _ ≤ 25 * T * max 1 (f qTwoA.size) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = 25 * max 1 (f qTwoA.size) * T := by ring
  have hN1_pow : N1 ≤ N1 ^ (2 - δ) := by
    calc N1 = N1 ^ (1 : ℝ) := (Real.rpow_one N1).symm
      _ ≤ N1 ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hN1_ge (by linarith)
  have hD1_sq : D1 ≤ D1 ^ (2 : ℕ) := by nlinarith
  have hnd_T : (I.n : ℝ) * (I.d : ℝ) ≤ T := by
    have h1 : (I.n : ℝ) * (I.d : ℝ) ≤ N1 * D1 :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (Nat.cast_nonneg I.d) (by linarith)
    have h2 : N1 * D1 ≤ N1 ^ (2 - δ) * D1 ^ (2 : ℕ) :=
      mul_le_mul hN1_pow hD1_sq (by linarith) (by positivity)
    exact h1.trans h2
  have hn_T : (I.n : ℝ) ≤ T := by
    have : (I.n : ℝ) ≤ N1 := le_max_right _ _
    have : (1 : ℝ) ≤ D1 ^ (2 : ℕ) := one_le_pow₀ hD1_ge
    nlinarith
  have hd_T : (I.d : ℝ) ≤ T := by
    have : (I.d : ℝ) ≤ D1 := le_max_right _ _
    have : (1 : ℝ) ≤ N1 ^ (2 - δ) := Real.one_le_rpow hN1_ge (by linarith)
    nlinarith
  have h3C : 3 * (M.time (encodeDBQuery (ovCountDB I, qTwoA)) : ℝ) ≤
      3 * C * 25 * max 1 (f qTwoA.size) * T := by
    have := mul_le_mul_of_nonneg_left hM_rhs (by positivity : (0 : ℝ) ≤ 3 * C)
    nlinarith
  nlinarith

end

end Papers.arxiv_2101_01945

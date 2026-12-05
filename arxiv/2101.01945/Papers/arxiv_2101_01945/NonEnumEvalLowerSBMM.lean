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

public import Papers.arxiv_2101_01945.NonEnumEvalLowerSBMMPrep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (`SBMM → RPQ-Eval` Lower Bounds — Lemma 5.11 & Theorem 5.12)

Formalizes the sparse Boolean matrix multiplication lower bounds for `RPQ-Eval`:
- `sbmmOfRPQEval` & `sbmmOfRPQEval_spec`: reduces `SBMM` to `RPQ-Eval` on the compressed three-layer
  graph database `sbmmDB I` in `O(m)` overhead, where `m = |listA| + |listB| + |A × B|`.
- **Lemma 5.11 (`sbmmLowerBoundEvalLemma`)**: `O((|q(D)| + |D|)^ω f(|q|))` for `RPQ-Eval` (`ω ≥ 1`)
  implies `O(m^ω)` for `SBMM`.
- **Theorem 5.12 (`sbmmLowerBoundEvalTheorem`)**: `O((|q(D)| + |D|) f(|q|))` for `RPQ-Eval`
  refutes `SBMMHypothesis`.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Word-RAM reduction from `SBMM` to `RPQ-Eval` (`sbmmOfRPQEval M`):
1. Runs `sbmmPrep`, constructing `encodeDBQuery (sbmmDB I, qTwoA)` in banks `10..13` and `orig` in
   bank `23` in `O(|listA| + |listB|)` time.
2. Executes `M.prog` embedded in slice `20` above register `40`.
3. Translates each compressed output pair `(u, v)` back to `(orig[u], orig[v])` in banks `0, 1`
   (length in register `25`). -/
@[expose] def sbmmOfRPQEval (M : WordRAM) : WordRAM where
  wExp := 2 * M.wExp * 4 + 2 * M.outBank 0 + 2 * M.outBank 1 + 50
  hwExp := by omega
  outBanks := 2
  outLenReg := fun _ ↦ 25
  outBank := fun b ↦ if b = 0 then 0 else 1
  prog := RAMProg.seqList
    [ sbmmPrep
    , .assign 29 (.lit 20)
    , M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b))
    , .assign 25 (if 0 < M.outBanks then .reg (40 + M.outLenReg 0) else .lit 0)
    , .forRange 24 (.reg 25)
        (RAMProg.seqList
          [ .load 26 (.lit (Nat.pair 20 (M.outBank 0))) (.reg 24)
          , .load 27 (.lit (Nat.pair 20 (M.outBank 1))) (.reg 24)
          , .load 26 (.lit 23) (.reg 26)
          , .load 27 (.lit 23) (.reg 27)
          , .store (.lit 0) (.reg 24) (.reg 26)
          , .store (.lit 1) (.reg 24) (.reg 27)
          ])
    ]

-- Combines `sbmmPrep_spec`, `RAMProg.exec_embedSub`, and the `O(|A × B|)` `orig`-translation loop.
theorem sbmmOfRPQEval_spec (M : WordRAM)
    (hM : M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQEvalOutput) :
    (sbmmOfRPQEval M).Computes encodeSBMM IsSBMMOutput ∧
    ∀ I : SBMMInst,
      (sbmmOfRPQEval M).time (encodeSBMM I) ≤
        3 * M.time (encodeDBQuery (sbmmDB I, qTwoA)) + 140 * I.totalEntries + 100 := by
  have hcore : ∀ I : SBMMInst,
      (sbmmOfRPQEval M).WordBounded (encodeSBMM I) ∧
      IsSBMMOutput I ((sbmmOfRPQEval M).evalRaw (encodeSBMM I)) ∧
      (sbmmOfRPQEval M).time (encodeSBMM I) ≤
        3 * M.time (encodeDBQuery (sbmmDB I, qTwoA)) + 140 * I.totalEntries + 100 := by
    intro I
    set inp₁ := encodeSBMM I
    set D := sbmmDB I
    set inp₂ := encodeDBQuery (D, qTwoA)
    set mF := sbmmMap I
    obtain ⟨hmF_wf, hmF_num, hmF_A, hmF_B⟩ := sbmmMap_spec I
    have hprep := sbmmPrep_spec I
    rcases hpP : sbmmPrep.exec inp₁ .init with ⟨stP, sP, mP⟩
    dsimp -iota only at hprep
    rw [hpP] at hprep; dsimp only at hprep
    rcases hprep with ⟨hPorig, hP40, _, _, hPm400, hPlen, hPdat, hPblt, hPbbd, hsP, hmP, hbd2⟩
    obtain ⟨hM_wb, hM_out⟩ := hM (D, qTwoA)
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
    rcases hsim with ⟨hE_regs, _, hE_mem, hE_othM, hsE_le, hmE_le⟩
    have hEorig : ∀ v < mF.numV, stE.mem 23 v = mF.orig v := fun v hv ↦
      (hE_othM 23 v (fun b ↦ nat_pair_ne_of_lt_sq (by omega))).trans (hPorig v hv)
    set L := (D.rpqEvalNat qTwoA).card
    have hL_card : L = I.prodSet.card := sbmmDB_eval_card I
    have hL_eq : (if 0 < M.outBanks then stE.regs (40 + M.outLenReg 0) else 0) = L := by
      have hlen0 := hM_out.1
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM, RAMInput.bankLen_eq] at hlen0
      dsimp only at hlen0
      by_cases h0 : 0 < M.outBanks
      · simp only [h0, ↓reduceIte] at hlen0 ⊢
        rw [hE_regs (M.outLenReg 0)]; exact hlen0
      · simp only [h0, ↓reduceIte] at hlen0 ⊢; exact hlen0
    set b0 := Nat.pair 20 (M.outBank 0)
    set b1 := Nat.pair 20 (M.outBank 1)
    have hb0_ne0 : b0 ≠ 0 := (nat_pair_ne_of_lt_sq (by omega : 0 < 20 * 20)).symm
    have hb0_ne1 : b0 ≠ 1 := (nat_pair_ne_of_lt_sq (by omega : 1 < 20 * 20)).symm
    have hb1_ne0 : b1 ≠ 0 := (nat_pair_ne_of_lt_sq (by omega : 0 < 20 * 20)).symm
    have hb1_ne1 : b1 ≠ 1 := (nat_pair_ne_of_lt_sq (by omega : 1 < 20 * 20)).symm
    have hpair_mem : ∀ k < L, (stE.mem b0 k, stE.mem b1 k) ∈ D.rpqEvalNat qTwoA := by
      intro k hk
      have hlen0 := hM_out.1; have hlen1 := hM_out.2.1
      have hmem := (hM_out.2.2.2 ((M.evalRaw inp₂).read 0 k, (M.evalRaw inp₂).read 1 k)).mpr
        ⟨k, hk, rfl⟩
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hmem hlen0 hlen1
      have h0pos : 0 < M.outBanks := by
        by_contra h0; simp [RAMInput.bankLen_eq, h0] at hlen0; omega
      have h1pos : 1 < M.outBanks := by
        by_contra h1; simp [RAMInput.bankLen_eq, h1] at hlen1; omega
      have hk0 : k < stM.regs (M.outLenReg 0) := by
        simpa [RAMInput.bankLen_eq, h0pos] using hk.trans_eq hlen0.symm
      have hk1 : k < stM.regs (M.outLenReg 1) := by
        simpa [RAMInput.bankLen_eq, h1pos] using hk.trans_eq hlen1.symm
      rw [hE_mem (M.outBank 0) k, hE_mem (M.outBank 1) k]
      simpa [RAMInput.read_eq, h0pos, h1pos, hk0, hk1] using hmem
    have hpair_nodup : ∀ k₁ < L, ∀ k₂ < L,
        (stE.mem b0 k₁, stE.mem b1 k₁) = (stE.mem b0 k₂, stE.mem b1 k₂) → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      by_contra hne
      have hnd := hM_out.2.2.1 k₁ hk₁ k₂ hk₂ hne
      have hlen0 := hM_out.1; have hlen1 := hM_out.2.1
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hnd hlen0 hlen1
      have h0pos : 0 < M.outBanks := by
        by_contra h0; simp [RAMInput.bankLen_eq, h0] at hlen0; omega
      have h1pos : 1 < M.outBanks := by
        by_contra h1; simp [RAMInput.bankLen_eq, h1] at hlen1; omega
      have hk01 : k₁ < stM.regs (M.outLenReg 0) := by
        simpa [RAMInput.bankLen_eq, h0pos] using hk₁.trans_eq hlen0.symm
      have hk11 : k₁ < stM.regs (M.outLenReg 1) := by
        simpa [RAMInput.bankLen_eq, h1pos] using hk₁.trans_eq hlen1.symm
      have hk02 : k₂ < stM.regs (M.outLenReg 0) := by
        simpa [RAMInput.bankLen_eq, h0pos] using hk₂.trans_eq hlen0.symm
      have hk12 : k₂ < stM.regs (M.outLenReg 1) := by
        simpa [RAMInput.bankLen_eq, h1pos] using hk₂.trans_eq hlen1.symm
      rw [hE_mem (M.outBank 0) k₁, hE_mem (M.outBank 1) k₁,
        hE_mem (M.outBank 0) k₂, hE_mem (M.outBank 1) k₂] at heq
      exact hnd (by simpa [RAMInput.read_eq, h0pos, h1pos, hk01, hk11, hk02, hk12] using heq)
    have hpair_cov : ∀ p ∈ D.rpqEvalNat qTwoA, ∃ k < L, (stE.mem b0 k, stE.mem b1 k) = p := by
      intro p hp
      obtain ⟨k, hk, hpeq⟩ := (hM_out.2.2.2 p).mp hp
      have hlen0 := hM_out.1; have hlen1 := hM_out.2.1
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hpeq hlen0 hlen1
      dsimp only [L] at hk hlen0 hlen1
      have h0pos : 0 < M.outBanks := by
        by_contra h0; simp [RAMInput.bankLen_eq, h0] at hlen0; omega
      have h1pos : 1 < M.outBanks := by
        by_contra h1; simp [RAMInput.bankLen_eq, h1] at hlen1; omega
      have hk0 : k < stM.regs (M.outLenReg 0) := by
        simpa [RAMInput.bankLen_eq, h0pos] using hk.trans_eq hlen0.symm
      have hk1 : k < stM.regs (M.outLenReg 1) := by
        simpa [RAMInput.bankLen_eq, h1pos] using hk.trans_eq hlen1.symm
      refine ⟨k, hk, ?_⟩
      rw [hE_mem (M.outBank 0) k, hE_mem (M.outBank 1) k]
      simpa [RAMInput.read_eq, h0pos, h1pos, hk0, hk1] using hpeq
    -- Post-pass: translate `(u, v) ↦ (orig[u], orig[v])` into banks `0, 1`
    let postBody : RAMProg := RAMProg.seqList
      [ .load 26 (.lit b0) (.reg 24)
      , .load 27 (.lit b1) (.reg 24)
      , .load 26 (.lit 23) (.reg 26)
      , .load 27 (.lit 23) (.reg 27)
      , .store (.lit 0) (.reg 24) (.reg 26)
      , .store (.lit 1) (.reg 24) (.reg 27)
      ]
    set stPost0 : RAMState := stE.setReg 25 L
    set WPost := max (max b0 b1) (max (max I.n mF.numV) (max L 30))
    let PostInv : ℕ → RAMState → Prop := fun t s ↦
      s.regs 25 = L ∧
      (∀ k, s.mem b0 k = stE.mem b0 k) ∧ (∀ k, s.mem b1 k = stE.mem b1 k) ∧
      (∀ v, s.mem 23 v = stE.mem 23 v) ∧
      (∀ k < t, s.mem 0 k = mF.orig (stE.mem b0 k) ∧ s.mem 1 k = mF.orig (stE.mem b1 k))
    have hPost := RAMProg.execFor_inv 24 (postBody.exec inp₁) L PostInv (fun _ ↦ 12) WPost
      (fun k hk s hs ↦ by
        rcases hs with ⟨hr25, hm0, hm1, hm23, hdone⟩
        have hpm := hpair_mem k hk
        have hlt := (AdjGraphDB.mem_rpqEvalNat_iff D qTwoA _ _).mp hpm
        have hu_lt : stE.mem b0 k < mF.numV := hlt.1
        have hv_lt : stE.mem b1 k < mF.numV := hlt.2.1
        have ho_u : mF.orig (stE.mem b0 k) < I.n := hmF_wf.2.2.2.1 _ hu_lt
        have ho_v : mF.orig (stE.mem b1 k) < I.n := hmF_wf.2.2.2.1 _ hv_lt
        dsimp [-ne_eq, postBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 26),
          RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 27),
          RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 27),
          RAMState.setReg_regs_ne _ (by decide : (27 : ℕ) ≠ 26),
          hm0, hm1, hm23, hEorig _ hu_lt, hEorig _ hv_lt]
        refine ⟨⟨by simp [hr25],
          fun a ↦ by simp [RAMState.setMem_eq, hb0_ne1, hb0_ne0, hm0],
          fun a ↦ by simp [RAMState.setMem_eq, hb1_ne1, hb1_ne0, hm1],
          fun v ↦ by simp [RAMState.setMem_eq, hm23], fun j hj ↦ ?_⟩,
          by omega, by repeat' first | apply max_le | omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
        · simp [RAMState.setMem_eq, show j ≠ k by omega, hdone j hltj]
        · simp [RAMState.setMem_eq])
      stPost0 ⟨by simp [stPost0], fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ h ↦ by omega⟩
    rcases hpPost : RAMProg.execFor 24 (postBody.exec inp₁) L 0 stPost0 with ⟨stF, sPost, mPost⟩
    rw [hpPost] at hPost; dsimp only at hPost
    rcases hPost with ⟨⟨hF25, _, _, _, hFdone⟩, hsPost, hmPost⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsPost
    -- Full run equation
    have hrun : (sbmmOfRPQEval M).runInit inp₁ =
        (stF, sP + 1 + sE + 1 + 1 + sPost,
          max mP (max 20 (max mE (max L (max L mPost))))) := by
      change (RAMProg.seq sbmmPrep
        (RAMProg.seq (.assign 29 (.lit 20))
          (RAMProg.seq (M.prog.embedSub 40 (.reg 29) tlLenReg (fun b ↦ .reg (tlBankReg b)))
            (RAMProg.seq (.assign 25 (if 0 < M.outBanks then .reg (40 + M.outLenReg 0) else .lit 0))
              (.forRange 24 (.reg 25) postBody))))).exec inp₁ .init = _
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hpP]; dsimp only
      rw [show stP.setReg 29 20 = stS from rfl, hpE]; dsimp only
      have h25_ev : (if 0 < M.outBanks then RAMExpr.reg (40 + M.outLenReg 0) else .lit 0).eval
          inp₁ stE.regs = L := by
        by_cases h0 : 0 < M.outBanks <;> simp [h0] <;> simpa [h0] using hL_eq
      have h25_ops : (if 0 < M.outBanks then RAMExpr.reg (40 + M.outLenReg 0) else .lit 0).ops =
          0 := by split_ifs <;> rfl
      have h25_mv : (if 0 < M.outBanks then RAMExpr.reg (40 + M.outLenReg 0) else .lit 0).maxVal
          inp₁ stE.regs = L := by
        by_cases h0 : 0 < M.outBanks <;> simp [h0] <;> simpa [h0] using hL_eq
      rw [h25_ev, h25_ops, h25_mv]
      rw [show stE.setReg 25 L = stPost0 from rfl, show stPost0.regs 25 = L from by simp [stPost0],
        hpPost]; dsimp only
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only; omega
    have hMtime_eq : M.time inp₂ = 1 + sM := by rw [WordRAM.time_eq, WordRAM.runInit_eq, hpM]
    have htime_le : (sbmmOfRPQEval M).time inp₁ ≤ 3 * M.time inp₂ + 140 * I.totalEntries + 100 := by
      rw [WordRAM.time_eq, hrun]; dsimp only
      have : I.totalEntries = I.listA.length + I.listB.length + I.prodSet.card := rfl
      omega
    refine ⟨?_, ?_, htime_le⟩
    · -- WordBounded
      set R := sbmmOfRPQEval M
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
          simpa [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.runInit_eq, hpM,
            inp₂] using hM_wb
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
          _ ≤ Z ^ R.wExp := hZ_pow_mono _ _ (by dsimp [R, sbmmOfRPQEval]; omega)
      have hmP_Z : mP ≤ Z ^ R.wExp :=
        hmP.trans ((Nat.pow_le_pow_left hZ_geP 2).trans
          (hZ_pow_mono 2 _ (by dsimp [R, sbmmOfRPQEval]; omega)))
      have hb0_Z : b0 ≤ Z ^ R.wExp :=
        (nat_pair_20_le_pow (M.outBank 0) Z hZ4).trans
          (hZ_pow_mono _ _ (by dsimp [R, sbmmOfRPQEval]; omega))
      have hb1_Z : b1 ≤ Z ^ R.wExp :=
        (nat_pair_20_le_pow (M.outBank 1) Z hZ4).trans
          (hZ_pow_mono _ _ (by dsimp [R, sbmmOfRPQEval]; omega))
      have hZ3_Z : Z ^ 3 ≤ Z ^ R.wExp := hZ_pow_mono 3 _ (by dsimp [R, sbmmOfRPQEval]; omega)
      have hn_bd : I.n ≤ inp₁.baseBound := by
        have := (encodeSBMM_reads I).1; rw [← this]; exact inp₁.read_le_baseBound 0 0
      have hlA_bd : I.listA.length ≤ inp₁.baseBound := by
        have := (encodeSBMM_reads I).2.1; rw [← this]; exact inp₁.read_le_baseBound 0 1
      have hlB_bd : I.listB.length ≤ inp₁.baseBound := by
        have := (encodeSBMM_reads I).2.2.1; rw [← this]; exact inp₁.read_le_baseBound 0 2
      have hL_le_Z2 : L ≤ Z ^ 2 := by
        have hL_le : L ≤ I.n * I.n := by
          rw [hL_card]; exact (Finset.card_le_univ _).trans (by simp)
        rw [sq]; exact hL_le.trans (Nat.mul_le_mul (by omega) (by omega))
      have hZ2_Z3 : Z ^ 2 ≤ Z ^ 3 := hZ_pow_mono 2 3 (by omega)
      have h4Z_Z2 : 4 * Z ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z hZ4
      have h30_Z3 : 30 ≤ Z ^ 3 := (by decide : 30 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hZ4 3)
      have hWPost_Z : WPost ≤ Z ^ R.wExp := by
        repeat' first
          | apply max_le | exact hb0_Z | exact hb1_Z
          | exact (hL_le_Z2.trans hZ2_Z3).trans hZ3_Z
          | exact h30_Z3.trans hZ3_Z
          | exact (by omega : I.n ≤ Z ^ 2).trans (hZ2_Z3.trans hZ3_Z)
          | exact (by dsimp only [mF]; omega : mF.numV ≤ Z ^ 2).trans (hZ2_Z3.trans hZ3_Z)
      have hmPost_Z : mPost ≤ Z ^ R.wExp :=
        hmPost.trans (max_le ((hL_le_Z2.trans hZ2_Z3).trans hZ3_Z) hWPost_Z)
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]; dsimp only
      repeat' first
        | apply max_le | exact hmP_Z | exact hmE_Z | exact hmPost_Z
        | exact (hL_le_Z2.trans hZ2_Z3).trans hZ3_Z
        | exact (by decide : 20 ≤ 4 ^ 3).trans ((Nat.pow_le_pow_left hZ4 3).trans hZ3_Z)
    · -- IsSBMMOutput
      rw [IsSBMMOutput_iff, RAMEnumerator.IsPairListOutput_iff, WordRAM.evalRaw_eq, hrun]
      set target := I.prodSet.image fun p ↦ (p.1.val, p.2.val)
      have hcard_target : target.card = L := by
        rw [hL_card]
        refine Finset.card_image_of_injective _ fun p₁ p₂ h ↦ ?_
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      have hread_out : ∀ k < L,
          ((sbmmOfRPQEval M).evalRaw inp₁).read 0 k = mF.orig (stE.mem b0 k) ∧
          ((sbmmOfRPQEval M).evalRaw inp₁).read 1 k = mF.orig (stE.mem b1 k) := by
        intro k hk
        rw [WordRAM.evalRaw_eq, hrun]
        simp only [sbmmOfRPQEval, RAMInput.read_eq, hF25, show (0 : ℕ) < 2 by omega,
          show (1 : ℕ) < 2 by omega, show (1 : ℕ) ≠ 0 by omega, hk, ↓reduceIte, and_self]
        exact hFdone k hk
      have hinj_orig : ∀ p₁ ∈ D.rpqEvalNat qTwoA, ∀ p₂ ∈ D.rpqEvalNat qTwoA,
          (mF.orig p₁.1, mF.orig p₁.2) = (mF.orig p₂.1, mF.orig p₂.2) → p₁ = p₂ := by
        intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        rw [sbmmDB_rpqEvalNat] at h1 h2
        rcases h1 with ⟨⟨i₁, j₁⟩, hp1, rfl, rfl⟩
        rcases h2 with ⟨⟨i₂, j₂⟩, hp2, rfl, rfl⟩
        simp only [SBMMInst.prodSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rcases hp1 with ⟨k₁, hA1, hB1⟩
        rcases hp2 with ⟨k₂, hA2, hB2⟩
        have ho1 := (hmF_wf.2.2.2.2.2.1 i₁.val (hmF_A (i₁, k₁) ((I.hA.2 _).mpr hA1)).1).1
        have ho2 := (hmF_wf.2.2.2.2.2.1 i₂.val (hmF_A (i₂, k₂) ((I.hA.2 _).mpr hA2)).1).1
        have hv1 := (hmF_wf.2.2.2.2.2.2.2.1 j₁.val (hmF_B (k₁, j₁) ((I.hB.2 _).mpr hB1)).2).1
        have hv2 := (hmF_wf.2.2.2.2.2.2.2.1 j₂.val (hmF_B (k₂, j₂) ((I.hB.2 _).mpr hB2)).2).1
        dsimp only [mF] at heq
        simp only [Prod.mk.injEq, ho1, ho2, hv1, hv2] at heq
        dsimp only; rw [heq.1, heq.2]
      refine ⟨by simp [sbmmOfRPQEval, hF25, hcard_target],
        by simp [sbmmOfRPQEval, hF25, hcard_target],
        fun k₁ hk₁ k₂ hk₂ hne heq ↦ ?_, fun p ↦ ⟨fun hp ↦ ?_, fun ⟨k, hk, hkeq⟩ ↦ ?_⟩⟩
      · rw [hcard_target] at hk₁ hk₂
        have hrd1 := hFdone k₁ hk₁; have hrd2 := hFdone k₂ hk₂
        simp only [sbmmOfRPQEval, RAMInput.read_eq, hF25, show (0 : ℕ) < 2 by omega,
          show (1 : ℕ) < 2 by omega, show (1 : ℕ) ≠ 0 by omega, hk₁, hk₂, ↓reduceIte,
          and_self, hrd1.1, hrd1.2, hrd2.1, hrd2.2] at heq
        exact hne (hpair_nodup k₁ hk₁ k₂ hk₂
          (hinj_orig _ (hpair_mem k₁ hk₁) _ (hpair_mem k₂ hk₂) heq))
      · dsimp only [target] at hp; rw [← sbmmDB_eval_image_orig I] at hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        obtain ⟨k, hk, hkeq⟩ := hpair_cov q hq
        refine ⟨k, hcard_target ▸ hk, ?_⟩
        have hrd := hFdone k hk
        simp only [sbmmOfRPQEval, RAMInput.read_eq, hF25, show (0 : ℕ) < 2 by omega,
          show (1 : ℕ) < 2 by omega, show (1 : ℕ) ≠ 0 by omega, hk, ↓reduceIte, and_self,
          hrd.1, hrd.2]
        rw [← hkeq]
      · rw [hcard_target] at hk
        have hmem := hpair_mem k hk
        have hrd := hFdone k hk
        simp only [sbmmOfRPQEval, RAMInput.read_eq, hF25, show (0 : ℕ) < 2 by omega,
          show (1 : ℕ) < 2 by omega, show (1 : ℕ) ≠ 0 by omega, hk, ↓reduceIte, and_self,
          hrd.1, hrd.2] at hkeq
        dsimp only [target]; rw [← hkeq, ← sbmmDB_eval_image_orig I]
        exact Finset.mem_image.mpr ⟨(stE.mem b0 k, stE.mem b1 k), hmem, rfl⟩
  exact ⟨fun I ↦ ⟨(hcore I).1, (hcore I).2.1⟩, fun I ↦ (hcore I).2.2⟩

/-- **Lemma 5.11** (`SBMMLowerBoundEvalLemma`): If `RPQ-Eval` can be solved in time
`O((|q(D)| + |D|)^ω f(|q|))` for some `f : ℕ → ℝ` and `ω ≥ 1`, then `SBMM` can be solved in time
`O(m^ω)` where `m = |A| + |B| + |A × B|`. -/
theorem sbmmLowerBoundEvalLemma (M : WordRAM) (ω : ℝ) (hω : 1 ≤ ω) (f : ℕ → ℝ)
    (hM : M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQEvalOutput)
    (hTime : M.RunsInTime (encodeDBQuery (Sym := Fin 1))
      (fun p ↦ (((p.1.rpqEvalNat p.2).card : ℝ) + (p.1.toGraphDB.graph.size : ℝ)) ^ ω *
        f p.2.size)) :
    (sbmmOfRPQEval M).Computes encodeSBMM IsSBMMOutput ∧
    (sbmmOfRPQEval M).RunsInTime encodeSBMM (fun I ↦ (I.totalEntries : ℝ) ^ ω) := by
  obtain ⟨hComp, hStep⟩ := sbmmOfRPQEval_spec M hM
  obtain ⟨C, hC_pos, hC⟩ := hTime
  refine ⟨hComp, 3 * C * (3 : ℝ) ^ ω * max 1 (f qTwoA.size) + 240, by positivity, fun I ↦ ?_⟩
  have h1 : ((sbmmOfRPQEval M).time (encodeSBMM I) : ℝ) ≤
      3 * (M.time (encodeDBQuery (sbmmDB I, qTwoA)) : ℝ) +
        140 * (I.totalEntries : ℝ) + 100 := by
    exact_mod_cast hStep I
  have hM' := hC (sbmmDB I, qTwoA)
  set m : ℝ := (I.totalEntries : ℝ)
  set S : ℝ := max 1 (m ^ ω)
  have h1S : 1 ≤ S := le_max_left _ _
  have hpowS : m ^ ω ≤ S := le_max_right _ _
  have h3w_ge : (1 : ℝ) ≤ (3 : ℝ) ^ ω := Real.one_le_rpow (by norm_num) (by linarith)
  have hf_ge : (1 : ℝ) ≤ max 1 (f qTwoA.size) := le_max_left _ _
  have hsum_le : (((sbmmDB I).rpqEvalNat qTwoA).card : ℝ) +
      ((sbmmDB I).toGraphDB.graph.size : ℝ) ≤ 3 * m := by
    have hcard : ((sbmmDB I).rpqEvalNat qTwoA).card = I.prodSet.card := sbmmDB_eval_card I
    have hsz : (sbmmDB I).toGraphDB.graph.size ≤ 3 * (I.listA.length + I.listB.length) :=
      sbmmDB_size_le I
    have htot : I.totalEntries = I.listA.length + I.listB.length + I.prodSet.card := rfl
    have hnat : ((sbmmDB I).rpqEvalNat qTwoA).card + (sbmmDB I).toGraphDB.graph.size ≤
        3 * I.totalEntries := by omega
    dsimp only [m]; exact_mod_cast hnat
  have hM_rhs : max 1 (((((sbmmDB I).rpqEvalNat qTwoA).card : ℝ) +
      ((sbmmDB I).toGraphDB.graph.size : ℝ)) ^ ω * f qTwoA.size) ≤
      (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * S := by
    apply max_le
    · nlinarith [mul_le_mul h3w_ge hf_ge (by positivity) (by positivity)]
    · have hpow : ((((sbmmDB I).rpqEvalNat qTwoA).card : ℝ) +
          ((sbmmDB I).toGraphDB.graph.size : ℝ)) ^ ω ≤ (3 : ℝ) ^ ω * m ^ ω := by
        calc ((((sbmmDB I).rpqEvalNat qTwoA).card : ℝ) +
              ((sbmmDB I).toGraphDB.graph.size : ℝ)) ^ ω
            ≤ (3 * m) ^ ω := Real.rpow_le_rpow (by positivity) hsum_le (by linarith)
          _ = (3 : ℝ) ^ ω * m ^ ω := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
      calc ((((sbmmDB I).rpqEvalNat qTwoA).card : ℝ) +
            ((sbmmDB I).toGraphDB.graph.size : ℝ)) ^ ω * f qTwoA.size
          ≤ ((((sbmmDB I).rpqEvalNat qTwoA).card : ℝ) +
              ((sbmmDB I).toGraphDB.graph.size : ℝ)) ^ ω * max 1 (f qTwoA.size) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ ≤ (3 : ℝ) ^ ω * m ^ ω * max 1 (f qTwoA.size) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * m ^ ω := by ring
        _ ≤ (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * S :=
            mul_le_mul_of_nonneg_left hpowS (by positivity)
  have hm_S : m ≤ S := by
    by_cases hm0 : I.totalEntries = 0
    · simp [m, hm0]; linarith
    · have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Nat.pos_of_ne_zero hm0
      calc m = m ^ (1 : ℝ) := (Real.rpow_one m).symm
        _ ≤ m ^ ω := Real.rpow_le_rpow_of_exponent_le hm1 hω
        _ ≤ S := hpowS
  have h3C : 3 * (M.time (encodeDBQuery (sbmmDB I, qTwoA)) : ℝ) ≤
      3 * C * (3 : ℝ) ^ ω * max 1 (f qTwoA.size) * S := by
    have := mul_le_mul_of_nonneg_left hM_rhs (by positivity : (0 : ℝ) ≤ 3 * C)
    nlinarith
  nlinarith

/-- **Theorem 5.12** (`SBMMLowerBoundEvalTheorem`): If `RPQ-Eval` can be solved in time
`O((|q(D)| + |D|) f(|q|))` for some `f : ℕ → ℝ`, then `SBMMHypothesis` fails. -/
theorem sbmmLowerBoundEvalTheorem (f : ℕ → ℝ)
    (hAlg : ∃ M : WordRAM,
      M.Computes (encodeDBQuery (Sym := Fin 1)) IsRPQEvalOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Fin 1))
        (fun p ↦ (((p.1.rpqEvalNat p.2).card : ℝ) + (p.1.toGraphDB.graph.size : ℝ)) *
          f p.2.size)) :
    ¬ SBMMHypothesis := by
  intro hHyp
  rcases hAlg with ⟨M, hM, hT⟩
  have hT1 : M.RunsInTime (encodeDBQuery (Sym := Fin 1))
      (fun p ↦ (((p.1.rpqEvalNat p.2).card : ℝ) + (p.1.toGraphDB.graph.size : ℝ)) ^ (1 : ℝ) *
        f p.2.size) := by
    simpa [Real.rpow_one] using hT
  obtain ⟨hComp, hRun⟩ := sbmmLowerBoundEvalLemma M 1 le_rfl f hM hT1
  apply hHyp
  refine ⟨sbmmOfRPQEval M, hComp, ?_⟩
  simpa [Real.rpow_one] using hRun

end

end Papers.arxiv_2101_01945

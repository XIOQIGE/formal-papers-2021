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

public import Papers.arxiv_2101_01945.FineGrained

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Williams–Williams Equivalence between `BMM` and `Triangle`

Formalizes the subcubic equivalence between Boolean Matrix Multiplication and Triangle Detection
(Williams & Williams 2010, cited in Section 4 of Casel & Schmid):
- `triangleOfBMM` and `triangleOfBMM_spec`: `O(n² + T_BMM(n))` Word-RAM reduction `BMM → Triangle`.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Word-RAM reduction `BMM → Triangle`: given any `M : WordRAM` computing `BMM`, compute
`A² = G.adj × G.adj` via `M` and scan all `n²` entries `(i, j)` for `G.adj[i, j] ∧ A²[i, j]`. -/
@[expose] def triangleOfBMM (M : WordRAM) : WordRAM where
  wExp := max (2 * M.wExp * 3 + 4) (Nat.pair 20 (M.outBank 0) + 1)
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 12
  outBank := fun _ ↦ 12
  prog := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .assign 1 (.binOp .mul (.reg 0) (.reg 0))
    , .assign 2 (.lit 1)
    , .assign 14 (.lit 0)
    , .store (.lit 10) (.lit 0) (.reg 0)
    , .forRange 3 (.reg 1)
        (RAMProg.seqList
          [ .readIn 4 1 (.reg 3)
          , .store (.lit 11) (.reg 3) (.reg 4)
          ])
    , .assign 5 (.lit 10)
    , .assign 6 (.lit 11)
    , .assign 13 (.lit 13)
    , .assign 7 (.lit 20)
    , M.prog.embedSub 15 (.reg 7)
        (fun b ↦ if b = 0 then 2 else if b = 1 ∨ b = 2 then 1 else 14)
        (fun b ↦ .reg (if b = 0 then 5 else if b = 1 ∨ b = 2 then 6 else 13))
    , .assign 8 (.lit 0)
    , .forRange 3 (.reg 1)
        (RAMProg.seqList
          [ .load 9 (.lit 11) (.reg 3)
          , .load 10 (.lit (Nat.pair 20 (M.outBank 0))) (.reg 3)
          , .ite (.binOp .mul (.reg 9) (.reg 10)) (.assign 8 (.lit 1)) .skip
          ])
    , .store (.lit 12) (.lit 0) (.reg 8)
    , .assign 12 (.lit 1)
    ]

/-- Correctness and `O(n² + T_BMM(n))` running time of `triangleOfBMM`. -/
theorem triangleOfBMM_spec (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput) :
    (triangleOfBMM M).Decides encodeTriangle TriangleInst.HasTriangle ∧
    ∀ G : TriangleInst,
      (triangleOfBMM M).time (encodeTriangle G) ≤
        3 * M.time (encodeBMM ⟨G.n, G.adj, G.adj⟩) + 16 * G.n * G.n + 30 := by
  have hmain : ∀ G : TriangleInst,
      (triangleOfBMM M).WordBounded (encodeTriangle G) ∧
      ((triangleOfBMM M).evalRaw (encodeTriangle G)).bankLen 0 = 1 ∧
      (((triangleOfBMM M).evalRaw (encodeTriangle G)).read 0 0 = 1 ↔ G.HasTriangle) ∧
      (triangleOfBMM M).time (encodeTriangle G) ≤
        3 * M.time (encodeBMM ⟨G.n, G.adj, G.adj⟩) + 16 * G.n * G.n + 30 := by
    intro G
    set inp := encodeTriangle G
    set I : BMMInst := ⟨G.n, G.adj, G.adj⟩
    set inpB := encodeBMM I
    set n := G.n
    set B := max (n * n + 2) (max n 20)
    have hB20 : 20 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hBn : n ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hBnn : n * n + 2 ≤ B := le_max_left _ _
    have hcopy_read : ∀ idx < n * n, inp.read 1 idx = inpB.read 1 idx ∧
        inp.read 1 idx = inpB.read 2 idx ∧ inp.read 1 idx ≤ 1 := by
      intro idx hidx
      have hn : 0 < G.n := Nat.pos_of_ne_zero (by intro h0; simp [n, h0] at hidx)
      let i : Fin G.n := ⟨idx / G.n, Nat.div_lt_of_lt_mul hidx⟩
      let j : Fin G.n := ⟨idx % G.n, Nat.mod_lt idx hn⟩
      have hidx_eq : i.val * G.n + j.val = idx := by
        dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx G.n
      rw [← hidx_eq]
      have hT := encodeTriangle_read_adj G i j
      have hA := encodeBMM_read_A I i j
      have hB := encodeBMM_read_B I i j
      dsimp only [inp, inpB] at *
      rw [hT, hA, hB]
      dsimp only [I]
      split_ifs <;> omega
    -- Phase 1: copy G.adj into bank 11
    let copyBody : RAMProg := RAMProg.seqList
      [.readIn 4 1 (.reg 3), .store (.lit 11) (.reg 3) (.reg 4)]
    set st0 : RAMState :=
      (((((RAMState.init.setReg 0 n).setReg 1 (n * n)).setReg 2 1).setReg 14 0).setMem 10 0 n)
    let InvC : ℕ → RAMState → Prop := fun k s ↦
      s.regs 0 = n ∧ s.regs 1 = n * n ∧ s.regs 2 = 1 ∧ s.regs 14 = 0 ∧
      (∀ r ≥ 15, s.regs r = 0) ∧
      s.mem 10 0 = n ∧ (∀ a > 0, s.mem 10 a = 0) ∧
      (∀ a < k, s.mem 11 a = inp.read 1 a) ∧ (∀ a ≥ k, s.mem 11 a = 0) ∧
      (∀ b, b ≠ 10 → b ≠ 11 → ∀ a, s.mem b a = 0)
    have hcp := RAMProg.execFor_inv 3 (copyBody.exec inp) (n * n) InvC (fun _ ↦ 4) B
      (fun idx hidx s hs ↦ by
        rcases hs with ⟨h0, h1, h2, h14, hr15, hm10, hm10o, hm11, hm11o, hmo⟩
        have hle := (hcopy_read idx hidx).2.2
        dsimp [-ne_eq, InvC, copyBody, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 4), h0, h1, h2, h14]
        refine ⟨⟨trivial, trivial, trivial, trivial, fun r hr ↦ by
          rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 4),
            RAMState.setReg_regs_ne _ (by omega : r ≠ 3)]; exact hr15 r hr,
          by simp [RAMState.setMem_eq, hm10],
          fun a ha ↦ by simp [RAMState.setMem_eq, hm10o a ha],
          fun a ha ↦ ?_,
          fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ idx by omega, hm11o a (by omega)],
          fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb2, hmo b hb1 hb2 a]⟩,
          by omega, by repeat first | apply max_le | omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · simp [RAMState.setMem_eq, show a ≠ idx by omega, hm11 a hlt]
        · subst heq; simp [RAMState.setMem_eq])
      st0 ⟨by simp [st0], by simp [st0], by simp [st0], by simp [st0],
        fun r hr ↦ by simp [st0, RAMState.setReg_regs_ne _ (by omega : r ≠ 14),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 2),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 1),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 0)],
        by simp [st0, RAMState.setMem_eq],
        fun a ha ↦ by simp [st0, RAMState.setMem_eq, show a ≠ 0 by omega],
        fun _ h ↦ by omega, fun a _ ↦ by simp [st0, RAMState.setMem_eq],
        fun b hb1 _ a ↦ by simp [st0, RAMState.setMem_eq, hb1]⟩
    rcases hrcp : RAMProg.execFor 3 (copyBody.exec inp) (n * n) 0 st0 with ⟨stC, sC, mC⟩
    rw [hrcp] at hcp; dsimp only at hcp
    rcases hcp with ⟨⟨hC0, hC1, hC2, hC14, hCr15, hCm10, hCm10o, hCm11, hCm11o, hCmo⟩, hsC, hmC⟩
    -- Phase 2: embed M.prog
    set stS := (((stC.setReg 5 10).setReg 6 11).setReg 13 13).setReg 7 20
    let lenR : ℕ → ℕ := fun b ↦ if b = 0 then 2 else if b = 1 ∨ b = 2 then 1 else 14
    let bankR : ℕ → ℕ := fun b ↦ if b = 0 then 5 else if b = 1 ∨ b = 2 then 6 else 13
    have hS_regs : ∀ r, stS.regs (15 + r) = RAMState.init.regs r := fun r ↦ by
      simp only [stS, RAMState.setReg_regs_ne _ (by omega : 15 + r ≠ 7),
        RAMState.setReg_regs_ne _ (by omega : 15 + r ≠ 13),
        RAMState.setReg_regs_ne _ (by omega : 15 + r ≠ 6),
        RAMState.setReg_regs_ne _ (by omega : 15 + r ≠ 5)]
      exact hCr15 (15 + r) (by omega)
    have hS_mem : ∀ b a, stS.mem (Nat.pair (stS.regs 7) b) a = RAMState.init.mem b a :=
      fun b a ↦ by
        have hge : 400 ≤ Nat.pair 20 b := nat_pair_ge_sq_left 20 b
        simp only [stS, RAMState.setReg_regs_self, RAMState.setReg_mem]
        exact hCmo (Nat.pair 20 b) (by omega) (by omega) a
    have hS_len : ∀ b, stS.regs (lenR b) = inpB.bankLen b := fun b ↦ by
      by_cases hb0 : b = 0
      · subst hb0; simp [lenR, stS, hC2, inpB, encodeBMM_eq]
      · by_cases hb12 : b = 1 ∨ b = 2
        · have hb3 : b < 3 := by omega
          simp [lenR, hb0, hb12, stS, hC1, inpB, encodeBMM_eq, hb3, I, n]
        · have hb3 : ¬ b < 3 := by omega
          simp [lenR, hb0, hb12, stS, hC14, inpB, encodeBMM_eq, RAMInput.bankLen_eq, hb3]
    have hS_data : ∀ b a, stS.mem (stS.regs (bankR b)) a = inpB.read b a := fun b a ↦ by
      by_cases hb0 : b = 0
      · subst hb0
        simp only [bankR, ↓reduceIte, stS, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6), RAMState.setReg_regs_self]
        by_cases ha : a = 0
        · subst ha; rw [hCm10, encodeBMM_read_0]
        · rw [hCm10o a (by omega)]; simp [inpB, encodeBMM_eq, RAMInput.read_eq, ha]
      · by_cases hb12 : b = 1 ∨ b = 2
        · simp only [bankR, hb0, hb12, ↓reduceIte, stS, RAMState.setReg_mem,
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13), RAMState.setReg_regs_self]
          by_cases ha : a < n * n
          · rw [hCm11 a ha]
            rcases hb12 with rfl | rfl
            · exact (hcopy_read a ha).1
            · exact (hcopy_read a ha).2.1
          · rw [hCm11o a (by omega)]
            simp [inpB, encodeBMM_eq, RAMInput.read_eq, hb0, ha, I, n]
        · have hb3 : ¬ b < 3 := by omega
          simp only [bankR, hb0, hb12, ↓reduceIte, stS, RAMState.setReg_mem,
            RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 7), RAMState.setReg_regs_self]
          rw [hCmo 13 (by omega) (by omega) a]
          simp [inpB, encodeBMM_eq, RAMInput.read_eq, hb3]
    have hS_disj : ∀ b b', stS.regs (bankR b) ≠ Nat.pair (stS.regs 7) b' := fun b b' ↦ by
      have hge : 400 ≤ Nat.pair 20 b' := nat_pair_ge_sq_left 20 b'
      have hval : stS.regs (bankR b) ≤ 13 := by
        dsimp only [bankR]; split_ifs <;> simp [stS]
      simp only [stS, RAMState.setReg_regs_self] at hval ⊢
      omega
    have hS_bd : ∀ b, stS.regs (bankR b) ≤ stS.regs 7 + inpB.baseBound := fun b ↦ by
      have hval : stS.regs (bankR b) ≤ 13 := by dsimp only [bankR]; split_ifs <;> simp [stS]
      have h7 : stS.regs 7 = 20 := by simp [stS]
      omega
    have hsim := RAMProg.exec_embedSub M.prog 15 7 (by omega) lenR
      (fun b ↦ by dsimp only [lenR]; split_ifs <;> omega)
      bankR (fun b ↦ by dsimp only [bankR]; split_ifs <;> omega)
      inpB inp .init stS hS_regs hS_mem hS_len hS_data hS_disj hS_bd
    have hge := RAMProg.embedSub_steps_ge M.prog 15 7 (by omega) lenR
      (fun b ↦ by dsimp only [lenR]; split_ifs <;> omega)
      bankR (fun b ↦ by dsimp only [bankR]; split_ifs <;> omega)
      inpB inp .init stS hS_regs hS_mem hS_len hS_data hS_disj hS_bd
    rcases hpM : M.prog.exec inpB .init with ⟨stM, sM, mM⟩
    rcases hpE : (M.prog.embedSub 15 (.reg 7) lenR (fun b ↦ .reg (bankR b))).exec inp stS with
      ⟨stE, sE, mE⟩
    dsimp only at hsim
    rw [hpM, hpE, show stS.regs 7 = 20 from by simp [stS]] at hsim
    rw [hpM, hpE] at hge
    dsimp only at hsim hge
    rcases hsim with ⟨_, hE_lt, hE_mem, hE_oth, hsE_le, hmE_le⟩
    have hM_spec := hM I
    have hM_wb : M.WordBounded inpB := hM_spec.1
    have hM_out : IsBMMOutput I (M.evalRaw inpB) := hM_spec.2
    have hM_entry : ∀ i j : Fin n,
        (stM.mem (M.outBank 0) (i.val * n + j.val) ≠ 0) ↔ I.prodProp i j := by
      intro i j
      have hij : i.val * n + j.val < n * n := by
        calc i.val * n + j.val < i.val * n + n := by omega
          _ = (i.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
      have h0lt : 0 < M.outBanks := by
        by_contra h0
        have h0' : M.outBanks = 0 := by omega
        have hlen := hM_out.1
        simp [WordRAM.evalRaw_eq, RAMInput.bankLen_eq, h0', I] at hlen
        have hn0 : n = 0 := by nlinarith
        exact Fin.elim0 (hn0 ▸ i)
      have hM_len0 : stM.regs (M.outLenReg 0) = n * n := by
        have h1 := hM_out.1
        simpa [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM, RAMInput.bankLen_eq, h0lt] using h1
      have h2 := hM_out.2 i j
      have hIn : I.n = n := rfl
      simpa [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM, RAMInput.read_eq, hM_len0, hIn, hij,
        h0lt] using h2
    -- Phase 3: scan all idx < n * n for G.adj[idx] * A²[idx] ≠ 0
    set outB := Nat.pair 20 (M.outBank 0)
    have hE_m11 : ∀ a < n * n, stE.mem 11 a = inp.read 1 a := fun a ha ↦ by
      rw [hE_oth 11 a (fun b' ↦ nat_pair_ne_of_lt_sq (by omega : 11 < 20 * 20))]
      simpa [stS] using hCm11 a ha
    have hE_mout : ∀ a, stE.mem outB a = stM.mem (M.outBank 0) a := fun a ↦ hE_mem (M.outBank 0) a
    have hE_r1 : stE.regs 1 = n * n := (hE_lt 1 (by omega)).trans (by simp [stS, hC1])
    have hM_cell_le : ∀ a, stM.mem (M.outBank 0) a ≤ mM := fun a ↦ by
      have h := M.mem_le_maxWord inpB (M.outBank 0) a
      simpa [WordRAM.runInit_eq, WordRAM.maxWord_eq, hpM] using h
    set Bscan := max (max B outB) mM
    let scanBody : RAMProg := RAMProg.seqList
      [ .load 9 (.lit 11) (.reg 3)
      , .load 10 (.lit outB) (.reg 3)
      , .ite (.binOp .mul (.reg 9) (.reg 10)) (.assign 8 (.lit 1)) .skip
      ]
    let InvS : ℕ → RAMState → Prop := fun k s ↦
      s.mem = stE.mem ∧ s.regs 8 ≤ 1 ∧
      (s.regs 8 = 1 ↔ ∃ (i j : Fin n), i.val * n + j.val < k ∧
        G.adj i j = true ∧ I.prodProp i j)
    have hscan := RAMProg.execFor_inv 3 (scanBody.exec inp) (n * n) InvS (fun _ ↦ 10) Bscan
      (fun idx hidx s hs ↦ by
        rcases hs with ⟨hsm, hs8b, hs8⟩
        have hn_pos : 0 < n := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hidx)
        let i0 : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul hidx⟩
        let j0 : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
        have hidx_eq : i0.val * n + j0.val = idx := by
          dsimp only [i0, j0]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
        have h11_val : s.mem 11 idx = if G.adj i0 j0 then 1 else 0 := by
          rw [hsm, hE_m11 idx hidx, ← hidx_eq, encodeTriangle_read_adj]
        have hout_val : s.mem outB idx = stM.mem (M.outBank 0) idx := by
          rw [hsm, hE_mout]
        have hcell_le : stM.mem (M.outBank 0) idx ≤ mM := hM_cell_le idx
        have hB_le : B ≤ Bscan := (le_max_left _ _).trans (le_max_left _ _)
        have houtB_le : outB ≤ Bscan := (le_max_right _ _).trans (le_max_left _ _)
        have hmM_le : mM ≤ Bscan := le_max_right _ _
        dsimp [-ne_eq, InvS, scanBody, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 9),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
          h11_val, hout_val]
        cases hGij : G.adj i0 j0
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, ne_eq, not_true_eq_false,
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 10),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 3)]
          refine ⟨⟨hsm, hs8b, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
          rw [hs8]
          constructor
          · rintro ⟨i, j, hij, h1, h2⟩; exact ⟨i, j, by omega, h1, h2⟩
          · rintro ⟨i, j, hij, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
            · exact ⟨i, j, hlt, h1, h2⟩
            · have hi_eq : i = i0 := Fin.ext (by
                have := congrArg (· / n) heq
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.isLt,
                  Nat.zero_add] at this
                exact this)
              have hj_eq : j = j0 := Fin.ext (by
                have := congrArg (· % n) heq
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt] at this
                exact this)
              subst hi_eq hj_eq; simp [hGij] at h1
        · simp only [↓reduceIte, Nat.one_mul]
          by_cases hzero : stM.mem (M.outBank 0) idx = 0
          · have hnprod : ¬ I.prodProp i0 j0 := fun hp ↦
              ((hM_entry i0 j0).mpr hp) (by rwa [hidx_eq])
            simp only [hzero, ne_eq, not_true_eq_false, ↓reduceIte, RAMState.setReg_mem,
              RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
              RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 3)]
            refine ⟨⟨hsm, hs8b, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
            rw [hs8]
            constructor
            · rintro ⟨i, j, hij, h1, h2⟩; exact ⟨i, j, by omega, h1, h2⟩
            · rintro ⟨i, j, hij, h1, h2⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
              · exact ⟨i, j, hlt, h1, h2⟩
              · have hi_eq : i = i0 := Fin.ext (by
                  have := congrArg (· / n) heq
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.isLt,
                    Nat.zero_add] at this
                  exact this)
                have hj_eq : j = j0 := Fin.ext (by
                  have := congrArg (· % n) heq
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt] at this
                  exact this)
                subst hi_eq hj_eq; exact absurd h2 hnprod
          · have hprod : I.prodProp i0 j0 := (hM_entry i0 j0).mp (by rwa [hidx_eq])
            simp only [ne_eq, hzero, not_false_eq_true, ↓reduceIte, RAMState.setReg_regs_self,
              RAMState.setReg_mem]
            refine ⟨⟨hsm, le_rfl, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
            exact ⟨fun _ ↦ ⟨i0, j0, by omega, hGij, hprod⟩, fun _ ↦ trivial⟩)
      (stE.setReg 8 0) ⟨by simp, by simp, by simp⟩
    rcases hrsc : RAMProg.execFor 3 (scanBody.exec inp) (n * n) 0 (stE.setReg 8 0) with
      ⟨stSc, sSc, mSc⟩
    rw [hrsc] at hscan; dsimp only at hscan
    rcases hscan with ⟨⟨_, hSc8b, hSc8⟩, hsSc, hmSc⟩
    set stF := (stSc.setMem 12 0 (stSc.regs 8)).setReg 12 1
    have hrun : (triangleOfBMM M).runInit inp =
        (stF, 15 + sC + sE + sSc,
          max (max 0 n) (max (max (n * n) (max n n)) (max 1 (max 0
            (max (max 10 (max 0 n)) (max (max (n * n) mC)
              (max 10 (max 11 (max 13 (max 20 (max mE
                (max 0 (max (max (n * n) mSc)
                  (max (max 12 (max 0 (stSc.regs 8))) 1)))))))))))))) := by
      have hp1 : (RAMProg.seq (.readIn 0 0 (.lit 0))
          (RAMProg.seq (.assign 1 (.binOp .mul (.reg 0) (.reg 0)))
            (RAMProg.seq (.assign 2 (.lit 1))
              (RAMProg.seq (.assign 14 (.lit 0))
                (.store (.lit 10) (.lit 0) (.reg 0)))))).exec inp .init =
          (st0, 6, max (max 0 n) (max (max (n * n) (max n n))
            (max 1 (max 0 (max 10 (max 0 n)))))) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [show inp.read 0 0 = n from encodeTriangle_read_0 G]
        simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 14),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1), RAMState.setReg_regs_self]
        rfl
      have hp2 : (RAMProg.forRange 3 (.reg 1) copyBody).exec inp st0 =
          (stC, 1 + sC, max (n * n) mC) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [show st0.regs 1 = n * n from by simp [st0], hrcp]
      have hp3 : (RAMProg.seq (.assign 5 (.lit 10))
          (RAMProg.seq (.assign 6 (.lit 11))
            (RAMProg.seq (.assign 13 (.lit 13))
              (.assign 7 (.lit 20))))).exec inp stC =
          (stS, 4, max 10 (max 11 (max 13 20))) := by
        rfl
      have hp4 : (RAMProg.forRange 3 (.reg 1) scanBody).exec inp (stE.setReg 8 0) =
          (stSc, 1 + sSc, max (n * n) mSc) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [show (stE.setReg 8 0).regs 1 = n * n from by simp [hE_r1], hrsc]
      have hp5 : (RAMProg.seq (.store (.lit 12) (.lit 0) (.reg 8))
          (.assign 12 (.lit 1))).exec inp stSc =
          (stF, 2, max (max 12 (max 0 (stSc.regs 8))) 1) := by
        rfl
      have hseq_app : ∀ (l₁ l₂ : List RAMProg) (s : RAMState),
          (RAMProg.seqList (l₁ ++ l₂)).exec inp s =
            let r1 := (RAMProg.seqList l₁).exec inp s
            let r2 := (RAMProg.seqList l₂).exec inp r1.1
            (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
        intro l₁ l₂ s
        induction l₁ generalizing s with
        | nil => simp
        | cons hd tl ih =>
          cases tl with
          | nil =>
            cases l₂ with
            | nil => simp
            | cons b bs => simp only [List.singleton_append,
                           RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
                           RAMProg.exec_seq]
          | cons a as =>
            simp only [List.cons_append,
              RAMProg.seqList_cons_cons,
              RAMProg.exec_seq]
            rw [← List.cons_append, ih]
            dsimp only
            refine Prod.ext rfl
              (Prod.ext (by dsimp only; simp only [Nat.add_assoc])
                (by dsimp only; simp only [max_assoc]))
      let k1 : List RAMProg :=
        [ .readIn 0 0 (.lit 0), .assign 1 (.binOp .mul (.reg 0) (.reg 0))
        , .assign 2 (.lit 1), .assign 14 (.lit 0), .store (.lit 10) (.lit 0) (.reg 0) ]
      let k2 : List RAMProg := [.forRange 3 (.reg 1) copyBody]
      let k3 : List RAMProg :=
        [.assign 5 (.lit 10), .assign 6 (.lit 11), .assign 13 (.lit 13), .assign 7 (.lit 20)]
      let k4 : List RAMProg := [M.prog.embedSub 15 (.reg 7) lenR (fun b ↦ .reg (bankR b))]
      let k5 : List RAMProg := [.assign 8 (.lit 0)]
      let k6 : List RAMProg := [.forRange 3 (.reg 1) scanBody]
      let k7 : List RAMProg := [.store (.lit 12) (.lit 0) (.reg 8), .assign 12 (.lit 1)]
      have hsp : (triangleOfBMM M).prog =
          RAMProg.seqList (k1 ++ (k2 ++ (k3 ++ (k4 ++ (k5 ++ (k6 ++ k7)))))) := rfl
      rw [WordRAM.runInit_eq, hsp]
      rw [hseq_app, show (RAMProg.seqList k1).exec inp .init = _ from hp1]; dsimp only
      rw [hseq_app, show (RAMProg.seqList k2).exec inp st0 = _ from hp2]; dsimp only
      rw [hseq_app, show (RAMProg.seqList k3).exec inp stC = _ from hp3]; dsimp only
      rw [hseq_app, show (RAMProg.seqList k4).exec inp stS = _ from hpE]; dsimp only
      rw [hseq_app, show (RAMProg.seqList k5).exec inp stE = (stE.setReg 8 0, 1, 0) from rfl]
      dsimp only
      rw [hseq_app, show (RAMProg.seqList k6).exec inp (stE.setReg 8 0) = _ from hp4]; dsimp only
      rw [show (RAMProg.seqList k7).exec inp stSc = _ from hp5]; dsimp only
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
      dsimp only
      simp only [max_assoc]
    have htime_eq : (triangleOfBMM M).time inp = 1 + (15 + sC + sE + sSc) := by
      rw [WordRAM.time_eq, hrun]
    have hMtime_eq : M.time inpB = 1 + sM := by rw [WordRAM.time_eq, WordRAM.runInit_eq, hpM]
    have hsC_le : sC ≤ 5 * (n * n) := by
      have h1 : (Finset.range (n * n)).sum (fun _ ↦ 4) = 4 * (n * n) := by simp; ring
      omega
    have hsSc_le : sSc ≤ 11 * (n * n) := by
      have h1 : (Finset.range (n * n)).sum (fun _ ↦ 10) = 10 * (n * n) := by simp; ring
      omega
    have htime_le : (triangleOfBMM M).time inp ≤ 3 * M.time inpB + 16 * n * n + 30 := by
      have : 16 * (n * n) = 16 * n * n := by ring
      omega
    refine ⟨?_, ?_, ?_, htime_le⟩
    · -- WordBounded
      set Z := inp.baseBound + (triangleOfBMM M).time inp + 2
      have hZ4 : 4 ≤ Z := by
        have := inp.two_le_baseBound; have := (triangleOfBMM M).one_le_time inp; omega
      have hpow_mono : ∀ a b, a ≤ b → Z ^ a ≤ Z ^ b := fun a b hab ↦
        Nat.pow_le_pow_right (by omega) hab
      have hnn_b : n * n ≤ inp.baseBound := by
        have hlen1 : inp.bankLen 1 = n * n := by simp [inp, encodeTriangle_eq,
          n]
        rw [← hlen1]; exact inp.bankLen_le_baseBound 1
      have hn_b : n ≤ inp.baseBound := by
        have h0 : inp.read 0 0 = n := encodeTriangle_read_0 G
        rw [← h0]; exact inp.read_le_baseBound 0 0
      have hinpB_tot : inpB.totalWords = 1 + 2 * (n * n) := by
        simp [RAMInput.totalWords_eq, inpB, encodeBMM_eq, Finset.sum_range_succ, I, n]; ring
      have hinpB_max : inpB.maxWord ≤ max n 1 := by
        apply Finset.sup_le; intro b _
        apply Finset.sup_le; intro a _
        simp only [inpB, encodeBMM_eq, I, n]
        split_ifs <;> omega
      have hinpB_bd : inpB.baseBound ≤ 4 * Z := by
        simp only [RAMInput.baseBound_eq, hinpB_tot]
        have : inpB.maxWord ≤ Z := hinpB_max.trans (max_le (by omega) (by omega))
        omega
      have hM_arg : inpB.baseBound + M.time inpB + 2 ≤ Z ^ 3 := by
        have : M.time inpB ≤ Z := by omega
        have h6 : inpB.baseBound + M.time inpB + 2 ≤ 6 * Z := by omega
        have h16 : 16 * Z ≤ Z ^ 3 := by
          have : 16 ≤ Z * Z := by clear * - hZ4; nlinarith
          calc 16 * Z ≤ (Z * Z) * Z := Nat.mul_le_mul_right Z this
            _ = Z ^ 3 := by ring
        clear * - h6 h16; omega
      have hmM_le : mM ≤ Z ^ (3 * M.wExp) := by
        have hwb : mM ≤ (inpB.baseBound + M.time inpB + 2) ^ M.wExp := by
          simpa [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.runInit_eq, hpM] using hM_wb
        calc mM ≤ (inpB.baseBound + M.time inpB + 2) ^ M.wExp := hwb
          _ ≤ (Z ^ 3) ^ M.wExp := Nat.pow_le_pow_left hM_arg _
          _ = Z ^ (3 * M.wExp) := by rw [← pow_mul]
      have hW_ge : 2 * M.wExp * 3 + 4 ≤ (triangleOfBMM M).wExp := le_max_left _ _
      have hW_outB : outB + 1 ≤ (triangleOfBMM M).wExp := le_max_right _ _
      have houtB_Z : outB ≤ Z ^ (triangleOfBMM M).wExp := by
        have h4 : ∀ k, k < 4 ^ (k + 1) := fun k ↦ by
          induction k with
          | zero => norm_num
          | succ k ih =>
            have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
            omega
        calc outB ≤ 4 ^ (outB + 1) := (h4 outB).le
          _ ≤ Z ^ (outB + 1) := Nat.pow_le_pow_left hZ4 _
          _ ≤ Z ^ (triangleOfBMM M).wExp := hpow_mono _ _ hW_outB
      have hB_Z : B ≤ Z ^ (triangleOfBMM M).wExp := by
        have hB_le : B ≤ Z ^ 3 := by
          have hB1 : B ≤ Z + 20 := max_le (by omega) (max_le (by omega) (by omega))
          have h16 : 16 * Z ≤ Z ^ 3 := by
            have : 16 ≤ Z * Z := by clear * - hZ4; nlinarith
            calc 16 * Z ≤ (Z * Z) * Z := Nat.mul_le_mul_right Z this
              _ = Z ^ 3 := by ring
          clear * - hB1 h16 hZ4; omega
        exact hB_le.trans (hpow_mono 3 _ (by have := M.hwExp; omega))
      have hmM_Z : mM ≤ Z ^ (triangleOfBMM M).wExp :=
        hmM_le.trans (hpow_mono _ _ (by have := M.hwExp; omega))
      have hBscan_Z : Bscan ≤ Z ^ (triangleOfBMM M).wExp :=
        max_le (max_le hB_Z houtB_Z) hmM_Z
      have hmE_Z : mE ≤ Z ^ (triangleOfBMM M).wExp := by
        have h20 : 20 ≤ Z ^ (3 * M.wExp + 1) := by
          have h1 : 3 ≤ 3 * M.wExp + 1 := by have := M.hwExp; omega
          exact (by decide : 20 ≤
            4 ^ 3).trans ((Nat.pow_le_pow_left hZ4 3).trans (hpow_mono _ _ h1))
        have hinpB1 : inpB.baseBound + 1 ≤ Z ^ (3 * M.wExp + 1) := by
          have h1 : inpB.baseBound + 1 ≤ Z ^ 3 := by
            have h16 : 16 * Z ≤ Z ^ 3 := by
              have : 16 ≤ Z * Z := by clear * - hZ4; nlinarith
              calc 16 * Z ≤ (Z * Z) * Z := Nat.mul_le_mul_right Z this
                _ = Z ^ 3 := by ring
            clear * - hinpB_bd h16 hZ4; omega
          exact h1.trans (hpow_mono 3 _ (by have := M.hwExp; omega))
        have hmM1 : mM ≤ Z ^ (3 * M.wExp + 1) := hmM_le.trans (hpow_mono _ _ (by omega))
        have hinner : max (max 20 mM) (inpB.baseBound + 1) + 2 ≤ Z ^ (3 * M.wExp + 2) := by
          have hm1 := max_le (max_le h20 hmM1) hinpB1
          have h2le : 2 ≤ Z ^ (3 * M.wExp + 1) :=
            (by omega : 2 ≤ Z).trans (by simpa using hpow_mono 1 _ (by omega))
          calc max (max 20 mM) (inpB.baseBound + 1) + 2
              ≤ Z ^ (3 * M.wExp + 1) + Z ^ (3 * M.wExp + 1) := Nat.add_le_add hm1 h2le
            _ = 2 * Z ^ (3 * M.wExp + 1) := by ring
            _ ≤ Z * Z ^ (3 * M.wExp + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = Z ^ (3 * M.wExp + 2) := by rw [← pow_succ']
        calc mE ≤ (max (max 20 mM) (inpB.baseBound + 1) + 2) ^ 2 := hmE_le
          _ ≤ (Z ^ (3 * M.wExp + 2)) ^ 2 := Nat.pow_le_pow_left hinner 2
          _ = Z ^ (2 * M.wExp * 3 + 4) := by rw [← pow_mul]; ring_nf
          _ ≤ Z ^ (triangleOfBMM M).wExp := hpow_mono _ _ hW_ge
      have hmC' : mC ≤ B := hmC.trans (max_le (by omega) le_rfl)
      have hmSc' : mSc ≤ Bscan := hmSc.trans (max_le (by
        have : B ≤ Bscan := (le_max_left _ _).trans (le_max_left _ _)
        omega) le_rfl)
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]
      repeat first
        | apply max_le | exact hmC'.trans hB_Z | exact hmE_Z | exact hmSc'.trans hBscan_Z
        | exact (by omega : _ ≤ B).trans hB_Z
    · rw [WordRAM.evalRaw_eq, hrun]; simp [triangleOfBMM, stF]
    · rw [WordRAM.evalRaw_eq, hrun]
      simp only [triangleOfBMM, RAMInput.read_eq, stF, RAMState.setReg_regs_self,
        RAMState.setReg_mem, RAMState.setMem_eq, Nat.zero_lt_one, ↓reduceIte, and_self]
      rw [hSc8]
      constructor
      · rintro ⟨i, j, _, hij, k, hik, hkj⟩
        exact ⟨i, k, j, hik, hkj, hij⟩
      · rintro ⟨i, j, k, hij, hjk, hik⟩
        have hik_lt : i.val * n + k.val < n * n := by
          calc i.val * n + k.val < i.val * n + n := by omega
            _ = (i.val + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
        exact ⟨i, k, hik_lt, hik, j, hij, hjk⟩
  exact ⟨fun G ↦ ⟨(hmain G).1, (hmain G).2.1, (hmain G).2.2.1⟩, fun G ↦ (hmain G).2.2.2⟩

end

end Papers.arxiv_2101_01945

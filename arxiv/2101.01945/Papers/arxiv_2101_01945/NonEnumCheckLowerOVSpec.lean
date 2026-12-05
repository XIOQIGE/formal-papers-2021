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


public import Papers.arxiv_2101_01945.NonEnumCheckLowerOVChunk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (`ovChunkRAM_spec` — Chunking Reduction Specification)

Proves `ovChunkRAM_spec`, establishing exact correctness, word-boundedness, and per-chunk
time bounds for the `OV → RPQ-Test` chunking machine `ovChunkRAM`.
-/

namespace Papers.arxiv_2101_01945

public section

private theorem ovChunk_preExec (swap : Bool) (inp : RAMInput) (s0 : RAMState)
    (c n sz off : ℕ) (h28 : s0.regs 28 = n) (h30 : s0.regs 30 = sz) :
    let len := min sz (n - off)
    let a_c := ovChunkA c
    let baseB := ovChunkBase c
    let rSlice := ovChunkSlice c
    let pSetup : List RAMProg :=
      [ .assign 35 (.binOp .sub (.reg 28) (.reg 34))
      , .ite (.binOp .lt (.reg 30) (.reg 35)) (.assign 35 (.reg 30)) .skip
      ] ++
      (if swap then
        [ .assign 1 (.lit 0), .assign 2 (.reg 28),
          .assign 3 (.reg 34), .assign 4 (.reg 35) ]
      else
        [ .assign 1 (.reg 34), .assign 2 (.reg 35),
          .assign 3 (.lit 0), .assign 4 (.reg 28) ]) ++
      [ .assign 34 (.binOp .add (.binOp .mul (.lit 2) (.reg 31)) (.lit 20))
      , .assign 5 (.binOp .add (.binOp .mul (.reg 34) (.reg 34)) (.reg 34))
      , .assign 27 (.binOp .add (.reg 5) (.lit 5))
      ]
    let sPre : RAMState :=
      ((((((((((s0.setReg 31 c).setReg 34 off).setReg 35 len).setReg
        1 (if swap then 0 else off)).setReg
        2 (if swap then n else len)).setReg
        3 (if swap then off else 0)).setReg
        4 (if swap then len else n)).setReg
        34 a_c).setReg 5 baseB).setReg 27 rSlice)
    (RAMProg.seqList pSetup).exec inp ((s0.setReg 31 c).setReg 34 off) =
      (sPre, if sz < n - off then 17 else 16,
        max (max (n - off) (max n off))
          (max (max (if sz < n - off then 1 else 0) (max sz (n - off)))
            (max (if sz < n - off then sz else 0)
              (max (max (if swap then 0 else off)
                (max (if swap then n else len)
                  (max (if swap then off else 0) (if swap then len else n))))
                (max (max a_c (max (max (2 * c) (max 2 c)) 20))
                  (max (max baseB (max (max (a_c * a_c) (max a_c a_c)) a_c))
                    (max rSlice (max baseB 5)))))))) := by
  intro len a_c baseB rSlice pSetup sPre
  have hset35 : (s0.setReg 31 c |>.setReg 34 off |>.setReg 35 (n - off) |>.setReg 35 sz) =
      (s0.setReg 31 c |>.setReg 34 off |>.setReg 35 sz) := by
    cases s0; simp only [RAMState.setReg_eq]; congr 1
    funext x; by_cases hx : x = 35 <;> simp [hx]
  cases swap <;> by_cases hszlt : sz < n - off
  · have hlen_eq : len = sz := min_eq_left (by omega)
    simp only [pSetup, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
      RAMProg.exec_assign,
      RAMProg.exec_seq, RAMProg.exec_ite,
      RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 4), h28, h30, hszlt, ne_eq,
      one_ne_zero, not_false_eq_true, hset35]
    simp only [sPre, Bool.false_eq_true, ↓reduceIte, hlen_eq, a_c, ovChunkA_eq, baseB,
      ovChunkBase_eq, rSlice, ovChunkSlice_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Nat.max_assoc, Nat.zero_max]
  · have hlen_eq : len = n - off := min_eq_right (by omega)
    simp only [pSetup, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
      RAMProg.exec_skip, RAMProg.exec_assign,
      RAMProg.exec_seq, RAMProg.exec_ite,
      RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 4), h28, h30, hszlt, ne_eq,
      not_true_eq_false]
    simp only [sPre, Bool.false_eq_true, ↓reduceIte, hlen_eq, a_c, ovChunkA_eq, baseB,
      ovChunkBase_eq, rSlice, ovChunkSlice_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Nat.max_assoc, Nat.zero_max, Nat.max_zero]
  · have hlen_eq : len = sz := min_eq_left (by omega)
    simp only [pSetup, ↓reduceIte, List.cons_append, List.nil_append,
      RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
      RAMProg.exec_assign,
      RAMProg.exec_seq, RAMProg.exec_ite,
      RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.eval_binOp,
      RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
      RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
      RAMBinOp.eval_def, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 4), h28, h30, hszlt, ne_eq,
      one_ne_zero, not_false_eq_true, hset35]
    simp only [sPre, ↓reduceIte, hlen_eq, a_c, ovChunkA_eq, baseB, ovChunkBase_eq, rSlice,
      ovChunkSlice_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Nat.max_assoc, Nat.zero_max]
  · have hlen_eq : len = n - off := min_eq_right (by omega)
    simp only [pSetup, ↓reduceIte, List.cons_append, List.nil_append,
      RAMProg.seqList_singleton, RAMProg.seqList_cons_cons, RAMProg.exec_skip,
      RAMProg.exec_assign,
      RAMProg.exec_seq, RAMProg.exec_ite,
      RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.eval_binOp,
      RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
      RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
      RAMBinOp.eval_def, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 4), h28, h30, hszlt, ne_eq,
      not_true_eq_false]
    simp only [sPre, ↓reduceIte, hlen_eq, a_c, ovChunkA_eq, baseB, ovChunkBase_eq, rSlice,
      ovChunkSlice_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Nat.max_assoc, Nat.zero_max, Nat.max_zero]

private theorem ovChunk_wordBound (wExpM outB p baseB n d g sz sG mG sL mL st32 supM : ℕ)
    (h2base : 2 ≤ baseB) (hn_bd : n ≤ baseB) (hd_bd : d ≤ baseB)
    (hgn : g ≤ n) (hsz_le : sz ≤ n)
    (hmG : mG ≤ max 1 (max p (n * n + n + 1))) (hst32 : st32 = 0 ∨ st32 = 1)
    (hsupM : supM ≤ (baseB + (1 + (12 + sG + sL)) + 2) ^ (6 * wExpM))
    (hmL : mL ≤ max (ovChunkSlice g + 10) (max (n * d + g * sz + 20)
      (max (12 * n * (d + 1) + 40) (max (Nat.pair (ovChunkSlice g) outB + 1)
        ((max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) + 2) ^ 2))))) :
    let Z' := baseB + (1 + (12 + sG + sL)) + 2
    let wE := 12 * wExpM + 2 * outB + p + 18
    max (max 0 n) (max (max 1 d) (max 0 (max (max n (max d
      (max mG (max (max sz (max (max (n + g - 1)
        (max (max (n + g) (max n g)) 1)) g))
        (max g mL)))))
      (max (max 0 (max 0 st32)) 1)))) ≤ Z' ^ wE := by
  intro Z' wE
  change supM ≤ Z' ^ (6 * wExpM) at hsupM
  have hZ' : 16 ≤ Z' := by omega
  have hpow_mono : ∀ e₁ e₂, e₁ ≤ e₂ → Z' ^ e₁ ≤ Z' ^ e₂ := fun e₁ e₂ h ↦
    Nat.pow_le_pow_right (by omega) h
  have hnat_pow : ∀ k, k ≤ Z' ^ k := fun k ↦
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k)
  have hZ1 : Z' ≤ Z' ^ wE := (by simp : Z' = Z' ^ 1).le.trans (hpow_mono 1 _ (by omega))
  have hZ2 : Z' ^ 2 ≤ Z' ^ wE := hpow_mono 2 _ (by omega)
  have hZ4 : Z' ^ 4 ≤ Z' ^ wE := hpow_mono 4 _ (by omega)
  have hZ_Z2 : Z' ≤ Z' ^ 2 := by rw [sq]; exact Nat.le_mul_self Z'
  have hZ2_ge : 256 ≤ Z' ^ 2 := by rw [sq]; exact Nat.mul_le_mul hZ' hZ'
  have hZ4_ge : 256 * Z' ^ 2 ≤ Z' ^ 4 := by
    have : Z' ^ 4 = Z' ^ 2 * Z' ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hZ2_ge
  have hZ5_ge : 16 * Z' ^ 4 ≤ Z' ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hZ'
  have hnd_Z2 : n * d ≤ Z' ^ 2 := by
    calc n * d ≤ Z' * Z' := Nat.mul_le_mul (by omega) (by omega)
      _ = Z' ^ 2 := by ring
  have hgsz_Z2 : g * sz ≤ Z' ^ 2 := by
    calc g * sz ≤ Z' * Z' := Nat.mul_le_mul (by omega) (by omega)
      _ = Z' ^ 2 := by ring
  have h12nd_Z4 : 12 * n * (d + 1) + 41 ≤ Z' ^ 4 := by
    have h1 : n * (d + 1) ≤ Z' ^ 2 := by
      calc n * (d + 1) ≤ Z' * Z' := Nat.mul_le_mul (by omega) (by omega)
        _ = Z' ^ 2 := by ring
    have h1' : 12 * n * (d + 1) = 12 * (n * (d + 1)) := by ring
    omega
  have hslg_Z4 : ovChunkSlice g + 10 ≤ Z' ^ 4 := by
    have ha_le : ovChunkA g ≤ 4 * Z' := by dsimp only [ovChunkA_eq]; omega
    have hsq : ovChunkA g * ovChunkA g ≤ 16 * Z' ^ 2 := by
      calc ovChunkA g * ovChunkA g ≤ (4 * Z') * (4 * Z') := Nat.mul_le_mul ha_le ha_le
        _ = 16 * Z' ^ 2 := by ring
    dsimp only [ovChunkSlice_eq, ovChunkBase_eq]; omega
  have hpair_le : Nat.pair (ovChunkSlice g) outB + 1 ≤ Z' ^ wE := by
    have hout : outB ≤ Z' ^ outB := hnat_pow outB
    have hmx : max (ovChunkSlice g) outB + 1 ≤ Z' ^ (outB + 5) := by
      have h1 : ovChunkSlice g + 1 ≤ Z' ^ (outB + 5) :=
        (by omega : ovChunkSlice g + 1 ≤ Z' ^ 4).trans (hpow_mono 4 _ (by omega))
      have h2 : outB + 1 ≤ Z' ^ (outB + 5) := by
        have h3 : Z' ^ outB + 1 ≤ Z' ^ (outB + 1) := by
          rw [pow_succ]
          have h1p : 1 ≤ Z' ^ outB := Nat.one_le_pow _ _ (by omega)
          have hmul : Z' ^ outB * 16 ≤ Z' ^ outB * Z' := Nat.mul_le_mul_left _ hZ'
          omega
        exact (by omega : outB + 1 ≤ Z' ^ outB + 1).trans (h3.trans (hpow_mono _ _ (by omega)))
      by_cases hle : ovChunkSlice g ≤ outB
      · rw [max_eq_right hle]; exact h2
      · rw [max_eq_left (by omega)]; exact h1
    calc Nat.pair (ovChunkSlice g) outB + 1
        ≤ (max (ovChunkSlice g) outB + 1) ^ 2 := Nat.pair_lt_max_add_one_sq (ovChunkSlice g) outB
      _ ≤ (Z' ^ (outB + 5)) ^ 2 := Nat.pow_le_pow_left hmx 2
      _ = Z' ^ (2 * outB + 10) := by rw [← pow_mul]; ring_nf
      _ ≤ Z' ^ wE := hpow_mono _ _ (by omega)
  have hmL_Z : mL ≤ Z' ^ wE := by
    have hsq_le : (max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) + 2) ^ 2 ≤ Z' ^ wE := by
      have hbase : max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) + 2 ≤
          Z' ^ (6 * wExpM + 5) := by
        have h1 : ovChunkSlice g + 2 ≤ Z' ^ (6 * wExpM + 5) :=
          (by omega : ovChunkSlice g + 2 ≤ Z' ^ 4).trans (hpow_mono 4 _ (by omega))
        have h2 : supM + 2 ≤ Z' ^ (6 * wExpM + 5) := by
          have h3 : Z' ^ (6 * wExpM) + 2 ≤ Z' ^ (6 * wExpM + 1) := by
            rw [pow_succ]
            have h1p : 1 ≤ Z' ^ (6 * wExpM) := Nat.one_le_pow _ _ (by omega)
            have hmul : Z' ^ (6 * wExpM) * 16 ≤ Z' ^ (6 * wExpM) * Z' := Nat.mul_le_mul_left _ hZ'
            omega
          exact (by omega : supM + 2 ≤ Z' ^ (6 * wExpM) + 2).trans
            (h3.trans (hpow_mono _ _ (by omega)))
        have h3 : 12 * n * (d + 1) + 41 + 2 ≤ Z' ^ (6 * wExpM + 5) :=
          (by omega : 12 * n * (d + 1) + 41 + 2 ≤ Z' ^ 5).trans (hpow_mono 5 _ (by omega))
        have hmx1 : max (ovChunkSlice g) supM ≤ Z' ^ (6 * wExpM + 5) - 2 :=
          max_le (by omega) (by omega)
        have hmx2 : max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) ≤
            Z' ^ (6 * wExpM + 5) - 2 := max_le hmx1 (by omega)
        omega
      calc (max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) + 2) ^ 2
          ≤ (Z' ^ (6 * wExpM + 5)) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ = Z' ^ (12 * wExpM + 10) := by rw [← pow_mul]; ring_nf
        _ ≤ Z' ^ wE := hpow_mono _ _ (by omega)
    have hnd_le : n * d + g * sz + 20 ≤ Z' ^ wE :=
      (by omega : n * d + g * sz + 20 ≤ Z' ^ 4).trans hZ4
    exact hmL.trans (max_le (hslg_Z4.trans hZ4) (max_le hnd_le (max_le
      ((by omega : 12 * n * (d + 1) + 40 ≤ Z' ^ 4).trans hZ4) (max_le hpair_le hsq_le))))
  have hmG_le : mG ≤ Z' ^ wE := by
    have hp_le : p ≤ Z' ^ wE := (hnat_pow p).trans (hpow_mono p _ (by omega))
    have hn2_le : n * n + n + 1 ≤ Z' ^ wE := by
      have : n * n ≤ Z' ^ 2 := by
        calc n * n ≤ Z' * Z' := Nat.mul_le_mul (by omega) (by omega)
          _ = Z' ^ 2 := by ring
      exact (by omega : n * n + n + 1 ≤ Z' ^ 4).trans hZ4
    exact hmG.trans (max_le (by omega) (max_le hp_le hn2_le))
  have hst32_Z : st32 ≤ Z' ^ wE := by rcases hst32 with h | h <;> rw [h] <;> omega
  have hng : n + g ≤ Z' ^ wE := by
    have : 2 * Z' ≤ Z' ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z' (by omega : 2 ≤ Z')
    exact (by omega : n + g ≤ Z' ^ 2).trans hZ2
  have h1Z : 1 ≤ Z' ^ wE := (by omega : 1 ≤ Z').trans hZ1
  have hnZ : n ≤ Z' ^ wE := (by omega : n ≤ Z').trans hZ1
  have hdZ : d ≤ Z' ^ wE := (by omega : d ≤ Z').trans hZ1
  have hgZ : g ≤ Z' ^ wE := (by omega : g ≤ Z').trans hZ1
  have hszZ : sz ≤ Z' ^ wE := (by omega : sz ≤ Z').trans hZ1
  have hng1Z : n + g - 1 ≤ Z' ^ wE := (by omega : n + g - 1 ≤ n + g).trans hng
  repeat first
    | apply max_le
    | exact hmG_le | exact hmL_Z | exact hst32_Z | exact hng
    | exact h1Z | exact hnZ | exact hdZ | exact hgZ | exact hszZ | exact hng1Z
    | exact Nat.zero_le _

-- `ovChunkRAM_spec` verifies the chunking loop, multi-call `embedSub`, and WordBoundedness.
/-- Complete specification of `ovChunkRAM swap p M`: assuming `M` decides `RPQ-Test` on all sparse
graph databases (`IsSparseDB D`), `ovChunkRAM swap p M` decides `OV` with exact per-chunk time
bound. -/
theorem ovChunkRAM_spec (swap : Bool) (p : ℕ) (hp : 1 ≤ p) (M : WordRAM)
    (hM : ∀ (D : AdjGraphDB (Fin 3)) (q : RE (Fin 3)) (u v : ℕ), IsSparseDB D →
      M.WordBounded (encodeTestInst (D, q, u, v)) ∧
      (M.evalRaw (encodeTestInst (D, q, u, v))).bankLen 0 = 1 ∧
      ((M.evalRaw (encodeTestInst (D, q, u, v))).read 0 0 = 1 ↔ rpqTestPred (D, q, u, v))) :
    (ovChunkRAM swap p M).Decides encodeOV OVInst.HasOrthogonalPair ∧
    (∀ I : OVInst, I.n = 0 → (ovChunkRAM swap p M).time (encodeOV I) = 7) ∧
    (∀ I : OVInst, I.n ≠ 0 → I.d = 0 → (ovChunkRAM swap p M).time (encodeOV I) = 9) ∧
    ∀ (I : OVInst) (hn : 1 ≤ I.n) (hd : 1 ≤ I.d),
      ∃ (g : ℕ) (hg1 : 1 ≤ g) (hgn : g ≤ I.n), I.n ≤ g ^ p ∧ (g - 1) ^ p < I.n ∧
      let sz := (I.n + g - 1) / g
      (ovChunkRAM swap p M).time (encodeOV I) ≤
        I.n * (5 * p + 15) +
        g * (85 * I.n * (I.d + 1) + max M.prog.regBound (M.outLenReg 0 + 1) + 125) + 25 +
        3 * ∑ c ∈ Finset.range g,
          if h : c * sz < I.n then
            let len := min sz (I.n - c * sz)
            let hlen : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
            let hle : c * sz + len ≤ I.n := by omega
            let Xc := ovSlice I.A (c * sz) len hle
            let inst :=
              if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
              else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
            M.time inst
          else 0 := by
  set K := max M.prog.regBound (M.outLenReg 0 + 1)
  have hK_rb : M.prog.regBound ≤ K := le_max_left _ _
  have hrun_ov_step : ∀ (inp : RAMInput) (pFind pBody : RAMProg),
      (RAMProg.seqList
        [ .readIn 28 0 (.lit 0), .readIn 0 0 (.lit 1), .assign 32 (.lit 0)
        , .ite (.reg 28)
            (.ite (.reg 0)
              (RAMProg.seqList
                [ pFind
                , .assign 30 (.binOp .div
                    (.binOp .sub (.binOp .add (.reg 28) (.reg 29)) (.lit 1)) (.reg 29))
                , .forRange 31 (.reg 29) pBody ])
              (.assign 32 (.lit 1)))
            .skip
        , .store (.lit 0) (.lit 0) (.reg 32), .assign 33 (.lit 1) ]).exec inp .init =
      let n := inp.read 0 0
      let d := inp.read 0 1
      let st0 := ((RAMState.init.setReg 28 n).setReg 0 d).setReg 32 0
      if n = 0 then
        ((st0.setMem 0 0 0).setReg 33 1, 6,
          max (max 0 0) (max (max 1 d) (max 0 (max (max 0 0) (max (max 0 (max 0 0)) 1)))))
      else if d = 0 then
        (((st0.setReg 32 1).setMem 0 0 1).setReg 33 1, 8,
          max (max 0 n) (max (max 1 0) (max 0 (max (max n (max 0 1))
            (max (max 0 (max 0 1)) 1)))))
      else
        let rG := pFind.exec inp st0
        let g := rG.1.regs 29
        let n' := rG.1.regs 28
        let sz := (n' + g - 1) / g
        let st1 := rG.1.setReg 30 sz
        let rL := RAMProg.execFor 31 (pBody.exec inp) (st1.regs 29) 0 st1
        (((rL.1.setMem 0 0 (rL.1.regs 32)).setReg 33 1),
          12 + rG.2.1 + rL.2.1,
          max (max 0 n) (max (max 1 d) (max 0 (max (max n (max d
            (max rG.2.2 (max (max sz (max (max (n' + g - 1)
              (max (max (n' + g) (max n' g)) 1)) g))
              (max (st1.regs 29) rL.2.2)))))
            (max (max 0 (max 0 (rL.1.regs 32))) 1))))) := by
    intro inp pFind pBody
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 32),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 0),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 32), ne_eq]
    by_cases hn0 : inp.read 0 0 = 0
    · simp only [hn0, not_true_eq_false, ↓reduceIte, RAMState.setReg_regs_self]
    · by_cases hd0 : inp.read 0 1 = 0
      · simp only [hn0, hd0, not_false_eq_true, not_true_eq_false, ↓reduceIte,
          RAMState.setReg_regs_self]
      · simp only [hn0, hd0, not_false_eq_true, ↓reduceIte]
        set st0 := ((RAMState.init.setReg 28 (inp.read 0 0)).setReg 0 (inp.read 0 1)).setReg 32 0
        rcases pFind.exec inp st0 with ⟨stG, sG, mG⟩
        dsimp only
        rcases RAMProg.execFor 31 (pBody.exec inp) ((stG.setReg 30
            ((stG.regs 28 + stG.regs 29 - 1) / stG.regs 29)).regs 29) 0
            (stG.setReg 30 ((stG.regs 28 + stG.regs 29 - 1) / stG.regs 29)) with ⟨stL, sL, mL⟩
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  have hmain : ∀ (I : OVInst),
      (ovChunkRAM swap p M).WordBounded (encodeOV I) ∧
      ((ovChunkRAM swap p M).evalRaw (encodeOV I)).bankLen 0 = 1 ∧
      (((ovChunkRAM swap p M).evalRaw (encodeOV I)).read 0 0 = 1 ↔ I.HasOrthogonalPair) ∧
      (I.n = 0 → (ovChunkRAM swap p M).time (encodeOV I) = 7) ∧
      (I.n ≠ 0 → I.d = 0 → (ovChunkRAM swap p M).time (encodeOV I) = 9) ∧
      (∀ (hn : 1 ≤ I.n) (hd : 1 ≤ I.d),
        ∃ (g : ℕ) (hg1 : 1 ≤ g) (hgn : g ≤ I.n), I.n ≤ g ^ p ∧ (g - 1) ^ p < I.n ∧
        let sz := (I.n + g - 1) / g
        (ovChunkRAM swap p M).time (encodeOV I) ≤
          I.n * (5 * p + 15) + g * (85 * I.n * (I.d + 1) + K + 125) + 25 +
          3 * ∑ c ∈ Finset.range g,
            if h : c * sz < I.n then
              let len := min sz (I.n - c * sz)
              let hlen : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
              let hle : c * sz + len ≤ I.n := by omega
              let Xc := ovSlice I.A (c * sz) len hle
              let inst :=
                if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
                else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
              M.time inst
            else 0) := by
    intro I
    set inp := encodeOV I
    set n := I.n
    set d := I.d
    have hr00 : inp.read 0 0 = n := encodeOV_read_0_0 I
    have hr01 : inp.read 0 1 = d := encodeOV_read_0_1 I
    have hn_bd : n ≤ inp.baseBound := by rw [← hr00]; exact inp.read_le_baseBound 0 0
    have hd_bd : d ≤ inp.baseBound := by rw [← hr01]; exact inp.read_le_baseBound 0 1
    have hwExp_ne : (ovChunkRAM swap p M).wExp ≠ 0 := by
      have := (ovChunkRAM swap p M).hwExp; omega
    by_cases hn0 : n = 0
    · have hrun : (ovChunkRAM swap p M).runInit inp =
          (((((RAMState.init.setReg 28 0).setReg 0 d).setReg 32 0).setMem 0 0 0).setReg 33 1,
            6, max (max 0 0) (max (max 1 d) (max 0 (max (max 0 0)
              (max (max 0 (max 0 0)) 1))))) := by
        dsimp only [WordRAM.runInit_eq, ovChunkRAM_wExp, ovChunkRAM_outBanks,
          ovChunkRAM_outLenReg, ovChunkRAM_outBank, ovChunkRAM_prog]
        rw [hrun_ov_step, hr00, hr01, hn0]
        simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, fun _ ↦ by rw [WordRAM.time_eq, hrun]; rfl,
        fun h _ ↦ absurd hn0 h, fun h _ ↦ by omega⟩
      · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hrun]; dsimp only
        have hZ : d ≤ inp.baseBound + (1 + 6) + 2 := by omega
        have h1 : 1 ≤ inp.baseBound + (1 + 6) + 2 := by omega
        have hpow_d : d ≤ (inp.baseBound + (1 + 6) + 2) ^ (ovChunkRAM swap p M).wExp :=
          hZ.trans (Nat.le_self_pow hwExp_ne _)
        have hpow_1 : 1 ≤ (inp.baseBound + (1 + 6) + 2) ^ (ovChunkRAM swap p M).wExp :=
          h1.trans (Nat.le_self_pow hwExp_ne _)
        repeat first | apply max_le | exact hpow_d | exact hpow_1 | exact Nat.zero_le _
      · rw [WordRAM.evalRaw_eq, hrun]; simp [ovChunkRAM_outBanks,
          ovChunkRAM_outLenReg, ovChunkRAM_outBank]
      · rw [WordRAM.evalRaw_eq, hrun]
        simp only [ovChunkRAM_outBanks, ovChunkRAM_outLenReg,
          ovChunkRAM_outBank, RAMInput.read_eq, RAMState.setReg_regs_self,
          RAMState.setReg_mem, RAMState.setMem_eq, Nat.zero_lt_one, ↓reduceIte, and_self,
          zero_ne_one, false_iff, OVInst.HasOrthogonalPair_iff]
        rintro ⟨i, _⟩; have := i.isLt; omega
    · by_cases hd0 : d = 0
      · have hrun : (ovChunkRAM swap p M).runInit inp =
            ((((((RAMState.init.setReg 28 n).setReg 0 0).setReg 32 0).setReg 32 1).setMem
              0 0 1).setReg 33 1, 8, max (max 0 n) (max (max 1 0) (max 0 (max (max n (max 0 1))
                (max (max 0 (max 0 1)) 1))))) := by
          dsimp only [WordRAM.runInit_eq, ovChunkRAM_wExp, ovChunkRAM_outBanks,
            ovChunkRAM_outLenReg, ovChunkRAM_outBank, ovChunkRAM_prog]
          rw [hrun_ov_step, hr00, hr01, hd0]
          simp only [hn0, ↓reduceIte]
        refine ⟨?_, ?_, ?_, fun h ↦ absurd h hn0,
          fun _ _ ↦ by rw [WordRAM.time_eq, hrun]; rfl, fun _ h ↦ by omega⟩
        · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hrun]; dsimp only
          have hZ : n ≤ inp.baseBound + (1 + 8) + 2 := by omega
          have h1 : 1 ≤ inp.baseBound + (1 + 8) + 2 := by omega
          have hpow_n : n ≤ (inp.baseBound + (1 + 8) + 2) ^ (ovChunkRAM swap p M).wExp :=
            hZ.trans (Nat.le_self_pow hwExp_ne _)
          have hpow_1 : 1 ≤ (inp.baseBound + (1 + 8) + 2) ^ (ovChunkRAM swap p M).wExp :=
            h1.trans (Nat.le_self_pow hwExp_ne _)
          repeat first | apply max_le | exact hpow_n | exact hpow_1 | exact Nat.zero_le _
        · rw [WordRAM.evalRaw_eq, hrun]; simp [ovChunkRAM_outBanks,
            ovChunkRAM_outLenReg, ovChunkRAM_outBank]
        · rw [WordRAM.evalRaw_eq, hrun]
          simp only [ovChunkRAM_outBanks, ovChunkRAM_outLenReg,
            ovChunkRAM_outBank, RAMInput.read_eq, RAMState.setReg_regs_self,
            RAMState.setReg_mem, RAMState.setMem_eq, Nat.zero_lt_one, ↓reduceIte, and_self,
            true_iff, OVInst.HasOrthogonalPair_iff]
          exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun k ↦ by have := k.isLt; omega⟩
      · have hn : 1 ≤ n := by omega
        have hd : 1 ≤ d := by omega
        set st0 := ((RAMState.init.setReg 28 n).setReg 0 d).setReg 32 0
        have hfind := ovFindGProg_spec p hp inp st0 n hn (by simp [st0])
        rcases hpG : (ovFindGProg p).exec inp st0 with ⟨stG, sG, mG⟩
        dsimp only at hfind; rw [hpG] at hfind; dsimp only at hfind
        rcases hfind with ⟨hGreg, hGmem, hg1, hgn, hngp, hgm1p, hsG, hmG⟩
        set g := stG.regs 29
        set sz := (n + g - 1) / g
        have hsz_pos : 1 ≤ sz := by
          dsimp only [sz]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by omega)
        have hsz_le : sz ≤ n := by
          dsimp only [sz]
          apply Nat.div_le_of_le_mul
          have h1 : g - 1 ≤ (g - 1) * n := Nat.le_mul_of_pos_right (g - 1) hn
          have h2 : g * n = n + (g - 1) * n := by
            calc g * n = (1 + (g - 1)) * n := by congr 1; omega
              _ = n + (g - 1) * n := by ring
          omega
        have hgsz_ge : n ≤ g * sz := by
          have hdiv := Nat.div_add_mod (n + g - 1) g
          have hmod := Nat.mod_lt (n + g - 1) (by omega : 0 < g)
          dsimp only [sz]; omega
        set st1 := stG.setReg 30 sz
        let chunkInst (c : ℕ) (hc : c * sz < n) : RAMInput :=
          let len := min sz (n - c * sz)
          let hlen : 1 ≤ len := by omega
          let hle : c * sz + len ≤ n := by omega
          let Xc := ovSlice I.A (c * sz) len hle
          if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
          else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
        let chunkTime (c : ℕ) : ℕ :=
          if h : c * sz < n then M.time (chunkInst c h) else 0
        let chunkStepBound (c : ℕ) : ℕ := 85 * n * (d + 1) + K + 124 + 3 * chunkTime c
        let LoopInv : ℕ → RAMState → Prop := fun c s ↦
          s.regs 0 = d ∧ s.regs 26 = 0 ∧ s.regs 28 = n ∧ s.regs 29 = g ∧ s.regs 30 = sz ∧
          (s.regs 32 = 0 ∨ s.regs 32 = 1) ∧
          (s.regs 32 = 1 ↔ ∃ (i : Fin n) (j : Fin n), i.val < c * sz ∧
            ∀ k : Fin d, !(I.A i k && I.B j k)) ∧
          (∀ a, s.mem 0 a = 0) ∧ (∀ a, s.mem 1 a = 0) ∧
          (∀ c' ≥ c, (∀ k < 5, ∀ a, s.mem (ovChunkBase c' + k) a = 0) ∧
            (∀ b' a, s.mem (Nat.pair (ovChunkSlice c') b') a = 0))
        let supM : ℕ := Finset.sup (Finset.range g) fun c ↦
          if h : c * sz < n then M.maxWord (chunkInst c h) else 0
        let W : ℕ :=
          max (ovChunkSlice g + 10)
            (max (n * d + g * sz + 20)
              (max (12 * n * (d + 1) + 40)
                (max (Nat.pair (ovChunkSlice g) (M.outBank 0) + 1)
                  ((max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) + 2) ^ 2))))
        have hW_slice : ∀ c < g, ovChunkSlice c ≤ ovChunkSlice g := fun c hc ↦ by
          have ha : ovChunkA c ≤ ovChunkA g := by dsimp only [ovChunkA_eq]; omega
          have hsq := Nat.mul_le_mul ha ha
          dsimp only [ovChunkSlice_eq, ovChunkBase_eq]; omega
        have hW_pair : ∀ c < g, Nat.pair (ovChunkSlice c) (M.outBank 0) ≤ W := fun c hc ↦ by
          have h1 : ovChunkSlice c ≤ ovChunkSlice g := hW_slice c hc
          have h2 : Nat.pair (ovChunkSlice c) (M.outBank 0) ≤
              Nat.pair (ovChunkSlice g) (M.outBank 0) := by
            rw [Nat.pair, Nat.pair]
            split_ifs with hlt1 hlt2 hlt2
            · omega
            · have : M.outBank 0 * M.outBank 0 ≤ ovChunkSlice g * ovChunkSlice g :=
                Nat.mul_le_mul (by omega) (by omega)
              omega
            · omega
            · have : ovChunkSlice c * ovChunkSlice c ≤ ovChunkSlice g * ovChunkSlice g :=
                Nat.mul_le_mul h1 h1
              omega
          have hWp : Nat.pair (ovChunkSlice g) (M.outBank 0) + 1 ≤ W :=
            (le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))
          omega
        have hW_sl : ovChunkSlice g + 10 ≤ W := le_max_left _ _
        have hW_nd : n * d + g * sz + 20 ≤ W := (le_max_left _ _).trans (le_max_right _ _)
        have hW_12 : 12 * n * (d + 1) + 40 ≤ W :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have hW_sq : (max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) + 2) ^ 2 ≤ W :=
          (le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))
        have hchunkLoop := execFor_inv_lower (rIdx := 31) (run := (ovChunkBody swap M).exec inp)
          g LoopInv chunkStepBound chunkTime W
          (fun c hc s0 hs0 ↦ by
            rcases hs0 with ⟨h0, h26, h28, h29, h30, h32b, h32iff, hm0, hm1, hfresh⟩
            have hcsz_le : c * sz ≤ g * sz := Nat.mul_le_mul_right sz hc.le
            by_cases hlt : c * sz < n
            · set off := c * sz
              set len := min sz (n - off)
              have hlen1 : 1 ≤ len := by omega
              have hle_n : off + len ≤ n := by omega
              set Xc := ovSlice I.A off len hle_n
              set a_c := ovChunkA c
              set baseB := ovChunkBase c
              set rSlice := ovChunkSlice c
              set dbBank := if swap then 2 else 1
              set qBank := if swap then 1 else 2
              let sPre : RAMState :=
                ((((((((((s0.setReg 31 c).setReg 34 off).setReg 35 len).setReg
                  1 (if swap then 0 else off)).setReg
                  2 (if swap then n else len)).setReg
                  3 (if swap then off else 0)).setReg
                  4 (if swap then len else n)).setReg
                  34 a_c).setReg 5 baseB).setReg 27 rSlice)
              have hsPre_mem : sPre.mem = s0.mem := by simp [sPre]
              have hBuild' :
                  let inst := chunkInst c hlt
                  let res := (ovBuildInstProg dbBank qBank).exec inp sPre
                  (∀ r, r < 6 ∨ 26 ≤ r → res.1.regs r = sPre.regs r) ∧
                  (∀ b, (b < baseB ∨ baseB + 5 ≤ b) → ∀ a, res.1.mem b a = sPre.mem b a) ∧
                  (∀ b, res.1.regs (ovInstLenReg b) = inst.bankLen b) ∧
                  (∀ b a, res.1.mem (res.1.regs (ovInstBankReg b)) a = inst.read b a) ∧
                  (∀ b, res.1.regs (ovInstBankReg b) ≤ baseB + 4) ∧
                  res.2.1 ≤ 85 * n * (d + 1) + 80 ∧
                  res.2.2 ≤ W := by
                have hW1 : baseB + 4 ≤ W := by
                  have h1 : baseB + 5 = ovChunkSlice c := rfl
                  have h2 := hW_slice c hc
                  omega
                have hnd_le : n * d ≤ n * (d + 1) := Nat.mul_le_mul_left _ (by omega)
                have hld_le : len * (d + 1) ≤ n * (d + 1) := Nat.mul_le_mul_right _ (by omega)
                have hld2 : len * d ≤ n * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
                have hoffd : (off + len) * d ≤ n * d := Nat.mul_le_mul_right _ hle_n
                have hnd_W : (0 + n) * d + 10 ≤ W := by rw [zero_add]; omega
                have hW_12' : 12 * (n * (d + 1)) + 40 ≤ W := by simpa [mul_assoc] using hW_12
                cases hsw : swap
                · simp only [hsw, Bool.false_eq_true, ↓reduceIte, dbBank, qBank, chunkInst]
                  have hBuild := ovBuildInstProg_spec 1 2 inp sPre Xc I.B hlen1 hn hd off 0 baseB
                    (by simp [sPre, h0, d]) (by simp [sPre, hsw]) (by simp [sPre, hsw])
                    (by simp [sPre, hsw]) (by simp [sPre, hsw, n]) (by simp [sPre])
                    (by simp [sPre, h26])
                    (fun i j ↦ encodeOV_read_A I ⟨off + i.val, by omega⟩ j)
                    (fun j k ↦ by simpa using encodeOV_read_B I j k)
                    (fun k hk a ↦ by rw [hsPre_mem]; exact (hfresh c le_rfl).1 k hk a)
                    (fun a ↦ by rw [hsPre_mem]; exact hm1 a)
                    (by have := ovChunkBase_ge c; omega)
                  have hsB_le : ((ovBuildInstProg 1 2).exec inp sPre).2.1 ≤
                      45 * (len * (d + 1)) + 40 * (n * d) + 80 := by
                    simpa [mul_assoc] using hBuild.2.2.2.2.2.2.2.1
                  have hmB_le : ((ovBuildInstProg 1 2).exec inp sPre).2.2 ≤
                      max (baseB + 4) (max ((off + len) * d + 10)
                        (max ((0 + n) * d + 10) (max (10 * (len * (d + 1)) + 20)
                          (2 * (n * d) + 10)))) := by
                    simpa [mul_assoc] using hBuild.2.2.2.2.2.2.2.2
                  exact ⟨hBuild.1, hBuild.2.1, hBuild.2.2.1, hBuild.2.2.2.1, hBuild.2.2.2.2.1,
                    by rw [mul_assoc 85]; omega,
                    hmB_le.trans (by repeat first | apply max_le | exact hnd_W | omega)⟩
                · simp only [hsw, ↓reduceIte, dbBank, qBank, chunkInst]
                  have hBuild := ovBuildInstProg_spec 2 1 inp sPre I.B Xc hn hlen1 hd 0 off baseB
                    (by simp [sPre, h0, d]) (by simp [sPre, hsw]) (by simp [sPre, hsw, n])
                    (by simp [sPre, hsw]) (by simp [sPre, hsw]) (by simp [sPre])
                    (by simp [sPre, h26])
                    (fun i j ↦ by simpa using encodeOV_read_B I i j)
                    (fun j k ↦ encodeOV_read_A I ⟨off + j.val, by omega⟩ k)
                    (fun k hk a ↦ by rw [hsPre_mem]; exact (hfresh c le_rfl).1 k hk a)
                    (fun a ↦ by rw [hsPre_mem]; exact hm1 a)
                    (by have := ovChunkBase_ge c; omega)
                  have hsB_le : ((ovBuildInstProg 2 1).exec inp sPre).2.1 ≤
                      45 * (n * (d + 1)) + 40 * (len * d) + 80 := by
                    simpa [mul_assoc] using hBuild.2.2.2.2.2.2.2.1
                  have hmB_le : ((ovBuildInstProg 2 1).exec inp sPre).2.2 ≤
                      max (baseB + 4) (max ((0 + n) * d + 10)
                        (max ((off + len) * d + 10) (max (10 * (n * (d + 1)) + 20)
                          (2 * (len * d) + 10)))) := by
                    simpa [mul_assoc] using hBuild.2.2.2.2.2.2.2.2
                  exact ⟨hBuild.1, hBuild.2.1, hBuild.2.2.1, hBuild.2.2.2.1, hBuild.2.2.2.2.1,
                    by rw [mul_assoc 85]; omega,
                    hmB_le.trans (by repeat first | apply max_le | exact hnd_W | omega)⟩
              rcases hpB : (ovBuildInstProg dbBank qBank).exec inp sPre with ⟨stB, sB, mB⟩
              dsimp only at hBuild'; rw [hpB] at hBuild'; dsimp only at hBuild'
              rcases hBuild' with ⟨hBreg, hBmem, hBlen, hBdat, hBbkLe, hsB, hmB⟩
              have hR := RAMProg.resetRegs_spec 36 K inp stB
              rcases hpR : (RAMProg.resetRegs 36 K).exec inp stB with ⟨stR, sR, mR⟩
              rw [hpR] at hR; dsimp only at hR
              rcases hR with ⟨hR0, hRoth, hRmem, hsR, hmR⟩
              have hRr27 : stR.regs 27 = rSlice := by
                rw [hRoth 27 (by omega), hBreg 27 (by omega)]; simp [sPre]
              have hRmem_slice : ∀ b a, stR.mem (Nat.pair (stR.regs 27) b) a = 0 := fun b a ↦ by
                rw [hRmem, hRr27]
                have hnb : Nat.pair rSlice b < baseB ∨ baseB + 5 ≤ Nat.pair rSlice b := by
                  have hge := nat_pair_ge_sq_left rSlice b
                  have hsq := Nat.le_mul_self rSlice
                  dsimp only [rSlice, ovChunkSlice_eq, baseB] at hge hsq ⊢; right; omega
                rw [hBmem _ hnb a, hsPre_mem]
                exact (hfresh c le_rfl).2 b a
              have hRdisj : ∀ b b', stR.regs (ovInstBankReg b) ≠
                  Nat.pair (stR.regs 27) b' := fun b b' ↦ by
                rw [hRoth _ (by dsimp only [ovInstBankReg_eq]; split_ifs <;> omega), hRr27]
                have hge := nat_pair_ge_sq_left rSlice b'
                have hsq := Nat.le_mul_self rSlice
                have hle := hBbkLe b
                dsimp only [rSlice, ovChunkSlice_eq, baseB] at hge hsq hle ⊢; omega
              have hRbkBd : ∀ b, stR.regs (ovInstBankReg b) ≤
                  stR.regs 27 + (chunkInst c hlt).baseBound := fun b ↦ by
                rw [hRoth _ (by dsimp only [ovInstBankReg_eq]; split_ifs <;> omega), hRr27]
                have hle := hBbkLe b; dsimp only [rSlice, ovChunkSlice_eq]; omega
              have hSub := RAMProg.exec_embedSub_finite M.prog 36 27 K (by omega) hK_rb
                ovInstLenReg ovInstBankReg
                (fun b ↦ by dsimp only [ovInstLenReg_eq]; split_ifs <;> omega)
                (fun b ↦ by dsimp only [ovInstBankReg_eq]; split_ifs <;> omega)
                (chunkInst c hlt) inp stR hR0 hRmem_slice
                (fun b ↦ by
                  rw [hRoth _ (by dsimp only [ovInstLenReg_eq]; split_ifs <;> omega)]
                  exact hBlen b)
                (fun b a ↦ by
                  rw [hRmem, hRoth _ (by dsimp only [ovInstBankReg_eq]; split_ifs <;> omega)]
                  exact hBdat b a)
                hRdisj hRbkBd
              rcases hpM1 : M.prog.exec (chunkInst c hlt) .init with ⟨stM1, sM1, mM1⟩
              rcases hpM2 : (M.prog.embedSub 36 (.reg 27) ovInstLenReg
                  (fun b ↦ .reg (ovInstBankReg b))).exec inp stR with ⟨stM2, sM2, mM2⟩
              dsimp only at hSub; rw [hpM1, hpM2] at hSub; dsimp only at hSub
              rcases hSub with ⟨_, hMlt, hMmem, hMoth, hsM1_le, hsM2, hmM2⟩
              have hMtime_eq : sM1 + 1 = M.time (chunkInst c hlt) := by
                rw [WordRAM.time_eq, WordRAM.runInit_eq, hpM1]; dsimp only; omega
              have hMmax_eq : mM1 = M.maxWord (chunkInst c hlt) := by
                rw [WordRAM.maxWord_eq, WordRAM.runInit_eq, hpM1]
              have hMsem : (stM1.mem (M.outBank 0) 0 = 1 ↔
                  ∃ (i' : Fin len) (j : Fin n), ∀ k : Fin d, !(Xc i' k && I.B j k)) ∧
                  stM1.mem (M.outBank 0) 0 ≤ mM1 := by
                have hdec_iff : stM1.mem (M.outBank 0) 0 = 1 ↔
                    ∃ (i' : Fin len) (j : Fin n), ∀ k : Fin d, !(Xc i' k && I.B j k) := by
                  cases hsw : swap
                  · have hinst : chunkInst c hlt =
                        encodeTestInst (ovDB Xc hlen1 hd, ovQuery I.B hn hd, 0, 1) := by
                      simp [chunkInst, hsw, Xc, off, len]
                    have hsp := hM (ovDB Xc hlen1 hd) (ovQuery I.B hn hd) 0 1
                      (ovDB_sparse Xc hlen1 hd).1
                    have hlen1' : (M.evalRaw (chunkInst c hlt)).bankLen 0 = 1 := by
                      rw [hinst]; exact hsp.2.1
                    have hdec' : (M.evalRaw (chunkInst c hlt)).read 0 0 = 1 ↔
                        rpqTestPred (ovDB Xc hlen1 hd, ovQuery I.B hn hd, 0, 1) := by
                      rw [hinst]; exact hsp.2.2
                    rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM1] at hlen1' hdec'
                    dsimp only [RAMInput.bankLen_eq, RAMInput.read_eq] at hlen1' hdec'
                    have h0lt : 0 < M.outBanks := by
                      by_contra h0; simp [h0] at hlen1'
                    simp only [h0lt, ↓reduceIte] at hlen1' hdec'
                    simp only [hlen1', Nat.zero_lt_one] at hdec'
                    exact hdec'.trans (ovDB_test_iff Xc I.B hlen1 hn hd)
                  · have hinst : chunkInst c hlt =
                        encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen1 hd, 0, 1) := by
                      simp [chunkInst, hsw, Xc, off, len]
                    have hsp := hM (ovDB I.B hn hd) (ovQuery Xc hlen1 hd) 0 1
                      (ovDB_sparse I.B hn hd).1
                    have hlen1' : (M.evalRaw (chunkInst c hlt)).bankLen 0 = 1 := by
                      rw [hinst]; exact hsp.2.1
                    have hdec' : (M.evalRaw (chunkInst c hlt)).read 0 0 = 1 ↔
                        rpqTestPred (ovDB I.B hn hd, ovQuery Xc hlen1 hd, 0, 1) := by
                      rw [hinst]; exact hsp.2.2
                    rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM1] at hlen1' hdec'
                    dsimp only [RAMInput.bankLen_eq, RAMInput.read_eq] at hlen1' hdec'
                    have h0lt : 0 < M.outBanks := by
                      by_contra h0; simp [h0] at hlen1'
                    simp only [h0lt, ↓reduceIte] at hlen1' hdec'
                    simp only [hlen1', Nat.zero_lt_one] at hdec'
                    refine hdec'.trans ((ovDB_test_iff I.B Xc hn hlen1 hd).trans ?_)
                    constructor
                    · rintro ⟨j, i', hk⟩; exact ⟨i', j, fun k ↦ by rw [Bool.and_comm]; exact hk k⟩
                    · rintro ⟨i', j, hk⟩; exact ⟨j, i', fun k ↦ by rw [Bool.and_comm]; exact hk k⟩
                refine ⟨hdec_iff, ?_⟩
                have h0 := ramProg_exec_mem_le_maxWord M.prog (chunkInst c hlt) .init 0
                  (fun _ _ ↦ le_rfl) (M.outBank 0) 0
                rw [hpM1] at h0; simpa using h0
              have hmM1_sup : mM1 ≤ supM := by
                rw [hMmax_eq]
                have hmem : c ∈ Finset.range g := Finset.mem_range.mpr hc
                have hle := Finset.le_sup (f := fun c' ↦
                  if h : c' * sz < n then M.maxWord (chunkInst c' h) else 0) hmem
                have hlt' : c * sz < n := hlt
                dsimp only [supM]
                simp only [hlt', ↓reduceDIte] at hle
                exact hle
              have hinst_bd : (chunkInst c hlt).baseBound ≤ 12 * n * (d + 1) + 40 := by
                cases hsw : swap
                · simp only [chunkInst, hsw, Bool.false_eq_true, ↓reduceIte]
                  have h1 := ovChunk_inst_baseBound Xc I.B hlen1 hn hd
                  have hmax_le : max len n = n := max_eq_right (by omega)
                  rw [hmax_le] at h1; exact h1
                · simp only [chunkInst, hsw, ↓reduceIte]
                  have h1 := ovChunk_inst_baseBound I.B Xc hn hlen1 hd
                  have hmax_le : max n len = n := max_eq_left (by omega)
                  rw [hmax_le] at h1; exact h1
              have hmM2_W : mM2 ≤ W := by
                have h1 : max (max rSlice mM1) ((chunkInst c hlt).baseBound + 1) ≤
                    max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) :=
                  max_le
                    (max_le ((hW_slice c hc).trans (le_max_left _ _) |>.trans (le_max_left _ _))
                      (hmM1_sup.trans (le_max_right _ _) |>.trans (le_max_left _ _)))
                    ((by omega : (chunkInst c hlt).baseBound + 1 ≤ 12 * n * (d + 1) + 41).trans
                      (le_max_right _ _))
                exact (hmM2.trans (by rw [hRr27]; exact Nat.pow_le_pow_left (by omega) 2)).trans
                  hW_sq
              have hMval_W : stM1.mem (M.outBank 0) 0 ≤ W := by
                have h2 : mM1 ≤ max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) + 2 := by
                  have : mM1 ≤ supM := hmM1_sup
                  have : supM ≤ max (ovChunkSlice g) supM := le_max_right _ _
                  have : max (ovChunkSlice g) supM ≤
                      max (max (ovChunkSlice g) supM) (12 * n * (d + 1) + 41) := le_max_left _ _
                  omega
                exact hMsem.2.trans (h2.trans ((Nat.le_self_pow (by decide) _).trans hW_sq))
              set ansBit := stM1.mem (M.outBank 0) 0
              have hM2_r27 : stM2.regs 27 = rSlice := (hMlt 27 (by omega)).trans hRr27
              have hM2_out : stM2.mem (Nat.pair rSlice (M.outBank 0)) 0 = ansBit := by
                rw [← hRr27]; exact hMmem (M.outBank 0) 0
              set sFin : RAMState :=
                if ansBit = 1 then (stM2.setReg 35 ansBit).setReg 32 1
                else stM2.setReg 35 ansBit
              have hBodyRun : (ovChunkBody swap M).exec inp (s0.setReg 31 c) =
                  let sSetup := if sz < n - off then 21 else 20
                  let sEnd := if ansBit = 1 then 5 else 4
                  let mPre := max (max off (max c sz)) (max (max 1 (max off n))
                    (max (max (n - off) (max n off))
                      (max (max (if sz < n - off then 1 else 0) (max sz (n - off)))
                        (max (if sz < n - off then sz else 0)
                          (max (max (if swap then 0 else off) (max (if swap then n else len)
                            (max (if swap then off else 0) (if swap then len else n))))
                            (max (max a_c (max (max (2 * c) (max 2 c)) 20))
                              (max (max baseB (max (max (a_c * a_c) (max a_c a_c)) a_c))
                                (max rSlice (max baseB 5)))))))))
                  let mEnd := max (max (max (max (Nat.pair rSlice (M.outBank 0))
                      (max rSlice (M.outBank 0))) 0) ansBit)
                    (max (max (if ansBit = 1 then 1 else 0) (max ansBit 1))
                      (if ansBit = 1 then 1 else 0))
                  (sFin, sSetup + sB + sR + sM2 + sEnd,
                    max mPre (max mB (max mR (max mM2 mEnd)))) := by
                let pSetup : List RAMProg :=
                  [ .assign 35 (.binOp .sub (.reg 28) (.reg 34))
                  , .ite (.binOp .lt (.reg 30) (.reg 35)) (.assign 35 (.reg 30)) .skip
                  ] ++
                  (if swap then
                    [ .assign 1 (.lit 0), .assign 2 (.reg 28),
                      .assign 3 (.reg 34), .assign 4 (.reg 35) ]
                  else
                    [ .assign 1 (.reg 34), .assign 2 (.reg 35),
                      .assign 3 (.lit 0), .assign 4 (.reg 28) ]) ++
                  [ .assign 34 (.binOp .add (.binOp .mul (.lit 2) (.reg 31)) (.lit 20))
                  , .assign 5 (.binOp .add (.binOp .mul (.reg 34) (.reg 34)) (.reg 34))
                  , .assign 27 (.binOp .add (.reg 5) (.lit 5))
                  ]
                let pMid : List RAMProg :=
                  [ ovBuildInstProg dbBank qBank
                  , RAMProg.resetRegs 36 K
                  , M.prog.embedSub 36 (.reg 27) ovInstLenReg (fun b ↦ .reg (ovInstBankReg b))
                  , .load 35 (.binOp .pair (.reg 27) (.lit (M.outBank 0))) (.lit 0)
                  , .ite (.binOp .eq (.reg 35) (.lit 1)) (.assign 32 (.lit 1)) .skip
                  ]
                have hPreExec := ovChunk_preExec swap inp s0 c n sz off h28 h30
                dsimp only at hPreExec
                have hMidExec : (RAMProg.seqList pMid).exec inp sPre =
                    (sFin, sB + sR + sM2 + (if ansBit = 1 then 5 else 4),
                      max mB (max mR (max mM2
                        (max (max (max (max (Nat.pair rSlice (M.outBank 0))
                            (max rSlice (M.outBank 0))) 0) ansBit)
                          (max (max (if ansBit = 1 then 1 else 0) (max ansBit 1))
                            (if ansBit = 1 then 1 else 0)))))) := by
                  dsimp [-ne_eq, pMid, RAMProg.exec_ite, RAMProg.exec_forRange,
                    RAMProg.exec_whileFuel]
                  rw [hpB]; dsimp only
                  rw [hpR]; dsimp only
                  rw [hpM2]; dsimp only
                  simp only [
                    hM2_r27,
                    hM2_out, RAMState.setReg_regs_self]
                  by_cases hb1 : ansBit = 1 <;>
                    simp only [sFin, hb1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
                      not_true_eq_false] <;>
                    exact Prod.ext rfl
                      (Prod.ext (by dsimp only; omega) (by simp only [Nat.max_assoc]))
                have hBodyEq : ovChunkBody swap M =
                    .seq (.assign 34 (.binOp .mul (.reg 31) (.reg 30)))
                      (.ite (.binOp .lt (.reg 34) (.reg 28))
                        (RAMProg.seqList (pSetup ++ pMid)) .skip) := by
                  dsimp only [ovChunkBody_eq, pSetup, pMid, dbBank, qBank, K]
                  cases swap <;> rfl
                rw [hBodyEq]
                dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
                simp only [RAMState.setReg_regs_self,
                  RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
                  RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 34),
                  RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 31),
                  h30, h28, show c * sz = off from rfl, hlt, ↓reduceIte, ne_eq, one_ne_zero,
                  not_false_eq_true]
                rw [seqList_append_exec_ov, hPreExec]; dsimp only
                rw [hMidExec]; dsimp only
                refine Prod.ext rfl (Prod.ext (by dsimp only; split_ifs <;> omega) ?_)
                simp only [Nat.max_assoc]; rfl
              rw [hBodyRun]; dsimp only
              have hregFin : ∀ r ∈ ({0, 26, 28, 29, 30} : Finset ℕ), sFin.regs r = s0.regs r := by
                intro r hr
                have hr_ne35 : r ≠ 35 := by fin_cases hr <;> decide
                have hr_ne32 : r ≠ 32 := by fin_cases hr <;> decide
                have h1 : sFin.regs r = stM2.regs r := by
                  dsimp only [sFin]; split_ifs <;>
                    simp [RAMState.setReg_regs_ne _ hr_ne32, RAMState.setReg_regs_ne _ hr_ne35]
                rw [h1, hMlt r (by fin_cases hr <;> omega),
                  hRoth r (by fin_cases hr <;> omega), hBreg r (by fin_cases hr <;> omega)]
                fin_cases hr <;> simp [sPre]
              have hM2_r32 : stM2.regs 32 = s0.regs 32 := by
                rw [hMlt 32 (by omega), hRoth 32 (by omega), hBreg 32 (by omega)]; simp [sPre]
              have hsFin_mem : sFin.mem = stM2.mem := by
                dsimp only [sFin]; split_ifs <;> simp
              have hmem_pres : ∀ b, (b < baseB ∨ baseB + 5 ≤ b) →
                  (∀ b', b ≠ Nat.pair rSlice b') → ∀ a, sFin.mem b a = s0.mem b a := by
                intro b hb hnp a
                rw [hsFin_mem, hMoth b a (by simpa [hRr27] using hnp), hRmem,
                  hBmem b hb a, hsPre_mem]
              have hct : chunkTime c = M.time (chunkInst c hlt) :=
                dite_eq_left_of_eq_true (eq_true hlt)
              refine ⟨⟨(hregFin 0 (by decide)).trans h0, (hregFin 26 (by decide)).trans h26,
                  (hregFin 28 (by decide)).trans h28, (hregFin 29 (by decide)).trans h29,
                  (hregFin 30 (by decide)).trans h30, ?_, ?_, ?_, ?_, ?_⟩,
                  by rw [hct, ← hMtime_eq]; split_ifs <;> omega,
                  by dsimp only [chunkStepBound]; split_ifs <;> omega, ?_⟩
              · dsimp only [sFin]; split_ifs
                · right; simp
                · rw [RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35), hM2_r32]; exact h32b
              · have hc1sz : (c + 1) * sz = off + sz := by dsimp only [off]; ring
                have hfin32 : sFin.regs 32 = 1 ↔ s0.regs 32 = 1 ∨ ansBit = 1 := by
                  dsimp only [sFin]
                  by_cases hb1 : ansBit = 1
                  · simp [hb1]
                  · simp [hb1, hM2_r32]
                rw [hfin32, h32iff, hMsem.1]
                constructor
                · rintro (⟨i, j, hi, hk⟩ | ⟨i', j, hk⟩)
                  · exact ⟨i, j, by omega, hk⟩
                  · have hi' : i'.val < len := i'.isLt
                    have hlen_sz : len ≤ sz := min_le_left _ _
                    exact ⟨⟨off + i'.val, by omega⟩, j, by dsimp only; omega, fun k ↦ hk k⟩
                · rintro ⟨i, j, hi, hk⟩
                  by_cases hi1 : i.val < off
                  · exact Or.inl ⟨i, j, hi1, hk⟩
                  · right
                    have hilen : i.val - off < len := by
                      have := i.isLt; omega
                    refine ⟨⟨i.val - off, hilen⟩, j, fun k ↦ ?_⟩
                    have hfeq : (⟨off + (i.val - off), by omega⟩ : Fin n) = i :=
                      Fin.ext (by dsimp only; omega)
                    simpa [Xc, ovSlice_eq, hfeq] using hk k
              · intro a
                rw [hmem_pres 0 (Or.inl (by have := ovChunkBase_ge c; dsimp only [baseB]; omega))
                  (fun b' ↦ by have := ovChunk_pair_slice_ge c b'; dsimp only [rSlice]; omega) a]
                exact hm0 a
              · intro a
                rw [hmem_pres 1 (Or.inl (by have := ovChunkBase_ge c; dsimp only [baseB]; omega))
                  (fun b' ↦ by have := ovChunk_pair_slice_ge c b'; dsimp only [rSlice]; omega) a]
                exact hm1 a
              · intro c' hc'
                constructor
                · intro k hk a
                  have hnb : ovChunkBase c' + k < baseB ∨ baseB + 5 ≤ ovChunkBase c' + k := by
                    right
                    have h1 : ovChunkA c + 2 ≤ ovChunkA c' := by dsimp only [ovChunkA_eq]; omega
                    have h2 : 2 ≤ ovChunkA c := by dsimp only [ovChunkA_eq]; omega
                    have h3 := Nat.mul_le_mul h1 h1
                    have h4 : (ovChunkA c + 2) * (ovChunkA c + 2) =
                        ovChunkA c * ovChunkA c + 4 * ovChunkA c + 4 := by ring
                    dsimp only [baseB, ovChunkBase_eq]; omega
                  rw [hmem_pres (ovChunkBase c' + k) hnb
                    (fun b' ↦ ovChunkBase_ne_pair_slice c' k c b' hk) a]
                  exact (hfresh c' (by omega)).1 k hk a
                · intro b' a
                  have hnb : Nat.pair (ovChunkSlice c') b' < baseB ∨
                      baseB + 5 ≤ Nat.pair (ovChunkSlice c') b' := by
                    right
                    have hge := nat_pair_ge_sq_left (ovChunkSlice c') b'
                    have hsq := Nat.le_mul_self (ovChunkSlice c')
                    have ha : ovChunkA c ≤ ovChunkA c' := by dsimp only [ovChunkA_eq]; omega
                    have hsqA := Nat.mul_le_mul ha ha
                    dsimp only [ovChunkSlice_eq, ovChunkBase_eq, baseB] at hge hsq ⊢; omega
                  have hnp : ∀ b'', Nat.pair (ovChunkSlice c') b' ≠ Nat.pair rSlice b'' := by
                    intro b'' heq
                    have h1 := (Nat.pair_eq_pair.mp heq).1
                    have := ovChunkSlice_inj c' c h1; omega
                  rw [hmem_pres (Nat.pair (ovChunkSlice c') b') hnb hnp a]
                  exact (hfresh c' (by omega)).2 b' a
              · have ha_le : a_c ≤ rSlice := by
                  have hsq := Nat.le_mul_self a_c
                  dsimp only [rSlice, ovChunkSlice_eq, ovChunkBase_eq, a_c] at hsq ⊢; omega
                have ha2_le : a_c * a_c ≤ rSlice := by
                  dsimp only [rSlice, ovChunkSlice_eq, ovChunkBase_eq, a_c]; omega
                have h2c_le : 2 * c ≤ a_c := by dsimp only [a_c, ovChunkA_eq]; omega
                have hrSlice_W : rSlice ≤ W := by
                  have := hW_slice c hc; omega
                have hMout_W : M.outBank 0 ≤ W := by
                  have h1 := hW_pair c hc
                  have h2 : M.outBank 0 ≤ Nat.pair rSlice (M.outBank 0) := by
                    rw [Nat.pair]; split_ifs
                    · have : M.outBank 0 ≤ M.outBank 0 * M.outBank 0 := Nat.le_mul_self _; omega
                    · omega
                  exact h2.trans h1
                have hpair_W : Nat.pair rSlice (M.outBank 0) ≤ W := hW_pair c hc
                have hn_W : n ≤ W := by
                  have : n ≤ n * d := Nat.le_mul_of_pos_right n hd; omega
                have hsz_W : sz ≤ W := by omega
                have hbase_W : baseB ≤ W := by
                  dsimp only [rSlice, ovChunkSlice_eq] at hrSlice_W; omega
                have hif1 : (if sz < n - off then 1 else 0) ≤ W := by split_ifs <;> omega
                have hif2 : (if sz < n - off then sz else 0) ≤ W := by split_ifs <;> omega
                have hif3 : (if swap = true then 0 else off) ≤ W := by split_ifs <;> omega
                have hif4 : (if swap = true then n else len) ≤ W := by split_ifs <;> omega
                have hif5 : (if swap = true then off else 0) ≤ W := by split_ifs <;> omega
                have hif6 : (if swap = true then len else n) ≤ W := by split_ifs <;> omega
                have hif7 : (if ansBit = 1 then 1 else 0) ≤ W := by split_ifs <;> omega
                repeat first
                  | apply max_le
                  | exact hmB
                  | exact hmM2_W
                  | exact hMval_W
                  | exact hpair_W
                  | exact hMout_W
                  | exact hif1 | exact hif2 | exact hif3 | exact hif4
                  | exact hif5 | exact hif6 | exact hif7
                  | omega
            · have hBodySkip : (ovChunkBody swap M).exec inp (s0.setReg 31 c) =
                  ((s0.setReg 31 c).setReg 34 (c * sz), 4,
                    max (max (c * sz) (max c sz)) (max (max 0 (max (c * sz) n)) 0)) := by
                dsimp [-ne_eq, ovChunkBody_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
                  RAMProg.exec_whileFuel]
                simp only [RAMState.setReg_regs_self,
                  RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
                  RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 34),
                  RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 31),
                  h30, h28, hlt, ↓reduceIte, ne_eq, not_true_eq_false]
              rw [hBodySkip]; dsimp only
              have hsz_W : sz ≤ W := by
                have : sz ≤ g * sz := Nat.le_mul_of_pos_left sz hg1; omega
              have hn_W : n ≤ W := by
                have : n ≤ n * d := Nat.le_mul_of_pos_right n hd; omega
              refine ⟨⟨by simp [h0], by simp [h26], by simp [h28], by simp [h29], by simp [h30],
                by simpa using h32b, ?_, by simpa using hm0, by simpa using hm1,
                fun c' hc' ↦ by simpa using hfresh c' (by omega)⟩,
                by simp [chunkTime, hlt],
                by dsimp only [chunkStepBound]; omega, by repeat first | apply max_le | omega⟩
              simp only [RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 34),
                RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 31), h32iff]
              constructor
              · rintro ⟨i, j, hi, hk⟩
                have hle : c * sz ≤ (c + 1) * sz := Nat.mul_le_mul_right sz (by omega)
                exact ⟨i, j, lt_of_lt_of_le hi hle, hk⟩
              · rintro ⟨i, j, hi, hk⟩; exact ⟨i, j, by have := i.isLt; omega, hk⟩)
          st1
          ⟨by simp [st1, hGreg 0 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), st0],
           by simp [st1, hGreg 26 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), st0],
           by simp [st1, hGreg 28 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), st0],
           by simp [st1, g], by simp [st1],
           Or.inl (by simp [st1, hGreg 32 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), st0]),
           by simp [st1, hGreg 32 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), st0],
           fun a ↦ by simp [st1, hGmem, st0],
           fun a ↦ by simp [st1, hGmem, st0],
           fun c' _ ↦ ⟨fun k _ a ↦ by simp [st1, hGmem, st0], fun b' a ↦ by simp [st1, hGmem, st0]⟩⟩
        rcases hpL : RAMProg.execFor 31 ((ovChunkBody swap M).exec inp) g 0 st1 with ⟨stL, sL, mL⟩
        rw [hpL] at hchunkLoop; dsimp only at hchunkLoop
        rcases hchunkLoop with ⟨⟨_, _, _, _, _, hL32b, hL32iff, _, _, _⟩, hL_lo, hsL, hmL⟩
        have hmL' : mL ≤ W := hmL.trans (max_le (by
          have : g ≤ g * sz := Nat.le_mul_of_pos_right g hsz_pos; omega) le_rfl)
        have hrun : (ovChunkRAM swap p M).runInit inp =
            (((stL.setMem 0 0 (stL.regs 32)).setReg 33 1),
              12 + sG + sL,
              max (max 0 n) (max (max 1 d) (max 0 (max (max n (max d
                (max mG (max (max sz (max (max (n + g - 1)
                  (max (max (n + g) (max n g)) 1)) g))
                  (max g mL)))))
                (max (max 0 (max 0 (stL.regs 32))) 1))))) := by
          dsimp only [WordRAM.runInit_eq, ovChunkRAM_wExp, ovChunkRAM_outBanks,
            ovChunkRAM_outLenReg, ovChunkRAM_outBank, ovChunkRAM_prog]
          rw [hrun_ov_step, hr00, hr01]
          simp only [hn0, hd0, ↓reduceIte,
            show ((RAMState.init.setReg 28 n).setReg 0 d).setReg 32 0 = st0 from rfl, hpG,
            hGreg 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            show st0.regs 28 = n from by simp [st0],
            show stG.regs 29 = g from rfl,
            show (n + g - 1) / g = sz from rfl,
            show stG.setReg 30 sz = st1 from rfl]
          rw [show st1.regs 29 = g by simp [st1, g], hpL]
        have hsum_bound : sL ≤ g * (85 * n * (d + 1) + K + 125) +
            3 * ∑ c ∈ Finset.range g, chunkTime c := by
          have h1 : g + (Finset.range g).sum chunkStepBound =
              g * (85 * n * (d + 1) + K + 125) + 3 * ∑ c ∈ Finset.range g, chunkTime c := by
            have heq : ∀ c, chunkStepBound c =
                (85 * n * (d + 1) + K + 124) + 3 * chunkTime c := fun _ ↦ rfl
            simp_rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              ← Finset.mul_sum]
            ring
          rw [← h1]; exact hsL
        -- Word-boundedness via `ovChunk_wordBound`
        set totalSteps := 12 + sG + sL
        set Z' := inp.baseBound + (1 + totalSteps) + 2
        have hZ' : 16 ≤ Z' := by have := inp.two_le_baseBound; omega
        have hZ_Z2 : Z' ≤ Z' ^ 2 := by rw [sq]; exact Nat.le_mul_self Z'
        have hZ2_ge : 256 ≤ Z' ^ 2 := by rw [sq]; exact Nat.mul_le_mul hZ' hZ'
        have hZ4_ge : 256 * Z' ^ 2 ≤ Z' ^ 4 := by
          have : Z' ^ 4 = Z' ^ 2 * Z' ^ 2 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hZ2_ge
        have hZ6_ge : 256 * Z' ^ 4 ≤ Z' ^ 6 := by
          have : Z' ^ 6 = Z' ^ 2 * Z' ^ 4 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hZ2_ge
        have h12nd_Z4 : 12 * n * (d + 1) + 41 ≤ Z' ^ 4 := by
          have h1 : n * (d + 1) ≤ Z' ^ 2 := by
            calc n * (d + 1) ≤ Z' * Z' := Nat.mul_le_mul (by omega) (by omega)
              _ = Z' ^ 2 := by ring
          have h1' : 12 * n * (d + 1) = 12 * (n * (d + 1)) := by ring
          omega
        have hsupM_le : supM ≤ Z' ^ (6 * M.wExp) := by
          apply Finset.sup_le; intro c hc
          have hc' : c < g := Finset.mem_range.mp hc
          split_ifs with hlt
          · set off := c * sz
            set len := min sz (n - off)
            have hlen1 : 1 ≤ len := by omega
            have hle_n : off + len ≤ n := by omega
            set Xc := ovSlice I.A off len hle_n
            have hwbM : M.WordBounded (chunkInst c hlt) := by
              cases hsw : swap
              · simp only [chunkInst, hsw, Bool.false_eq_true, ↓reduceIte]
                exact (hM (ovDB Xc hlen1 hd) (ovQuery I.B hn hd) 0 1 (ovDB_sparse Xc hlen1 hd).1).1
              · simp only [chunkInst, hsw, ↓reduceIte]
                exact (hM (ovDB I.B hn hd) (ovQuery Xc hlen1 hd) 0 1 (ovDB_sparse I.B hn hd).1).1
            have hbd : (chunkInst c hlt).baseBound ≤ 12 * n * (d + 1) + 40 := by
              cases hsw : swap
              · simp only [chunkInst, hsw, Bool.false_eq_true, ↓reduceIte]
                have h1 := ovChunk_inst_baseBound Xc I.B hlen1 hn hd
                rw [max_eq_right (by omega)] at h1; exact h1
              · simp only [chunkInst, hsw, ↓reduceIte]
                have h1 := ovChunk_inst_baseBound I.B Xc hn hlen1 hd
                rw [max_eq_left (by omega)] at h1; exact h1
            have htm : M.time (chunkInst c hlt) ≤ sL := by
              have h1 := hL_lo c hc'
              dsimp only [chunkTime] at h1
              rwa [dite_eq_left_of_eq_true (eq_true hlt)] at h1
            have hbase_le : (chunkInst c hlt).baseBound + M.time (chunkInst c hlt) + 2 ≤
                Z' ^ 6 := by
              omega
            calc M.maxWord (chunkInst c hlt)
                ≤ ((chunkInst c hlt).baseBound + M.time (chunkInst c hlt) + 2) ^ M.wExp := hwbM
              _ ≤ (Z' ^ 6) ^ M.wExp := Nat.pow_le_pow_left hbase_le M.wExp
              _ = Z' ^ (6 * M.wExp) := (pow_mul Z' 6 M.wExp).symm
          · exact Nat.zero_le _
        refine ⟨?_, ?_, ?_, fun h ↦ absurd h hn0, fun _ h ↦ absurd h hd0,
          fun _ _ ↦ ⟨g, hg1, hgn, hngp, hgm1p, ?_⟩⟩
        · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hrun]; dsimp only
          exact ovChunk_wordBound M.wExp (M.outBank 0) p inp.baseBound n d g sz sG mG sL mL
            (stL.regs 32) supM inp.two_le_baseBound hn_bd hd_bd hgn hsz_le hmG hL32b hsupM_le hmL'
        · rw [WordRAM.evalRaw_eq, hrun]; simp [ovChunkRAM_outBanks,
            ovChunkRAM_outLenReg, ovChunkRAM_outBank]
        · rw [WordRAM.evalRaw_eq, hrun]
          simp only [ovChunkRAM_outBanks, ovChunkRAM_outLenReg,
            ovChunkRAM_outBank, RAMInput.read_eq, RAMState.setReg_regs_self,
            RAMState.setReg_mem, RAMState.setMem_eq, Nat.zero_lt_one, ↓reduceIte, and_self,
            hL32iff, OVInst.HasOrthogonalPair_iff]
          constructor
          · rintro ⟨i, j, _, hk⟩; exact ⟨i, j, hk⟩
          · rintro ⟨i, j, hk⟩; exact ⟨i, j, lt_of_lt_of_le i.isLt hgsz_ge, hk⟩
        · rw [WordRAM.time_eq, hrun]; dsimp only
          have hsum_eq : (∑ c ∈ Finset.range g, chunkTime c) =
              ∑ c ∈ Finset.range g,
                if h : c * sz < I.n then
                  let len := min sz (I.n - c * sz)
                  let hlen : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
                  let hle : c * sz + len ≤ I.n := by omega
                  let Xc := ovSlice I.A (c * sz) len hle
                  let inst :=
                    if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
                    else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
                  M.time inst
                else 0 := Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [← hsum_eq]
          change 1 + (12 + sG + sL) ≤ n * (5 * p + 15) +
            g * (85 * n * (d + 1) + K + 125) + 25 + 3 * ∑ c ∈ Finset.range g, chunkTime c
          clear * - hsG hsum_bound; omega
  exact ⟨fun I ↦ ⟨(hmain I).1, (hmain I).2.1, (hmain I).2.2.1⟩,
    fun I h ↦ (hmain I).2.2.2.1 h,
    fun I h1 h2 ↦ (hmain I).2.2.2.2.1 h1 h2,
    fun I hn hd ↦ (hmain I).2.2.2.2.2 hn hd⟩


end

end Papers.arxiv_2101_01945

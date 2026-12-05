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

public import Papers.arxiv_2101_01945.NonEnumCheckLowerOVPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Theorem 5.5 Query Builder & Multi-Call Subroutine Helper)

Completes the linear-time Word-RAM instance builder for Theorem 5.5:
- `ovBuildQueryProg` and `ovBuildQueryProg_spec`: writes `ovQuery Y` (bank `baseB + 3`) and
  endpoint pair `[0, 1]` (bank `baseB + 4`) in `O(qN * d)` steps.
- `ovBuildInstProg` and `ovBuildInstProg_spec`: composes `ovBuildDBProg` and `ovBuildQueryProg`
  to emit the exact 5-bank encoding `encodeTestInst (ovDB X, ovQuery Y, 0, 1)` into freshly zeroed
  banks `baseB .. baseB + 4` in `O((dbM + qN) * d)` steps.
- `RAMProg.embedSub_regBound_le` and `RAMProg.exec_embedSub_finite`: reusable multi-call
  subroutine lemma requiring only `∀ r < K, st.regs (rOff + r) = 0` (achieved by `resetRegs`),
  rather than zeroing infinitely many registers.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Query + Endpoints Builder `ovBuildQueryProg` -/

/-- Word-RAM program writing `(ovQuery Y hY hd).toPrefixTokens` into bank `baseB + 3` and `[0, 1]`
into bank `baseB + 4` (`baseB = r 5`), reading rows `r 3 .. r 3 + r 4 - 1` of dimension `r 0`
from input bank `qBank`. Sets length registers `r 9, r 10` and bank registers `r 14, r 15, r 16`,
using only scratch registers `17..25`. -/
@[expose] def ovBuildQueryProg (qBank : ℕ) : RAMProg :=
  RAMProg.seqList
    [ .assign 14 (.binOp .add (.reg 5) (.lit 3))
    , .assign 15 (.binOp .add (.reg 5) (.lit 4))
    , .assign 16 (.lit 1)
    , .store (.reg 14) (.lit 0) (.lit 5)
    , .store (.reg 14) (.lit 1) (.lit 3)
    , .store (.reg 14) (.lit 2) (.lit 5)
    , .assign 17 (.lit 3)
    , .forRange 19 (.reg 4)
        (RAMProg.seqList
          [ .ite (.binOp .lt (.binOp .add (.reg 19) (.lit 1)) (.reg 4))
              (RAMProg.seqList
                [ .store (.reg 14) (.reg 17) (.lit 6)
                , .assign 17 (.binOp .add (.reg 17) (.lit 1))
                ])
              .skip
          , .forRange 20 (.reg 0)
              (RAMProg.seqList
                [ .ite (.binOp .lt (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
                    (RAMProg.seqList
                      [ .store (.reg 14) (.reg 17) (.lit 5)
                      , .assign 17 (.binOp .add (.reg 17) (.lit 1))
                      ])
                    .skip
                , .readIn 21 qBank
                    (.binOp .add (.binOp .mul (.binOp .add (.reg 3) (.reg 19)) (.reg 0)) (.reg 20))
                , .store (.reg 14) (.reg 17) (.binOp .add (.lit 1) (.reg 21))
                , .assign 17 (.binOp .add (.reg 17) (.lit 1))
                ])
          ])
    , .store (.reg 14) (.reg 17) (.lit 3)
    , .assign 17 (.binOp .add (.reg 17) (.lit 1))
    , .store (.reg 15) (.lit 0) (.lit 0)
    , .store (.reg 15) (.lit 1) (.lit 1)
    , .assign 9 (.reg 17)
    , .assign 10 (.lit 2)
    ]

private theorem ovQuery_token_alt {n d : ℕ} (Y : Fin n → Fin d → Bool) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (j : ℕ) (hj : j + 1 < n) :
    (ovQuery Y hn hd).toPrefixTokens.getD (3 + j * (2 * d)) 0 = 6 := by
  have h1 : 3 + j * (2 * d) < 2 * n * d + 2 := by
    have : (j + 1) * (2 * d) ≤ n * (2 * d) := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
    have : (j + 1) * (2 * d) = j * (2 * d) + 2 * d := by ring
    have : n * (2 * d) = 2 * n * d := by ring
    omega
  rw [ovQuery_toPrefixTokens_getD]
  simp only [show 3 + j * (2 * d) ≠ 0 by omega, show 3 + j * (2 * d) ≠ 1 by omega,
    show 3 + j * (2 * d) ≠ 2 by omega, h1, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [ovAltAux_toPrefixTokens_getD]
  have h2 : j * (2 * d) < (n - 1) * (2 * d) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hmod : (j * (2 * d)) % (2 * d) = 0 := Nat.mul_mod_left j (2 * d)
  simp [h2, hmod]

private theorem ovQuery_token_word {n d : ℕ} (Y : Fin n → Fin d → Bool) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (j : ℕ) (hj : j < n) (r : ℕ) (hr : r < 2 * d - 1) :
    let base := if j + 1 < n then 3 + j * (2 * d) + 1 else 3 + j * (2 * d)
    (ovQuery Y hn hd).toPrefixTokens.getD (base + r) 0 =
      (ovWordRE (Y ⟨j, hj⟩) hd).toPrefixTokens.getD r 0 := by
  intro base
  have hmul : n * (2 * d) = 2 * n * d := by ring
  by_cases hj1 : j + 1 < n
  · have hbase : base = 3 + j * (2 * d) + 1 := by simp [base, hj1]
    have hlt1 : base + r < 2 * n * d + 2 := by
      have : (j + 2) * (2 * d) ≤ n * (2 * d) := Nat.mul_le_mul_right _ hj1
      have : (j + 2) * (2 * d) = j * (2 * d) + 4 * d := by ring
      omega
    rw [ovQuery_toPrefixTokens_getD]
    simp only [show base + r ≠ 0 by omega, show base + r ≠ 1 by omega,
      show base + r ≠ 2 by omega, hlt1, ↓reduceIte]
    rw [ovAltAux_toPrefixTokens_getD]
    have hsub : base + r - 3 = j * (2 * d) + (r + 1) := by omega
    have hlt2 : base + r - 3 < (n - 1) * (2 * d) := by
      have : (j + 1) * (2 * d) ≤ (n - 1) * (2 * d) := Nat.mul_le_mul_right _ (by omega)
      have : (j + 1) * (2 * d) = j * (2 * d) + 2 * d := by ring
      omega
    have hdiv : (base + r - 3) / (2 * d) = j := by
      rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * d),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (base + r - 3) % (2 * d) = r + 1 := by
      rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp [hlt2, hdiv, hmod]
  · have hjeq : j = n - 1 := by omega
    have hbase : base = 3 + (n - 1) * (2 * d) := by
      dsimp only [base]; simp only [hj1, ↓reduceIte]; rw [hjeq]
    have hlt1 : base + r < 2 * n * d + 2 := by
      have : (n - 1) * (2 * d) + 2 * d = 2 * n * d := by
        have : (n - 1 + 1) * (2 * d) = n * (2 * d) := by rw [Nat.sub_add_cancel hn]
        linarith
      omega
    rw [ovQuery_toPrefixTokens_getD]
    simp only [show base + r ≠ 0 by omega, show base + r ≠ 1 by omega,
      show base + r ≠ 2 by omega, hlt1, ↓reduceIte]
    rw [ovAltAux_toPrefixTokens_getD]
    have hsub : base + r - 3 = (n - 1) * (2 * d) + r := by omega
    have hge : ¬ base + r - 3 < (n - 1) * (2 * d) := by omega
    have hlt2 : base + r - 3 < (n - 1 + 1) * (2 * d) - 1 := by
      rw [Nat.sub_add_cancel hn, hmul]; omega
    simp only [hge, hlt2, ↓reduceIte, ↓reduceDIte, Nat.zero_add,
      show base + r - 3 - (n - 1) * (2 * d) = r by omega]
    have hfin : (⟨n - 1, by omega⟩ : Fin n) = ⟨j, hj⟩ := Fin.ext hjeq.symm
    rw [hfin]

-- `ovBuildQueryProg_spec` verifies the nested `forRange` loops writing `ovQuery Y` tokens.
/-- Exact specification of `ovBuildQueryProg qBank`: populates banks `baseB + 3` and `baseB + 4`
with the prefix tokens of `ovQuery Y hn hd` and `[0, 1]` in `O(n d)` steps. -/
theorem ovBuildQueryProg_spec (qBank : ℕ) (inp : RAMInput) (st : RAMState)
    {n d : ℕ} (Y : Fin n → Fin d → Bool) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (qOff baseB : ℕ)
    (hr0 : st.regs 0 = d) (hr3 : st.regs 3 = qOff) (hr4 : st.regs 4 = n)
    (hr5 : st.regs 5 = baseB)
    (hq : ∀ (j : Fin n) (k : Fin d),
      inp.read qBank ((qOff + j.val) * d + k.val) = if Y j k then 1 else 0)
    (hfresh3 : ∀ a, st.mem (baseB + 3) a = 0)
    (hfresh4 : ∀ a, st.mem (baseB + 4) a = 0) :
    let q := ovQuery Y hn hd
    let res := (ovBuildQueryProg qBank).exec inp st
    (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → (r < 17 ∨ 26 ≤ r) →
      res.1.regs r = st.regs r) ∧
    (∀ b, b ≠ baseB + 3 → b ≠ baseB + 4 → ∀ a, res.1.mem b a = st.mem b a) ∧
    res.1.regs 9 = 2 * n * d + 3 ∧
    res.1.regs 10 = 2 ∧
    res.1.regs 14 = baseB + 3 ∧
    res.1.regs 15 = baseB + 4 ∧
    res.1.regs 16 = 1 ∧
    (∀ a, res.1.mem (baseB + 3) a = q.toPrefixTokens.getD a 0) ∧
    (∀ a, res.1.mem (baseB + 4) a = if a = 0 then 0 else if a = 1 then 1 else 0) ∧
    res.2.1 ≤ 40 * n * d + 30 ∧
    res.2.2 ≤ max (baseB + 4) (max ((qOff + n) * d + 10) (2 * n * d + 10)) := by
  intro q
  set B := max (baseB + 4) (max ((qOff + n) * d + 10) (2 * n * d + 10))
  have hB_b : baseB + 4 ≤ B := le_max_left _ _
  have hB_in : (qOff + n) * d + 10 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_sz : 2 * n * d + 10 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hqOff_le : qOff + n ≤ (qOff + n) * d := by
    calc qOff + n = (qOff + n) * 1 := (Nat.mul_one _).symm
      _ ≤ (qOff + n) * d := Nat.mul_le_mul_left _ hd
  let BaseInv : RAMState → Prop := fun s ↦
    (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → (r < 17 ∨ 26 ≤ r) →
      s.regs r = st.regs r) ∧
    (∀ b, b ≠ baseB + 3 → b ≠ baseB + 4 → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ a, s.mem (baseB + 4) a = 0) ∧
    s.regs 14 = baseB + 3 ∧ s.regs 15 = baseB + 4 ∧ s.regs 16 = 1
  let c0 : List RAMProg :=
    [ .assign 14 (.binOp .add (.reg 5) (.lit 3))
    , .assign 15 (.binOp .add (.reg 5) (.lit 4))
    , .assign 16 (.lit 1)
    , .store (.reg 14) (.lit 0) (.lit 5)
    , .store (.reg 14) (.lit 1) (.lit 3)
    , .store (.reg 14) (.lit 2) (.lit 5)
    , .assign 17 (.lit 3)
    ]
  let kBody : RAMProg := RAMProg.seqList
    [ .ite (.binOp .lt (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
        (RAMProg.seqList
          [ .store (.reg 14) (.reg 17) (.lit 5)
          , .assign 17 (.binOp .add (.reg 17) (.lit 1))
          ])
        .skip
    , .readIn 21 qBank
        (.binOp .add (.binOp .mul (.binOp .add (.reg 3) (.reg 19)) (.reg 0)) (.reg 20))
    , .store (.reg 14) (.reg 17) (.binOp .add (.lit 1) (.reg 21))
    , .assign 17 (.binOp .add (.reg 17) (.lit 1))
    ]
  let jBody : RAMProg := RAMProg.seqList
    [ .ite (.binOp .lt (.binOp .add (.reg 19) (.lit 1)) (.reg 4))
        (RAMProg.seqList
          [ .store (.reg 14) (.reg 17) (.lit 6)
          , .assign 17 (.binOp .add (.reg 17) (.lit 1))
          ])
        .skip
    , .forRange 20 (.reg 0) kBody
    ]
  let c1 : List RAMProg := [.forRange 19 (.reg 4) jBody]
  let c2 : List RAMProg :=
    [ .store (.reg 14) (.reg 17) (.lit 3)
    , .assign 17 (.binOp .add (.reg 17) (.lit 1))
    , .store (.reg 15) (.lit 0) (.lit 0)
    , .store (.reg 15) (.lit 1) (.lit 1)
    , .assign 9 (.reg 17)
    , .assign 10 (.lit 2)
    ]
  have hsplit : ovBuildQueryProg qBank = RAMProg.seqList (c0 ++ (c1 ++ c2)) := rfl
  -- Chunk 0
  rcases hr0e : (RAMProg.seqList c0).exec inp st with ⟨st0, s0, m0⟩
  have hc0 : BaseInv st0 ∧ st0.regs 17 = 3 ∧
      (∀ a < 3, st0.mem (baseB + 3) a = q.toPrefixTokens.getD a 0) ∧
      (∀ a ≥ 3, st0.mem (baseB + 3) a = 0) ∧ s0 ≤ 12 ∧ m0 ≤ B := by
    have h0e : (RAMProg.seqList c0).exec inp st =
        (((((((st.setReg 14 (baseB + 3)).setReg 15 (baseB + 4)).setReg 16 1).setMem (baseB + 3) 0
          5).setMem (baseB + 3) 1 3).setMem (baseB + 3) 2 5).setReg 17 3, 9,
        max (max (baseB + 3) (max baseB 3))
          (max (max (baseB + 4) (max baseB 4))
            (max 1 (max (max (baseB + 3) (max 0 5))
              (max (max (baseB + 3) (max 1 3)) (max (max (baseB + 3) (max 2 5)) 3)))))) := by
      dsimp [-ne_eq, c0, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 16), hr5]
    rw [h0e] at hr0e; cases hr0e
    refine ⟨⟨fun r h9 h10 h14 h15 h16 h17 ↦ by
        simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 17),
          RAMState.setReg_regs_ne _ h16, RAMState.setReg_regs_ne _ h15,
          RAMState.setReg_regs_ne _ h14],
      fun b hb3 hb4 a ↦ by simp [RAMState.setMem_eq, hb3],
      fun a ↦ by simp [RAMState.setMem_eq, hfresh4 a],
      by simp [RAMState.setMem_regs], by simp [RAMState.setMem_regs],
      by simp [RAMState.setMem_regs]⟩, by simp, fun a ha ↦ ?_,
      fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 0 by omega, show a ≠ 1 by omega,
        show a ≠ 2 by omega, hfresh3 a],
      by omega, by repeat first | apply max_le | omega⟩
    rw [ovQuery_toPrefixTokens_getD]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp [RAMState.setMem_eq]
  rcases hc0 with ⟨h0B, h0pos, h0lt, h0ge, hs0, hm0⟩
  -- Chunk 1: outer loop over j = 0 .. n - 1
  let InvJ : ℕ → RAMState → Prop := fun j s ↦
    BaseInv s ∧
    s.regs 17 = (if j < n then 3 + j * (2 * d) else 2 * n * d + 2) ∧
    (∀ a < s.regs 17, s.mem (baseB + 3) a = q.toPrefixTokens.getD a 0) ∧
    (∀ a ≥ s.regs 17, s.mem (baseB + 3) a = 0)
  have hLJ := RAMProg.execFor_inv 19 (jBody.exec inp) n InvJ (fun _ ↦ 22 * d + 12) B
    (fun j hj sJ hJ ↦ by
      rcases hJ with ⟨hJB, hJpos, hJlt, hJge⟩
      have hposJ : sJ.regs 17 = 3 + j * (2 * d) := by simpa [hj] using hJpos
      have hn' : sJ.regs 4 = n := (hJB.1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans hr4
      have hd' : sJ.regs 0 = d := (hJB.1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans hr0
      have hoff' : sJ.regs 3 = qOff := (hJB.1 3 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans hr3
      have h2jd : (j + 1) * (2 * d) ≤ 2 * n * d := by
        have := Nat.mul_le_mul_right (2 * d) (by omega : j + 1 ≤ n)
        have : n * (2 * d) = 2 * n * d := by ring
        omega
      have h2jd' : (j + 1) * (2 * d) = j * (2 * d) + 2 * d := by ring
      -- Step 1 of jBody: emit `6` if `j + 1 < n`
      let sJ0 := sJ.setReg 19 j
      let base := if j + 1 < n then 3 + j * (2 * d) + 1 else 3 + j * (2 * d)
      let sA := if j + 1 < n then
          (sJ0.setMem (baseB + 3) (3 + j * (2 * d)) 6).setReg 17 (3 + j * (2 * d) + 1)
        else sJ0
      have hstepA : ∃ sA_s sA_m, (RAMProg.seqList
          [ .ite (.binOp .lt (.binOp .add (.reg 19) (.lit 1)) (.reg 4))
              (RAMProg.seqList
                [ .store (.reg 14) (.reg 17) (.lit 6)
                , .assign 17 (.binOp .add (.reg 17) (.lit 1))
                ])
              .skip
          ]).exec inp sJ0 = (sA, sA_s, sA_m) ∧ sA_s ≤ 10 ∧ sA_m ≤ B := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [sJ0, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 19),
          RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 19),
          RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 19),
          hn', hJB.2.2.2.1, hposJ]
        by_cases hj1 : j + 1 < n
        · simp only [hj1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, sA, sJ0]
          refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
          repeat first | apply max_le | omega
        · simp only [hj1, ↓reduceIte, ne_eq, not_true_eq_false, sA, sJ0]
          refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
          repeat first | apply max_le | omega
      rcases hstepA with ⟨sA_s, sA_m, hstepA_eq, hsA_s, hmA_m⟩
      have hA_inv : BaseInv sA ∧ sA.regs 19 = j ∧ sA.regs 17 = base ∧
          (∀ a < base, sA.mem (baseB + 3) a = q.toPrefixTokens.getD a 0) ∧
          (∀ a ≥ base, sA.mem (baseB + 3) a = 0) := by
        by_cases hj1 : j + 1 < n
        · have hb : base = 3 + j * (2 * d) + 1 := by simp [base, hj1]
          have hsA : sA = (sJ0.setMem (baseB + 3) (3 + j * (2 * d)) 6).setReg 17
              (3 + j * (2 * d) + 1) := by simp [sA, hj1]
          rw [hsA, hb]
          refine ⟨⟨fun r h9 h10 h14 h15 h16 h17 ↦ by
              simp [sJ0, RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 17),
                RAMState.setReg_regs_ne _ (by omega : r ≠ 19),
                hJB.1 r h9 h10 h14 h15 h16 h17],
            fun b hb3 hb4 a ↦ by simp [sJ0, RAMState.setMem_eq, hb3, hJB.2.1 b hb3 hb4 a],
            fun a ↦ by simp [sJ0, RAMState.setMem_eq, hJB.2.2.1 a],
            by simp [sJ0, RAMState.setMem_regs, hJB.2.2.2.1],
            by simp [sJ0, RAMState.setMem_regs, hJB.2.2.2.2.1],
            by simp [sJ0, RAMState.setMem_regs, hJB.2.2.2.2.2]⟩,
            by simp [sJ0, RAMState.setMem_regs], by simp, fun a ha ↦ ?_,
            fun a ha ↦ by
              simp only [sJ0, RAMState.setReg_mem, RAMState.setMem_eq,
                show a ≠ 3 + j * (2 * d) by omega, and_false, ↓reduceIte]
              exact hJge a (by omega)⟩
          by_cases he : a = 3 + j * (2 * d)
          · subst he
            rw [show q = ovQuery Y hn hd from rfl, ovQuery_token_alt Y hn hd j hj1]
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, and_self, ↓reduceIte]
          · simp only [sJ0, RAMState.setReg_mem, RAMState.setMem_eq, he, and_false, ↓reduceIte]
            exact hJlt a (by omega)
        · have hb : base = 3 + j * (2 * d) := by simp [base, hj1]
          have hsA : sA = sJ0 := by simp [sA, hj1]
          rw [hsA, hb]
          refine ⟨⟨fun r h9 h10 h14 h15 h16 h17 ↦ by
              simp [sJ0, RAMState.setReg_regs_ne _ (by omega : r ≠ 19),
                hJB.1 r h9 h10 h14 h15 h16 h17],
            hJB.2.1, hJB.2.2.1,
            by simp [sJ0, hJB.2.2.2.1], by simp [sJ0, hJB.2.2.2.2.1],
            by simp [sJ0, hJB.2.2.2.2.2]⟩,
            by simp [sJ0], by simp [sJ0, hposJ],
            fun a ha ↦ hJlt a (by omega), fun a ha ↦ hJge a (by omega)⟩
      -- Inner loop over k = 0 .. d - 1
      let InvK : ℕ → RAMState → Prop := fun k s ↦
        BaseInv s ∧ s.regs 19 = j ∧
        s.regs 17 = (if k < d then base + 2 * k else base + (2 * d - 1)) ∧
        (∀ a < s.regs 17, s.mem (baseB + 3) a = q.toPrefixTokens.getD a 0) ∧
        (∀ a ≥ s.regs 17, s.mem (baseB + 3) a = 0)
      have hLK := RAMProg.execFor_inv 20 (kBody.exec inp) d InvK (fun _ ↦ 20) B
        (fun k hk sK hK ↦ by
          rcases hK with ⟨hKB, hK19, hKpos, hKlt, hKge⟩
          have hposK : sK.regs 17 = base + 2 * k := by simpa [hk] using hKpos
          have hdK : sK.regs 0 = d := (hKB.1 0 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)).trans hr0
          have hoffK : sK.regs 3 = qOff := (hKB.1 3 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)).trans hr3
          set bit := inp.read qBank ((qOff + j) * d + k)
          have hbit_eq : bit = if Y ⟨j, hj⟩ ⟨k, hk⟩ then 1 else 0 := hq ⟨j, hj⟩ ⟨k, hk⟩
          have hbit1 : bit ≤ 1 := by rw [hbit_eq]; split_ifs <;> omega
          have haddr_B : (qOff + j) * d + k ≤ B := by
            have : (qOff + j + 1) * d ≤ (qOff + n) * d := Nat.mul_le_mul_right d (by omega)
            have : (qOff + j + 1) * d = (qOff + j) * d + d := by ring
            omega
          have hpos_B : base + 2 * k + 2 ≤ B := by
            have : base ≤ 3 + j * (2 * d) + 1 := by dsimp [base]; split_ifs <;> omega
            omega
          -- Evaluate `kBody` in the two cases `k + 1 < d` vs `k + 1 = d`
          let sK0 := sK.setReg 20 k
          by_cases hk1 : k + 1 < d
          · let sEnd := ((((sK0.setMem (baseB + 3) (base + 2 * k) 5).setReg 17
              (base + 2 * k + 1)).setReg 21 bit).setMem (baseB + 3) (base + 2 * k + 1)
              (1 + bit)).setReg 17 (base + 2 * k + 2)
            have hstep : ∃ sK_s sK_m, kBody.exec inp sK0 = (sEnd, sK_s, sK_m) ∧
                sK_s ≤ 20 ∧ sK_m ≤ B := by
              dsimp [-ne_eq, kBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
              simp only [sK0, RAMState.setReg_regs_self, RAMState.setMem_regs,
                RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 21),
                RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 21),
                RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 17),
                hdK, hoffK, hK19, hKB.2.2.2.1, hposK, hk1, ↓reduceIte, ne_eq, one_ne_zero,
                not_false_eq_true, bit, sEnd, show base + 2 * k + 1 + 1 = base + 2 * k + 2 by omega]
              refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
              repeat first | apply max_le | omega
            rcases hstep with ⟨sK_s, sK_m, hstep_eq, hsK_s, hmK_m⟩
            rw [hstep_eq]; dsimp only
            refine ⟨⟨⟨fun r h9 h10 h14 h15 h16 h17 ↦ by
                simp [sEnd, sK0, RAMState.setMem_regs,
                  RAMState.setReg_regs_ne _ (by omega : r ≠ 17),
                  RAMState.setReg_regs_ne _ (by omega : r ≠ 21),
                  RAMState.setReg_regs_ne _ (by omega : r ≠ 20),
                  hKB.1 r h9 h10 h14 h15 h16 h17],
              fun b hb3 hb4 a ↦ by
                simp [sEnd, sK0, RAMState.setMem_eq, hb3, hKB.2.1 b hb3 hb4 a],
              fun a ↦ by
                simp [sEnd, sK0, RAMState.setMem_eq, hKB.2.2.1 a],
              by simp [sEnd, sK0, RAMState.setMem_regs, hKB.2.2.2.1],
              by simp [sEnd, sK0, RAMState.setMem_regs, hKB.2.2.2.2.1],
              by simp [sEnd, sK0, RAMState.setMem_regs, hKB.2.2.2.2.2]⟩,
              by simp [sEnd, sK0, RAMState.setMem_regs, hK19],
              by simp [sEnd, hk1]; omega, fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
              hsK_s, hmK_m⟩
            · simp only [sEnd, RAMState.setReg_regs_self] at ha
              by_cases ha1 : a = base + 2 * k + 1
              · subst ha1
                have htok := ovQuery_token_word Y hn hd j hj (2 * k + 1) (by omega)
                dsimp only at htok
                have hwr : (ovWordRE (Y ⟨j, hj⟩) hd).toPrefixTokens.getD (2 * k + 1) 0 =
                    1 + bit := by
                  rw [ovWordRE_eq, ovWordAux_toPrefixTokens_getD, hbit_eq]
                  simp only [show 2 * k + 1 < 2 * (d - 1) by omega, ↓reduceIte,
                    show (2 * k + 1) % 2 ≠ 0 by omega, Nat.zero_add,
                    show (2 * k + 1) / 2 = k by omega, hk, ↓reduceDIte]
                  cases Y ⟨j, hj⟩ ⟨k, hk⟩ <;> rfl
                rw [show q = ovQuery Y hn hd from rfl,
                  show base + 2 * k + 1 = base + (2 * k + 1) by omega, htok, hwr]
                simp only [sEnd, RAMState.setReg_mem, RAMState.setMem_eq,
                  show base + (2 * k + 1) = base + 2 * k + 1 by omega, and_self, ↓reduceIte]
              · by_cases ha0 : a = base + 2 * k
                · subst ha0
                  have htok := ovQuery_token_word Y hn hd j hj (2 * k) (by omega)
                  dsimp only at htok
                  have hwr : (ovWordRE (Y ⟨j, hj⟩) hd).toPrefixTokens.getD (2 * k) 0 = 5 := by
                    rw [ovWordRE_eq, ovWordAux_toPrefixTokens_getD]
                    simp [show 2 * k < 2 * (d - 1) by omega]
                  rw [show q = ovQuery Y hn hd from rfl, htok, hwr]
                  simp only [sEnd, RAMState.setReg_mem, RAMState.setMem_eq, ha1, and_false,
                    and_self, ↓reduceIte]
                · simp only [sEnd, sK0, RAMState.setReg_mem, RAMState.setMem_eq, ha1, ha0,
                    and_false, ↓reduceIte]
                  exact hKlt a (by omega)
            · simp only [sEnd, RAMState.setReg_regs_self] at ha
              simp only [sEnd, sK0, RAMState.setReg_mem, RAMState.setMem_eq,
                show a ≠ base + 2 * k + 1 by omega, show a ≠ base + 2 * k by omega, and_false,
                ↓reduceIte]
              exact hKge a (by omega)
          · have hkeq : k = d - 1 := by omega
            let sEnd := ((sK0.setReg 21 bit).setMem (baseB + 3) (base + 2 * k)
              (1 + bit)).setReg 17 (base + 2 * k + 1)
            have hstep : ∃ sK_s sK_m, kBody.exec inp sK0 = (sEnd, sK_s, sK_m) ∧
                sK_s ≤ 20 ∧ sK_m ≤ B := by
              dsimp [-ne_eq, kBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
              simp only [sK0, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 21),
                RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 21),
                RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 20),
                RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
                hdK, hoffK, hK19, hKB.2.2.2.1, hposK, hk1, ↓reduceIte, ne_eq, not_true_eq_false,
                bit, sEnd]
              refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
              repeat first | apply max_le | omega
            rcases hstep with ⟨sK_s, sK_m, hstep_eq, hsK_s, hmK_m⟩
            rw [hstep_eq]; dsimp only
            refine ⟨⟨⟨fun r h9 h10 h14 h15 h16 h17 ↦ by
                simp [sEnd, sK0, RAMState.setMem_regs,
                  RAMState.setReg_regs_ne _ (by omega : r ≠ 17),
                  RAMState.setReg_regs_ne _ (by omega : r ≠ 21),
                  RAMState.setReg_regs_ne _ (by omega : r ≠ 20),
                  hKB.1 r h9 h10 h14 h15 h16 h17],
              fun b hb3 hb4 a ↦ by
                simp [sEnd, sK0, RAMState.setMem_eq, hb3, hKB.2.1 b hb3 hb4 a],
              fun a ↦ by
                simp [sEnd, sK0, RAMState.setMem_eq, hKB.2.2.1 a],
              by simp [sEnd, sK0, RAMState.setMem_regs, hKB.2.2.2.1],
              by simp [sEnd, sK0, RAMState.setMem_regs, hKB.2.2.2.2.1],
              by simp [sEnd, sK0, RAMState.setMem_regs, hKB.2.2.2.2.2]⟩,
              by simp [sEnd, sK0, RAMState.setMem_regs, hK19],
              by simp [sEnd, hk1]; omega, fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
              hsK_s, hmK_m⟩
            · simp only [sEnd, RAMState.setReg_regs_self] at ha
              by_cases ha0 : a = base + 2 * k
              · subst ha0
                have htok := ovQuery_token_word Y hn hd j hj (2 * k) (by omega)
                dsimp only at htok
                have hwr : (ovWordRE (Y ⟨j, hj⟩) hd).toPrefixTokens.getD (2 * k) 0 = 1 + bit := by
                  rw [ovWordRE_eq, ovWordAux_toPrefixTokens_getD, hbit_eq]
                  simp only [show ¬ 2 * k < 2 * (d - 1) by omega,
                    eq_true (show 2 * k = 2 * (d - 1) by omega), ↓reduceIte, Nat.zero_add,
                    show d - 1 < d by omega, ↓reduceDIte]
                  have hkeq' : (⟨d - 1, by omega⟩ : Fin d) = ⟨k, hk⟩ := Fin.ext hkeq.symm
                  rw [hkeq']; cases Y ⟨j, hj⟩ ⟨k, hk⟩ <;> rfl
                rw [show q = ovQuery Y hn hd from rfl, htok, hwr]
                simp only [sEnd, RAMState.setReg_mem, RAMState.setMem_eq, and_self, ↓reduceIte]
              · simp only [sEnd, sK0, RAMState.setReg_mem, RAMState.setMem_eq, ha0, and_false,
                  ↓reduceIte]
                exact hKlt a (by omega)
            · simp only [sEnd, RAMState.setReg_regs_self] at ha
              simp only [sEnd, sK0, RAMState.setReg_mem, RAMState.setMem_eq,
                show a ≠ base + 2 * k by omega, and_false, ↓reduceIte]
              exact hKge a (by omega))
        sA ⟨hA_inv.1, hA_inv.2.1, by simp [show 0 < d by omega, hA_inv.2.2.1],
          by simpa [hA_inv.2.2.1] using hA_inv.2.2.2.1,
          by simpa [hA_inv.2.2.1] using hA_inv.2.2.2.2⟩
      rcases hrK : RAMProg.execFor 20 (kBody.exec inp) d 0 sA with ⟨sKF, sKS, mK⟩
      rw [hrK] at hLK; dsimp only at hLK
      rcases hLK with ⟨⟨hKFB, _, hKFpos, hKFlt, hKFge⟩, hsK, hmK⟩
      have hdA : sA.regs 0 = d := (hA_inv.1.1 0 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans hr0
      have hjBody_run : jBody.exec inp sJ0 = (sKF, sA_s + (1 + sKS), max sA_m (max d mK)) := by
        have hspJ : jBody = RAMProg.seqList
            ([ .ite (.binOp .lt (.binOp .add (.reg 19) (.lit 1)) (.reg 4))
                (RAMProg.seqList
                  [ .store (.reg 14) (.reg 17) (.lit 6)
                  , .assign 17 (.binOp .add (.reg 17) (.lit 1))
                  ])
                .skip
            ] ++ [.forRange 20 (.reg 0) kBody]) := rfl
        rw [hspJ, seqList_append_exec_ov, hstepA_eq]; dsimp only
        have hf : (RAMProg.seqList [.forRange 20 (.reg 0) kBody]).exec inp sA =
            (sKF, 1 + sKS, max d mK) := by
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          rw [hdA, hrK]
        rw [hf]
      rw [hjBody_run]; dsimp only
      have hsK_le : sKS ≤ 21 * d := by
        have : (Finset.range d).sum (fun _ ↦ 20) = 20 * d := by simp; ring
        omega
      have hmK_B : mK ≤ B := hmK.trans (max_le (by omega) le_rfl)
      have hposF : sKF.regs 17 = if j + 1 < n then 3 + (j + 1) * (2 * d) else 2 * n * d + 2 := by
        simp only [lt_irrefl, ↓reduceIte] at hKFpos
        rw [hKFpos]
        by_cases hj1 : j + 1 < n
        · simp only [hj1, ↓reduceIte, base]; omega
        · have hjeq : j + 1 = n := by omega
          simp only [hj1, ↓reduceIte, base]
          have : (j + 1) * (2 * d) = 2 * n * d := by rw [hjeq]; ring
          omega
      refine ⟨⟨hKFB, hposF, hKFlt, hKFge⟩, by omega, ?_⟩
      repeat first | apply max_le | exact hmA_m | exact hmK_B | omega)
    st0 ⟨h0B, by simp [show 0 < n by omega, h0pos], by simpa [h0pos] using h0lt,
      by simpa [h0pos] using h0ge⟩
  rcases hrJ : RAMProg.execFor 19 (jBody.exec inp) n 0 st0 with ⟨st1, s1, m1⟩
  rw [hrJ] at hLJ; dsimp only at hLJ
  rcases hLJ with ⟨⟨h1B, h1pos, h1lt, h1ge⟩, hs1, hm1⟩
  have h1pos' : st1.regs 17 = 2 * n * d + 2 := by simpa using h1pos
  have hc1 : (RAMProg.seqList c1).exec inp st0 = (st1, 1 + s1, max n m1) := by
    dsimp [-ne_eq, c1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    have hr4' : st0.regs 4 = n := (h0B.1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hr4
    rw [hr4', hrJ]
  -- Chunk 2: final '#' token, bank 4 = [0, 1], length registers
  let stF := (((((st1.setMem (baseB + 3) (2 * n * d + 2) 3).setReg 17 (2 * n * d + 3)).setMem
    (baseB + 4) 0 0).setMem (baseB + 4) 1 1).setReg 9 (2 * n * d + 3)).setReg 10 2
  have hc2 : (RAMProg.seqList c2).exec inp st1 =
      (stF, 7,
        max (max (baseB + 3) (max (2 * n * d + 2) 3))
          (max (max (2 * n * d + 3) (max (2 * n * d + 2) 1))
            (max (max (baseB + 4) (max 0 0))
              (max (max (baseB + 4) (max 1 1)) (max (2 * n * d + 3) 2))))) := by
    dsimp [-ne_eq, c2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
      h1B.2.2.2.1, h1B.2.2.2.2.1, h1pos', stF]
  have hrun : (ovBuildQueryProg qBank).exec inp st =
      (stF, s0 + ((1 + s1) + 7),
        max m0 (max (max n m1)
          (max (max (baseB + 3) (max (2 * n * d + 2) 3))
            (max (max (2 * n * d + 3) (max (2 * n * d + 2) 1))
              (max (max (baseB + 4) (max 0 0))
                (max (max (baseB + 4) (max 1 1)) (max (2 * n * d + 3) 2))))))) := by
    rw [hsplit]
    rw [seqList_append_exec_ov, hr0e]; dsimp only
    rw [seqList_append_exec_ov, hc1]; dsimp only
    rw [hc2]
  rw [hrun]; dsimp only
  have hs1_le : s1 ≤ n * (22 * d + 13) := by
    have : (Finset.range n).sum (fun _ ↦ 22 * d + 12) = n * (22 * d + 12) := by simp
    have : n + n * (22 * d + 12) = n * (22 * d + 13) := by ring
    omega
  have hm1_B : m1 ≤ B := hm1.trans (max_le (by omega) le_rfl)
  refine ⟨fun r h9 h10 h14 h15 h16 h17 ↦ by
      simp [stF, RAMState.setMem_regs, RAMState.setReg_regs_ne _ h10,
        RAMState.setReg_regs_ne _ h9, RAMState.setReg_regs_ne _ (by omega : r ≠ 17),
        h1B.1 r h9 h10 h14 h15 h16 h17],
    fun b hb3 hb4 a ↦ by simp [stF, RAMState.setMem_eq, hb3, hb4, h1B.2.1 b hb3 hb4 a],
    by simp [stF], by simp [stF],
    by simp [stF, RAMState.setMem_regs, h1B.2.2.2.1],
    by simp [stF, RAMState.setMem_regs, h1B.2.2.2.2.1],
    by simp [stF, RAMState.setMem_regs, h1B.2.2.2.2.2],
    fun a ↦ ?_, fun a ↦ ?_,
    by
      have hmul : n * (22 * d + 13) = 22 * (n * d) + 13 * n := by ring
      have h40 : 40 * n * d = 40 * (n * d) := by ring
      have hnd : n ≤ n * d := by nlinarith
      omega,
    by repeat first | apply max_le | exact hm0 | exact hm1_B | omega⟩
  · by_cases ha : a < 2 * n * d + 2
    · simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq,
        show baseB + 3 ≠ baseB + 4 by omega, false_and, show a ≠ 2 * n * d + 2 by omega,
        and_false, ↓reduceIte]
      exact h1lt a (by omega)
    · by_cases hae : a = 2 * n * d + 2
      · subst hae
        have hnd1 : 1 ≤ n * d := Nat.mul_pos hn hd
        have h2nd : 2 * n * d = 2 * (n * d) := by ring
        rw [show q = ovQuery Y hn hd from rfl, ovQuery_toPrefixTokens_getD]
        simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq,
          show baseB + 3 ≠ baseB + 4 by omega, and_self, show 2 * n * d + 2 ≠ 0 by omega,
          show 2 * n * d + 2 ≠ 1 by omega, show 2 * n * d + 2 ≠ 2 by omega, lt_irrefl,
          ↓reduceIte]
      · rw [show q = ovQuery Y hn hd from rfl, ovQuery_toPrefixTokens_getD]
        simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq,
          show baseB + 3 ≠ baseB + 4 by omega, hae, and_false, show a ≠ 0 by omega,
          show a ≠ 1 by omega, show a ≠ 2 by omega, show ¬ a < 2 * n * d + 2 by omega,
          ↓reduceIte]
        exact h1ge a (by omega)
  · by_cases ha1 : a = 1
    · subst ha1; simp [stF, RAMState.setMem_eq]
    · by_cases ha0 : a = 0
      · subst ha0; simp [stF, RAMState.setMem_eq]
      · simp [stF, RAMState.setMem_eq, ha1, ha0, h1B.2.2.1 a]

/-! ### 2. Combined 5-Bank Instance Builder `ovBuildInstProg` -/

/-- Combined Word-RAM instance builder populating banks `baseB .. baseB + 4` with
`encodeTestInst (ovDB X hX hd, ovQuery Y hY hd, 0, 1)`. -/
@[expose] def ovBuildInstProg (dbBank qBank : ℕ) : RAMProg :=
  .seq (ovBuildDBProg dbBank) (ovBuildQueryProg qBank)

/-- Length-register mapping for `ovBuildInstProg`: banks `0..4` live in registers `6..10`, and
banks `≥ 5` map to register `26` (kept at `0`). -/
@[expose] def ovInstLenReg (b : ℕ) : ℕ :=
  if b < 5 then 6 + b else 26

theorem ovInstLenReg_eq (b : ℕ) :
    ovInstLenReg b = if b < 5 then 6 + b else 26 := rfl

/-- Bank-index register mapping for `ovBuildInstProg`: banks `0..4` live in registers `11..15`,
and banks `≥ 5` map to register `16` (holding clean zero bank `1`). -/
@[expose] def ovInstBankReg (b : ℕ) : ℕ :=
  if b < 5 then 11 + b else 16

theorem ovInstBankReg_eq (b : ℕ) :
    ovInstBankReg b = if b < 5 then 11 + b else 16 := rfl

theorem ovBuildInstProg_spec (dbBank qBank : ℕ) (inp : RAMInput) (st : RAMState)
    {m n d : ℕ} (X : Fin m → Fin d → Bool) (Y : Fin n → Fin d → Bool)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (dbOff qOff baseB : ℕ)
    (hr0 : st.regs 0 = d) (hr1 : st.regs 1 = dbOff) (hr2 : st.regs 2 = m)
    (hr3 : st.regs 3 = qOff) (hr4 : st.regs 4 = n) (hr5 : st.regs 5 = baseB)
    (hr26 : st.regs 26 = 0)
    (hdb : ∀ (i : Fin m) (j : Fin d),
      inp.read dbBank ((dbOff + i.val) * d + j.val) = if X i j then 1 else 0)
    (hq : ∀ (j : Fin n) (k : Fin d),
      inp.read qBank ((qOff + j.val) * d + k.val) = if Y j k then 1 else 0)
    (hfresh : ∀ k < 5, ∀ a, st.mem (baseB + k) a = 0)
    (hzero1 : ∀ a, st.mem 1 a = 0) (hbaseB_ge2 : 2 ≤ baseB) :
    let inst := encodeTestInst (ovDB X hm hd, ovQuery Y hn hd, 0, 1)
    let res := (ovBuildInstProg dbBank qBank).exec inp st
    (∀ r, r < 6 ∨ 26 ≤ r → res.1.regs r = st.regs r) ∧
    (∀ b, (b < baseB ∨ baseB + 5 ≤ b) → ∀ a, res.1.mem b a = st.mem b a) ∧
    (∀ b, res.1.regs (ovInstLenReg b) = inst.bankLen b) ∧
    (∀ b a, res.1.mem (res.1.regs (ovInstBankReg b)) a = inst.read b a) ∧
    (∀ b, res.1.regs (ovInstBankReg b) ≤ baseB + 4) ∧
    (∀ b, b < 5 → res.1.regs (ovInstBankReg b) = baseB + b) ∧
    (∀ b, 5 ≤ b → res.1.regs (ovInstBankReg b) = 1) ∧
    res.2.1 ≤ 45 * m * (d + 1) + 40 * n * d + 80 ∧
    res.2.2 ≤ max (baseB + 4)
      (max ((dbOff + m) * d + 10)
        (max ((qOff + n) * d + 10)
          (max (10 * m * (d + 1) + 20) (2 * n * d + 10)))) := by
  intro inst
  have h1 := ovBuildDBProg_spec dbBank inp st X hm hd dbOff baseB hr0 hr1 hr2 hr5 hdb
    (fun k hk ↦ hfresh k (by omega))
  rcases hp1 : (ovBuildDBProg dbBank).exec inp st with ⟨st1, s1, m1⟩
  dsimp only at h1; rw [hp1] at h1; dsimp only at h1
  rcases h1 with ⟨h1reg, h1mem, h1r6, h1r7, h1r8, h1r11, h1r12, h1r13, h1data, hs1, hm1⟩
  have h2 := ovBuildQueryProg_spec qBank inp st1 Y hn hd qOff baseB
    ((h1reg 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      hr0)
    ((h1reg 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      hr3)
    ((h1reg 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      hr4)
    ((h1reg 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      hr5)
    hq
    (fun a ↦ (h1mem (baseB + 3) (by omega) (by omega) (by omega) a).trans (hfresh 3 (by omega) a))
    (fun a ↦ (h1mem (baseB + 4) (by omega) (by omega) (by omega) a).trans (hfresh 4 (by omega) a))
  rcases hp2 : (ovBuildQueryProg qBank).exec inp st1 with ⟨st2, s2, m2⟩
  dsimp only at h2; rw [hp2] at h2; dsimp only at h2
  rcases h2 with ⟨h2reg, h2mem, h2r9, h2r10, h2r14, h2r15, h2r16, h2q, h2ep, hs2, hm2⟩
  have hexec : (ovBuildInstProg dbBank qBank).exec inp st = (st2, s1 + s2, max m1 m2) := by
    dsimp [-ne_eq, ovBuildInstProg, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]; rw [hp1]; dsimp only; rw [hp2]
  rw [hexec]; dsimp only
  have hspecD := encodeAdjGraph_spec (ovDB X hm hd).toAdjSigmaGraph
  dsimp only at hspecD
  have hD_N : (ovDB X hm hd).toAdjSigmaGraph.numVerts = 2 + m * (d + 1) := rfl
  have hD_K : Fintype.card (Fin 3) + 1 = 4 := by decide
  have hlen_eq : ∀ b, st2.regs (ovInstLenReg b) = inst.bankLen b := by
    intro b
    by_cases hb : b < 5
    · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
      · simp [ovInstLenReg, inst, encodeTestInst_eq, encodeDBQuery_eq,
          encodeAdjGraph_eq,
          h2reg 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1r6]
      · simp only [ovInstLenReg, show (1 : ℕ) < 5 by decide, ↓reduceIte,
          h2reg 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1r7]
        simp only [inst, encodeTestInst_eq, encodeDBQuery_eq, RAMInput.bankLen_eq,
          show (1 : ℕ) < 5 by decide, show (1 : ℕ) < 4 by decide, show (1 : ℕ) < 3 by decide,
          ↓reduceIte]
        have hbl1 : (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).len 1 =
            (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).bankLen 1 := rfl
        rw [hbl1, hspecD.2.1, hD_N, hD_K]; ring
      · simp only [ovInstLenReg, show (2 : ℕ) < 5 by decide, ↓reduceIte,
          h2reg 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1r8]
        simp only [inst, encodeTestInst_eq, encodeDBQuery_eq, RAMInput.bankLen_eq,
          show (2 : ℕ) < 5 by decide, show (2 : ℕ) < 4 by decide, show (2 : ℕ) < 3 by decide,
          ↓reduceIte]
        have hbl2 : (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).len 2 =
            (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).bankLen 2 := rfl
        rw [hbl2]; exact hspecD.2.2.1.symm
      · simp [ovInstLenReg, inst, encodeTestInst_eq, encodeDBQuery_eq,
          RE.length_toPrefixTokens, ovQuery_nodeCount, h2r9]
      · simp [ovInstLenReg, inst, encodeTestInst_eq, h2r10]
    · simp [ovInstLenReg, hb, inst, encodeTestInst_eq, RAMInput.bankLen_eq,
        h2reg 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        h1reg 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr26]
  have hbk_lt5 : ∀ b < 5, st2.regs (ovInstBankReg b) = baseB + b := by
    intro b hb
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [ovInstBankReg,
        h2reg 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1r11]
    · simp [ovInstBankReg,
        h2reg 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1r12]
    · simp [ovInstBankReg,
        h2reg 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1r13]
    · simp [ovInstBankReg, h2r14]
    · simp [ovInstBankReg, h2r15]
  have hbk_ge5 : ∀ b, 5 ≤ b → st2.regs (ovInstBankReg b) = 1 := fun b hb ↦ by
    simp [ovInstBankReg, show ¬ b < 5 by omega, h2r16]
  refine ⟨fun r hr ↦ (h2reg r (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (h1reg r (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)),
    fun b hb a ↦ (h2mem b (by omega) (by omega) a).trans
      (h1mem b (by omega) (by omega) (by omega) a),
    hlen_eq, fun b a ↦ ?_,
    fun b ↦ by
      by_cases hb : b < 5
      · rw [hbk_lt5 b hb]; omega
      · rw [hbk_ge5 b (by omega)]; omega,
    hbk_lt5, hbk_ge5, by omega,
    max_le (hm1.trans (by repeat first | apply max_le | omega))
      (hm2.trans (by repeat first | apply max_le | omega))⟩
  by_cases hb : b < 5
  · rw [hbk_lt5 b hb]
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [h2mem (baseB + 0) (by omega) (by omega) a, h1data 0 (by omega) a]
      simp [inst, encodeTestInst_eq, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
    · rw [h2mem (baseB + 1) (by omega) (by omega) a, h1data 1 (by omega) a]
      simp [inst, encodeTestInst_eq, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
    · rw [h2mem (baseB + 2) (by omega) (by omega) a, h1data 2 (by omega) a]
      simp [inst, encodeTestInst_eq, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
    · rw [h2q a]
      by_cases ha : a < (ovQuery Y hn hd).toPrefixTokens.length
      · simp [inst, encodeTestInst_eq, encodeDBQuery_eq, ha]
      · simp only [inst, encodeTestInst_eq, encodeDBQuery_eq, RAMInput.read_eq,
          show (3 : ℕ) < 5 by decide, show (3 : ℕ) < 4 by decide, show ¬ (3 : ℕ) < 3 by decide,
          ↓reduceIte, ha]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · rw [h2ep a]
      simp only [inst, encodeTestInst_eq, RAMInput.read_eq, show (4 : ℕ) < 5 by decide,
        show ¬ (4 : ℕ) < 4 by decide, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · by_cases ha1 : a = 1
        · subst ha1; simp
        · simp [ha0, ha1, show ¬ a < 2 by omega]
  · rw [hbk_ge5 b (by omega), h2mem 1 (by omega) (by omega) a,
      h1mem 1 (by omega) (by omega) (by omega) a, hzero1 a]
    simp [inst, encodeTestInst_eq, RAMInput.read_eq, hb]

/-! ### 3. Reusable Multi-Call `embedSub` Helper (Finite Register Reset) -/

theorem RAMExpr.shiftRegs_redirectIn_regBound (e : RAMExpr) (rOff : ℕ) (lenReg : ℕ → ℕ)
    (hlen : ∀ b, lenReg b < rOff) :
    ((e.shiftRegs rOff).redirectIn lenReg).regBound ≤ rOff + e.regBound := by
  induction e with
  | lit _ => simp
  | reg r => simp
  | inLen b =>
    have := hlen b
    simp; omega
  | binOp _ _ _ ih₁ ih₂ =>
    simp only [
      RAMExpr.shiftRegs_binOp,
      RAMExpr.redirectIn_binOp,
      RAMExpr.regBound_binOp]
    exact max_le (ih₁.trans (by omega)) (ih₂.trans (by omega))

theorem RAMProg.embedSub_regBound_le (p : RAMProg) (rOff rSlice : ℕ) (hrSlice : rSlice < rOff)
    (lenReg inBankReg : ℕ → ℕ) (hlen : ∀ b, lenReg b < rOff) (hbk : ∀ b, inBankReg b < rOff) :
    (p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).regBound ≤
      rOff + p.regBound := by
  induction p with
  | skip => simp [RAMProg.embedSub_eq]
  | assign r e =>
    have he := RAMExpr.shiftRegs_redirectIn_regBound e rOff lenReg hlen
    simp only [RAMProg.embedSub_eq, RAMProg.shiftRegs_assign,
      RAMProg.sliceMem_assign,
      RAMProg.redirectIn_assign,
      RAMProg.regBound_assign]
    exact max_le (by omega) (he.trans (by omega))
  | readIn r b idx =>
    have hi := RAMExpr.shiftRegs_redirectIn_regBound idx rOff lenReg hlen
    have hb := hbk b
    simp only [RAMProg.embedSub_eq,
      RAMProg.shiftRegs_readIn,
      RAMProg.sliceMem_readIn,
      RAMProg.redirectIn_readIn,
      RAMProg.regBound_readIn, RAMProg.regBound_load,
      RAMExpr.regBound_reg]
    exact max_le (by omega) (max_le (by omega) (hi.trans (by omega)))
  | load r bank addr =>
    have hb := RAMExpr.shiftRegs_redirectIn_regBound bank rOff lenReg hlen
    have ha := RAMExpr.shiftRegs_redirectIn_regBound addr rOff lenReg hlen
    simp only [RAMProg.embedSub_eq,
      RAMProg.shiftRegs_load,
      RAMProg.sliceMem_load,
      RAMProg.redirectIn_load,
      RAMProg.regBound_load,
      RAMExpr.redirectIn_reg,
      RAMExpr.redirectIn_binOp,
      RAMExpr.regBound_reg, RAMExpr.regBound_binOp]
    exact max_le (by omega) (max_le (max_le (by omega) (hb.trans (by omega))) (ha.trans (by omega)))
  | store bank addr val =>
    have hb := RAMExpr.shiftRegs_redirectIn_regBound bank rOff lenReg hlen
    have ha := RAMExpr.shiftRegs_redirectIn_regBound addr rOff lenReg hlen
    have hv := RAMExpr.shiftRegs_redirectIn_regBound val rOff lenReg hlen
    simp only [RAMProg.embedSub_eq, RAMProg.shiftRegs_store, RAMProg.sliceMem_store,
      RAMProg.redirectIn_store, RAMProg.regBound_store, RAMExpr.redirectIn_reg,
      RAMExpr.redirectIn_binOp, RAMExpr.regBound_reg, RAMExpr.regBound_binOp]
    exact max_le (max_le (by omega) (hb.trans (by omega)))
      (max_le (ha.trans (by omega)) (hv.trans (by omega)))
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [RAMProg.embedSub_eq, RAMProg.shiftRegs_seq, RAMProg.sliceMem_seq,
      RAMProg.redirectIn_seq, RAMProg.regBound_seq]
    exact max_le (ih₁.trans (by omega)) (ih₂.trans (by omega))
  | ite c p₁ p₂ ih₁ ih₂ =>
    have hc := RAMExpr.shiftRegs_redirectIn_regBound c rOff lenReg hlen
    simp only [RAMProg.embedSub_eq, RAMProg.shiftRegs_ite, RAMProg.sliceMem_ite,
      RAMProg.redirectIn_ite, RAMProg.regBound_ite]
    exact max_le (hc.trans (by omega)) (max_le (ih₁.trans (by omega)) (ih₂.trans (by omega)))
  | forRange r b body ih =>
    have hb := RAMExpr.shiftRegs_redirectIn_regBound b rOff lenReg hlen
    simp only [RAMProg.embedSub_eq, RAMProg.shiftRegs_forRange, RAMProg.sliceMem_forRange,
      RAMProg.redirectIn_forRange, RAMProg.regBound_forRange]
    exact max_le (by omega) (max_le (hb.trans (by omega)) (ih.trans (by omega)))
  | whileFuel f c body ih =>
    have hf := RAMExpr.shiftRegs_redirectIn_regBound f rOff lenReg hlen
    have hc := RAMExpr.shiftRegs_redirectIn_regBound c rOff lenReg hlen
    simp only [RAMProg.embedSub_eq, RAMProg.shiftRegs_whileFuel, RAMProg.sliceMem_whileFuel,
      RAMProg.redirectIn_whileFuel, RAMProg.regBound_whileFuel]
    exact max_le (hf.trans (by omega)) (max_le (hc.trans (by omega)) (ih.trans (by omega)))

/-- Multi-call version of `RAMProg.exec_embedSub`: requires only that the first `K` registers
starting at `rOff` (`K ≥ p.regBound`) are zeroed (e.g., via `RAMProg.resetRegs rOff K`), and
guarantees exact simulation on all registers `< rOff + K`, all memory, steps, and maxWord. -/
theorem RAMProg.exec_embedSub_finite (p : RAMProg) (rOff rSlice K : ℕ)
    (hrSlice : rSlice < rOff) (hK : p.regBound ≤ K)
    (lenReg inBankReg : ℕ → ℕ)
    (hlenReg : ∀ b, lenReg b < rOff) (hinBankReg : ∀ b, inBankReg b < rOff)
    (inp₁ inp₂ : RAMInput) (st₂ : RAMState)
    (hregs : ∀ r < K, st₂.regs (rOff + r) = 0)
    (hmem : ∀ b a, st₂.mem (Nat.pair (st₂.regs rSlice) b) a = 0)
    (hlen : ∀ b, st₂.regs (lenReg b) = inp₁.bankLen b)
    (hinData : ∀ b a, st₂.mem (st₂.regs (inBankReg b)) a = inp₁.read b a)
    (hdisj : ∀ b b', st₂.regs (inBankReg b) ≠ Nat.pair (st₂.regs rSlice) b')
    (hinBankBound : ∀ b, st₂.regs (inBankReg b) ≤ st₂.regs rSlice + inp₁.baseBound) :
    let ep := p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))
    let (st₁', s₁, m₁) := p.exec inp₁ .init
    let (st₂', s₂, m₂) := ep.exec inp₂ st₂
    (∀ r < K, st₂'.regs (rOff + r) = st₁'.regs r) ∧
    (∀ r < rOff, st₂'.regs r = st₂.regs r) ∧
    (∀ b a, st₂'.mem (Nat.pair (st₂.regs rSlice) b) a = st₁'.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair (st₂.regs rSlice) b') → st₂'.mem b a = st₂.mem b a) ∧
    s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
    m₂ ≤ (max (max (st₂.regs rSlice) m₁) (inp₁.baseBound + 1) + 2) ^ 2 := by
  let ep := p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))
  let st₀ : RAMState :=
    { regs := fun r ↦ if rOff + K ≤ r then 0 else st₂.regs r
      mem := st₂.mem }
  have hrb : ep.regBound ≤ rOff + K :=
    (RAMProg.embedSub_regBound_le p rOff rSlice hrSlice lenReg inBankReg hlenReg hinBankReg).trans
      (by omega)
  have hcongr := RAMProg.exec_congr_regs_lt ep inp₂ hrb st₂ st₀
    (fun r hr ↦ by simp [st₀, show ¬ rOff + K ≤ r by omega]) rfl
  have h0_regs : ∀ r, st₀.regs (rOff + r) = RAMState.init.regs r := fun r ↦ by
    dsimp only [st₀, RAMState.init_eq]
    by_cases hr : r < K
    · simp [show ¬ rOff + K ≤ rOff + r by omega, hregs r hr]
    · simp [show rOff + K ≤ rOff + r by omega]
  have h0_slice : st₀.regs rSlice = st₂.regs rSlice := by
    simp [st₀, show ¬ rOff + K ≤ rSlice by omega]
  have h0_len : ∀ b, st₀.regs (lenReg b) = inp₁.bankLen b := fun b ↦ by
    have := hlenReg b; simp [st₀, show ¬ rOff + K ≤ lenReg b by omega, hlen b]
  have h0_bank : ∀ b, st₀.regs (inBankReg b) = st₂.regs (inBankReg b) := fun b ↦ by
    have := hinBankReg b; simp [st₀, show ¬ rOff + K ≤ inBankReg b by omega]
  have hsim := RAMProg.exec_embedSub p rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg
    inp₁ inp₂ .init st₀ h0_regs (by rw [h0_slice]; exact hmem) h0_len
    (fun b a ↦ by rw [h0_bank b]; exact hinData b a)
    (fun b b' ↦ by rw [h0_bank b, h0_slice]; exact hdisj b b')
    (fun b ↦ by rw [h0_bank b, h0_slice]; exact hinBankBound b)
  have hge := RAMProg.embedSub_steps_ge p rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg
    inp₁ inp₂ .init st₀ h0_regs (by rw [h0_slice]; exact hmem) h0_len
    (fun b a ↦ by rw [h0_bank b]; exact hinData b a)
    (fun b b' ↦ by rw [h0_bank b, h0_slice]; exact hdisj b b')
    (fun b ↦ by rw [h0_bank b, h0_slice]; exact hinBankBound b)
  rcases hp1 : p.exec inp₁ .init with ⟨st₁', s₁, m₁⟩
  rcases hp2 : ep.exec inp₂ st₂ with ⟨st₂', s₂, m₂⟩
  rcases hp0 : ep.exec inp₂ st₀ with ⟨st₀', s₀, m₀⟩
  dsimp only [ep] at hp2 hp0 hcongr hsim hge ⊢
  rw [hp1, hp0, h0_slice] at hsim
  rw [hp1, hp0] at hge
  rw [hp2, hp0] at hcongr
  dsimp only at hcongr hsim hge
  have hs_eq : s₂ = s₀ := congrArg Prod.fst hcongr.2.2
  have hm_eq : m₂ = m₀ := congrArg Prod.snd hcongr.2.2
  rw [hp2]; dsimp only
  refine ⟨fun r hr ↦ (hcongr.1 (rOff + r) (by omega)).trans (hsim.1 r),
    fun r hr ↦ (hcongr.1 r (by omega)).trans ((hsim.2.1 r hr).trans
      (by simp [st₀, show ¬ rOff + K ≤ r by omega])),
    fun b a ↦ by rw [hcongr.2.1]; exact hsim.2.2.1 b a,
    fun b a hne ↦ by rw [hcongr.2.1]; exact hsim.2.2.2.1 b a hne,
    by omega, by omega, by rw [hm_eq]; exact hsim.2.2.2.2.2⟩

end

end Papers.arxiv_2101_01945

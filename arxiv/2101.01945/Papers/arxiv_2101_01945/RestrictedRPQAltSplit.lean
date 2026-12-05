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

public import Papers.arxiv_2101_01945.RestrictedRPQDefs
public import Papers.arxiv_2101_01945.RAMCompose
import Papers.arxiv_2101_01945.ThompsonRAM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear `O(|q|)` Alternation Splitter (`altSplitProg`)

Implements and verifies `altSplitProg`, a linear-time `O(|q|)` Word-RAM parser that decomposes the
prefix-token stream of a regular expression `q` (in input bank `3` of `encodeDBQuery (D, q)`) into
its `m = q.splitAlt.length` top-level alternation leaves `q.splitAlt[0..m-1]`, storing the token
lengths in memory bank `11` and the sub-query token streams in memory banks `100 .. 100 + m - 1`.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Conditional dispatch inside `altSubEndBody`: updates `subEnd` (bank `20`) and stack (bank `21`)
depending on whether `r6` is an atom (`< r1`), unary `plus` (`= r1`), or binary (`> r1`). -/
@[expose] def altSubEndIf : RAMProg :=
  .ite (.binOp .lt (.reg 6) (.reg 1))
    (RAMProg.seqList
      [ .assign 8 (.binOp .add (.reg 5) (.lit 1))
      , .store (.lit 20) (.reg 5) (.reg 8)
      , .store (.lit 21) (.reg 7) (.reg 8)
      , .assign 7 (.binOp .add (.reg 7) (.lit 1))
      ])
    (.ite (.binOp .eq (.reg 6) (.reg 1))
      (RAMProg.seqList
        [ .load 8 (.lit 21) (.binOp .sub (.reg 7) (.lit 1))
        , .store (.lit 20) (.reg 5) (.reg 8)
        ])
      (RAMProg.seqList
        [ .assign 7 (.binOp .sub (.reg 7) (.lit 1))
        , .load 8 (.lit 21) (.binOp .sub (.reg 7) (.lit 1))
        , .store (.lit 20) (.reg 5) (.reg 8)
        ]))

/-- Right-to-left subtree-end pass (`subEnd` in bank `20`, stack in bank `21`):
for every index `p < L` in `q.toPrefixTokens`, computes `subEnd[p] = p + r.nodeCount` where `r` is
the sub-expression rooted at `p`. Uses registers `1, 2, 4..8` and banks `20, 21`. -/
@[expose] def altSubEndBody : RAMProg :=
  RAMProg.seqList
    [ .assign 5 (.binOp .sub (.binOp .sub (.reg 2) (.lit 1)) (.reg 4))
    , .readIn 6 3 (.reg 5)
    , altSubEndIf
    ]

/-- Top-down explicit-stack splitter body: pops `(rP, rCurE)` from work stack `(22, 23)`;
if `tok[rP] = K + 2` (`.alt`) and `tok[subEnd[rP + 1]] ≠ 0` (`β ≠ ε`), pushes right child
`(mid, rCurE)` then left child `(rP + 1, mid)`; otherwise copies `tok[rP .. rCurE - 1]` into
bank `100 + rM`, sets `mem[11][rM] := rCurE - rP`, and increments `rM`. -/
@[expose] def altSplitStep : RAMProg :=
  RAMProg.seqList
    [ .assign 10 (.binOp .sub (.reg 10) (.lit 1))
    , .load 5 (.lit 22) (.reg 10)
    , .load 11 (.lit 23) (.reg 10)
    , .readIn 6 3 (.reg 5)
    , .assign 8 (.lit 0)
    , .ite (.binOp .eq (.reg 6) (.binOp .add (.reg 1) (.lit 2)))
        (RAMProg.seqList
          [ .load 9 (.lit 20) (.binOp .add (.reg 5) (.lit 1))
          , .readIn 15 3 (.reg 9)
          , .ite (.reg 15)
              (RAMProg.seqList
                [ .assign 8 (.lit 1)
                , .store (.lit 22) (.reg 10) (.reg 9)
                , .store (.lit 23) (.reg 10) (.reg 11)
                , .store (.lit 22) (.binOp .add (.reg 10) (.lit 1))
                    (.binOp .add (.reg 5) (.lit 1))
                , .store (.lit 23) (.binOp .add (.reg 10) (.lit 1)) (.reg 9)
                , .assign 10 (.binOp .add (.reg 10) (.lit 2))
                ])
              .skip
          ])
        .skip
    , .ite (.binOp .eq (.reg 8) (.lit 0))
        (RAMProg.seqList
          [ .assign 12 (.binOp .sub (.reg 11) (.reg 5))
          , .assign 13 (.binOp .add (.lit 100) (.reg 3))
          , .store (.lit 11) (.reg 3) (.reg 12)
          , .forRange 14 (.reg 12)
              (RAMProg.seqList
                [ .readIn 15 3 (.binOp .add (.reg 5) (.reg 14))
                , .store (.reg 13) (.reg 14) (.reg 15)
                ])
          , .assign 3 (.binOp .add (.reg 3) (.lit 1))
          ])
        .skip
    ]

/-- Full `O(|q|)` alternation splitter: reads `K = inp.read 0 1` and `L = inp.bankLen 3`,
computes `subEnd` in bank `20`, splits `q` into `rM = q.splitAlt.length` sub-queries stored in
banks `100 .. 100 + rM - 1` with token lengths in bank `11`. Uses registers `1..15` and banks
`11, 20, 21, 22, 23` plus `100 .. 100 + m - 1`. -/
@[expose] def altSplitProg : RAMProg :=
  RAMProg.seqList
    [ .readIn 1 0 (.lit 1)
    , .assign 2 (.inLen 3)
    , .assign 7 (.lit 0)
    , .forRange 4 (.reg 2) altSubEndBody
    , .assign 3 (.lit 0)
    , .store (.lit 22) (.lit 0) (.lit 0)
    , .store (.lit 23) (.lit 0) (.reg 2)
    , .assign 10 (.lit 1)
    , .whileFuel (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.lit 1)) (.reg 10) altSplitStep
    ]

/-- Valid `subEnd` table predicate for a sub-expression `r` positioned at `[p, p + r.nodeCount)`
inside `toks`. -/
@[expose] def SubEndValid {Sym : Type*} [Fintype Sym] (subEnd : ℕ → ℕ) :
    RE Sym → ℕ → Prop
  | .atom _, p => subEnd p = p + 1
  | .plus α, p => subEnd p = p + 1 + α.nodeCount ∧ SubEndValid subEnd α (p + 1)
  | .concat α β, p =>
      subEnd p = p + 1 + α.nodeCount + β.nodeCount ∧
      SubEndValid subEnd α (p + 1) ∧
      SubEndValid subEnd β (p + 1 + α.nodeCount)
  | .alt α β, p =>
      subEnd p = p + 1 + α.nodeCount + β.nodeCount ∧
      SubEndValid subEnd α (p + 1) ∧
      SubEndValid subEnd β (p + 1 + α.nodeCount)

private theorem subEndValid_root {Sym : Type*} [Fintype Sym] {subEnd : ℕ → ℕ}
    {r : RE Sym} {p : ℕ} (h : SubEndValid subEnd r p) :
    subEnd p = p + r.nodeCount := by
  cases r with
  | atom _ => simpa [SubEndValid] using h
  | plus α => simpa [SubEndValid, Nat.add_assoc] using h.1
  | concat α β =>
    have := h.1; simp only [RE.nodeCount_concat]; omega
  | alt α β =>
    have := h.1; simp only [RE.nodeCount_alt]; omega

private theorem subEndValid_congr {Sym : Type*} [Fintype Sym] {f g : ℕ → ℕ}
    {r : RE Sym} {p : ℕ} (h : SubEndValid f r p)
    (heq : ∀ j, p ≤ j → j < p + r.nodeCount → g j = f j) :
    SubEndValid g r p := by
  induction r generalizing p with
  | atom a =>
    dsimp only [SubEndValid] at h ⊢
    rw [heq p le_rfl (by simp), h]
  | plus α ih =>
    dsimp only [SubEndValid] at h ⊢
    refine ⟨by rw [heq p le_rfl (by simp), h.1],
      ih h.2 (fun j hj1 hj2 ↦ heq j (by omega) (by simp; omega))⟩
  | concat α β ih₁ ih₂ =>
    dsimp only [SubEndValid] at h ⊢
    refine ⟨by rw [heq p le_rfl (by simp), h.1],
      ih₁ h.2.1 (fun j hj1 hj2 ↦ heq j (by omega) (by simp; omega)),
      ih₂ h.2.2 (fun j hj1 hj2 ↦ heq j (by omega) (by simp; omega))⟩
  | alt α β ih₁ ih₂ =>
    dsimp only [SubEndValid] at h ⊢
    refine ⟨by rw [heq p le_rfl (by simp), h.1],
      ih₁ h.2.1 (fun j hj1 hj2 ↦ heq j (by omega) (by simp; omega)),
      ih₂ h.2.2 (fun j hj1 hj2 ↦ heq j (by omega) (by simp; omega))⟩

private theorem altSubEndIf_step (inp : RAMInput) (st st0 : RAMState)
    (K L p tok sp : ℕ) (hp_lt : p < L)
    (hr1 : st0.regs 1 = K) (hr2 : st0.regs 2 = L) (hr5 : st0.regs 5 = p)
    (hr6 : st0.regs 6 = tok) (hr7 : st0.regs 7 = sp)
    (hmem0 : ∀ b a, st0.mem b a = st.mem b a) :
    let (st', s, m) := altSubEndIf.exec inp st0
    st'.regs 1 = K ∧ st'.regs 2 = L ∧
    (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a ≠ p, st'.mem 20 a = st.mem 20 a) ∧
    s ≤ 10 ∧
    (tok < K → st'.mem 20 p = p + 1 ∧ st'.regs 7 = sp + 1 ∧ st'.mem 21 sp = p + 1 ∧
      (∀ a ≠ sp, st'.mem 21 a = st.mem 21 a) ∧
      m ≤ max 21 (max K (max L (max (sp + 1) (tok + 1))))) ∧
    (tok = K → st'.mem 20 p = st.mem 21 (sp - 1) ∧ st'.regs 7 = sp ∧
      (∀ a, st'.mem 21 a = st.mem 21 a) ∧
      m ≤ max 21 (max K (max L (max sp (max (st.mem 21 (sp - 1)) (tok + 1)))))) ∧
    (K < tok → st'.mem 20 p = st.mem 21 (sp - 2) ∧ st'.regs 7 = sp - 1 ∧
      (∀ a, st'.mem 21 a = st.mem 21 a) ∧
      m ≤ max 21 (max K (max L (max sp (max (st.mem 21 (sp - 2)) (tok + 1)))))) := by
  by_cases h1c : tok < K
  · have hex : altSubEndIf.exec inp st0 =
        ((((st0.setReg 8 (p + 1)).setMem 20 p (p + 1)).setMem 21 sp (p + 1)).setReg 7 (sp + 1),
          8,
          max (max 1 (max tok K))
            (max (max (p + 1) (max p 1))
              (max (max 20 (max p (p + 1)))
                (max (max 21 (max sp (p + 1))) (max (sp + 1) (max sp 1)))))) := by
      dsimp [-ne_eq, altSubEndIf, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hr1, hr5, hr6, hr7, h1c, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
        RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 8),
        RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 8)]
    dsimp only; rw [hex]; dsimp only
    refine ⟨by simp [hr1], by simp [hr2],
      fun b hb20 hb21 a ↦ by simp [RAMState.setMem_eq, hb20, hb21, hmem0],
      fun a ha ↦ by simp [RAMState.setMem_eq, ha, hmem0], by omega,
      fun _ ↦ ⟨by simp [RAMState.setMem_eq], by simp, by simp [RAMState.setMem_eq],
        fun a ha ↦ by simp [RAMState.setMem_eq, ha, hmem0],
        by repeat' first | apply max_le | omega⟩,
      fun h ↦ by omega, fun h ↦ by omega⟩
  · by_cases h2c : tok = K
    · have hex : altSubEndIf.exec inp st0 =
          ((st0.setReg 8 (st.mem 21 (sp - 1))).setMem 20 p (st.mem 21 (sp - 1)),
            7,
            max (max 0 (max tok K))
              (max (max 1 (max tok K))
                (max (max (max 21 (max (sp - 1) (max sp 1))) (st.mem 21 (sp - 1)))
                  (max 20 (max p (st.mem 21 (sp - 1))))))) := by
        dsimp [-ne_eq, altSubEndIf, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [hr1, hr5, hr6, hr7, h1c, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        simp only [h2c, eq_self, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
          RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 8),
          hr5, hmem0]
      dsimp only; rw [hex]; dsimp only
      refine ⟨by simp [hr1], by simp [hr2],
        fun b hb20 _ a ↦ by simp [RAMState.setMem_eq, hb20, hmem0],
        fun a ha ↦ by simp [RAMState.setMem_eq, ha, hmem0], by omega,
        fun h ↦ absurd h h1c,
        fun _ ↦ ⟨by simp [RAMState.setMem_eq], by simp [hr7],
          fun _ ↦ by simp [RAMState.setMem_eq, hmem0],
          by repeat' first | apply max_le | omega⟩,
        fun h ↦ by omega⟩
    · have hsub2 : sp - 1 - 1 = sp - 2 := by omega
      have hex : altSubEndIf.exec inp st0 =
          (((st0.setReg 7 (sp - 1)).setReg 8 (st.mem 21 (sp - 2))).setMem 20 p
              (st.mem 21 (sp - 2)),
            9,
            max (max 0 (max tok K))
              (max (max 0 (max tok K))
                (max (max (sp - 1) (max sp 1))
                  (max (max (max 21 (max (sp - 2) (max (sp - 1) 1))) (st.mem 21 (sp - 2)))
                    (max 20 (max p (st.mem 21 (sp - 2)))))))) := by
        dsimp [-ne_eq, altSubEndIf, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [hr1, hr5, hr6, hr7, h1c, h2c, ite_false, show ((0 : ℕ) ≠ 0) = False by decide,
          RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 8), hmem0, hsub2]
      dsimp only; rw [hex]; dsimp only
      refine ⟨by simp [hr1], by simp [hr2],
        fun b hb20 _ a ↦ by simp [RAMState.setMem_eq, hb20, hmem0],
        fun a ha ↦ by simp [RAMState.setMem_eq, ha, hmem0], by omega,
        fun h ↦ absurd h h1c, fun h ↦ absurd h h2c,
        fun _ ↦ ⟨by simp [RAMState.setMem_eq], by simp,
          fun _ ↦ by simp [RAMState.setMem_eq, hmem0],
          by repeat' first | apply max_le | omega⟩⟩

private theorem altSubEndBody_step (inp : RAMInput) (st : RAMState)
    (K L i : ℕ) (h1 : st.regs 1 = K) (h2 : st.regs 2 = L) (hi : i < L) :
    let p := L - 1 - i
    let tok := inp.read 3 p
    let sp := st.regs 7
    let (st', s, m) := altSubEndBody.exec inp (st.setReg 4 i)
    st'.regs 1 = K ∧ st'.regs 2 = L ∧
    (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a ≠ p, st'.mem 20 a = st.mem 20 a) ∧
    s ≤ 14 ∧
    (tok < K →
      st'.mem 20 p = p + 1 ∧
      st'.regs 7 = sp + 1 ∧
      st'.mem 21 sp = p + 1 ∧
      (∀ a ≠ sp, st'.mem 21 a = st.mem 21 a) ∧
      m ≤ max 21 (max K (max L (max (sp + 1) (tok + 1))))) ∧
    (tok = K →
      st'.mem 20 p = st.mem 21 (sp - 1) ∧
      st'.regs 7 = sp ∧
      (∀ a, st'.mem 21 a = st.mem 21 a) ∧
      m ≤ max 21 (max K (max L (max sp (max (st.mem 21 (sp - 1)) (tok + 1)))))) ∧
    (K < tok →
      st'.mem 20 p = st.mem 21 (sp - 2) ∧
      st'.regs 7 = sp - 1 ∧
      (∀ a, st'.mem 21 a = st.mem 21 a) ∧
      m ≤ max 21 (max K (max L (max sp (max (st.mem 21 (sp - 2)) (tok + 1)))))) := by
  set p := L - 1 - i
  set tok := inp.read 3 p
  set sp := st.regs 7
  have hp_lt : p < L := by omega
  have hp_eq : L - 1 - i = p := rfl
  have htok_eq : inp.read 3 p = tok := rfl
  have hsp_eq : st.regs 7 = sp := rfl
  set st0 := (((st.setReg 4 i).setReg 5 p).setReg 6 tok)
  have hpre : (RAMProg.seq (.assign 5 (.binOp .sub (.binOp .sub (.reg 2) (.lit 1)) (.reg 4)))
      (.readIn 6 3 (.reg 5))).exec inp (st.setReg 4 i) =
      (st0, 4, max (max p (max (max (L - 1) (max L 1)) i)) (max p tok)) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 4),
      h2, hp_eq, htok_eq]
    rfl
  have hst0_1 : st0.regs 1 = K := by simp [st0, h1]
  have hst0_2 : st0.regs 2 = L := by simp [st0, h2]
  have hst0_5 : st0.regs 5 = p := by simp [st0]
  have hst0_6 : st0.regs 6 = tok := by simp [st0]
  have hst0_7 : st0.regs 7 = sp := by simp [st0, hsp_eq]
  have hif := altSubEndIf_step inp st st0 K L p tok sp hp_lt
    hst0_1 hst0_2 hst0_5 hst0_6 hst0_7 (fun _ _ ↦ rfl)
  dsimp only at hif
  have hsplit : altSubEndBody.exec inp (st.setReg 4 i) =
      let r1 := (RAMProg.seq (.assign 5 (.binOp .sub (.binOp .sub (.reg 2) (.lit 1)) (.reg 4)))
        (.readIn 6 3 (.reg 5))).exec inp (st.setReg 4 i)
      let r2 := altSubEndIf.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
    dsimp [-ne_eq, altSubEndBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; exact (Nat.add_assoc _ _ _).symm
    · dsimp only; simp only [max_assoc]
  dsimp only
  rw [hsplit, hpre]; dsimp only
  rcases hrIf : altSubEndIf.exec inp st0 with ⟨stIf, sIf, mIf⟩
  rw [hrIf] at hif; dsimp only at hif ⊢
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hif
  refine ⟨o1, o2, o3, o4, by omega,
    fun h ↦ let ⟨a, b, c, d, e⟩ := o6 h; ⟨a, b, c, d,
      max_le (by repeat' first | apply max_le | omega) e⟩,
    fun h ↦ let ⟨a, b, c, d⟩ := o7 h; ⟨a, b, c,
      max_le (by repeat' first | apply max_le | omega) d⟩,
    fun h ↦ let ⟨a, b, c, d⟩ := o8 h; ⟨a, b, c,
      max_le (by repeat' first | apply max_le | omega) d⟩⟩

private theorem altSubEnd_max_le {K L a b c m : ℕ}
    (hm : m ≤ max 21 (max K (max L (max a (max b c)))))
    (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ K + 3) : m ≤ max 21 (max (K + 3) L) :=
  hm.trans (max_le (le_max_left _ _)
    (max_le ((Nat.le_add_right K 3).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (max_le ((le_max_right _ _).trans (le_max_right _ _))
    (max_le (ha.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (max_le (hb.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (hc.trans ((le_max_left _ _).trans (le_max_right _ _))))))))

private theorem altSubEnd_pass_bin {Sym : Type*} [Fintype Sym]
    (inp : RAMInput) (L : ℕ) (r α β : RE Sym) (p : ℕ) (stk : List ℕ) (st : RAMState)
    (hnc : r.nodeCount = 1 + α.nodeCount + β.nodeCount)
    (hK : st.regs 1 = Fintype.card Sym + 1) (hL : st.regs 2 = L)
    (hbound : p + r.nodeCount ≤ L)
    (htok_gtK : Fintype.card Sym + 1 < inp.read 3 p ∧ inp.read 3 p ≤ Fintype.card Sym + 3)
    (hα_toks : ∀ j < α.nodeCount, inp.read 3 (p + 1 + j) = α.toPrefixTokens.getD j 0)
    (hβ_toks : ∀ j < β.nodeCount,
      inp.read 3 (p + 1 + α.nodeCount + j) = β.toPrefixTokens.getD j 0)
    (hsp : st.regs 7 = stk.length)
    (hstk : ∀ j < stk.length, st.mem 21 j = stk.getD j 0)
    (hstk_le : ∀ x ∈ stk, x ≤ L)
    (hlen_le : stk.length + r.nodeCount ≤ L)
    (h20_le : ∀ a, st.mem 20 a ≤ L)
    (hse_mk : ∀ mem, mem p = p + r.nodeCount → SubEndValid mem α (p + 1) →
      SubEndValid mem β (p + 1 + α.nodeCount) → SubEndValid mem r p)
    (ih₁ : ∀ (p' : ℕ) (stk' : List ℕ) (st0 : RAMState),
      st0.regs 1 = Fintype.card Sym + 1 → st0.regs 2 = L →
      p' + α.nodeCount ≤ L →
      (∀ j < α.nodeCount, inp.read 3 (p' + j) = α.toPrefixTokens.getD j 0) →
      st0.regs 7 = stk'.length →
      (∀ j < stk'.length, st0.mem 21 j = stk'.getD j 0) →
      (∀ x ∈ stk', x ≤ L) → stk'.length + α.nodeCount ≤ L → (∀ a, st0.mem 20 a ≤ L) →
      ∀ (st' : RAMState) (s m : ℕ),
        RAMProg.execFor 4 (altSubEndBody.exec inp) α.nodeCount (L - (p' + α.nodeCount)) st0 =
          (st', s, m) →
        let K := Fintype.card Sym + 1
        st'.regs 1 = K ∧ st'.regs 2 = L ∧ st'.regs 7 = stk'.length + 1 ∧
        (∀ j < stk'.length, st'.mem 21 j = stk'.getD j 0) ∧
        st'.mem 21 stk'.length = p' + α.nodeCount ∧
        SubEndValid (st'.mem 20) α p' ∧ (∀ a, st'.mem 20 a ≤ L) ∧
        (∀ a, (a < p' ∨ p' + α.nodeCount ≤ a) → st'.mem 20 a = st0.mem 20 a) ∧
        (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, st'.mem b a = st0.mem b a) ∧
        s ≤ 15 * α.nodeCount ∧ m ≤ max 21 (max (K + 3) L))
    (ih₂ : ∀ (p' : ℕ) (stk' : List ℕ) (st0 : RAMState),
      st0.regs 1 = Fintype.card Sym + 1 → st0.regs 2 = L →
      p' + β.nodeCount ≤ L →
      (∀ j < β.nodeCount, inp.read 3 (p' + j) = β.toPrefixTokens.getD j 0) →
      st0.regs 7 = stk'.length →
      (∀ j < stk'.length, st0.mem 21 j = stk'.getD j 0) →
      (∀ x ∈ stk', x ≤ L) → stk'.length + β.nodeCount ≤ L → (∀ a, st0.mem 20 a ≤ L) →
      ∀ (st' : RAMState) (s m : ℕ),
        RAMProg.execFor 4 (altSubEndBody.exec inp) β.nodeCount (L - (p' + β.nodeCount)) st0 =
          (st', s, m) →
        let K := Fintype.card Sym + 1
        st'.regs 1 = K ∧ st'.regs 2 = L ∧ st'.regs 7 = stk'.length + 1 ∧
        (∀ j < stk'.length, st'.mem 21 j = stk'.getD j 0) ∧
        st'.mem 21 stk'.length = p' + β.nodeCount ∧
        SubEndValid (st'.mem 20) β p' ∧ (∀ a, st'.mem 20 a ≤ L) ∧
        (∀ a, (a < p' ∨ p' + β.nodeCount ≤ a) → st'.mem 20 a = st0.mem 20 a) ∧
        (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, st'.mem b a = st0.mem b a) ∧
        s ≤ 15 * β.nodeCount ∧ m ≤ max 21 (max (K + 3) L))
    (st' : RAMState) (s m : ℕ)
    (hres : RAMProg.execFor 4 (altSubEndBody.exec inp) r.nodeCount (L - (p + r.nodeCount)) st =
      (st', s, m)) :
    let K := Fintype.card Sym + 1
    st'.regs 1 = K ∧ st'.regs 2 = L ∧
    st'.regs 7 = stk.length + 1 ∧
    (∀ j < stk.length, st'.mem 21 j = stk.getD j 0) ∧
    st'.mem 21 stk.length = p + r.nodeCount ∧
    SubEndValid (st'.mem 20) r p ∧
    (∀ a, st'.mem 20 a ≤ L) ∧
    (∀ a, (a < p ∨ p + r.nodeCount ≤ a) → st'.mem 20 a = st.mem 20 a) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, st'.mem b a = st.mem b a) ∧
    s ≤ 15 * r.nodeCount ∧
    m ≤ max 21 (max (K + 3) L) := by
  set K := Fintype.card Sym + 1
  have hnc_add : 1 + α.nodeCount + β.nodeCount = (β.nodeCount + α.nodeCount) + 1 := by omega
  rcases hrβ : RAMProg.execFor 4 (altSubEndBody.exec inp) β.nodeCount
      (L - (p + 1 + α.nodeCount + β.nodeCount)) st with ⟨st1, s1, m1⟩
  obtain ⟨h1_1, h2_1, h7_1, hstk1, htop1, hseβ, h20_1, hpres20_1, hpresB_1, hs1, hm1⟩ :=
    ih₂ (p + 1 + α.nodeCount) stk st hK hL (by omega) hβ_toks hsp hstk hstk_le (by omega)
      h20_le st1 s1 m1 hrβ
  let stk1 := stk ++ [p + 1 + α.nodeCount + β.nodeCount]
  have hstk1_get : ∀ j < stk1.length, st1.mem 21 j = stk1.getD j 0 := by
    intro j hj
    simp only [stk1, List.length_append, List.length_singleton] at hj
    by_cases hlt : j < stk.length
    · rw [hstk1 j hlt]; simp [stk1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have hjeq : j = stk.length := by omega
      subst hjeq; rw [htop1]; simp [stk1, List.getD_eq_getElem?_getD]
  have hstk1_le : ∀ x ∈ stk1, x ≤ L := by
    intro x hx; simp only [stk1, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hstk_le x hx
    · omega
  rcases hrα : RAMProg.execFor 4 (altSubEndBody.exec inp) α.nodeCount
      (L - (p + 1 + α.nodeCount)) st1 with ⟨st2, s2, m2⟩
  obtain ⟨h1_2, h2_2, h7_2, hstk2, htop2, hseα, h20_2, hpres20_2, hpresB_2, hs2, hm2⟩ :=
    ih₁ (p + 1) stk1 st1 h1_1 h2_1 (by omega) hα_toks (by simp [stk1, h7_1]) hstk1_get hstk1_le
      (by simp [stk1]; omega) h20_1 st2 s2 m2 hrα
  have hstep := altSubEndBody_step inp st2 K L (L - 1 - p) h1_2 h2_2 (by omega)
  have hp_eq : L - 1 - (L - 1 - p) = p := by omega
  rcases hr3 : altSubEndBody.exec inp (st2.setReg 4 (L - 1 - p)) with ⟨st3, s3, m3⟩
  rw [hr3, hp_eq] at hstep; dsimp only at hstep
  obtain ⟨h1_3, h2_3, hpresB_3, hpres20_3, hs3, _, _, hgtK⟩ := hstep
  obtain ⟨h20p, h7_3, h21_3, hm3⟩ := hgtK htok_gtK.1
  have hsp2_eq : st2.regs 7 = stk.length + 2 := by simp [stk1] at h7_2; omega
  have hst2_top : st2.mem 21 stk.length = p + 1 + α.nodeCount + β.nodeCount := by
    have h := hstk2 stk.length (by simp [stk1])
    simpa [stk1, List.getD_eq_getElem?_getD] using h
  rw [hsp2_eq, show stk.length + 2 - 2 = stk.length by omega, hst2_top] at h20p hm3
  rw [hsp2_eq, show stk.length + 2 - 1 = stk.length + 1 by omega] at h7_3
  have hs_eq2 : L - (p + 1 + α.nodeCount + β.nodeCount) + β.nodeCount =
      L - (p + 1 + α.nodeCount) := by omega
  have hs_eq3 : L - (p + 1 + α.nodeCount + β.nodeCount) + (β.nodeCount + α.nodeCount) =
      L - 1 - p := by omega
  rw [hnc] at hres
  rw [show p + (1 + α.nodeCount + β.nodeCount) = p + 1 + α.nodeCount + β.nodeCount by omega,
    hnc_add, RAMProg.execFor_add, RAMProg.execFor_add, hrβ] at hres; dsimp only at hres
  rw [hs_eq2, hrα] at hres; dsimp only at hres
  rw [hs_eq3] at hres; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ] at hres
  rw [hr3] at hres; dsimp only at hres
  rcases Prod.mk.inj hres with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
  have hαp : 1 ≤ α.nodeCount := by cases α <;> simp <;> omega
  have hβp : 1 ≤ β.nodeCount := by cases β <;> simp <;> omega
  refine ⟨h1_3, h2_3, h7_3, fun j hj ↦ ?_, by rw [h21_3, hst2_top, hnc]; omega,
    hse_mk (st3.mem 20) (by rw [h20p, hnc]; omega)
      (subEndValid_congr hseα (fun j hj1 _ ↦ hpres20_3 j (by omega)))
      (subEndValid_congr hseβ (fun j hj1 hj2 ↦ by
        rw [hpres20_3 j (by omega), hpres20_2 j (by omega)])),
    fun a ↦ by
      by_cases hap : a = p
      · subst hap; rw [h20p]; omega
      · rw [hpres20_3 a hap]; exact h20_2 a,
    fun a ha ↦ by
      rw [hpres20_3 a (by omega), hpres20_2 a (by omega), hpres20_1 a (by omega)],
    fun b hb20 hb21 a ↦ by
      rw [hpresB_3 b hb20 hb21 a, hpresB_2 b hb20 hb21 a, hpresB_1 b hb20 hb21 a],
    by omega,
    max_le (max_le hm1 hm2) (max_le ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
      (max_le (altSubEnd_max_le hm3 (by omega) (by omega) (by omega)) (Nat.zero_le _)))⟩
  · rw [h21_3, hstk2 j (by simp [stk1]; omega)]
    simp [stk1, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem altSubEnd_pass_spec {Sym : Type*} [Fintype Sym]
    (inp : RAMInput) (L : ℕ) (r : RE Sym) (p : ℕ) (stk : List ℕ) (st : RAMState)
    (hK : st.regs 1 = Fintype.card Sym + 1)
    (hL : st.regs 2 = L)
    (hbound : p + r.nodeCount ≤ L)
    (htoks : ∀ j < r.nodeCount, inp.read 3 (p + j) = r.toPrefixTokens.getD j 0)
    (hsp : st.regs 7 = stk.length)
    (hstk : ∀ j < stk.length, st.mem 21 j = stk.getD j 0)
    (hstk_le : ∀ x ∈ stk, x ≤ L)
    (hlen_le : stk.length + r.nodeCount ≤ L)
    (h20_le : ∀ a, st.mem 20 a ≤ L)
    (st' : RAMState) (s m : ℕ)
    (hres : RAMProg.execFor 4 (altSubEndBody.exec inp) r.nodeCount (L - (p + r.nodeCount)) st =
      (st', s, m)) :
    let K := Fintype.card Sym + 1
    st'.regs 1 = K ∧ st'.regs 2 = L ∧
    st'.regs 7 = stk.length + 1 ∧
    (∀ j < stk.length, st'.mem 21 j = stk.getD j 0) ∧
    st'.mem 21 stk.length = p + r.nodeCount ∧
    SubEndValid (st'.mem 20) r p ∧
    (∀ a, st'.mem 20 a ≤ L) ∧
    (∀ a, (a < p ∨ p + r.nodeCount ≤ a) → st'.mem 20 a = st.mem 20 a) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, st'.mem b a = st.mem b a) ∧
    s ≤ 15 * r.nodeCount ∧
    m ≤ max 21 (max (K + 3) L) := by
  induction r generalizing p stk st st' s m with
  | atom a =>
    set K := Fintype.card Sym + 1
    have hnc : (RE.atom a).nodeCount = 1 := rfl
    have hbound1 : p + 1 ≤ L := hnc ▸ hbound
    have hlen1 : stk.length + 1 ≤ L := hnc ▸ hlen_le
    have hstart : L - 1 - (L - (p + 1)) = p := by omega
    have htok0 : inp.read 3 p = (RE.atom a).toPrefixTokens.getD 0 0 := by
      simpa using htoks 0 (by omega)
    have hltK : inp.read 3 p < K := by
      rw [htok0]
      cases a with
      | none => simp [K]
      | some c =>
        simp only [RE.toPrefixTokens_atom_some,
          List.getD_cons_zero]
        have := (Fintype.equivFin Sym c).isLt
        omega
    have hstep := altSubEndBody_step inp st K L (L - (p + 1)) hK hL (by omega)
    rw [hnc] at hres; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ] at hres
    rcases hr : altSubEndBody.exec inp (st.setReg 4 (L - (p + 1))) with ⟨st1, s1, m1⟩
    rw [hr] at hstep hres; dsimp only at hstep hres
    rcases Prod.mk.inj hres with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    rw [hstart] at hstep
    obtain ⟨h1, h2, hpresB, hpres20, hs1, hlt, _, _⟩ := hstep
    obtain ⟨h20p, hsp1, h21sp, h21ne, hm1⟩ := hlt hltK
    refine ⟨h1, h2, by rw [hsp1, hsp], fun j hj ↦ ?_, by rw [← hsp, h21sp, hnc],
      by simpa [SubEndValid] using h20p,
      fun a ↦ by
        by_cases hap : a = p
        · subst hap; rw [h20p]; omega
        · rw [hpres20 a hap]; exact h20_le a,
      fun a ha ↦ hpres20 a (by omega), hpresB, by omega, ?_⟩
    · rw [h21ne j (by omega), hstk j hj]
    · exact max_le ((Nat.sub_le _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (max_le (hm1.trans (by repeat' first | apply max_le | omega)) (Nat.zero_le _))
  | plus α ih =>
    set K := Fintype.card Sym + 1
    have hnc : (RE.plus α).nodeCount = α.nodeCount + 1 := by simp; omega
    have hbound1 : p + (α.nodeCount + 1) ≤ L := hnc ▸ hbound
    have hlen1 : stk.length + (α.nodeCount + 1) ≤ L := hnc ▸ hlen_le
    have hstart_eq : L - (p + (RE.plus α).nodeCount) = L - ((p + 1) + α.nodeCount) := by omega
    have hα_toks : ∀ j < α.nodeCount, inp.read 3 (p + 1 + j) = α.toPrefixTokens.getD j 0 := by
      intro j hj
      have h := htoks (j + 1) (by omega)
      rw [show p + (j + 1) = p + 1 + j by omega] at h
      simpa using h
    rcases hr1 : RAMProg.execFor 4 (altSubEndBody.exec inp) α.nodeCount
        (L - ((p + 1) + α.nodeCount)) st with ⟨st1, s1, m1⟩
    obtain ⟨h1_1, h2_1, h7_1, hstk1, htop1, hse1, h20_1, hpres20_1, hpresB_1, hs1, hm1⟩ :=
      ih (p + 1) stk st hK hL (by omega) hα_toks hsp hstk hstk_le (by omega) h20_le st1 s1 m1 hr1
    have hnext_i : L - ((p + 1) + α.nodeCount) + α.nodeCount = L - 1 - p := by omega
    have hstep := altSubEndBody_step inp st1 K L (L - 1 - p) h1_1 h2_1 (by omega)
    have hp_eq : L - 1 - (L - 1 - p) = p := by omega
    rcases hr2 : altSubEndBody.exec inp (st1.setReg 4 (L - 1 - p)) with ⟨st2, s2, m2⟩
    rw [hr2, hp_eq] at hstep; dsimp only at hstep
    obtain ⟨h1_2, h2_2, hpresB_2, hpres20_2, hs2, _, heqK, _⟩ := hstep
    have htok_p : inp.read 3 p = K := by
      have h := htoks 0 (by omega); simpa [K] using h
    obtain ⟨h20p, h7_2, h21_2, hm2⟩ := heqK htok_p
    rw [h7_1, show stk.length + 1 - 1 = stk.length by omega, htop1] at h20p hm2
    rw [h7_1] at h7_2
    rw [hstart_eq, hnc, RAMProg.execFor_add, hr1] at hres; dsimp only at hres
    rw [hnext_i] at hres; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ] at hres
    rw [hr2] at hres; dsimp only at hres
    rcases Prod.mk.inj hres with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    refine ⟨h1_2, h2_2, h7_2, fun j hj ↦ by rw [h21_2, hstk1 j hj],
      by rw [h21_2, htop1]; omega,
      ⟨by omega, subEndValid_congr hse1 (fun j hj1 _ ↦ hpres20_2 j (by omega))⟩,
      fun a ↦ by
        by_cases hap : a = p
        · subst hap; rw [h20p]; omega
        · rw [hpres20_2 a hap]; exact h20_1 a,
      fun a ha ↦ by rw [hpres20_2 a (by omega), hpres20_1 a (by omega)],
      fun b hb20 hb21 a ↦ by rw [hpresB_2 b hb20 hb21 a, hpresB_1 b hb20 hb21 a],
      by omega,
      max_le hm1 (max_le ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
        (max_le (altSubEnd_max_le hm2 (by omega) (by omega) (by omega)) (Nat.zero_le _)))⟩
  | concat α β ih₁ ih₂ =>
    refine altSubEnd_pass_bin inp L (.concat α β) α β p stk st (by simp) hK hL hbound
      (by
        have h := htoks 0 (by simp)
        simp at h; omega)
      (fun j hj ↦ by
        have h := htoks (j + 1) (by simp; omega)
        rw [show p + (j + 1) = p + 1 + j by omega] at h
        have hlenα : α.toPrefixTokens.length = α.nodeCount := α.length_toPrefixTokens
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlenα, hj] using h)
      (fun j hj ↦ by
        have h := htoks (1 + α.nodeCount + j) (by simp; omega)
        rw [show p + (1 + α.nodeCount + j) = p + 1 + α.nodeCount + j by omega] at h
        have hlenα : α.toPrefixTokens.length = α.nodeCount := α.length_toPrefixTokens
        rw [RE.toPrefixTokens_concat, show 1 + α.nodeCount + j = (α.nodeCount + j) + 1 by omega,
          List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlenα, Nat.add_sub_cancel_left] at h
        simpa [List.getD_eq_getElem?_getD] using h)
      hsp hstk hstk_le hlen_le h20_le
      (fun _ h1 h2 h3 ↦ ⟨by rw [RE.nodeCount_concat] at h1; omega, h2, h3⟩)
      ih₁ ih₂ st' s m hres
  | alt α β ih₁ ih₂ =>
    refine altSubEnd_pass_bin inp L (.alt α β) α β p stk st (by simp) hK hL hbound
      (by
        have h := htoks 0 (by simp)
        simp at h; omega)
      (fun j hj ↦ by
        have h := htoks (j + 1) (by simp; omega)
        rw [show p + (j + 1) = p + 1 + j by omega] at h
        have hlenα : α.toPrefixTokens.length = α.nodeCount := α.length_toPrefixTokens
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlenα, hj] using h)
      (fun j hj ↦ by
        have h := htoks (1 + α.nodeCount + j) (by simp; omega)
        rw [show p + (1 + α.nodeCount + j) = p + 1 + α.nodeCount + j by omega] at h
        have hlenα : α.toPrefixTokens.length = α.nodeCount := α.length_toPrefixTokens
        rw [RE.toPrefixTokens_alt, show 1 + α.nodeCount + j = (α.nodeCount + j) + 1 by omega,
          List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlenα, Nat.add_sub_cancel_left] at h
        simpa [List.getD_eq_getElem?_getD] using h)
      hsp hstk hstk_le hlen_le h20_le
      (fun _ h1 h2 h3 ↦ ⟨by rw [RE.nodeCount_alt] at h1; omega, h2, h3⟩)
      ih₁ ih₂ st' s m hres

private theorem copyLoop_spec (inp : RAMInput) (st : RAMState) (p bank : ℕ)
    (hp : st.regs 5 = p) (hb : st.regs 13 = bank) :
    ∀ len start,
      let (st', s, m) :=
        RAMProg.execFor 14
          ((RAMProg.seqList
            [ .readIn 15 3 (.binOp .add (.reg 5) (.reg 14))
            , .store (.reg 13) (.reg 14) (.reg 15)
            ]).exec inp)
          len start st
      st'.regs 1 = st.regs 1 ∧ st'.regs 2 = st.regs 2 ∧ st'.regs 3 = st.regs 3 ∧
      st'.regs 5 = p ∧ st'.regs 10 = st.regs 10 ∧ st'.regs 13 = bank ∧
      (∀ b ≠ bank, ∀ a, st'.mem b a = st.mem b a) ∧
      (∀ j, start ≤ j → j < start + len → st'.mem bank j = inp.read 3 (p + j)) ∧
      (∀ j, (j < start ∨ start + len ≤ j) → st'.mem bank j = st.mem bank j) ∧
      s ≤ 5 * len ∧
      m ≤ max bank (max (p + start + len) inp.baseBound) := by
  intro len
  induction len generalizing st with
  | zero =>
    intro start
    refine ⟨rfl, rfl, rfl, hp, rfl, hb, fun _ _ _ ↦ rfl, fun _ h1 h2 ↦ by omega,
      fun _ _ ↦ rfl, by omega, Nat.zero_le _⟩
  | succ len ih =>
    intro start
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    set st1 := ((st.setReg 14 start).setReg 15 (inp.read 3 (p + start))).setMem bank start
      (inp.read 3 (p + start))
    have hbody : (RAMProg.seqList
        [ .readIn 15 3 (.binOp .add (.reg 5) (.reg 14))
        , .store (.reg 13) (.reg 14) (.reg 15)
        ]).exec inp (st.setReg 14 start) =
        (st1, 3, max (max (max (p + start) (max p start)) (inp.read 3 (p + start)))
          (max bank (max start (inp.read 3 (p + start))))) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [
        RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15), hp, hb]
      rfl
    rw [hbody]
    have hrec := ih st1 (by simp [st1, hp]) (by simp [st1, hb]) (start + 1)
    rcases hr : RAMProg.execFor 14 _ len (start + 1) st1 with ⟨st2, s2, m2⟩
    rw [hr] at hrec; dsimp only at hrec ⊢
    obtain ⟨hr1, hr2, hr3, hr5, hr10, hr13, hpresB, hmemIn, hmemOut, hs2, hm2⟩ := hrec
    have hrd_le : inp.read 3 (p + start) ≤ inp.baseBound := inp.read_le_baseBound 3 (p + start)
    refine ⟨by simpa [st1] using hr1, by simpa [st1] using hr2, by simpa [st1] using hr3,
      hr5, by simpa [st1] using hr10, hr13,
      fun b hbb a ↦ by rw [hpresB b hbb a]; simp [st1, RAMState.setMem_eq, hbb],
      fun j hj1 hj2 ↦ ?_, fun j hj ↦ ?_, by omega, by omega⟩
    · by_cases hjs : j = start
      · subst hjs
        rw [hmemOut j (by omega)]
        simp [st1, RAMState.setMem_eq]
      · exact hmemIn j (by omega) (by omega)
    · rw [hmemOut j (by omega)]
      have hne : j ≠ start := by omega
      simp [st1, RAMState.setMem_eq, hne]

/-- Number of while-loop iterations needed by `altSplitStep` to process `r`. -/
@[expose] def RE.splitAltSteps {Sym : Type*} : RE Sym → ℕ
  | .alt _ (.atom none) => 1
  | .alt α β => 1 + α.splitAltSteps + β.splitAltSteps
  | _ => 1

theorem RE.splitAltSteps_le {Sym : Type*} (r : RE Sym) : r.splitAltSteps ≤ 2 * r.nodeCount := by
  induction r with
  | atom _ => simp [RE.splitAltSteps]
  | plus _ => simp [RE.splitAltSteps]; omega
  | concat _ _ => simp [RE.splitAltSteps]; omega
  | alt α β ih₁ ih₂ =>
    cases β with
    | atom a =>
      cases a with
      | none => simp [RE.splitAltSteps]; omega
      | some _ => simp [RE.splitAltSteps] at ih₁ ih₂ ⊢; omega
    | concat _ _ => simp [RE.splitAltSteps] at ih₁ ih₂ ⊢; omega
    | alt _ _ => simp [RE.splitAltSteps] at ih₁ ih₂ ⊢; omega
    | plus _ => simp [RE.splitAltSteps] at ih₁ ih₂ ⊢; omega

/-- Helper lemma: `r.toPrefixTokens.getD 0 0 = 0 ↔ r = .atom none`. -/
theorem RE.prefixTokens_head_eq_zero_iff {Sym : Type*} [Fintype Sym] (r : RE Sym) :
    r.toPrefixTokens.getD 0 0 = 0 ↔ r = .atom none := by
  cases r with
  | atom a => cases a <;> simp
  | plus _ => simp
  | concat _ _ => simp
  | alt _ _ => simp

/-- Helper: `r.toPrefixTokens.getD 0 0 = Fintype.card Sym + 3 ↔ ∃ α β, r = .alt α β`. -/
theorem RE.prefixTokens_head_eq_alt_iff {Sym : Type*} [Fintype Sym] (r : RE Sym) :
    r.toPrefixTokens.getD 0 0 = Fintype.card Sym + 3 ↔ ∃ α β, r = .alt α β := by
  cases r with
  | atom a =>
    cases a with
    | none => simp
    | some c =>
      have := (Fintype.equivFin Sym c).isLt
      simp; omega
  | plus _ => simp
  | concat _ _ => simp
  | alt α β => simp

private theorem exec_seqList_append (inp : RAMInput) (xs ys : List RAMProg) (hy : ys ≠ [])
    (st : RAMState) :
    (RAMProg.seqList (xs ++ ys)).exec inp st =
      let r1 := (RAMProg.seqList xs).exec inp st
      let r2 := (RAMProg.seqList ys).exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
  induction xs generalizing st with
  | nil =>
    simp only [List.nil_append, RAMProg.seqList_nil,
      RAMProg.exec_skip,
      Nat.zero_add, Nat.zero_max]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact (hy rfl).elim
      | cons y ys' => rfl
    | cons x' xs' =>
      change (RAMProg.seq x (RAMProg.seqList ((x' :: xs') ++ ys))).exec inp st = _
      dsimp only [RAMProg.exec_seq]
      rw [ih]
      exact Prod.ext rfl (Prod.ext (Nat.add_assoc _ _ _).symm (max_assoc _ _ _).symm)

private def altSplitPre5List : List RAMProg :=
  [ .assign 10 (.binOp .sub (.reg 10) (.lit 1))
  , .load 5 (.lit 22) (.reg 10)
  , .load 11 (.lit 23) (.reg 10)
  , .readIn 6 3 (.reg 5)
  , .assign 8 (.lit 0) ]

private def altSplitBranch1 : RAMProg :=
  .ite (.binOp .eq (.reg 6) (.binOp .add (.reg 1) (.lit 2)))
    (RAMProg.seqList
      [ .load 9 (.lit 20) (.binOp .add (.reg 5) (.lit 1))
      , .readIn 15 3 (.reg 9)
      , .ite (.reg 15)
          (RAMProg.seqList
            [ .assign 8 (.lit 1)
            , .store (.lit 22) (.reg 10) (.reg 9)
            , .store (.lit 23) (.reg 10) (.reg 11)
            , .store (.lit 22) (.binOp .add (.reg 10) (.lit 1)) (.binOp .add (.reg 5) (.lit 1))
            , .store (.lit 23) (.binOp .add (.reg 10) (.lit 1)) (.reg 9)
            , .assign 10 (.binOp .add (.reg 10) (.lit 2)) ])
          .skip ])
    .skip

private def altSplitBranch2 : RAMProg :=
  .ite (.binOp .eq (.reg 8) (.lit 0))
    (RAMProg.seqList
      [ .assign 12 (.binOp .sub (.reg 11) (.reg 5))
      , .assign 13 (.binOp .add (.lit 100) (.reg 3))
      , .store (.lit 11) (.reg 3) (.reg 12)
      , .forRange 14 (.reg 12)
          (RAMProg.seqList
            [ .readIn 15 3 (.binOp .add (.reg 5) (.reg 14))
            , .store (.reg 13) (.reg 14) (.reg 15) ])
      , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
    .skip

private theorem altSplitStep_pre5 (inp : RAMInput) (st : RAMState)
    (K L wp m p e : ℕ)
    (h1 : st.regs 1 = K) (h2 : st.regs 2 = L) (h3 : st.regs 3 = m) (h10 : st.regs 10 = wp + 1)
    (hws1 : st.mem 22 wp = p) (hws2 : st.mem 23 wp = e) :
    let st0 := ((((st.setReg 10 wp).setReg 5 p).setReg 11 e).setReg 6 (inp.read 3 p)).setReg 8 0
    ∃ s0 m0, (RAMProg.seqList altSplitPre5List).exec inp st = (st0, s0, m0) ∧ s0 ≤ 6 ∧
      m0 ≤ max 23 (max (wp + 1) (max p (max e inp.baseBound))) ∧
      st0.regs 1 = K ∧ st0.regs 2 = L ∧ st0.regs 3 = m ∧ st0.regs 5 = p ∧
      st0.regs 6 = inp.read 3 p ∧ st0.regs 8 = 0 ∧ st0.regs 10 = wp ∧ st0.regs 11 = e ∧
      st0.mem = st.mem := by
  have hrp_le : inp.read 3 p ≤ inp.baseBound := inp.read_le_baseBound 3 p
  dsimp [-ne_eq, altSplitPre5List, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [h10, show wp + 1 - 1 = wp by omega, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 5),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 11), hws1, hws2]
  refine ⟨_, _, rfl, by omega, by repeat' first | apply max_le | omega,
    by simp [h1], by simp [h2], by simp [h3], by simp,
    by simp, by simp, by simp, by simp, by simp⟩

private theorem altSplitStep_split (inp : RAMInput) (st : RAMState)
    (K L wp m p e mid : ℕ)
    (h1 : st.regs 1 = K) (h2 : st.regs 2 = L) (h3 : st.regs 3 = m) (h10 : st.regs 10 = wp + 1)
    (hws1 : st.mem 22 wp = p) (hws2 : st.mem 23 wp = e)
    (htokp : inp.read 3 p = K + 2)
    (hmid : st.mem 20 (p + 1) = mid)
    (htokm : inp.read 3 mid ≠ 0) :
    let (st', s, maxW) := altSplitStep.exec inp st
    st'.regs 1 = K ∧ st'.regs 2 = L ∧ st'.regs 3 = m ∧ st'.regs 10 = wp + 2 ∧
    st'.mem 22 wp = mid ∧ st'.mem 23 wp = e ∧
    st'.mem 22 (wp + 1) = p + 1 ∧ st'.mem 23 (wp + 1) = mid ∧
    (∀ a < wp, st'.mem 22 a = st.mem 22 a ∧ st'.mem 23 a = st.mem 23 a) ∧
    (∀ b, b ≠ 22 → b ≠ 23 → ∀ a, st'.mem b a = st.mem b a) ∧
    s ≤ 25 ∧
    maxW ≤ max 23 (max (K + 2) (max (wp + 2) (max (p + 1) (max e (max mid inp.baseBound))))) := by
  have hrm_le : inp.read 3 mid ≤ inp.baseBound := inp.read_le_baseBound 3 mid
  obtain ⟨s0, m0, hp5, hs0, hm0, r1, r2, r3, r5, r6, _, r10, r11, hmem0⟩ :=
    altSplitStep_pre5 inp st K L wp m p e h1 h2 h3 h10 hws1 hws2
  generalize hst0_eq :
      ((((st.setReg 10 wp).setReg 5 p).setReg 11 e).setReg 6 (inp.read 3 p)).setReg 8 0 = st0
    at hp5 r1 r2 r3 r5 r6 r10 r11 hmem0
  have hsplit : altSplitStep =
      RAMProg.seqList (altSplitPre5List ++ [altSplitBranch1, altSplitBranch2]) := rfl
  rw [hsplit, exec_seqList_append _ _ _ (by decide), hp5]; dsimp only
  dsimp [-ne_eq, altSplitBranch1, altSplitBranch2, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  simp only [r1, r5, r6, htokp, eq_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
    RAMState.setReg_regs_self, RAMState.setReg_mem, RAMState.setMem_regs, hmem0, hmid,
    eq_true htokm,
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 10),
    r10, r11, show ((1 : ℕ) = 0) = False by decide,
    show ((0 : ℕ) ≠ 0) = False by decide]
  refine ⟨by simp [r1], by simp [r2], by simp [r3], by simp,
    by simp [RAMState.setMem_eq], by simp [RAMState.setMem_eq],
    by simp [RAMState.setMem_eq], by simp [RAMState.setMem_eq],
    fun a ha ↦ ⟨by simp [RAMState.setMem_eq, show a ≠ wp by omega, show a ≠ wp + 1 by omega, hmem0],
      by simp [RAMState.setMem_eq, show a ≠ wp by omega, show a ≠ wp + 1 by omega, hmem0]⟩,
    fun b hb22 hb23 a ↦ by simp [RAMState.setMem_eq, hb22, hb23, hmem0],
    by omega, ?_⟩
  have hm0' : m0 ≤ max 23 (max (K + 2) (max (wp + 2)
      (max (p + 1) (max e (max mid inp.baseBound))))) := by
    set B0 := max 23 (max (K + 2) (max (wp + 2)
      (max (p + 1) (max e (max mid inp.baseBound)))))
    have hBbase : inp.baseBound ≤ B0 :=
      (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact hm0.trans (by repeat' first | exact hBbase | apply max_le | omega)
  repeat' first | exact hm0' | apply max_le | omega

private theorem altSplitStep_leaf (inp : RAMInput) (st : RAMState)
    (K L wp m p e : ℕ)
    (h1 : st.regs 1 = K) (h2 : st.regs 2 = L) (h3 : st.regs 3 = m) (h10 : st.regs 10 = wp + 1)
    (hws1 : st.mem 22 wp = p) (hws2 : st.mem 23 wp = e) (hpe : p ≤ e)
    (hleaf : inp.read 3 p ≠ K + 2 ∨ inp.read 3 (st.mem 20 (p + 1)) = 0) :
    let (st', s, maxW) := altSplitStep.exec inp st
    st'.regs 1 = K ∧ st'.regs 2 = L ∧ st'.regs 3 = m + 1 ∧ st'.regs 10 = wp ∧
    st'.mem 11 m = e - p ∧
    (∀ j < e - p, st'.mem (100 + m) j = inp.read 3 (p + j)) ∧
    (∀ j, e - p ≤ j → st'.mem (100 + m) j = st.mem (100 + m) j) ∧
    (∀ a ≠ m, st'.mem 11 a = st.mem 11 a) ∧
    (∀ b, b ≠ 11 → b ≠ 100 + m → ∀ a, st'.mem b a = st.mem b a) ∧
    s ≤ 5 * (e - p) + 23 ∧
    maxW ≤ max (100 + m) (max (K + 2) (max (wp + 1) (max (e + 1)
      (max (st.mem 20 (p + 1)) inp.baseBound)))) := by
  have hrp_le : inp.read 3 p ≤ inp.baseBound := inp.read_le_baseBound 3 p
  have hrm_le : inp.read 3 (st.mem 20 (p + 1)) ≤ inp.baseBound :=
    inp.read_le_baseBound 3 (st.mem 20 (p + 1))
  have hpre_spec :
      let (st1, s1, m1) := (RAMProg.seqList (altSplitPre5List ++ [altSplitBranch1])).exec inp st
      st1.regs 1 = K ∧ st1.regs 2 = L ∧ st1.regs 3 = m ∧ st1.regs 5 = p ∧
      st1.regs 8 = 0 ∧ st1.regs 10 = wp ∧ st1.regs 11 = e ∧ st1.mem = st.mem ∧
      s1 ≤ 13 ∧
      m1 ≤ max 23 (max (K + 2) (max (wp + 1) (max (p + 1) (max e
        (max (st.mem 20 (p + 1)) inp.baseBound))))) := by
    obtain ⟨s0, m0, hp5, hs0, hm0, r1, r2, r3, r5, r6, r8, r10, r11, hmem0⟩ :=
      altSplitStep_pre5 inp st K L wp m p e h1 h2 h3 h10 hws1 hws2
    generalize hst0_eq :
        ((((st.setReg 10 wp).setReg 5 p).setReg 11 e).setReg 6 (inp.read 3 p)).setReg 8 0 = st0
      at hp5 r1 r2 r3 r5 r6 r8 r10 r11 hmem0
    dsimp only; rw [exec_seqList_append _ _ _ (by decide), hp5]; dsimp only
    have hm0' : m0 ≤ max 23 (max (K + 2) (max (wp + 1) (max (p + 1) (max e
        (max (st.mem 20 (p + 1)) inp.baseBound))))) := by
      set B0 := max 23 (max (K + 2) (max (wp + 1) (max (p + 1) (max e
        (max (st.mem 20 (p + 1)) inp.baseBound)))))
      have hBbase : inp.baseBound ≤ B0 :=
        (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      exact hm0.trans (by repeat' first | exact hBbase | apply max_le | omega)
    by_cases htok : inp.read 3 p = K + 2
    · have hm0'' : inp.read 3 (st.mem 20 (p + 1)) = 0 := hleaf.resolve_left (not_not.mpr htok)
      have hbr : (RAMProg.seqList [altSplitBranch1]).exec inp st0 =
          ((st0.setReg 9 (st.mem 20 (p + 1))).setReg 15 0, 7,
            max (max 1 (max (K + 2) (max (K + 2) (max K 2))))
              (max (max (max 20 (max (p + 1) (max p 1))) (st.mem 20 (p + 1)))
                (max (max (st.mem 20 (p + 1)) 0) (max 0 0)))) := by
        dsimp [-ne_eq, altSplitBranch1, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [r1, r6, htok, eq_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
          RAMState.setReg_regs_self, r5, hmem0, hm0'', show ((0 : ℕ) ≠ 0) = False by decide]
      rw [hbr]; dsimp only
      refine ⟨by simp [r1], by simp [r2], by simp [r3], by simp [r5], by simp [r8],
        by simp [r10], by simp [r11], hmem0, by omega, ?_⟩
      repeat' first | exact hm0' | apply max_le | omega
    · have hbr : (RAMProg.seqList [altSplitBranch1]).exec inp st0 =
          (st0, 3, max 0 (max (inp.read 3 p) (max (K + 2) (max K 2)))) := by
        dsimp [-ne_eq, altSplitBranch1, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [r1, r6, htok, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide, Nat.max_zero]
      rw [hbr]; dsimp only
      refine ⟨r1, r2, r3, r5, r8, r10, r11, hmem0, by omega, ?_⟩
      repeat' first | exact hm0' | apply max_le | omega
  have hsplit : altSplitStep =
      RAMProg.seqList ((altSplitPre5List ++ [altSplitBranch1]) ++ [altSplitBranch2]) := rfl
  rw [hsplit, exec_seqList_append _ _ _ (by decide)]; dsimp only
  rcases hpre : (RAMProg.seqList (altSplitPre5List ++ [altSplitBranch1])).exec inp st with
    ⟨st1, s1, m1⟩
  rw [hpre] at hpre_spec; dsimp only at hpre_spec
  obtain ⟨h1_1, h2_1, h3_1, h5_1, h8_1, h10_1, h11_1, hmem1, hs1, hm1⟩ := hpre_spec
  set st2 := ((st1.setReg 12 (e - p)).setReg 13 (100 + m)).setMem 11 m (e - p)
  have hcopy := copyLoop_spec inp st2 p (100 + m)
    (by simp [st2, h5_1]) (by simp [st2]) (e - p) 0
  set pCopyPre : List RAMProg :=
    [ .assign 12 (.binOp .sub (.reg 11) (.reg 5))
    , .assign 13 (.binOp .add (.lit 100) (.reg 3))
    , .store (.lit 11) (.reg 3) (.reg 12) ]
  set pCopyPost : List RAMProg :=
    [ .forRange 14 (.reg 12)
        (RAMProg.seqList
          [ .readIn 15 3 (.binOp .add (.reg 5) (.reg 14))
          , .store (.reg 13) (.reg 14) (.reg 15) ])
    , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ]
  have hst2_eq : (RAMProg.seqList pCopyPre).exec inp st1 =
      (st2, 5, max (max (e - p) (max e p))
        (max (max (100 + m) (max 100 m)) (max 11 (max m (e - p))))) := by
    dsimp [-ne_eq, pCopyPre, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne,
      ne_eq, show (3 : ℕ) ≠ 12 by decide, show (3 : ℕ) ≠ 13 by decide,
      show (12 : ℕ) ≠ 13 by decide, not_false_eq_true, h3_1, h5_1, h11_1]
    rfl
  have htail : (RAMProg.seqList (pCopyPre ++ pCopyPost)).exec inp st1 =
      let rC := RAMProg.execFor 14
        ((RAMProg.seqList
          [ .readIn 15 3 (.binOp .add (.reg 5) (.reg 14))
          , .store (.reg 13) (.reg 14) (.reg 15) ]).exec inp) (e - p) 0 st2
      (rC.1.setReg 3 (rC.1.regs 3 + 1), 5 + (1 + rC.2.1 + 2),
        max (max (max (e - p) (max e p))
          (max (max (100 + m) (max 100 m)) (max 11 (max m (e - p)))))
          (max (max (e - p) rC.2.2) (max (rC.1.regs 3 + 1) (max (rC.1.regs 3) 1)))) := by
    rw [exec_seqList_append _ _ _ (by decide), hst2_eq]; dsimp only
    dsimp [-ne_eq, pCopyPost, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [st2, RAMState.setMem_regs, RAMState.setReg_regs_self, RAMState.setReg_regs_ne,
      ne_eq, show (12 : ℕ) ≠ 13 by decide, not_false_eq_true]
  have hbr2 : (RAMProg.seqList [altSplitBranch2]).exec inp st1 =
      let r := (RAMProg.seqList (pCopyPre ++ pCopyPost)).exec inp st1
      (r.1, 2 + r.2.1, max (max 1 (max 0 0)) r.2.2) := by
    dsimp [-ne_eq, altSplitBranch2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [h8_1, eq_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
    rfl
  rw [hbr2, htail]; dsimp only
  rcases hC : RAMProg.execFor 14 _ (e - p) 0 st2 with ⟨st3, s3, m3⟩
  rw [hC] at hcopy; dsimp only at hcopy ⊢
  obtain ⟨h3_1', h3_2', h3_3', _, h3_10', _, hpresB, hmemIn, hmemOut, hs3, hm3⟩ := hcopy
  have h1_3 : st3.regs 1 = K := by simpa [st2, h1_1] using h3_1'
  have h2_3 : st3.regs 2 = L := by simpa [st2, h2_1] using h3_2'
  have h3_3 : st3.regs 3 = m := by simpa [st2, h3_1] using h3_3'
  have h10_3 : st3.regs 10 = wp := by simpa [st2, h10_1] using h3_10'
  refine ⟨by simp [h1_3], by simp [h2_3], by simp [h3_3], by simp [h10_3], ?_, ?_, ?_, ?_, ?_,
    by omega, ?_⟩
  · simp only [RAMState.setReg_mem]; rw [hpresB 11 (by omega) m]; simp [st2, RAMState.setMem_eq]
  · intro j hj; simp only [RAMState.setReg_mem]; exact hmemIn j (Nat.zero_le _) (by omega)
  · intro j hj
    simp only [RAMState.setReg_mem]
    rw [hmemOut j (by omega)]
    simp [st2, RAMState.setMem_eq, show (100 + m : ℕ) ≠ 11 by omega, hmem1]
  · intro a ha
    simp only [RAMState.setReg_mem]
    rw [hpresB 11 (by omega) a]; simp [st2, RAMState.setMem_eq, ha, hmem1]
  · intro b hb11 hbm a
    simp only [RAMState.setReg_mem]
    rw [hpresB b hbm a]; simp [st2, RAMState.setMem_eq, hb11, hmem1]
  · rw [h3_3]
    set Bf := max (100 + m) (max (K + 2) (max (wp + 1) (max (e + 1)
      (max (st.mem 20 (p + 1)) inp.baseBound))))
    have hB1 : 100 + m ≤ Bf := le_max_left _ _
    have hB2 : K + 2 ≤ Bf := (le_max_left _ _).trans (le_max_right _ _)
    have hB3 : wp + 1 ≤ Bf := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hB4 : e + 1 ≤ Bf :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    have hB5 : st.mem 20 (p + 1) ≤ Bf :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    have hB6 : inp.baseBound ≤ Bf :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    have hm1' : m1 ≤ Bf := hm1.trans (max_le (by omega) (max_le (by omega) (max_le (by omega)
      (max_le (by omega) (max_le (by omega) (max_le hB5 hB6))))))
    have hm3' : m3 ≤ Bf := hm3.trans (max_le hB1 (max_le (by omega) hB6))
    clear_value Bf
    repeat' first | apply max_le | exact hm1' | exact hm3' | exact hB1 | omega

private theorem altSplitWhile_leaf {Sym : Type*} [Fintype Sym] (inp : RAMInput) (L : ℕ)
    (r : RE Sym) (p wp m : ℕ) (st : RAMState)
    (h1 : st.regs 1 = Fintype.card Sym + 1)
    (h2 : st.regs 2 = L) (h3 : st.regs 3 = m) (h10 : st.regs 10 = wp + 1)
    (hws1 : st.mem 22 wp = p) (hws2 : st.mem 23 wp = p + r.nodeCount)
    (hbound : p + r.nodeCount ≤ L)
    (htoks : ∀ j < r.nodeCount, inp.read 3 (p + j) = r.toPrefixTokens.getD j 0)
    (h20_le : ∀ a, st.mem 20 a ≤ L)
    (hsteps : r.splitAltSteps = 1) (hspl : r.splitAlt = [r])
    (hleaf : inp.read 3 p ≠ Fintype.card Sym + 3 ∨ inp.read 3 (st.mem 20 (p + 1)) = 0) :
    let K := Fintype.card Sym + 1
    let leaves := r.splitAlt
    ∃ st' s1 m1,
      (∀ rest, RAMProg.execWhile (.reg 10) inp (altSplitStep.exec inp)
          (r.splitAltSteps + rest) st =
        let (st2, s2, m2) := RAMProg.execWhile (.reg 10) inp (altSplitStep.exec inp) rest st'
        (st2, s1 + s2, max m1 m2)) ∧
      st'.regs 1 = K ∧ st'.regs 2 = L ∧ st'.regs 3 = m + leaves.length ∧ st'.regs 10 = wp ∧
      (∀ i (hi : i < leaves.length),
        st'.mem 11 (m + i) = (leaves[i]).toPrefixTokens.length ∧
        (∀ j < (leaves[i]).toPrefixTokens.length,
          st'.mem (100 + (m + i)) j = (leaves[i]).toPrefixTokens.getD j 0) ∧
        (∀ j, (leaves[i]).toPrefixTokens.length ≤ j →
          st'.mem (100 + (m + i)) j = st.mem (100 + (m + i)) j)) ∧
      (∀ a, (a < m ∨ m + leaves.length ≤ a) → st'.mem 11 a = st.mem 11 a) ∧
      (∀ a < wp, st'.mem 22 a = st.mem 22 a ∧ st'.mem 23 a = st.mem 23 a) ∧
      (∀ a, st'.mem 20 a = st.mem 20 a) ∧
      (∀ b, b ≠ 11 → b ≠ 22 → b ≠ 23 →
        (∀ i < leaves.length, b ≠ 100 + (m + i)) → ∀ a, st'.mem b a = st.mem b a) ∧
      s1 ≤ 30 * r.nodeCount ∧
      m1 ≤ max (100 + m + r.nodeCount) (max (K + 2) (max (wp + r.nodeCount + 2)
        (max (L + 1) inp.baseBound))) := by
  set K := Fintype.card Sym + 1
  have hnc_pos : 1 ≤ r.nodeCount := by cases r <;> simp <;> omega
  have hst := altSplitStep_leaf inp st K L wp m p (p + r.nodeCount) h1 h2 h3 h10 hws1 hws2
    (by omega) (by simpa [K] using hleaf)
  rcases hr : altSplitStep.exec inp st with ⟨st1, s1, m1⟩
  rw [hr] at hst; dsimp only at hst
  obtain ⟨h1_1, h2_1, h3_1, h10_1, h11m, hcopy, hcopyOut, h11ne, hpresB, hs1, hm1⟩ := hst
  have h20p1 : st.mem 20 (p + 1) ≤ L := h20_le (p + 1)
  have hsub : p + r.nodeCount - p = r.nodeCount := by omega
  have hlenr : r.toPrefixTokens.length = r.nodeCount := r.length_toPrefixTokens
  refine ⟨st1, 1 + s1, max (wp + 1) m1, fun rest ↦ ?_, h1_1, h2_1, ?_, h10_1, ?_, ?_, ?_, ?_, ?_,
    by omega, by omega⟩
  · rw [hsteps, show 1 + rest = rest + 1 by omega]
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    simp only [RAMExpr.eval_reg,
      RAMExpr.maxVal_reg,
      RAMExpr.ops_reg, h10,
      Nat.add_one_ne_zero, ↓reduceIte, hr]
    rcases hrest : RAMProg.execWhile (.reg 10) inp (altSplitStep.exec inp) rest st1
      with ⟨st2, s2, m2⟩
    simp only [Nat.zero_add, Nat.add_assoc, max_assoc]
  · simp [hspl, h3_1]
  · intro i hi
    have hi0 : i = 0 := by simp [hspl] at hi; omega
    subst hi0
    have hl0 : r.splitAlt[0]'hi = r := by simp [hspl]
    simp only [hl0, Nat.add_zero, hlenr]
    refine ⟨by rw [h11m, hsub], fun j hj ↦ ?_, fun j hj ↦ hcopyOut j (by omega)⟩
    rw [hcopy j (by omega), htoks j hj]
  · intro a ha
    have hlen : r.splitAlt.length = 1 := by simp [hspl]
    exact h11ne a (by omega)
  · intro a _
    exact ⟨hpresB 22 (by decide) (by omega) a, hpresB 23 (by decide) (by omega) a⟩
  · intro a; exact hpresB 20 (by decide) (by omega) a
  · intro b hb11 _ _ hbi a
    exact hpresB b hb11 (by simpa using hbi 0 (by simp [hspl])) a

private theorem altSplitWhile_spec {Sym : Type*} [Fintype Sym] (inp : RAMInput) (L : ℕ)
    (r : RE Sym) (p wp m : ℕ) (st : RAMState)
    (h1 : st.regs 1 = Fintype.card Sym + 1)
    (h2 : st.regs 2 = L) (h3 : st.regs 3 = m) (h10 : st.regs 10 = wp + 1)
    (hws1 : st.mem 22 wp = p) (hws2 : st.mem 23 wp = p + r.nodeCount)
    (hbound : p + r.nodeCount ≤ L)
    (htoks : ∀ j < r.nodeCount, inp.read 3 (p + j) = r.toPrefixTokens.getD j 0)
    (hsub : SubEndValid (st.mem 20) r p) (h20_le : ∀ a, st.mem 20 a ≤ L) :
    let K := Fintype.card Sym + 1
    let leaves := r.splitAlt
    ∃ st' s1 m1,
      (∀ rest, RAMProg.execWhile (.reg 10) inp (altSplitStep.exec inp)
          (r.splitAltSteps + rest) st =
        let (st2, s2, m2) := RAMProg.execWhile (.reg 10) inp (altSplitStep.exec inp) rest st'
        (st2, s1 + s2, max m1 m2)) ∧
      st'.regs 1 = K ∧ st'.regs 2 = L ∧ st'.regs 3 = m + leaves.length ∧ st'.regs 10 = wp ∧
      (∀ i (hi : i < leaves.length),
        st'.mem 11 (m + i) = (leaves[i]).toPrefixTokens.length ∧
        (∀ j < (leaves[i]).toPrefixTokens.length,
          st'.mem (100 + (m + i)) j = (leaves[i]).toPrefixTokens.getD j 0) ∧
        (∀ j, (leaves[i]).toPrefixTokens.length ≤ j →
          st'.mem (100 + (m + i)) j = st.mem (100 + (m + i)) j)) ∧
      (∀ a, (a < m ∨ m + leaves.length ≤ a) → st'.mem 11 a = st.mem 11 a) ∧
      (∀ a < wp, st'.mem 22 a = st.mem 22 a ∧ st'.mem 23 a = st.mem 23 a) ∧
      (∀ a, st'.mem 20 a = st.mem 20 a) ∧
      (∀ b, b ≠ 11 → b ≠ 22 → b ≠ 23 →
        (∀ i < leaves.length, b ≠ 100 + (m + i)) → ∀ a, st'.mem b a = st.mem b a) ∧
      s1 ≤ 30 * r.nodeCount ∧
      m1 ≤ max (100 + m + r.nodeCount) (max (K + 2) (max (wp + r.nodeCount + 2)
        (max (L + 1) inp.baseBound))) := by
  induction r generalizing p wp m st with
  | atom a =>
    apply altSplitWhile_leaf inp L (.atom a) p wp m st h1 h2 h3 h10 hws1 hws2 hbound htoks
      h20_le rfl rfl
    left
    have h0 : inp.read 3 p = (RE.atom a).toPrefixTokens.getD 0 0 := by
      simpa using htoks 0 (by simp)
    rw [h0]; intro hc; obtain ⟨_, _, hne⟩ := (RE.prefixTokens_head_eq_alt_iff (.atom a)).mp hc
    cases hne
  | plus α =>
    apply altSplitWhile_leaf inp L (.plus α) p wp m st h1 h2 h3 h10 hws1 hws2 hbound htoks
      h20_le rfl rfl
    left
    have h0 : inp.read 3 p = (RE.plus α).toPrefixTokens.getD 0 0 := by
      simpa using htoks 0 (by simp)
    rw [h0]; intro hc; obtain ⟨_, _, hne⟩ := (RE.prefixTokens_head_eq_alt_iff (.plus α)).mp hc
    cases hne
  | concat α β =>
    apply altSplitWhile_leaf inp L (.concat α β) p wp m st h1 h2 h3 h10 hws1 hws2 hbound htoks
      h20_le rfl rfl
    left
    have h0 : inp.read 3 p = (RE.concat α β).toPrefixTokens.getD 0 0 := by
      simpa using htoks 0 (by simp)
    rw [h0]; intro hc
    obtain ⟨_, _, hne⟩ := (RE.prefixTokens_head_eq_alt_iff (.concat α β)).mp hc; cases hne
  | alt α β ih₁ ih₂ =>
    set K := Fintype.card Sym + 1
    have hα_pos : 1 ≤ α.nodeCount := by cases α <;> simp <;> omega
    have hβ_pos : 1 ≤ β.nodeCount := by cases β <;> simp <;> omega
    have hnc_eq : (RE.alt α β).nodeCount = 1 + α.nodeCount + β.nodeCount := by simp
    have hmid : st.mem 20 (p + 1) = p + 1 + α.nodeCount := subEndValid_root hsub.2.1
    have hα_toks : ∀ j < α.nodeCount, inp.read 3 (p + 1 + j) = α.toPrefixTokens.getD j 0 := by
      intro j hj
      have h := htoks (j + 1) (by omega)
      rw [show p + (j + 1) = p + 1 + j by omega] at h
      have hlenα : α.toPrefixTokens.length = α.nodeCount := α.length_toPrefixTokens
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlenα, hj]
        using h
    have hβ_toks : ∀ j < β.nodeCount,
        inp.read 3 (p + 1 + α.nodeCount + j) = β.toPrefixTokens.getD j 0 := by
      intro j hj
      have h := htoks (1 + α.nodeCount + j) (by omega)
      rw [show p + (1 + α.nodeCount + j) = p + 1 + α.nodeCount + j by omega] at h
      have hlenα : α.toPrefixTokens.length = α.nodeCount := α.length_toPrefixTokens
      have hge : α.toPrefixTokens.length ≤ α.nodeCount + j := by omega
      have hsub' : α.nodeCount + j - α.toPrefixTokens.length = j := by omega
      rw [RE.toPrefixTokens_alt] at h
      have h1' : ((Fintype.card Sym + 3) :: (α.toPrefixTokens ++ β.toPrefixTokens)).getD
          (1 + α.nodeCount + j) 0 =
          (α.toPrefixTokens ++ β.toPrefixTokens).getD (α.nodeCount + j) 0 := by
        rw [show 1 + α.nodeCount + j = (α.nodeCount + j) + 1 by omega]; rfl
      rw [h1', List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub',
        ← List.getD_eq_getElem?_getD] at h
      exact h
    by_cases hβnone : β = .atom none
    · subst hβnone
      apply altSplitWhile_leaf inp L (.alt α (.atom none)) p wp m st h1 h2 h3 h10 hws1 hws2
        hbound htoks h20_le rfl rfl
      right; rw [hmid]; simpa using hβ_toks 0 (by simp)
    · have hsteps_eq : (RE.alt α β).splitAltSteps = 1 + α.splitAltSteps + β.splitAltSteps := by
        cases β with
        | atom a => cases a with | none => exact (hβnone rfl).elim | some _ => rfl
        | plus _ | concat _ _ | alt _ _ => rfl
      have hspl_eq : (RE.alt α β).splitAlt = α.splitAlt ++ β.splitAlt := by
        cases β with
        | atom a => cases a with | none => exact (hβnone rfl).elim | some _ => rfl
        | plus _ | concat _ _ | alt _ _ => rfl
      have htokp : inp.read 3 p = K + 2 := by
        simpa [K] using htoks 0 (by omega)
      have htokm : inp.read 3 (p + 1 + α.nodeCount) ≠ 0 := by
        have h0 := hβ_toks 0 (by omega); rw [Nat.add_zero] at h0; rw [h0]
        intro hz; exact hβnone ((RE.prefixTokens_head_eq_zero_iff β).mp hz)
      have hstep := altSplitStep_split inp st K L wp m p (p + (RE.alt α β).nodeCount)
        (p + 1 + α.nodeCount) h1 h2 h3 h10 hws1 hws2 htokp hmid htokm
      rcases hr1 : altSplitStep.exec inp st with ⟨st1, s1, m1⟩
      rw [hr1] at hstep; dsimp only at hstep
      obtain ⟨h1_1, h2_1, h3_1, h10_1, h22w, h23w, h22w1, h23w1, hws_lt1, hpres1, hs1, hm1⟩ := hstep
      have h20_st1 : ∀ a, st1.mem 20 a = st.mem 20 a := fun a ↦ hpres1 20 (by decide) (by decide) a
      have hIH1 := ih₁ (p + 1) (wp + 1) m st1 h1_1 h2_1 h3_1 h10_1 h22w1 h23w1 (by omega)
        hα_toks (subEndValid_congr hsub.2.1 (fun j _ _ ↦ h20_st1 j))
        (fun a ↦ by rw [h20_st1 a]; exact h20_le a)
      obtain ⟨st2, s2, m2, hwhile1, h1_2, h2_2, h3_2, h10_2, hleaves1, h11o1, hws_lt2, h20_st2,
        hpres2, hs2, hm2⟩ := hIH1
      have hws2_w : st2.mem 22 wp = p + 1 + α.nodeCount ∧
          st2.mem 23 wp = p + 1 + α.nodeCount + β.nodeCount := by
        have h := hws_lt2 wp (by omega)
        rw [h.1, h.2, h22w, h23w]; exact ⟨rfl, by omega⟩
      have hIH2 := ih₂ (p + 1 + α.nodeCount) wp (m + α.splitAlt.length) st2 h1_2 h2_2 h3_2 h10_2
        hws2_w.1 hws2_w.2 (by omega) hβ_toks
        (subEndValid_congr hsub.2.2 (fun j _ _ ↦ by rw [h20_st2 j, h20_st1 j]))
        (fun a ↦ by rw [h20_st2 a, h20_st1 a]; exact h20_le a)
      obtain ⟨st3, s3, m3, hwhile2, h1_3, h2_3, h3_3, h10_3, hleaves2, h11o2, hws_lt3, h20_st3,
        hpres3, hs3, hm3⟩ := hIH2
      have hαlen_le : α.splitAlt.length ≤ α.nodeCount := α.splitAlt_length_le
      have hm_all : max (wp + 1) (max m1 (max m2 m3)) ≤
          max (100 + m + (RE.alt α β).nodeCount)
            (max (K + 2) (max (wp + (RE.alt α β).nodeCount + 2)
              (max (L + 1) inp.baseBound))) := by
        set Bw := max (100 + m + (RE.alt α β).nodeCount)
          (max (K + 2) (max (wp + (RE.alt α β).nodeCount + 2) (max (L + 1) inp.baseBound)))
        have hB1 : 100 + m + (RE.alt α β).nodeCount ≤ Bw := le_max_left _ _
        have hB2 : K + 2 ≤ Bw := (le_max_left _ _).trans (le_max_right _ _)
        have hB3 : wp + (RE.alt α β).nodeCount + 2 ≤ Bw :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hB4 : L + 1 ≤ Bw :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)
        have hB5 : inp.baseBound ≤ Bw :=
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)
        refine max_le (by omega) (max_le (hm1.trans ?_) (max_le (hm2.trans ?_) (hm3.trans ?_)))
        · repeat' first | exact hB5 | apply max_le | omega
        · repeat' first | exact hB5 | apply max_le | omega
        · repeat' first | exact hB5 | apply max_le | omega
      refine ⟨st3, 1 + s1 + s2 + s3, max (wp + 1) (max m1 (max m2 m3)), fun rest ↦ ?_,
        h1_3, h2_3, ?_, h10_3, ?_, ?_, ?_, ?_, ?_, by omega, hm_all⟩
      · rw [hsteps_eq, show 1 + α.splitAltSteps + β.splitAltSteps + rest =
            (α.splitAltSteps + (β.splitAltSteps + rest)) + 1 by omega]
        dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
        simp only [RAMExpr.eval_reg,
          RAMExpr.maxVal_reg,
          RAMExpr.ops_reg, h10,
          Nat.add_one_ne_zero, ↓reduceIte, hr1]
        rw [hwhile1 (β.splitAltSteps + rest), hwhile2 rest]
        rcases hrest : RAMProg.execWhile (.reg 10) inp (altSplitStep.exec inp) rest st3
          with ⟨st4, s4, m4⟩
        dsimp only
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; repeat rw [max_assoc]))
      · rw [hspl_eq, List.length_append, h3_3]; omega
      · intro i hi
        have hlen_app : (RE.alt α β).splitAlt.length = α.splitAlt.length + β.splitAlt.length := by
          rw [hspl_eq, List.length_append]
        by_cases hilt : i < α.splitAlt.length
        · have hel : (RE.alt α β).splitAlt[i]'hi = α.splitAlt[i]'hilt := by
            simp [hspl_eq, List.getElem_append_left hilt]
          rw [hel]; obtain ⟨h11i, hci, hcoi⟩ := hleaves1 i hilt
          refine ⟨by rw [h11o2 (m + i) (by omega), h11i], fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · rw [hpres3 (100 + (m + i)) (by omega) (by omega) (by omega)
              (fun k _ ↦ by omega) j, hci j hj]
          · rw [hpres3 (100 + (m + i)) (by omega) (by omega) (by omega)
              (fun k _ ↦ by omega) j, hcoi j hj, hpres1 (100 + (m + i)) (by omega) (by omega) j]
        · have hjlt : i - α.splitAlt.length < β.splitAlt.length := by omega
          have hel : (RE.alt α β).splitAlt[i]'hi = β.splitAlt[i - α.splitAlt.length]'hjlt := by
            simp [hspl_eq, List.getElem_append_right (by omega : α.splitAlt.length ≤ i)]
          rw [hel]; obtain ⟨h11j, hcj, hcoj⟩ := hleaves2 (i - α.splitAlt.length) hjlt
          rw [show m + α.splitAlt.length + (i - α.splitAlt.length) =
            m + i by omega] at h11j hcj hcoj
          refine ⟨h11j, hcj, fun j hj ↦ ?_⟩
          rw [hcoj j hj, hpres2 (100 + (m + i)) (by omega) (by omega) (by omega)
              (fun k hk ↦ by omega) j, hpres1 (100 + (m + i)) (by omega) (by omega) j]
      · intro a ha
        have hlen_app : (RE.alt α β).splitAlt.length = α.splitAlt.length + β.splitAlt.length := by
          rw [hspl_eq, List.length_append]
        rw [h11o2 a (by omega), h11o1 a (by omega), hpres1 11 (by decide) (by decide) a]
      · intro a ha
        have h3a := hws_lt3 a ha; have h2a := hws_lt2 a (by omega); have h1a := hws_lt1 a ha
        exact ⟨by rw [h3a.1, h2a.1, h1a.1], by rw [h3a.2, h2a.2, h1a.2]⟩
      · intro a; rw [h20_st3 a, h20_st2 a, h20_st1 a]
      · intro b hb11 hb22 hb23 hbi a
        have hlen_app : (RE.alt α β).splitAlt.length = α.splitAlt.length + β.splitAlt.length := by
          rw [hspl_eq, List.length_append]
        rw [hpres3 b hb11 hb22 hb23
            (fun k hk ↦ by have := hbi (α.splitAlt.length + k) (by omega); omega) a,
          hpres2 b hb11 hb22 hb23 (fun k hk ↦ hbi k (by omega)) a, hpres1 b hb22 hb23 a]

/-- Full end-to-end specification of `altSplitProg` on `encodeDBQuery (D, q)` from `RAMState.init`:
runs in `≤ 48 * q.nodeCount + 25` steps, stores `m = q.splitAlt.length` in register `3`, stores
each sub-query token length in `mem[11][i]`, copies each sub-query token stream into
`mem[100 + i]` (matching `(encodeDBQuery (D, q.splitAlt[i])).read 3`), and leaves all banks
outside `{11, 20, 21, 22, 23} ∪ {100 .. 100 + m - 1}` identically zero. -/
theorem altSplitProg_spec {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    let K := Fintype.card Sym + 1
    let L := q.nodeCount
    let leaves := q.splitAlt
    let (st, s, m) := altSplitProg.exec inp RAMState.init
    st.regs 1 = K ∧ st.regs 2 = L ∧ st.regs 3 = leaves.length ∧
    (∀ i (hi : i < leaves.length),
      st.mem 11 i = (encodeDBQuery (D, leaves[i])).bankLen 3 ∧
      (∀ a, st.mem (100 + i) a = (encodeDBQuery (D, leaves[i])).read 3 a)) ∧
    (∀ b, b ≠ 11 → b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 →
      (∀ i < leaves.length, b ≠ 100 + i) → ∀ a, st.mem b a = 0) ∧
    s ≤ 48 * L + 25 ∧
    m ≤ max (100 + L) (max (K + 3) (max (2 * L + 3) inp.baseBound)) := by
  classical
  set inp := encodeDBQuery (D, q)
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set leaves := q.splitAlt
  have hK_read : inp.read 0 1 = K := by
    simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, K]
  have hL_len : inp.bankLen 3 = L := by
    simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, L] using q.length_toPrefixTokens
  have htoks : ∀ j < L, inp.read 3 (0 + j) = q.toPrefixTokens.getD j 0 := by
    intro j hj; rw [Nat.zero_add]
    have hlen : j < q.toPrefixTokens.length := by rw [q.length_toPrefixTokens]; exact hj
    simp only [inp, encodeDBQuery_eq, RAMInput.read_eq, show (3 : ℕ) < 4 by omega,
      show ¬ (3 : ℕ) < 3 by omega, eq_self, hlen, and_self, ↓reduceIte]
  set st0 := ((RAMState.init.setReg 1 K).setReg 2 L).setReg 7 0
  rcases hr1 : RAMProg.execFor 4 (altSubEndBody.exec inp) L 0 st0 with ⟨st1, s1, m1⟩
  have hPass1 := altSubEnd_pass_spec inp L q 0 [] st0 (by simp [st0, K]) (by simp [st0]) (by omega)
    htoks (by simp [st0]) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) (by simp [L])
    (fun _ ↦ by simp [st0, RAMState.init_eq]) st1 s1 m1
    (by rwa [show L - (0 + q.nodeCount) = 0 by omega])
  obtain ⟨h1_1, h2_1, _, _, _, hse1, h20_1, _, hpresB1, hs1, hm1⟩ := hPass1
  set st2 := ((((st1.setReg 3 0).setMem 22 0 0).setMem 23 0 L).setReg 10 1)
  have hPass2 := altSplitWhile_spec inp L q 0 0 0 st2 (by simp [st2, h1_1]) (by simp [st2, h2_1])
    (by simp [st2]) (by simp [st2])
    (by simp [st2, RAMState.setMem_eq, show ((22 : ℕ) = 23) = False by decide])
    (by simp [st2, RAMState.setMem_eq, L]) (by omega) htoks
    (subEndValid_congr hse1 (fun j _ _ ↦ by simp [st2, RAMState.setMem_eq]))
    (fun a ↦ by simp [st2, RAMState.setMem_eq, h20_1 a])
  obtain ⟨st3, s2, m2, hwhile, h1_3, h2_3, h3_3, h10_3, hleaves3, _, _, _, hpres3, hs2, hm2⟩ :=
    hPass2
  have hsteps_le : q.splitAltSteps ≤ 2 * L := q.splitAltSteps_le
  have hwhile_full : RAMProg.execWhile (.reg 10) inp (altSplitStep.exec inp) (2 * L + 1) st2 =
      (st3, s2 + 1, max m2 0) := by
    rw [show 2 * L + 1 = q.splitAltSteps + ((2 * L - q.splitAltSteps) + 1) by omega,
      hwhile ((2 * L - q.splitAltSteps) + 1)]
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    simp only [RAMExpr.eval_reg,
      RAMExpr.maxVal_reg,
      RAMExpr.ops_reg, h10_3,
      ↓reduceIte]
  have hExec : ∃ sF mF, altSplitProg.exec inp RAMState.init = (st3, sF, mF) ∧
      sF ≤ s1 + s2 + 18 ∧
      mF ≤ max (100 + L) (max (K + 3) (max (2 * L + 3) inp.baseBound)) := by
    have hK_le_base : K ≤ inp.baseBound := by rw [← hK_read]; exact inp.read_le_baseBound 0 1
    have hL_le_base : L ≤ inp.baseBound := by rw [← hL_len]; exact inp.bankLen_le_baseBound 3
    set Bf := max (100 + L) (max (K + 3) (max (2 * L + 3) inp.baseBound))
    have hBf1 : 100 + L ≤ Bf := le_max_left _ _
    have hBf2 : K + 3 ≤ Bf := (le_max_left _ _).trans (le_max_right _ _)
    have hBf3 : 2 * L + 3 ≤ Bf :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hBf4 : inp.baseBound ≤ Bf :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hm1_B : m1 ≤ Bf := hm1.trans (max_le (by omega) (max_le (by omega) (by omega)))
    have hm2_B : m2 ≤ Bf := hm2.trans (by repeat' first | exact hBf4 | apply max_le | omega)
    set c1 : List RAMProg := [.readIn 1 0 (.lit 1), .assign 2 (.inLen 3), .assign 7 (.lit 0)]
    set c2 : List RAMProg := [.forRange 4 (.reg 2) altSubEndBody]
    set c3 : List RAMProg :=
      [.assign 3 (.lit 0), .store (.lit 22) (.lit 0) (.lit 0),
       .store (.lit 23) (.lit 0) (.reg 2), .assign 10 (.lit 1)]
    set c4 : List RAMProg :=
      [.whileFuel (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.lit 1)) (.reg 10) altSplitStep]
    have hspl : altSplitProg = RAMProg.seqList (c1 ++ (c2 ++ (c3 ++ c4))) := rfl
    have hc1 : (RAMProg.seqList c1).exec inp RAMState.init = (st0, 3, max (max 1 K) (max L 0)) := by
      dsimp [-ne_eq, c1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hK_read, hL_len]; rfl
    have hc2 : (RAMProg.seqList c2).exec inp st0 = (st1, 1 + s1, max L m1) := by
      dsimp [-ne_eq, c2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [show st0.regs 2 = L by simp [st0], hr1]
    have hc3 : (RAMProg.seqList c3).exec inp st1 =
        (st2, 4, max 0 (max (max 22 (max 0 0)) (max (max 23 (max 0 L)) 1))) := by
      dsimp [-ne_eq, c3, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp [st2, h2_1]
    have hc4 : (RAMProg.seqList c4).exec inp st2 =
        (st3, 3 + (s2 + 1), max (max (2 * L + 1) (max (max (2 * L) (max 2 L)) 1)) (max m2 0)) := by
      dsimp [-ne_eq, c4, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp [st2, h2_1, hwhile_full]
    rw [hspl, exec_seqList_append _ _ _ (by decide), hc1]; dsimp only
    rw [exec_seqList_append _ _ _ (by decide), hc2]; dsimp only
    rw [exec_seqList_append _ _ _ (by decide), hc3]; dsimp only
    rw [hc4]; dsimp only
    refine ⟨_, _, rfl, by omega, ?_⟩
    repeat' first | exact hm1_B | exact hm2_B | apply max_le | omega
  rcases hExec with ⟨sF, mF, hExec_eq, hsF_le, hmF_le⟩
  dsimp only; rw [hExec_eq]; dsimp only
  refine ⟨h1_3, h2_3, by simpa [leaves] using h3_3, fun i hi ↦ ?_, fun b hb11 hb20 hb21 hb22 hb23
    hbi a ↦ ?_, by omega, hmF_le⟩
  · obtain ⟨h11i, hci, hcoi⟩ := hleaves3 i hi
    simp only [Nat.zero_add] at h11i hci hcoi
    refine ⟨by simpa [encodeDBQuery_eq, RAMInput.bankLen_eq] using h11i, fun a ↦ ?_⟩
    by_cases ha : a < (leaves[i]'hi).toPrefixTokens.length
    · rw [hci a ha]
      simp only [leaves, encodeDBQuery_eq, RAMInput.read_eq, show (3 : ℕ) < 4 by omega,
        show ¬ (3 : ℕ) < 3 by omega, eq_self, ha, and_self, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    · have hge : (leaves[i]'hi).toPrefixTokens.length ≤ a := by omega
      rw [hcoi a hge]
      have h0_st2 : st2.mem (100 + i) a = 0 := by
        simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq,
          show (100 + i : ℕ) ≠ 23 by omega, show (100 + i : ℕ) ≠ 22 by omega, false_and,
          ↓reduceIte]
        rw [hpresB1 (100 + i) (by omega) (by omega) a]; simp [st0, RAMState.init_eq]
      rw [h0_st2]
      simp only [leaves, encodeDBQuery_eq, RAMInput.read_eq, show (3 : ℕ) < 4 by omega,
        show ¬ (3 : ℕ) < 3 by omega, ha, and_false, ↓reduceIte]
  · rw [hpres3 b hb11 hb22 hb23 (fun i hi ↦ by simpa using hbi i hi) a]
    simp only [st2, RAMState.setReg_mem, RAMState.setMem_eq, hb23, hb22, false_and, ↓reduceIte]
    rw [hpresB1 b hb20 hb21 a]; simp [st0, RAMState.init_eq]

end

end Papers.arxiv_2101_01945


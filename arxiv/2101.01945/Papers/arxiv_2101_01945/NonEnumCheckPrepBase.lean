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

public import Papers.arxiv_2101_01945.NonEnumCheckEquiv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Phase 1–3 CSR Construction Specs for `wrapHashPrep`)
Decomposes the CSR construction phases of `wrapHashPrep` (Phases 1–3) into standalone
specifications so that `NonEnumCheckEquivSpec.lean` assembles `wrapHashPrep_spec`, Lemmas 5.1–5.2,
and Theorems 5.3–5.4 cleanly within default heartbeats and `< 1,200` lines per module.
-/
namespace Papers.arxiv_2101_01945
public section
/-! ### 1. Basic Input & Block Adjacency Helpers -/
/-- Target wrapped graph database (`booleToCheckDB` if `isBTC`, else `checkToBooleDB`). -/
@[expose] noncomputable def wrapHashTargetDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (u₀ v₀ : ℕ) : AdjGraphDB (Option Sym) :=
  if isBTC then booleToCheckDB D else checkToBooleDB D u₀ v₀
theorem wrapHashTargetDB_eq {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (isBTC : Bool)
    (D : AdjGraphDB Sym) (u₀ v₀ : ℕ) :
    wrapHashTargetDB isBTC D u₀ v₀ =
      if isBTC then booleToCheckDB D else checkToBooleDB D u₀ v₀ := rfl
theorem wrapHashTargetDB_numVerts {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (u₀ v₀ : ℕ) :
    (wrapHashTargetDB isBTC D u₀ v₀).numVerts = D.numVerts + 2 := by
  cases isBTC <;> simp [wrapHashTargetDB, booleToCheckDB_eq, checkToBooleDB_eq,
    wrapHashDB_numVerts]
  split_ifs <;> rfl
private theorem adj_fin_cast_eq {Sym : Type*}
    (G H : AdjGraphDB Sym) (hEq : G = H) (u : ℕ) (huG : u < G.numVerts)
    (huH : u < H.numVerts) (x : Option Sym) :
    (G.adj ⟨u, huG⟩ x).map Fin.val = (H.adj ⟨u, huH⟩ x).map Fin.val := by
  subst hEq; rfl
theorem wrapHash_adj_map_val {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (u₀ v₀ : ℕ)
    (u : Fin (D.numVerts + 2)) (c : Fin (Fintype.card (Option Sym) + 1)) :
    let D' : AdjGraphDB (Option Sym) := wrapHashTargetDB isBTC D u₀ v₀
    let K := Fintype.card Sym + 1
    (D'.adj ⟨u.val, (wrapHashTargetDB_numVerts isBTC D u₀ v₀).symm ▸ u.isLt⟩
      ((optionCode (Sym := Option Sym)).symm c)).map Fin.val =
      if hc : c.val < K then
        if hu : u.val < D.numVerts then
          (D.adj ⟨u.val, hu⟩ ((optionCode (Sym := Sym)).symm ⟨c.val, hc⟩)).map Fin.val
        else []
      else if u.val < D.numVerts then
        if isBTC ∨ (u₀ < D.numVerts ∧ v₀ < D.numVerts ∧ u.val = v₀) then [D.numVerts + 1] else []
      else if u.val = D.numVerts then
        if isBTC then List.range D.numVerts
        else if u₀ < D.numVerts ∧ v₀ < D.numVerts then [u₀] else []
      else [] := by
  dsimp only
  let K := Fintype.card Sym + 1
  have hK' : Fintype.card (Option Sym) + 1 = K + 1 := by simp [K, Fintype.card_option]
  have hwrap : ∀ (srcL : List (Fin D.numVerts)) (hnd : srcL.Nodup) (inSink : Fin D.numVerts → Bool),
      ((wrapHashDB D srcL hnd inSink).adj u ((optionCode (Sym := Option Sym)).symm c)).map Fin.val =
        if hc : c.val < K then
          if hu : u.val < D.numVerts then
            (D.adj ⟨u.val, hu⟩ ((optionCode (Sym := Sym)).symm ⟨c.val, hc⟩)).map Fin.val
          else []
        else if hu : u.val < D.numVerts then
          if inSink ⟨u.val, hu⟩ then [D.numVerts + 1] else []
        else if u.val = D.numVerts then srcL.map Fin.val else [] := by
    intro srcL hnd inSink
    by_cases hc : c.val < K
    · simp only [hc, ↓reduceDIte]
      rw [optionCode_symm_ext_lt c hc]
      cases hopt : (optionCode (Sym := Sym)).symm ⟨c.val, hc⟩ with
      | none =>
        rw [Option.map_none, (wrapHashDB D srcL hnd inSink).adj_none_empty u, List.map_nil]
        by_cases hu : u.val < D.numVerts
        · simp only [hu, ↓reduceDIte, D.adj_none_empty, List.map_nil]
        · simp only [hu, ↓reduceDIte]
      | some a =>
        simp only [Option.map_some, wrapHashDB_adj_embed]
        by_cases hu : u.val < D.numVerts
        · simp only [hu, ↓reduceDIte]
          change List.map (Fin.val (n := D.numVerts + 2)) _ = _; rw [List.map_map]; rfl
        · simp only [hu, ↓reduceDIte]
          change List.map (Fin.val (n := D.numVerts + 2)) [] = []; rfl
    · simp only [hc, ↓reduceDIte]
      have hcK : c.val = K := by have := c.isLt; omega
      have hceq : c = ⟨Fintype.card Sym + 1, by rw [Fintype.card_option]; omega⟩ := Fin.ext hcK
      rw [hceq, optionCode_symm_ext_hash, wrapHashDB_adj_hash]
      by_cases hu : u.val < D.numVerts
      · simp only [hu, ↓reduceDIte]
        cases inSink ⟨u.val, hu⟩ <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
      · by_cases huN : u.val = D.numVerts
        · simp only [huN, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
          change List.map (Fin.val (n := D.numVerts + 2)) _ = _; rw [List.map_map]; rfl
        · simp only [hu, huN, ↓reduceDIte, ↓reduceIte]
          change List.map (Fin.val (n := D.numVerts + 2)) [] = []; rfl
  cases isBTC
  · by_cases huv : u₀ < D.numVerts ∧ v₀ < D.numVerts
    · have hEq : wrapHashTargetDB false D u₀ v₀ =
          wrapHashDB D [⟨u₀, huv.1⟩] (List.nodup_singleton _)
            (fun x : Fin D.numVerts ↦ decide (x.val = v₀)) := by
        simp [wrapHashTargetDB, checkToBooleDB_eq, huv]
      rw [adj_fin_cast_eq _ _ hEq u.val _ u.isLt]
      change ((wrapHashDB D [⟨u₀, huv.1⟩] (List.nodup_singleton _)
        (fun x ↦ decide (x.val = v₀))).adj u _).map Fin.val = _
      rw [hwrap]
      by_cases hc : c.val < K
      · simp only [hc, ↓reduceDIte, K]
      · simp only [hc, ↓reduceDIte, K, Bool.false_eq_true, false_or, huv.1, huv.2, true_and,
          decide_eq_true_eq, List.map_singleton, ↓reduceIte, dite_eq_ite]
    · have hEq : wrapHashTargetDB false D u₀ v₀ =
          wrapHashDB D [] List.nodup_nil (fun _ ↦ false) := by
        simp [wrapHashTargetDB, checkToBooleDB_eq, huv]
      rw [adj_fin_cast_eq _ _ hEq u.val _ u.isLt]
      change ((wrapHashDB D [] List.nodup_nil (fun _ ↦ false)).adj u _).map Fin.val = _
      rw [hwrap]
      by_cases hc : c.val < K
      · simp only [hc, ↓reduceDIte, K]
      · have hne : ∀ h : u.val < D.numVerts, ¬ (u₀ < D.numVerts ∧ v₀ < D.numVerts ∧ u.val = v₀) :=
          fun _ ⟨h1, h2, _⟩ ↦ huv ⟨h1, h2⟩
        simp only [hc, ↓reduceDIte, K, Bool.false_eq_true, false_or, huv, ↓reduceIte, List.map_nil]
        by_cases hu : u.val < D.numVerts
        · simp [hu, hne hu]
        · simp [hu]
  · have hEq : wrapHashTargetDB true D u₀ v₀ =
        wrapHashDB D (List.finRange D.numVerts) (List.nodup_finRange _) (fun _ ↦ true) := rfl
    rw [adj_fin_cast_eq _ _ hEq u.val _ u.isLt]
    change ((wrapHashDB D (List.finRange D.numVerts) (List.nodup_finRange _)
      (fun _ ↦ true)).adj u _).map Fin.val = _
    rw [hwrap]
    have hfr : (List.finRange D.numVerts).map Fin.val = List.range D.numVerts :=
      List.ext_getElem (by simp) (fun i _ _ ↦ by simp)
    by_cases hc : c.val < K
    · simp only [hc, ↓reduceDIte, K]
    · simp only [hc, ↓reduceDIte, K, true_or, ↓reduceIte, hfr, dite_eq_ite]
theorem encodeTestInst_read_lt4 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (u v b : ℕ) (hb : b < 4) (i : ℕ) :
    (encodeTestInst (D, q, u, v)).read b i = (encodeDBQuery (D, q)).read b i := by
  simp only [RAMInput.read_eq, encodeTestInst_eq, encodeDBQuery_eq, hb, show b < 5 by omega,
    ↓reduceIte]
theorem encodeTestInst_bankLen_lt4 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (u v b : ℕ) (hb : b < 4) :
    (encodeTestInst (D, q, u, v)).bankLen b = (encodeDBQuery (D, q)).bankLen b := by
  simp only [RAMInput.bankLen_eq, encodeTestInst_eq, encodeDBQuery_eq, hb, show b < 5 by omega,
    ↓reduceIte]
theorem encodeTestInst_read_4 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (u v i : ℕ) :
    (encodeTestInst (D, q, u, v)).read 4 i =
      if i = 0 then u else if i = 1 then v else 0 := by
  simp only [RAMInput.read_eq, encodeTestInst_eq, show (4 : ℕ) < 5 by omega,
    show ¬ (4 : ℕ) < 4 by omega, ↓reduceIte]
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h1 : i = 1
    · subst h1; simp
    · simp [h0, h1, show ¬ i < 2 by omega]
theorem read_encodeDBQuery_3 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (i : ℕ) :
    (encodeDBQuery (D, q)).read 3 i = q.toPrefixTokens.getD i 0 := by
  simp only [RAMInput.read_eq, encodeDBQuery_eq, show (3 : ℕ) < 4 by omega,
    show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte]
  by_cases hi : i < q.toPrefixTokens.length
  · simp [hi]
  · simp [List.getElem?_eq_none (by omega : q.toPrefixTokens.length ≤ i)]
/-! ### 2. Shared Subprograms & Invariants for `wrapHashPrep` -/
/-- RAM input for `wrapHashPrep` (`encodeDBQuery` for Boole-to-Check, `encodeTestInst` else). -/
@[expose] noncomputable def wrapHashInput {Sym : Type*} [Fintype Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) : RAMInput :=
  if isBTC then encodeDBQuery (D, q) else encodeTestInst (D, q, u₀, v₀)
theorem wrapHashInput_eq {Sym : Type*} [Fintype Sym] (isBTC : Bool) (D : AdjGraphDB Sym)
    (q : RE Sym) (u₀ v₀ : ℕ) :
    wrapHashInput isBTC D q u₀ v₀ =
      if isBTC then encodeDBQuery (D, q) else encodeTestInst (D, q, u₀, v₀) := rfl
/-- Adjacency list (as vertex indices) of `wrapHashTargetDB` at vertex `u` and code `c`. -/
@[expose] noncomputable def wrapHashBlkList {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (u₀ v₀ u c : ℕ) : List ℕ :=
  let D' := wrapHashTargetDB isBTC D u₀ v₀
  if hu : u < D'.numVerts then
    if hc : c < Fintype.card (Option Sym) + 1 then
      (D'.adj ⟨u, hu⟩ ((optionCode (Sym := Option Sym)).symm ⟨c, hc⟩)).map Fin.val
    else []
  else []
theorem wrapHashBlkList_eq {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (u₀ v₀ u c : ℕ) :
    wrapHashBlkList isBTC D u₀ v₀ u c =
      let D' := wrapHashTargetDB isBTC D u₀ v₀
      if hu : u < D'.numVerts then
        if hc : c < Fintype.card (Option Sym) + 1 then
          (D'.adj ⟨u, hu⟩ ((optionCode (Sym := Option Sym)).symm ⟨c, hc⟩)).map Fin.val
        else []
      else [] := rfl
/-- Base register and scratch-bank invariant preserved across all phases of `wrapHashPrep`. -/
@[expose] def wrapHashBaseInv {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (s : RAMState) : Prop :=
  let N := D.numVerts
  let K := Fintype.card Sym + 1
  s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 2 = D.toGraphDB.edges.card ∧
  s.regs 3 = q.nodeCount ∧ s.regs 4 = K + 1 ∧
  s.regs 6 = (if isBTC then 0 else u₀) ∧
  s.regs 7 = (if isBTC then 0 else v₀) ∧
  s.regs 8 = (if isBTC then 1 else if u₀ < N ∧ v₀ < N then 1 else 0) ∧
  (∀ r ≥ 30, s.regs r = 0) ∧
  (∀ b, b ≠ 11 → b ≠ 12 → ∀ a, s.mem b a = 0)
theorem wrapHashBaseInv_eq {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (s : RAMState) :
    wrapHashBaseInv isBTC D q u₀ v₀ s =
      (let N := D.numVerts; let K := Fintype.card Sym + 1
      s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 2 = D.toGraphDB.edges.card ∧
      s.regs 3 = q.nodeCount ∧ s.regs 4 = K + 1 ∧
      s.regs 6 = (if isBTC then 0 else u₀) ∧
      s.regs 7 = (if isBTC then 0 else v₀) ∧
      s.regs 8 = (if isBTC then 1 else if u₀ < N ∧ v₀ < N then 1 else 0) ∧
      (∀ r ≥ 30, s.regs r = 0) ∧
      (∀ b, b ≠ 11 → b ≠ 12 → ∀ a, s.mem b a = 0)) := rfl
/-- CSR prefix invariant stating that banks `11` and `12` match `wrapHashBlkList` up to `bound`. -/
@[expose] def wrapHashBlocksOk {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (u₀ v₀ bound : ℕ) (s : RAMState) : Prop :=
  let K' := Fintype.card Sym + 2
  (0 < bound → s.mem 11 0 = 0) ∧
  (∀ idx < bound,
    let offNext := if idx + 1 = bound then s.regs 5 else s.mem 11 (idx + 1)
    let lst := wrapHashBlkList isBTC D u₀ v₀ (idx / K') (idx % K')
    offNext = s.mem 11 idx + lst.length ∧
    ∀ k (hk : k < lst.length), s.mem 12 (s.mem 11 idx + k) = lst[k]) ∧
  (∀ a ≥ bound, s.mem 11 a = 0) ∧
  (∀ a ≥ s.regs 5, s.mem 12 a = 0)
/-- Monotonicity helper: inside `wrapHashBlocksOk bound s`, every offset in `0 .. bound` is
bounded by `s.regs 5`. -/
theorem wrapHashBlocksOk_off_le {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {isBTC : Bool} {D : AdjGraphDB Sym} {u₀ v₀ bound : ℕ} {s : RAMState}
    (hblk : wrapHashBlocksOk isBTC D u₀ v₀ bound s) {j : ℕ} (hj : j ≤ bound) :
    (if j = bound then s.regs 5 else s.mem 11 j) ≤ s.regs 5 := by
  have hdesc : ∀ d ≤ bound,
      (if bound - d = bound then s.regs 5 else s.mem 11 (bound - d)) ≤ s.regs 5 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : bound - (d + 1) < bound := by omega
      have hp := (hblk.2.1 (bound - (d + 1)) hlt).1
      have hstep_eq : bound - (d + 1) + 1 = bound - d := by omega
      rw [hstep_eq] at hp
      have hle := ih (by omega)
      simp only [show bound - (d + 1) ≠ bound by omega, ↓reduceIte]
      omega
  have hsub : bound - (bound - j) = j := by omega
  simpa [hsub] using hdesc (bound - j) (by omega)
/-- Inner loop body copying one original edge destination into bank `12`. -/
@[expose] def wrapHashCopyEdgeBody : RAMProg :=
  RAMProg.seqList
    [ .readIn 29 2 (.binOp .add (.reg 26) (.reg 28))
    , .store (.lit 12) (.reg 5) (.reg 29)
    , .assign 5 (.binOp .add (.reg 5) (.lit 1))
    ]
/-- Loop body copying all edges of symbol code `reg 23` out of vertex `reg 22`. -/
@[expose] def wrapHashInnerCBody : RAMProg :=
  RAMProg.seqList
    [ .assign 24 (.binOp .add (.binOp .mul (.reg 22) (.reg 4)) (.reg 23))
    , .store (.lit 11) (.reg 24) (.reg 5)
    , .assign 25 (.binOp .add (.binOp .mul (.reg 22) (.reg 1)) (.reg 23))
    , .readIn 26 1 (.reg 25)
    , .readIn 27 1 (.binOp .add (.reg 25) (.lit 1))
    , .forRange 28 (.binOp .sub (.reg 27) (.reg 26)) wrapHashCopyEdgeBody
    ]
/-- Outer loop body emitting CSR entries for an original vertex `reg 22`, including `#`-edges. -/
@[expose] def wrapHashOuterUBody (isBTC : Bool) : RAMProg :=
  RAMProg.seqList
    [ .forRange 23 (.reg 1) wrapHashInnerCBody
    , .assign 24 (.binOp .add (.binOp .mul (.reg 22) (.reg 4)) (.reg 1))
    , .store (.lit 11) (.reg 24) (.reg 5)
    , if isBTC then
        RAMProg.seqList [ .store (.lit 12) (.reg 5) (.binOp .add (.reg 0) (.lit 1)),
          .assign 5 (.binOp .add (.reg 5) (.lit 1)) ]
      else
        .ite (.binOp .mul (.reg 8) (.binOp .eq (.reg 22) (.reg 7)))
          (RAMProg.seqList [ .store (.lit 12) (.reg 5) (.binOp .add (.reg 0) (.lit 1)),
            .assign 5 (.binOp .add (.reg 5) (.lit 1)) ]) .skip ]
/-- Loop body filling empty non-`#` CSR offsets for the new source vertex `N`. -/
@[expose] def wrapHashFillNBody : RAMProg :=
  .store (.lit 11) (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 23)) (.reg 5)
theorem wrapHashFillNBody_eq :
    wrapHashFillNBody =
      .store (.lit 11) (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 23)) (.reg 5) := rfl
/-- Subprogram emitting `#`-edges leaving the new source vertex `N`. -/
@[expose] def wrapHashEmitSrcProg (isBTC : Bool) : RAMProg :=
  if isBTC then
    .forRange 28 (.reg 0)
      (RAMProg.seqList [ .store (.lit 12) (.reg 5) (.reg 28),
        .assign 5 (.binOp .add (.reg 5) (.lit 1)) ])
  else
    .ite (.reg 8)
      (RAMProg.seqList [ .store (.lit 12) (.reg 5) (.reg 6),
        .assign 5 (.binOp .add (.reg 5) (.lit 1)) ]) .skip
theorem wrapHashEmitSrcProg_eq (isBTC : Bool) :
    wrapHashEmitSrcProg isBTC =
      if isBTC then
        .forRange 28 (.reg 0)
          (RAMProg.seqList [ .store (.lit 12) (.reg 5) (.reg 28),
            .assign 5 (.binOp .add (.reg 5) (.lit 1)) ])
      else
        .ite (.reg 8)
          (RAMProg.seqList [ .store (.lit 12) (.reg 5) (.reg 6),
            .assign 5 (.binOp .add (.reg 5) (.lit 1)) ]) .skip := rfl
/-- Loop body filling empty CSR offsets for the new sink vertex `N + 1`. -/
@[expose] def wrapHashFillSinkBody : RAMProg :=
  .store (.lit 11)
    (.binOp .add (.binOp .mul (.binOp .add (.reg 0) (.lit 1)) (.reg 4)) (.reg 23)) (.reg 5)
theorem wrapHashFillSinkBody_eq :
    wrapHashFillSinkBody =
      .store (.lit 11)
        (.binOp .add (.binOp .mul (.binOp .add (.reg 0) (.lit 1)) (.reg 4)) (.reg 23)) (.reg 5) :=
  rfl
/-- Loop body shifting prefix-token codes of `q` into bank `13` for the extended alphabet. -/
@[expose] def wrapHashTokBody : RAMProg :=
  RAMProg.seqList
    [ .readIn 29 3 (.reg 22)
    , .ite (.binOp .le (.reg 1) (.reg 29)) (.assign 29 (.binOp .add (.reg 29) (.lit 1))) .skip
    , .store (.lit 13) (.binOp .add (.reg 22) (.lit 3)) (.reg 29) ]
theorem wrapHashTokBody_eq :
    wrapHashTokBody =
      RAMProg.seqList
        [ .readIn 29 3 (.reg 22)
        , .ite (.binOp .le (.reg 1) (.reg 29)) (.assign 29 (.binOp .add (.reg 29) (.lit 1))) .skip
        , .store (.lit 13) (.binOp .add (.reg 22) (.lit 3)) (.reg 29) ] := rfl
/-- Uniform word-size bound maintained throughout `wrapHashPrep`. -/
@[expose] def wrapHashWordBound {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) : ℕ :=
  let N := D.numVerts; let K := Fintype.card Sym + 1; let E := D.toGraphDB.edges.card
  let L := q.nodeCount; let uVal := if isBTC then 0 else u₀; let vVal := if isBTC then 0 else v₀
  max (max ((N + 2) * (K + 1) + 1) (E + 2 * N + 2))
    (max (max (K + 4) (L + 4)) (max (max uVal vVal) 30))
theorem wrapHashWordBound_bounds {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) :
    let N := D.numVerts; let K := Fintype.card Sym + 1; let E := D.toGraphDB.edges.card
    let B := wrapHashWordBound isBTC D q u₀ v₀
    (N + 2) * (K + 1) + 1 ≤ B ∧ E + 2 * N + 2 ≤ B ∧ K + 4 ≤ B ∧ 30 ≤ B :=
  ⟨(le_max_left _ _).trans (le_max_left _ _),
   (le_max_right _ _).trans (le_max_left _ _),
   ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
   (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
theorem wrapHashInput_read_lt3 {Sym : Type*} [Fintype Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ b : ℕ) (hb : b < 3) (i : ℕ) :
    (wrapHashInput isBTC D q u₀ v₀).read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i := by
  have hdb : (encodeDBQuery (D, q)).read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i := by
    dsimp only [RAMInput.read_eq]; simp [encodeDBQuery_eq, encodeAdjGraph_eq, hb,
      show b < 4 by omega]
  cases isBTC
  · simp only [wrapHashInput, Bool.false_eq_true, ↓reduceIte]
    rw [encodeTestInst_read_lt4 D q u₀ v₀ b (by omega), hdb]
  · simp only [wrapHashInput, ↓reduceIte]; exact hdb
/-! ### 3. Phase 1 Specification (`u = 0 .. N - 1`) -/
private theorem nat_sum_range_sub (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i ≤ f (i + 1)) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun i hi ↦ h i (by omega))]
    have h0k : f 0 ≤ f k := by
      clear ih; induction k with
      | zero => exact le_rfl
      | succ m ihm => exact (ihm (fun i hi ↦ h i (by omega))).trans (h m (by omega))
    have hks : f k ≤ f (k + 1) := h k (by omega)
    omega
private theorem wrapHashBlocksOk_setReg_ne5 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {isBTC : Bool} {D : AdjGraphDB Sym} {u₀ v₀ lim r v : ℕ} {s : RAMState}
    (hr : r ≠ 5) (h : wrapHashBlocksOk isBTC D u₀ v₀ lim s) :
    wrapHashBlocksOk isBTC D u₀ v₀ lim (s.setReg r v) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, fun idx hidx ↦ by simpa [RAMState.setReg_regs_ne _ hr.symm] using h2 idx hidx, h3,
    fun a ha ↦ h4 a (by rw [RAMState.setReg_regs_ne _ hr.symm] at ha; exact ha)⟩
private def wrapHashCopyInv {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ u lo cur0 : ℕ)
    (s' s1 : RAMState) (k : ℕ) (s'' : RAMState) : Prop :=
  wrapHashBaseInv isBTC D q u₀ v₀ s'' ∧ s''.regs 22 = u ∧ s''.regs 26 = lo ∧
  s''.regs 5 = cur0 + k ∧
  (∀ a, s''.mem 11 a = s1.mem 11 a) ∧
  (∀ a < cur0, s''.mem 12 a = s'.mem 12 a) ∧
  (∀ j < k, s''.mem 12 (cur0 + j) = (wrapHashInput isBTC D q u₀ v₀).read 2 (lo + j)) ∧
  (∀ a ≥ cur0 + k, s''.mem 12 a = 0)

private theorem wrapHash_copyLoop_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ u cur0 idxD idxD' lo hi : ℕ)
    (hu : u < D.numVerts) (hcur0_le : cur0 ≤ lo + u)
    (hhi_le_E : hi ≤ D.toGraphDB.edges.card)
    (hread2_lt : ∀ p < D.toGraphDB.edges.card,
      (wrapHashInput isBTC D q u₀ v₀).read 2 p < D.numVerts)
    (s' : RAMState) (hs'_base : wrapHashBaseInv isBTC D q u₀ v₀ s')
    (hs'_5 : s'.regs 5 = cur0)
    (hs'_22 : s'.regs 22 = u)
    (hs'_m12z : ∀ a ≥ cur0, s'.mem 12 a = 0) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let s1 := ((((((s'.setReg 23 (idxD - u * (Fintype.card Sym + 1))).setReg 24 idxD').setMem 11
      idxD' cur0).setReg 25 idxD).setReg 26 lo).setReg 27 hi)
    let res := RAMProg.execFor 28 (wrapHashCopyEdgeBody.exec inp₁) (hi - lo) 0 s1
    wrapHashCopyInv isBTC D q u₀ v₀ u lo cur0 s' s1 (hi - lo) res.1 ∧
    res.2.1 ≤ 10 * (hi - lo) ∧ res.2.2 ≤ max (hi - lo) B := by
  intro inp₁ B s1
  have ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  rcases hs'_base with ⟨h0', h1', h2', h3', h4', h6', h7', h8', hr30', hmo'⟩
  have hCp := RAMProg.execFor_inv 28 (wrapHashCopyEdgeBody.exec inp₁) (hi - lo)
    (wrapHashCopyInv isBTC D q u₀ v₀ u lo cur0 s' s1) (fun _ ↦ 9) B
    (fun k hk s'' hs'' ↦ by
      rcases hs'' with ⟨⟨a0, a1, a2, a3, a4, a6, a7, a8, ar30, amo⟩, a22, a26, a5,
        am11, am12p, am12k, am12z⟩
      have hval_lt : inp₁.read 2 (lo + k) < D.numVerts := hread2_lt (lo + k) (by omega)
      dsimp [-ne_eq, wrapHashCopyInv, wrapHashBaseInv, wrapHashCopyEdgeBody, RAMProg.exec_ite,
        RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
        RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 28),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 28),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 29),
        RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 28),
        RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 29),
        RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 5),
        RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 29),
        RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 5),
        a26, a5]
      refine ⟨⟨⟨by simp [RAMState.setReg_eq, a0], by simp [RAMState.setReg_eq, a1],
        by simp [RAMState.setReg_eq, a2], by simp [RAMState.setReg_eq, a3],
        by simp [RAMState.setReg_eq, a4], by simp [RAMState.setReg_eq, a6],
        by simp [RAMState.setReg_eq, a7], by simp [RAMState.setReg_eq, a8],
        fun r hr ↦ by
          simp [RAMState.setReg_eq, show r ≠ 5 by omega, show r ≠ 29 by omega,
            show r ≠ 28 by omega, ar30 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb2, amo b hb1 hb2 a]⟩,
        a22, trivial, by omega, ?_, ?_, ?_, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
      · intro a; simp [RAMState.setReg_mem, RAMState.setMem_eq, am11 a]
      · intro a ha
        simp [RAMState.setReg_mem, RAMState.setMem_eq, show a ≠ cur0 + k by omega, am12p a ha]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · simp [RAMState.setReg_mem, RAMState.setMem_eq, show j ≠ k by omega, am12k j hlt]
        · simp [RAMState.setReg_mem, RAMState.setMem_eq, inp₁]
      · intro a ha
        simp [RAMState.setReg_mem, RAMState.setMem_eq, show a ≠ cur0 + k by omega,
          am12z a (by omega)])
    s1 ⟨⟨by simp [s1, h0'], by simp [s1, h1'], by simp [s1, h2'], by simp [s1, h3'],
      by simp [s1, h4'], by simp [s1, h6'], by simp [s1, h7'], by simp [s1, h8'],
      fun r hr ↦ by
        simp only [s1, RAMState.setMem_regs,
          RAMState.setReg_regs_ne _ (by omega : r ≠ 27),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 26),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 25),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 24),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 23)]
        exact hr30' r hr,
      fun b hb1 hb2 a ↦ by simp [s1, RAMState.setMem_eq, hb1, hmo' b hb1 hb2 a]⟩,
      by simp [s1, hs'_22], by simp [s1], by simp [s1, hs'_5],
      fun _ ↦ rfl, fun a _ ↦ by simp [s1, RAMState.setMem_eq],
      fun _ hj ↦ by omega,
      fun a ha ↦ by
        simp only [s1, RAMState.setReg_mem, RAMState.setMem_eq,
          show ¬ (12 : ℕ) = 11 by decide, false_and, ↓reduceIte]
        exact hs'_m12z a ha⟩
  have hsum9 : (hi - lo) + ∑ _ ∈ Finset.range (hi - lo), (9 : ℕ) = 10 * (hi - lo) := by
    simp; ring
  exact ⟨hCp.1, hCp.2.1.trans_eq hsum9, hCp.2.2⟩

private def wrapHashInnerInv {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ u : ℕ) (c : ℕ) (s' : RAMState) :
    Prop :=
  let K := Fintype.card Sym + 1; let K' := K + 1
  wrapHashBaseInv isBTC D q u₀ v₀ s' ∧ s'.regs 22 = u ∧
  s'.regs 5 ≤ (wrapHashInput isBTC D q u₀ v₀).read 1 (u * K + c) + u ∧
  wrapHashBlocksOk isBTC D u₀ v₀ (u * K' + c) s'

private theorem wrapHash_innerStep_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ u c : ℕ)
    (hu : u < D.numVerts) (hc : c < Fintype.card Sym + 1)
    (hmono1 : ∀ i j, i ≤ j → j ≤ D.numVerts * (Fintype.card Sym + 1) →
      (wrapHashInput isBTC D q u₀ v₀).read 1 i ≤ (wrapHashInput isBTC D q u₀ v₀).read 1 j)
    (hread1_0 : (wrapHashInput isBTC D q u₀ v₀).read 1 0 = 0)
    (hread1_end : (wrapHashInput isBTC D q u₀ v₀).read 1
      (D.numVerts * (Fintype.card Sym + 1)) = D.toGraphDB.edges.card)
    (hread2_lt : ∀ p < D.toGraphDB.edges.card,
      (wrapHashInput isBTC D q u₀ v₀).read 2 p < D.numVerts)
    (hspecD_1b : ∀ (u' : Fin D.numVerts) (c' : Fin (Fintype.card Sym + 1)),
      (wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val + 1) =
        (wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val) +
          ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length)
    (hspecD_2b : ∀ (u' : Fin D.numVerts) (c' : Fin (Fintype.card Sym + 1))
      (k : ℕ) (hk : k < ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length),
      (wrapHashInput isBTC D q u₀ v₀).read 2
        ((wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val) + k) =
        ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val)[k])
    (s' : RAMState) (hs' : wrapHashInnerInv isBTC D q u₀ v₀ u c s') :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let K := Fintype.card Sym + 1
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let res := wrapHashInnerCBody.exec inp₁ (s'.setReg 23 c)
    wrapHashInnerInv isBTC D q u₀ v₀ u (c + 1) res.1 ∧
    res.2.1 ≤ 14 + 10 * (inp₁.read 1 (u * K + c + 1) - inp₁.read 1 (u * K + c)) ∧
    res.2.2 ≤ B := by
  intro inp₁ K B
  set N := D.numVerts; set E := D.toGraphDB.edges.card; set K' := K + 1
  have ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  rcases hs' with ⟨hs'_base, h22', hcur', hblk'⟩
  have h0' := hs'_base.1; have h1' := hs'_base.2.1; have h4' := hs'_base.2.2.2.2.1
  set cur0 := s'.regs 5; set idxD := u * K + c; set idxD' := u * K' + c
  set lo := inp₁.read 1 idxD; set hi := inp₁.read 1 (idxD + 1)
  have huK_le : (u + 1) * K ≤ N * K := Nat.mul_le_mul_right K hu
  have hidxD_le : idxD + 1 ≤ N * K := by
    calc u * K + c + 1 ≤ u * K + K := by omega
      _ = (u + 1) * K := by ring
      _ ≤ N * K := huK_le
  have hlo_le_hi : lo ≤ hi := hmono1 idxD (idxD + 1) (by omega) hidxD_le
  have hhi_le_E : hi ≤ E := by rw [← hread1_end]; exact hmono1 _ _ hidxD_le le_rfl
  have hhi_eq : hi = lo + ((D.adj ⟨u, hu⟩ ((optionCode (Sym := Sym)).symm ⟨c, hc⟩)).map
      Fin.val).length := hspecD_1b ⟨u, hu⟩ ⟨c, hc⟩
  have hidxD'_lt : idxD' < (N + 2) * K' := by
    calc u * K' + c < u * K' + K' := by omega
      _ = (u + 1) * K' := by ring
      _ ≤ (N + 2) * K' := Nat.mul_le_mul_right K' (by omega)
  have hcopy := wrapHash_copyLoop_spec isBTC D q u₀ v₀ u cur0 idxD idxD' lo hi hu hcur' hhi_le_E
    hread2_lt s' hs'_base rfl h22' hblk'.2.2.2
  have hidxD_sub : idxD - u * K = c := by dsimp only [idxD]; omega
  rw [hidxD_sub] at hcopy
  set s1 := ((((((s'.setReg 23 c).setReg 24 idxD').setMem 11 idxD' cur0).setReg 25 idxD).setReg 26
    lo).setReg 27 hi)
  obtain ⟨s2, sc2, mc2, hrCp⟩ : ∃ s2 sc2 mc2,
      RAMProg.execFor 28 (wrapHashCopyEdgeBody.exec inp₁) (hi - lo) 0 s1 = (s2, sc2, mc2) :=
    ⟨_, _, _, rfl⟩
  dsimp only at hcopy; rw [hrCp] at hcopy; dsimp only at hcopy
  rcases hcopy with ⟨⟨h2Base, h22_2, _, h5_2, hm11_2, hm12p_2, hm12k_2, hm12z_2⟩, hsc2, hmc2⟩
  have hmc2' : mc2 ≤ B := hmc2.trans (max_le (by omega) le_rfl)
  have hK'_B : K' ≤ B := by dsimp only [K', K]; omega
  have huK'_B : u * K' + c ≤ B := by
    have h1 : (u + 1) * K' ≤ (N + 2) * K' := Nat.mul_le_mul_right K' (by omega)
    have h2 : (u + 1) * K' = u * K' + K' := by ring
    dsimp only [K', K, N] at *; omega
  have huK_B : u * K + c + 1 ≤ B := by
    have h1 : (u + 1) * K ≤ (N + 2) * (K + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (u + 1) * K = u * K + K := by ring
    dsimp only [K, N] at *; omega
  have hlo_B : lo ≤ B := by dsimp only [E] at hhi_le_E; omega
  have hhi_B : hi ≤ B := by dsimp only [E] at hhi_le_E; omega
  have hcur_B : cur0 ≤ B :=
    (hcur'.trans (Nat.add_le_add_right (hlo_le_hi.trans hhi_le_E) u)).trans
      (by dsimp only [E, N] at *; omega)
  have hrunIn : ∃ mIn, wrapHashInnerCBody.exec inp₁ (s'.setReg 23 c) = (s2, 12 + sc2, mIn) ∧
      mIn ≤ B := by
    dsimp [-ne_eq, wrapHashInnerCBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton,
      RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 24),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 24),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 24),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 24),
      RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 26),
      RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 27), h22', h4', h1']
    rw [show ((((((s'.setReg 23 c).setReg 24 (u * K' + c)).setMem 11 (u * K' + c)
      (s'.regs 5)).setReg 25 (u * K + c)).setReg 26 (inp₁.read 1 (u * K + c))).setReg
      27 (inp₁.read 1 (u * K + c + 1))) = s1 from rfl, hrCp]
    refine ⟨_, Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl), ?_⟩
    dsimp only [lo, hi, cur0, idxD', idxD, K', K] at hlo_B hhi_B hcur_B huK'_B huK_B ⊢
    repeat' first | apply max_le | exact hmc2' | omega
  rcases hrunIn with ⟨mIn, hrunIn_eq, hmIn_le⟩
  rw [hrunIn_eq]; dsimp only
  have hblk_new : wrapHashBlocksOk isBTC D u₀ v₀ (u * K' + (c + 1)) s2 := by
    have hidx_succ : u * K' + (c + 1) = idxD' + 1 := by omega
    rw [hidx_succ]
    have hm11_s1 : ∀ a, s2.mem 11 a = if a = idxD' then cur0 else s'.mem 11 a := fun a ↦ by
      rw [hm11_2 a]; simp [s1, RAMState.setMem_eq]
    refine ⟨fun _ ↦ ?_, fun idx hidx ↦ ?_,
      fun a ha ↦ by rw [hm11_s1 a]; simp [show a ≠ idxD' by omega, hblk'.2.2.1 a (by omega)],
      fun a ha ↦ hm12z_2 a (by omega)⟩
    · by_cases h0z : idxD' = 0
      · rw [hm11_s1 0, h0z]; simp only [↓reduceIte]
        have : u = 0 ∧ c = 0 := by
          have : u * K' = 0 := by omega
          rcases Nat.mul_eq_zero.mp this with rfl | h' <;> omega
        rcases this with ⟨rfl, rfl⟩
        have hle0 : cur0 ≤ inp₁.read 1 (0 * K + 0) + 0 := hcur'
        rw [Nat.zero_mul, Nat.zero_add, hread1_0] at hle0; omega
      · rw [hm11_s1 0]; simp only [Ne.symm h0z, ↓reduceIte]; exact hblk'.1 (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · have hprev := hblk'.2.1 idx hlt; dsimp only at hprev ⊢
        rw [hm11_s1 idx]
        simp only [show idx ≠ idxD' by omega, show idx + 1 ≠ idxD' + 1 by omega, ↓reduceIte,
          hm11_s1 (idx + 1)]
        refine ⟨hprev.1, fun k hk ↦ ?_⟩
        have hle_next := wrapHashBlocksOk_off_le hblk' (show idx + 1 ≤ idxD' by omega)
        have hlt_cur : s'.mem 11 idx + k < cur0 := by omega
        rw [hm12p_2 _ hlt_cur]; exact hprev.2 k hk
      · dsimp only; simp only [↓reduceIte, hm11_s1 idxD', h5_2]
        have hdiv : idxD' / K' = u := by
          dsimp only [idxD']
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < K'),
            Nat.div_eq_of_lt (by omega : c < K'), Nat.zero_add]
        have hmod : idxD' % K' = c := by
          dsimp only [idxD']
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : c < K')]
        have hlst_eq : wrapHashBlkList isBTC D u₀ v₀ (idxD' / K') (idxD' % K') =
            (D.adj ⟨u, hu⟩ ((optionCode (Sym := Sym)).symm ⟨c, hc⟩)).map Fin.val := by
          rw [hdiv, hmod]; dsimp only [wrapHashBlkList]
          simp only [show u < (wrapHashTargetDB isBTC D u₀ v₀).numVerts by
              rw [wrapHashTargetDB_numVerts]; omega,
            show c < Fintype.card (Option Sym) + 1 by rw [Fintype.card_option]; omega, ↓reduceDIte]
          have hw := wrapHash_adj_map_val isBTC D u₀ v₀ ⟨u, by omega⟩
            ⟨c, by rw [Fintype.card_option]; omega⟩
          dsimp only at hw
          simp only [show c < Fintype.card Sym + 1 from hc, show u < D.numVerts from hu,
            ↓reduceDIte] at hw
          exact hw
        have hlst_eq' : wrapHashBlkList isBTC D u₀ v₀
            (idxD' / (Fintype.card Sym + 2)) (idxD' % (Fintype.card Sym + 2)) =
            (D.adj ⟨u, hu⟩ ((optionCode (Sym := Sym)).symm ⟨c, hc⟩)).map Fin.val := hlst_eq
        rw [hlst_eq']
        refine ⟨by omega, fun k hk ↦ ?_⟩
        rw [hm12k_2 k (by omega)]
        exact hspecD_2b ⟨u, hu⟩ ⟨c, hc⟩ k hk
  have hcur_new : s2.regs 5 ≤ inp₁.read 1 (u * K + (c + 1)) + u := by
    have hhi_eq' : hi = inp₁.read 1 (u * K + (c + 1)) := rfl; omega
  exact ⟨⟨h2Base, h22_2, hcur_new, hblk_new⟩, by omega, hmIn_le⟩

private theorem wrapHash_innerLoop_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ u : ℕ)
    (hu : u < D.numVerts)
    (hmono1 : ∀ i j, i ≤ j → j ≤ D.numVerts * (Fintype.card Sym + 1) →
      (wrapHashInput isBTC D q u₀ v₀).read 1 i ≤ (wrapHashInput isBTC D q u₀ v₀).read 1 j)
    (hread1_0 : (wrapHashInput isBTC D q u₀ v₀).read 1 0 = 0)
    (hread1_end : (wrapHashInput isBTC D q u₀ v₀).read 1
      (D.numVerts * (Fintype.card Sym + 1)) = D.toGraphDB.edges.card)
    (hread2_lt : ∀ p < D.toGraphDB.edges.card,
      (wrapHashInput isBTC D q u₀ v₀).read 2 p < D.numVerts)
    (hspecD_1b : ∀ (u' : Fin D.numVerts) (c' : Fin (Fintype.card Sym + 1)),
      (wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val + 1) =
        (wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val) +
          ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length)
    (hspecD_2b : ∀ (u' : Fin D.numVerts) (c' : Fin (Fintype.card Sym + 1))
      (k : ℕ) (hk : k < ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length),
      (wrapHashInput isBTC D q u₀ v₀).read 2
        ((wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val) + k) =
        ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val)[k])
    (s : RAMState) (hs_base : wrapHashBaseInv isBTC D q u₀ v₀ s)
    (hcur_le : s.regs 5 ≤ (wrapHashInput isBTC D q u₀ v₀).read 1 (u * (Fintype.card Sym + 1)) + u)
    (hblk : wrapHashBlocksOk isBTC D u₀ v₀ (u * (Fintype.card Sym + 2)) s) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let K := Fintype.card Sym + 1
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let res := RAMProg.execFor 23 (wrapHashInnerCBody.exec inp₁) K 0 (s.setReg 22 u)
    wrapHashInnerInv isBTC D q u₀ v₀ u K res.1 ∧
    res.2.1 ≤ 15 * K + 10 * (inp₁.read 1 ((u + 1) * K) - inp₁.read 1 (u * K)) ∧
    res.2.2 ≤ B := by
  intro inp₁ K B
  rcases hs_base with ⟨h0, h1, h2, h3, h4, h6, h7, h8, hr30, hmo⟩
  have hIn := RAMProg.execFor_inv 23 (wrapHashInnerCBody.exec inp₁) K
    (wrapHashInnerInv isBTC D q u₀ v₀ u)
    (fun c ↦ 14 + 10 * (inp₁.read 1 (u * K + c + 1) - inp₁.read 1 (u * K + c))) B
    (fun c hc s' hs' ↦
      wrapHash_innerStep_spec isBTC D q u₀ v₀ u c hu hc hmono1 hread1_0 hread1_end hread2_lt
        hspecD_1b hspecD_2b s' hs')
    (s.setReg 22 u)
    ⟨⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4],
      by simp [h6], by simp [h7], by simp [h8],
      fun r hr ↦ by rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 22)]; exact hr30 r hr,
      fun b hb1 hb2 a ↦ by simp [hmo b hb1 hb2 a]⟩,
      by simp, by simpa using hcur_le,
      wrapHashBlocksOk_setReg_ne5 (by decide : (22 : ℕ) ≠ 5) hblk⟩
  have huK_le : (u + 1) * K ≤ D.numVerts * K := Nat.mul_le_mul_right K hu
  have htele_c : K + ∑ c ∈ Finset.range K,
      (14 + 10 * (inp₁.read 1 (u * K + c + 1) - inp₁.read 1 (u * K + c))) =
      15 * K + 10 * (inp₁.read 1 ((u + 1) * K) - inp₁.read 1 (u * K)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    have hsub : ∑ c ∈ Finset.range K,
        (inp₁.read 1 (u * K + c + 1) - inp₁.read 1 (u * K + c)) =
        inp₁.read 1 (u * K + K) - inp₁.read 1 (u * K + 0) := by
      have hm : ∀ i < K, inp₁.read 1 (u * K + i) ≤ inp₁.read 1 (u * K + (i + 1)) :=
        fun i hi ↦ hmono1 _ _ (by omega) (by
          calc u * K + (i + 1) ≤ u * K + K := by omega
            _ = (u + 1) * K := by ring
            _ ≤ D.numVerts * K := huK_le)
      simpa [Nat.add_assoc] using nat_sum_range_sub (fun i ↦ inp₁.read 1 (u * K + i)) K hm
    rw [hsub, Nat.add_zero, show u * K + K = (u + 1) * K by ring]; ring
  have ⟨_, _, hB_K, _⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  exact ⟨hIn.1, hIn.2.1.trans_eq htele_c,
    hIn.2.2.trans (max_le (by dsimp only [K, B] at *; omega) le_rfl)⟩

private theorem wrapHash_outerEmit_exec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ u idxH curH : ℕ)
    (hidxH : idxH = u * (Fintype.card Sym + 2) + (Fintype.card Sym + 1))
    (hidxH_B : idxH ≤ wrapHashWordBound isBTC D q u₀ v₀)
    (hcurH_B : curH + 1 ≤ wrapHashWordBound isBTC D q u₀ v₀)
    (hu_lt : u < D.numVerts)
    (s sI : RAMState) (scI mcI : ℕ)
    (hs1 : s.regs 1 = Fintype.card Sym + 1)
    (hrIn : RAMProg.execFor 23 (wrapHashInnerCBody.exec (wrapHashInput isBTC D q u₀ v₀))
      (Fintype.card Sym + 1) 0 (s.setReg 22 u) = (sI, scI, mcI))
    (hmcI : mcI ≤ wrapHashWordBound isBTC D q u₀ v₀)
    (hI0 : sI.regs 0 = D.numVerts) (hI1 : sI.regs 1 = Fintype.card Sym + 1)
    (hI4 : sI.regs 4 = Fintype.card Sym + 2)
    (hI5 : sI.regs 5 = curH) (hI7 : sI.regs 7 = if isBTC then 0 else v₀)
    (hI8 : sI.regs 8 = if isBTC then 1 else if u₀ < D.numVerts ∧ v₀ < D.numVerts then 1 else 0)
    (hI22 : sI.regs 22 = u) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let sH0 := (sI.setReg 24 idxH).setMem 11 idxH curH
    let emitFlag : Bool := isBTC || decide (u₀ < D.numVerts ∧ v₀ < D.numVerts ∧ u = v₀)
    let sH := if emitFlag then (sH0.setMem 12 curH (D.numVerts + 1)).setReg 5 (curH + 1) else sH0
    let res := (wrapHashOuterUBody isBTC).exec inp₁ (s.setReg 22 u)
    res.1 = sH ∧ res.2.1 ≤ scI + 12 ∧ res.2.2 ≤ wrapHashWordBound isBTC D q u₀ v₀ := by
  intro inp₁ sH0 emitFlag sH
  set N := D.numVerts; set K := Fintype.card Sym + 1; set K' := K + 1
  set B := wrapHashWordBound isBTC D q u₀ v₀
  have ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  have hK'_B : K' ≤ B := by dsimp only [K', K]; omega
  let hashEmitU : RAMProg :=
    if isBTC then
      RAMProg.seqList
        [ .store (.lit 12) (.reg 5) (.binOp .add (.reg 0) (.lit 1))
        , .assign 5 (.binOp .add (.reg 5) (.lit 1)) ]
    else
      .ite (.binOp .mul (.reg 8) (.binOp .eq (.reg 22) (.reg 7)))
        (RAMProg.seqList
          [ .store (.lit 12) (.reg 5) (.binOp .add (.reg 0) (.lit 1))
          , .assign 5 (.binOp .add (.reg 5) (.lit 1)) ])
        .skip
  have hseq : ∀ (p r : RAMProg) (st : RAMState),
      (RAMProg.seq p r).exec inp₁ st =
        let r1 := p.exec inp₁ st; let r2 := r.exec inp₁ r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hstep1 : ∃ s1 m1, (wrapHashOuterUBody isBTC).exec inp₁ (s.setReg 22 u) =
      (let rH := hashEmitU.exec inp₁ sH0; (rH.1, s1 + rH.2.1, max m1 rH.2.2)) ∧
      s1 ≤ scI + 5 ∧ m1 ≤ B := by
    change ∃ s1 m1, (RAMProg.seq (.forRange 23 (.reg 1) wrapHashInnerCBody)
      (RAMProg.seq (.assign 24 (.binOp .add (.binOp .mul (.reg 22) (.reg 4)) (.reg 1)))
        (RAMProg.seq (.store (.lit 11) (.reg 24) (.reg 5)) hashEmitU))).exec inp₁
          (s.setReg 22 u) = _ ∧ _
    rw [hseq]
    have hfr : (RAMProg.forRange 23 (.reg 1) wrapHashInnerCBody).exec inp₁ (s.setReg 22 u) =
        (sI, 1 + scI, max K mcI) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 22), hs1, hrIn]
    rw [hfr]; dsimp only; rw [hseq]
    have h24 : ∃ m24, (RAMProg.assign 24 (.binOp .add (.binOp .mul (.reg 22) (.reg 4))
        (.reg 1))).exec inp₁ sI = (sI.setReg 24 idxH, 3, m24) ∧ m24 ≤ B := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hI22, hI4, hI1, ← hidxH]
      refine ⟨_, rfl, ?_⟩
      dsimp only [K', K] at hK'_B hidxH_B
      repeat' first | apply max_le | omega
    rcases h24 with ⟨m24, h24_eq, hm24_le⟩
    rw [h24_eq]; dsimp only; rw [hseq]
    have hst : (RAMProg.store (.lit 11) (.reg 24) (.reg 5)).exec inp₁ (sI.setReg 24 idxH) =
        (sH0, 1, max 11 (max idxH curH)) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 24), hI5]
    rw [hst]; dsimp only
    refine ⟨(1 + scI) + (3 + 1), max (max K mcI) (max m24 (max 11 (max idxH curH))),
      Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; simp only [max_assoc])),
      by omega, ?_⟩
    repeat' first | apply max_le | exact hmcI | exact hm24_le | omega
  rcases hstep1 with ⟨s1, m1, hstep1_eq, hs1_le, hm1_le⟩
  rw [hstep1_eq]; dsimp only
  cases hbtc : isBTC
  · dsimp only [hashEmitU]
    rw [ite_eq_right (fun h ↦ by simp [hbtc] at h), RAMProg.exec_ite]; dsimp only
    have hvB : v₀ ≤ B := by
      have h1 : (if isBTC then 0 else v₀) ≤ B :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      simpa [hbtc] using h1
    have hmul_val :
        (RAMExpr.binOp .mul (.reg 8) (.binOp .eq (.reg 22) (.reg 7))).eval inp₁ sH0.regs =
          (if u₀ < N ∧ v₀ < N then 1 else 0) * (if u = v₀ then 1 else 0) := by
      simp [sH0, hI8, hI22, hI7, hbtc, N]
    have hmv_le :
        (RAMExpr.binOp .mul (.reg 8) (.binOp .eq (.reg 22) (.reg 7))).maxVal inp₁ sH0.regs ≤ B := by
      simp only [RAMExpr.maxVal_binOp, RAMExpr.maxVal_reg, RAMExpr.eval_binOp, RAMExpr.eval_reg,
        RAMBinOp.eval_def, sH0, RAMState.setMem_regs,
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 24),
        RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 24),
        RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 24), hI8, hI22, hI7, hbtc]
      dsimp only [N] at *
      repeat' first | apply max_le | omega | (split_ifs <;> omega)
    by_cases hcond : u₀ < N ∧ v₀ < N ∧ u = v₀
    · have hef : emitFlag = true := by simp [emitFlag, hbtc, hcond, N]
      have hne0 :
          (RAMExpr.binOp .mul (.reg 8) (.binOp .eq (.reg 22) (.reg 7))).eval inp₁ sH0.regs ≠ 0 := by
        rw [hmul_val]
        simp [hcond.1, hcond.2.1, hcond.2.2]
      rw [ite_eq_left (fun h ↦ absurd h hne0)]
      simp only [RAMProg.seqList_singleton, RAMProg.seqList_cons_cons, RAMProg.exec_seq,
        RAMProg.exec_store, RAMProg.exec_assign, RAMExpr.eval_lit, RAMExpr.eval_reg,
        RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
        RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def,
        sH0, RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 24),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 24),
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 24),
        RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 24),
        RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 24), hI0, hI5, hI8, hI22, hI7, hbtc]
      refine ⟨by simp [sH, hef, sH0, N], by omega, ?_⟩
      dsimp only [N] at *
      repeat' first | apply max_le | exact hm1_le | omega | (split_ifs <;> omega)
    · have hef : emitFlag = false := by simp [emitFlag, hbtc, hcond, N]
      have heq0 :
          (RAMExpr.binOp .mul (.reg 8) (.binOp .eq (.reg 22) (.reg 7))).eval inp₁ sH0.regs = 0 := by
        rw [hmul_val]
        by_cases h1c : u₀ < N ∧ v₀ < N
        · have : u ≠ v₀ := fun heq ↦ hcond ⟨h1c.1, h1c.2, heq⟩; simp [h1c, this]
        · simp [h1c]
      rw [ite_eq_right (fun h ↦ absurd heq0 h), RAMProg.exec_skip]
      simp only [RAMExpr.ops_binOp, RAMExpr.ops_reg]
      refine ⟨by simp [sH, hef, sH0], by omega, ?_⟩
      dsimp only [N] at *
      repeat' first | exact hm1_le | exact hmv_le | apply max_le | omega
  · have hef : emitFlag = true := by simp [emitFlag, hbtc]
    simp only [hashEmitU, hbtc, ↓reduceIte, RAMProg.exec_assign, RAMProg.exec_store,
      RAMProg.exec_seq, RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.eval_binOp,
      RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
      RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMProg.seqList_singleton,
      RAMProg.seqList_cons_cons, sH0, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 24),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 24), hI0, hI5]
    refine ⟨by simp [sH, hef, sH0, N], by omega, ?_⟩
    dsimp only [N] at *
    repeat' first | apply max_le | exact hm1_le | omega

private theorem wrapHash_outerStep_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ u : ℕ)
    (hu : u < D.numVerts)
    (hmono1 : ∀ i j, i ≤ j → j ≤ D.numVerts * (Fintype.card Sym + 1) →
      (wrapHashInput isBTC D q u₀ v₀).read 1 i ≤ (wrapHashInput isBTC D q u₀ v₀).read 1 j)
    (hread1_0 : (wrapHashInput isBTC D q u₀ v₀).read 1 0 = 0)
    (hread1_end : (wrapHashInput isBTC D q u₀ v₀).read 1
      (D.numVerts * (Fintype.card Sym + 1)) = D.toGraphDB.edges.card)
    (hread2_lt : ∀ p < D.toGraphDB.edges.card,
      (wrapHashInput isBTC D q u₀ v₀).read 2 p < D.numVerts)
    (hspecD_1b : ∀ (u' : Fin D.numVerts) (c' : Fin (Fintype.card Sym + 1)),
      (wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val + 1) =
        (wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val) +
          ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length)
    (hspecD_2b : ∀ (u' : Fin D.numVerts) (c' : Fin (Fintype.card Sym + 1))
      (k : ℕ) (hk : k < ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length),
      (wrapHashInput isBTC D q u₀ v₀).read 2
        ((wrapHashInput isBTC D q u₀ v₀).read 1 (u'.val * (Fintype.card Sym + 1) + c'.val) + k) =
        ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val)[k])
    (s : RAMState) (hs_base : wrapHashBaseInv isBTC D q u₀ v₀ s)
    (hcur_le : s.regs 5 ≤ (wrapHashInput isBTC D q u₀ v₀).read 1 (u * (Fintype.card Sym + 1)) + u)
    (hblk : wrapHashBlocksOk isBTC D u₀ v₀ (u * (Fintype.card Sym + 2)) s) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let K := Fintype.card Sym + 1; let K' := K + 1
    let res := (wrapHashOuterUBody isBTC).exec inp₁ (s.setReg 22 u)
    wrapHashBaseInv isBTC D q u₀ v₀ res.1 ∧
    res.1.regs 5 ≤ inp₁.read 1 ((u + 1) * K) + (u + 1) ∧
    wrapHashBlocksOk isBTC D u₀ v₀ ((u + 1) * K') res.1 ∧
    res.2.1 ≤ 25 * K + 10 * (inp₁.read 1 ((u + 1) * K) - inp₁.read 1 (u * K)) + 15 ∧
    res.2.2 ≤ wrapHashWordBound isBTC D q u₀ v₀ := by
  intro inp₁ K K'
  set N := D.numVerts; set E := D.toGraphDB.edges.card
  set B := wrapHashWordBound isBTC D q u₀ v₀
  have ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  have hIn := wrapHash_innerLoop_spec isBTC D q u₀ v₀ u hu hmono1 hread1_0 hread1_end hread2_lt
    hspecD_1b hspecD_2b s hs_base hcur_le hblk
  obtain ⟨sI, scI, mcI, hrIn⟩ : ∃ sI scI mcI,
      RAMProg.execFor 23 (wrapHashInnerCBody.exec inp₁) K 0 (s.setReg 22 u) = (sI, scI, mcI) :=
    ⟨_, _, _, rfl⟩
  dsimp only at hIn; rw [hrIn] at hIn; dsimp only at hIn
  rcases hIn with ⟨⟨hIBase, hI22, hIcur, hIblk⟩, hscI, hmcI⟩
  rcases hIBase with ⟨hI0, hI1, hI2, hI3, hI4, hI6, hI7, hI8, hIr30, hImo⟩
  set idxH := u * K' + K; set curH := sI.regs 5
  have hidxH_eq : idxH + 1 = (u + 1) * K' := by dsimp only [idxH, K']; ring
  have hidxH_lt : idxH < (N + 2) * K' := by
    have : (u + 1) * K' ≤ (N + 2) * K' := Nat.mul_le_mul_right K' (by omega)
    omega
  have huK_le : (u + 1) * K ≤ N * K := Nat.mul_le_mul_right K hu
  have hread_u_end : inp₁.read 1 ((u + 1) * K) ≤ E := by
    rw [← hread1_end]; exact hmono1 _ _ huK_le le_rfl
  have hcurH_le : curH ≤ inp₁.read 1 ((u + 1) * K) + u := by
    simpa [Nat.add_mul, Nat.one_mul] using hIcur
  have hcurH_le_E : curH ≤ E + u := by omega
  have hrunOut := wrapHash_outerEmit_exec isBTC D q u₀ v₀ u idxH curH rfl
    (by dsimp only [idxH, K', K, N] at *; omega)
    (by dsimp only [N, E] at *; omega)
    hu s sI scI mcI hs_base.2.1 hrIn hmcI hI0 hI1 hI4 rfl hI7 hI8 hI22
  dsimp only at hrunOut
  rcases hrunOut with ⟨hres1, hres21, hres22⟩
  set sH0 := (sI.setReg 24 idxH).setMem 11 idxH curH
  let emitFlag : Bool := isBTC || decide (u₀ < N ∧ v₀ < N ∧ u = v₀)
  set sH : RAMState :=
    if emitFlag then (sH0.setMem 12 curH (N + 1)).setReg 5 (curH + 1) else sH0
  dsimp only; rw [hres1]
  have hH_base : wrapHashBaseInv isBTC D q u₀ v₀ sH := by
    cases hEf : emitFlag <;> simp only [sH, hEf, Bool.false_eq_true, ↓reduceIte, sH0,
      wrapHashBaseInv]
    · refine ⟨by simp [hI0], by simp [hI1], by simp [hI2], by simp [hI3], by simp [hI4],
        by simp [hI6], by simp [hI7], by simp [hI8],
        fun r hr ↦ by
          rw [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 24)]
          exact hIr30 r hr,
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hImo b hb1 hb2 a]⟩
    · refine ⟨by simp [hI0], by simp [hI1], by simp [hI2], by simp [hI3], by simp [hI4],
        by simp [hI6], by simp [hI7], by simp [hI8],
        fun r hr ↦ by
          rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 5), RAMState.setMem_regs,
            RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 24)]
          exact hIr30 r hr,
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, hImo b hb1 hb2 a]⟩
  have hH_cur : sH.regs 5 = curH + if emitFlag then 1 else 0 := by
    cases hEf : emitFlag <;> simp [sH, hEf, sH0, curH]
  have hH_m11 : ∀ a, sH.mem 11 a = if a = idxH then curH else sI.mem 11 a := fun a ↦ by
    cases hEf : emitFlag <;> simp [sH, hEf, sH0, RAMState.setMem_eq]
  have hH_m12 : ∀ a, sH.mem 12 a =
      if emitFlag ∧ a = curH then N + 1 else sI.mem 12 a := fun a ↦ by
    cases hEf : emitFlag <;> simp [sH, hEf, sH0, RAMState.setMem_eq]
  have hH_blk : wrapHashBlocksOk isBTC D u₀ v₀ ((u + 1) * K') sH := by
    rw [← hidxH_eq]
    refine ⟨fun _ ↦ ?_, fun idx hidx ↦ ?_,
      fun a ha ↦ by rw [hH_m11 a]; simp [show a ≠ idxH by omega, hIblk.2.2.1 a (by omega)],
      fun a ha ↦ ?_⟩
    · rw [hH_m11 0]; simp only [show (0 : ℕ) ≠ idxH by omega, ↓reduceIte]; exact hIblk.1 (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · have hprev := hIblk.2.1 idx hlt; dsimp only at hprev ⊢
        rw [hH_m11 idx]
        simp only [show idx ≠ idxH by omega, show idx + 1 ≠ idxH + 1 by omega, ↓reduceIte,
          hH_m11 (idx + 1)]
        refine ⟨hprev.1, fun k hk ↦ ?_⟩
        have hle_next := wrapHashBlocksOk_off_le hIblk (show idx + 1 ≤ idxH by omega)
        have hlt_curH : sI.mem 11 idx + k < curH := by omega
        rw [hH_m12 _]; simp [show sI.mem 11 idx + k ≠ curH by omega, hprev.2 k hk]
      · dsimp only; simp only [↓reduceIte, hH_m11 idxH, hH_cur]
        have hdiv : idxH / K' = u := by
          dsimp only [idxH]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < K'),
            Nat.div_eq_of_lt (by omega : K < K'), Nat.zero_add]
        have hmod : idxH % K' = K := by
          dsimp only [idxH]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : K < K')]
        have hlst_eq : wrapHashBlkList isBTC D u₀ v₀ (idxH / K') (idxH % K') =
            if emitFlag then [N + 1] else [] := by
          rw [hdiv, hmod]; dsimp only [wrapHashBlkList]
          simp only [show u < (wrapHashTargetDB isBTC D u₀ v₀).numVerts by
              rw [wrapHashTargetDB_numVerts]; omega,
            show K < Fintype.card (Option Sym) + 1 by rw [Fintype.card_option]; omega, ↓reduceDIte]
          have hw := wrapHash_adj_map_val isBTC D u₀ v₀ ⟨u, by omega⟩
            ⟨K, by rw [Fintype.card_option]; omega⟩
          dsimp only at hw
          simp only [show ¬ K < Fintype.card Sym + 1 by omega,
            show u < D.numVerts from hu, ↓reduceDIte] at hw
          cases hbtc : isBTC
          · subst hbtc
            simp only [Bool.false_eq_true, false_or] at hw
            simp only [emitFlag, Bool.false_or, decide_eq_true_eq]; exact hw
          · subst hbtc
            simp only [true_or, ↓reduceIte] at hw
            simp only [emitFlag, Bool.true_or, ↓reduceIte]; exact hw
        have hlst_eq' : wrapHashBlkList isBTC D u₀ v₀
            (idxH / (Fintype.card Sym + 2)) (idxH % (Fintype.card Sym + 2)) =
            if emitFlag then [N + 1] else [] := hlst_eq
        rw [hlst_eq']
        cases hEf : emitFlag
        · simp
        · simp only [↓reduceIte, List.length_singleton, true_and]
          intro k hk; have hk0 : k = 0 := by omega
          subst hk0; rw [hH_m12 (curH + 0)]; simp [hEf]
    · rw [hH_m12 a]; rw [hH_cur] at ha
      have ha_gt : curH ≤ a := by omega
      have hne : ¬ (emitFlag = true ∧ a = curH) := by
        cases hEf : emitFlag
        · simp
        · simp only [hEf, ↓reduceIte] at ha; simp only [true_and]; omega
      simp only [hne, ↓reduceIte]; exact hIblk.2.2.2 a ha_gt
  have hcur_next : sH.regs 5 ≤ inp₁.read 1 ((u + 1) * K) + (u + 1) := by
    rw [hH_cur]; cases emitFlag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨hH_base, hcur_next, hH_blk, ?_, hres22⟩
  dsimp only [inp₁, K] at hscI hres21 ⊢; omega

theorem wrapHashPrep_phase1_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (st0 : RAMState)
    (h0_base : wrapHashBaseInv isBTC D q u₀ v₀ st0)
    (h0_cur : st0.regs 5 = 0)
    (h0_m11 : ∀ a, st0.mem 11 a = 0)
    (h0_m12 : ∀ a, st0.mem 12 a = 0) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let E := D.toGraphDB.edges.card
    let B := wrapHashWordBound isBTC D q u₀ v₀
    let (st1, s1, m1) := RAMProg.execFor 22 ((wrapHashOuterUBody isBTC).exec inp₁) N 0 st0
    wrapHashBaseInv isBTC D q u₀ v₀ st1 ∧
    st1.regs 5 ≤ E + N ∧
    wrapHashBlocksOk isBTC D u₀ v₀ (N * (K + 1)) st1 ∧
    s1 ≤ 26 * N * K + 10 * E + 16 * N ∧
    m1 ≤ B := by
  set inp₁ := wrapHashInput isBTC D q u₀ v₀
  set N := D.numVerts; set K := Fintype.card Sym + 1; set E := D.toGraphDB.edges.card
  set K' := K + 1; set B := wrapHashWordBound isBTC D q u₀ v₀
  have hK_pos : 0 < K := by omega
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hr_lt3 : ∀ b < 3, ∀ i, inp₁.read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i :=
    fun b hb i ↦ wrapHashInput_read_lt3 isBTC D q u₀ v₀ b hb i
  have hmono1 : ∀ i j, i ≤ j → j ≤ N * K → inp₁.read 1 i ≤ inp₁.read 1 j := by
    intro i j hij hj
    rw [hr_lt3 1 (by omega), hr_lt3 1 (by omega)]
    have hadj := hspecD.2.2.2.2.2.2.2.2.1
    have hstep : ∀ d, i + d ≤ N * K →
        (encodeAdjGraph D.toAdjSigmaGraph).read 1 i ≤
          (encodeAdjGraph D.toAdjSigmaGraph).read 1 (i + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd; exact (ih (by omega)).trans (hadj (i + d) (by dsimp only [N, K] at hd ⊢; omega))
    simpa [Nat.add_sub_of_le hij] using hstep (j - i) (by omega)
  have hread1_0 : inp₁.read 1 0 = 0 := by rw [hr_lt3 1 (by omega)]; exact hspecD.2.2.2.2.2.2.1
  have hread1_end : inp₁.read 1 (N * K) = E := by
    rw [hr_lt3 1 (by omega)]; exact hspecD.2.2.2.2.2.2.2.1
  have hread2_lt : ∀ p < E, inp₁.read 2 p < N := fun p hp ↦ by
    rw [hr_lt3 2 (by omega)]; exact hspecD.2.2.2.2.2.2.2.2.2.1 p hp
  have hspecD_1b : ∀ (u' : Fin N) (c' : Fin K),
      inp₁.read 1 (u'.val * K + c'.val + 1) =
        inp₁.read 1 (u'.val * K + c'.val) +
          ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length := fun u' c' ↦ by
    have hblkD := encodeAdjGraph_read_block D.toAdjSigmaGraph u' c'
    simpa [hr_lt3 1 (by omega)] using hblkD.1
  have hspecD_2b : ∀ (u' : Fin N) (c' : Fin K) (k : ℕ)
      (hk : k < ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val).length),
      inp₁.read 2 (inp₁.read 1 (u'.val * K + c'.val) + k) =
        ((D.adj u' ((optionCode (Sym := Sym)).symm c')).map Fin.val)[k] := fun u' c' k hk ↦ by
    have hblkD := encodeAdjGraph_read_block D.toAdjSigmaGraph u' c'
    have h2b := hblkD.2 k hk
    rwa [hr_lt3 2 (by omega), hr_lt3 1 (by omega)]
  have ⟨hB_off, hB_E, hB_K, hB_30⟩ := wrapHashWordBound_bounds isBTC D q u₀ v₀
  let OuterInv : ℕ → RAMState → Prop := fun u s ↦
    wrapHashBaseInv isBTC D q u₀ v₀ s ∧
    s.regs 5 ≤ inp₁.read 1 (u * K) + u ∧
    wrapHashBlocksOk isBTC D u₀ v₀ (u * K') s
  have hP1 := RAMProg.execFor_inv 22 ((wrapHashOuterUBody isBTC).exec inp₁) N OuterInv
    (fun u ↦ 25 * K + 10 * (inp₁.read 1 ((u + 1) * K) - inp₁.read 1 (u * K)) + 15) B
    (fun u hu s hs ↦ by
      have ho := wrapHash_outerStep_spec isBTC D q u₀ v₀ u hu hmono1 hread1_0 hread1_end hread2_lt
        hspecD_1b hspecD_2b s hs.1 hs.2.1 hs.2.2
      exact ⟨⟨ho.1, ho.2.1, ho.2.2.1⟩, ho.2.2.2.1, ho.2.2.2.2⟩)
    st0 ⟨h0_base, by simp [h0_cur], ⟨fun h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun a _ ↦ h0_m11 a, fun a _ ↦ h0_m12 a⟩⟩
  obtain ⟨st1, s1, m1, hrP1⟩ : ∃ st1 s1 m1,
      RAMProg.execFor 22 ((wrapHashOuterUBody isBTC).exec inp₁) N 0 st0 = (st1, s1, m1) :=
    ⟨_, _, _, rfl⟩
  dsimp only
  rw [hrP1] at hP1 ⊢; dsimp only at hP1 ⊢
  rcases hP1 with ⟨⟨h1Base, h1cur_le, h1blk⟩, hs1, hm1⟩
  have h1cur_E : st1.regs 5 ≤ E + N := by rw [hread1_end] at h1cur_le; exact h1cur_le
  have hs1_le : s1 ≤ 26 * N * K + 10 * E + 16 * N := by
    have htele_u : ∑ u ∈ Finset.range N,
        (25 * K + 10 * (inp₁.read 1 ((u + 1) * K) - inp₁.read 1 (u * K)) + 15) =
        25 * N * K + 10 * (inp₁.read 1 (N * K) - inp₁.read 1 (0 * K)) + 15 * N := by
      have hm : ∀ i < N, inp₁.read 1 (i * K) ≤ inp₁.read 1 ((i + 1) * K) :=
        fun i hi ↦ hmono1 _ _ (Nat.mul_le_mul_right K (by omega)) (Nat.mul_le_mul_right K hi)
      have ht := nat_sum_range_sub (fun i ↦ inp₁.read 1 (i * K)) N hm
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, ht]; ring
    rw [htele_u, Nat.zero_mul, hread1_0, hread1_end, Nat.sub_zero] at hs1
    have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N hK_pos
    have h25_26 : 25 * N * K + N ≤ 26 * N * K := by
      have : 26 * N * K = 25 * N * K + N * K := by ring
      omega
    omega
  exact ⟨h1Base, h1cur_E, h1blk, hs1_le, hm1.trans (max_le (by omega) le_rfl)⟩
/-! ### 4. Phases 2 & 3 Specification (Vertices `N`, `N + 1`, Sentinel & CSR Uniqueness) -/
end
end Papers.arxiv_2101_01945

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
public import Papers.arxiv_2101_01945.GraphKernels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.3 (`SRPQ`): Query Parser and Deduplicated Adjacency Builder (`srpqPrepProg`)

Implements and verifies the `O(|D| + |q|)` preprocessing phase of **Theorem 7.9** (`SRPQTheorem`)
for short regular path queries `q ∈ SRPQ`:
- `srpqParseProg`: parses `q.toPrefixTokens` in `O(|q|)` steps using a depth counter `need`,
  producing `isConcat ∈ {0, 1}` and symbol bitmaps `B1` (bank `20`) and `B2` (bank `21`).
- `srpqBuildAdj2Prog`: builds deduplicated CSR adjacency lists `adj2` (banks `24, 25`) for `r₂`
  in `O(|D|)` steps when `isConcat = 1`.
- `srpqBuildAdj1Prog`: builds deduplicated pruned CSR adjacency lists `adj1` (banks `22, 23`),
  the strictly increasing active-vertex array `ActiveV1` (bank `26`), and `Δ_eff ≤ max 1 Δ(D)`
  in `O(|D|)` steps.
- `srpqPrepProg_spec`: establishes full correctness, step bound `O(|D| + |q|)`, and word bound.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Prefix-Token Depth-Counter Parsing Lemma for `IsSymAlt` -/

/-- State transition of the arity counter while scanning `IsSymAlt` prefix tokens. -/
private def srpqScanTokens (K : ℕ) :
    List ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ × (ℕ → ℕ) × (ℕ → ℕ)
  | [], need, b1, b2 => (need, b1, b2)
  | t :: ts, need, b1, b2 =>
    if 0 < need then
      if t < K then
        srpqScanTokens K ts (need - 1) (Function.update b1 t 1) b2
      else
        srpqScanTokens K ts (need + 1) b1 b2
    else
      if t < K then
        srpqScanTokens K ts 0 b1 (Function.update b2 t 1)
      else
        srpqScanTokens K ts 0 b1 b2

private theorem srpqScanTokens_append (K : ℕ) (xs ys : List ℕ) (need : ℕ) (b1 b2 : ℕ → ℕ) :
    srpqScanTokens K (xs ++ ys) need b1 b2 =
      let r := srpqScanTokens K xs need b1 b2
      srpqScanTokens K ys r.1 r.2.1 r.2.2 := by
  induction xs generalizing need b1 b2 with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.cons_append, srpqScanTokens]
    split_ifs <;> exact ih _ _ _

private theorem srpqScanTokens_isSymAlt_pos {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {r : RE Sym} (hr : IsSymAlt r) (d : ℕ) (b1 b2 : ℕ → ℕ) :
    let res := srpqScanTokens (Fintype.card Sym + 1) r.toPrefixTokens (d + 1) b1 b2
    res.1 = d ∧
    (∀ c, res.2.1 c = if (∃ a ∈ r.symSet, c = 1 + (Fintype.equivFin Sym a).val) then 1 else b1 c) ∧
    res.2.2 = b2 := by
  induction hr generalizing d b1 b2 with
  | sym a =>
    have hlt : 1 + (Fintype.equivFin Sym a).val < Fintype.card Sym + 1 := by
      have := (Fintype.equivFin Sym a).isLt; omega
    simp only [RE.toPrefixTokens_atom_some,
      srpqScanTokens, Nat.succ_pos,
      ↓reduceIte, hlt, Nat.add_sub_cancel, RE.symSet_atom_some,
      Finset.mem_singleton]
    refine ⟨trivial, fun c ↦ ?_, trivial⟩
    by_cases hc : c = 1 + (Fintype.equivFin Sym a).val
    · subst hc; simp
    · simp [Function.update, hc]
  | @alt r₁ r₂ h₁ h₂ ih₁ ih₂ =>
    set K := Fintype.card Sym + 1
    have hge : ¬ Fintype.card Sym + 3 < K := by omega
    simp only [
      RE.toPrefixTokens_alt, srpqScanTokens, Nat.succ_pos,
      ↓reduceIte, hge, srpqScanTokens_append]
    have r1 := ih₁ (d + 1) b1 b2
    rcases hp1 : srpqScanTokens K r₁.toPrefixTokens (d + 2) b1 b2 with ⟨n1, b1_1, b2_1⟩
    rw [hp1] at r1; dsimp only at r1
    rcases r1 with ⟨hn1, hb1_1, hb2_1⟩
    rw [hn1, hb2_1]
    have r2 := ih₂ d b1_1 b2
    rcases hp2 : srpqScanTokens K r₂.toPrefixTokens (d + 1) b1_1 b2 with ⟨n2, b1_2, b2_2⟩
    rw [hp2] at r2; dsimp only at r2
    rcases r2 with ⟨hn2, hb1_2, hb2_2⟩
    refine ⟨hn2, fun c ↦ ?_, hb2_2⟩
    dsimp only
    rw [hb1_2 c, hb1_1 c]
    simp only [RE.symSet_alt,
      Finset.mem_union]
    by_cases h2c : ∃ a, a ∈ r₂.symSet ∧ c = 1 + (Fintype.equivFin Sym a).val
    · have hun : ∃ a, (a ∈ r₁.symSet ∨ a ∈ r₂.symSet) ∧ c = 1 + (Fintype.equivFin Sym a).val := by
        rcases h2c with ⟨a, ha, rfl⟩; exact ⟨a, Or.inr ha, rfl⟩
      simp [h2c, hun]
    · by_cases h1c : ∃ a, a ∈ r₁.symSet ∧ c = 1 + (Fintype.equivFin Sym a).val
      · have hun : ∃ a, (a ∈ r₁.symSet ∨ a ∈ r₂.symSet) ∧ c = 1 + (Fintype.equivFin Sym a).val := by
          rcases h1c with ⟨a, ha, rfl⟩; exact ⟨a, Or.inl ha, rfl⟩
        simp [h2c, h1c, hun]
      · have hnot : ¬ ∃ a, (a ∈ r₁.symSet ∨ a ∈ r₂.symSet) ∧
            c = 1 + (Fintype.equivFin Sym a).val := by
          rintro ⟨a, ha | ha, rfl⟩
          · exact h1c ⟨a, ha, rfl⟩
          · exact h2c ⟨a, ha, rfl⟩
        simp [h2c, h1c, hnot]

private theorem srpqScanTokens_isSymAlt_zero {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {r : RE Sym} (hr : IsSymAlt r) (b1 b2 : ℕ → ℕ) :
    let res := srpqScanTokens (Fintype.card Sym + 1) r.toPrefixTokens 0 b1 b2
    res.1 = 0 ∧ res.2.1 = b1 ∧
    (∀ c, res.2.2 c =
      if (∃ a ∈ r.symSet, c = 1 + (Fintype.equivFin Sym a).val) then 1 else b2 c) := by
  induction hr generalizing b1 b2 with
  | sym a =>
    have hlt : 1 + (Fintype.equivFin Sym a).val < Fintype.card Sym + 1 := by
      have := (Fintype.equivFin Sym a).isLt; omega
    simp only [RE.toPrefixTokens_atom_some,
      srpqScanTokens, lt_self_iff_false,
      ↓reduceIte, hlt, RE.symSet_atom_some,
      Finset.mem_singleton]
    refine ⟨trivial, trivial, fun c ↦ ?_⟩
    by_cases hc : c = 1 + (Fintype.equivFin Sym a).val
    · subst hc; simp
    · simp [Function.update, hc]
  | @alt r₁ r₂ h₁ h₂ ih₁ ih₂ =>
    set K := Fintype.card Sym + 1
    have hge : ¬ Fintype.card Sym + 3 < K := by omega
    simp only [
      RE.toPrefixTokens_alt, srpqScanTokens, lt_self_iff_false,
      ↓reduceIte, hge, srpqScanTokens_append]
    have r1 := ih₁ b1 b2
    rcases hp1 : srpqScanTokens K r₁.toPrefixTokens 0 b1 b2 with ⟨n1, b1_1, b2_1⟩
    rw [hp1] at r1; dsimp only at r1
    rcases r1 with ⟨hn1, hb1_1, hb2_1⟩
    rw [hn1, hb1_1]
    have r2 := ih₂ b1 b2_1
    rcases hp2 : srpqScanTokens K r₂.toPrefixTokens 0 b1 b2_1 with ⟨n2, b1_2, b2_2⟩
    rw [hp2] at r2; dsimp only at r2
    rcases r2 with ⟨hn2, hb1_2, hb2_2⟩
    refine ⟨hn2, hb1_2, fun c ↦ ?_⟩
    dsimp only
    rw [hb2_2 c, hb2_1 c]
    simp only [RE.symSet_alt,
      Finset.mem_union]
    by_cases h2c : ∃ a, a ∈ r₂.symSet ∧ c = 1 + (Fintype.equivFin Sym a).val
    · have hun : ∃ a, (a ∈ r₁.symSet ∨ a ∈ r₂.symSet) ∧ c = 1 + (Fintype.equivFin Sym a).val := by
        rcases h2c with ⟨a, ha, rfl⟩; exact ⟨a, Or.inr ha, rfl⟩
      simp [h2c, hun]
    · by_cases h1c : ∃ a, a ∈ r₁.symSet ∧ c = 1 + (Fintype.equivFin Sym a).val
      · have hun : ∃ a, (a ∈ r₁.symSet ∨ a ∈ r₂.symSet) ∧ c = 1 + (Fintype.equivFin Sym a).val := by
          rcases h1c with ⟨a, ha, rfl⟩; exact ⟨a, Or.inl ha, rfl⟩
        simp [h2c, h1c, hun]
      · have hnot : ¬ ∃ a, (a ∈ r₁.symSet ∨ a ∈ r₂.symSet) ∧
            c = 1 + (Fintype.equivFin Sym a).val := by
          rintro ⟨a, ha | ha, rfl⟩
          · exact h1c ⟨a, ha, rfl⟩
          · exact h2c ⟨a, ha, rfl⟩
        simp [h2c, h1c, hnot]

/-! ### 2. Query Parser `srpqParseProg` -/

/-- Parses an `SRPQ` query from bank 3 of `encodeDBQuery (D, q)` into:
- `r0 = N`, `r1 = K`, `r2 = M`, `r3 = isConcat ∈ {0, 1}`,
- bank `20`: `B1[c] = 1` iff `c = 1 + equivFin a` for `a ∈ r₁.symSet`,
- bank `21`: `B2[c] = 1` iff `isConcat = 1 ∧ c = 1 + equivFin a` for `a ∈ r₂.symSet`. -/
@[expose] def srpqParseProg : RAMProg :=
  RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .readIn 1 0 (.lit 1)
    , .readIn 2 0 (.lit 2)
    , .assign 11 (.inLen 3)
    , .readIn 12 3 (.lit 0)
    , .assign 3 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 1)))
    , .ite (.reg 3)
        (RAMProg.seqList
          [ .assign 13 (.lit 1)
          , .forRange 14 (.binOp .sub (.reg 11) (.lit 1))
              (RAMProg.seqList
                [ .readIn 15 3 (.binOp .add (.reg 14) (.lit 1))
                , .ite (.reg 13)
                    (.ite (.binOp .lt (.reg 15) (.reg 1))
                      (RAMProg.seqList
                        [ .store (.lit 20) (.reg 15) (.lit 1)
                        , .assign 13 (.binOp .sub (.reg 13) (.lit 1)) ])
                      (.assign 13 (.binOp .add (.reg 13) (.lit 1))))
                    (.ite (.binOp .lt (.reg 15) (.reg 1))
                      (.store (.lit 21) (.reg 15) (.lit 1))
                      .skip) ]) ])
        (.forRange 14 (.reg 11)
          (RAMProg.seqList
            [ .readIn 15 3 (.reg 14)
            , .ite (.binOp .lt (.reg 15) (.reg 1))
                (.store (.lit 20) (.reg 15) (.lit 1))
                .skip ])) ]

private theorem isSymAlt_head_ne_concat {Sym : Type*} [Fintype Sym]
    {r : RE Sym} (hr : IsSymAlt r) :
    r.toPrefixTokens.head? ≠ some (Fintype.card Sym + 2) := by
  cases hr with
  | sym a =>
    have hlt := (Fintype.equivFin Sym a).isLt
    simp only [RE.toPrefixTokens_atom_some,
      List.head?_cons, ne_eq,
      Option.some.injEq]
    omega
  | alt _ _ =>
    simp only [
      RE.toPrefixTokens_alt, List.head?_cons, ne_eq,
      Option.some.injEq]
    omega

private theorem isSymAlt_tokens_nonempty {Sym : Type*} [Fintype Sym]
    {r : RE Sym} (hr : IsSymAlt r) : r.toPrefixTokens ≠ [] := by
  cases hr <;> simp

private theorem srpq_bitmap_char {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {r : RE Sym} (c : ℕ) (hc : c < Fintype.card Sym + 1) :
    (∃ a ∈ r.symSet, c = 1 + (Fintype.equivFin Sym a).val) ↔
      ∃ a : Sym, a ∈ r.symSet ∧ optionCode (some a) = ⟨c, hc⟩ := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, Fin.ext (by simp [optionCode_eq]; omega)⟩
  · rintro ⟨a, ha, heq⟩
    have hv := congrArg Fin.val heq
    simp only [optionCode_eq, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
      finSuccEquiv_symm_some, Fin.val_succ] at hv
    exact ⟨a, ha, by omega⟩

/-- Exact specification of `srpqParseProg` on any `q ∈ SRPQ`. -/
theorem srpqParseProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (hq : q ∈ SRPQ) :
    let inp := encodeDBQuery (D, q)
    let r := srpqParseProg.exec inp .init
    let K := Fintype.card Sym + 1
    r.1.regs 0 = D.numVerts ∧ r.1.regs 1 = K ∧ r.1.regs 2 = D.toGraphDB.edges.card ∧
    (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, r.1.mem b a = 0) ∧
    (∀ a, r.1.mem 20 a ≤ 1) ∧ (∀ a, r.1.mem 21 a ≤ 1) ∧
    (r.1.mem 20 0 = 0) ∧ (r.1.mem 21 0 = 0) ∧
    (match q with
     | .concat r₁ r₂ =>
       r.1.regs 3 = 1 ∧
       (∀ a : Sym, r.1.mem 20 (1 + (Fintype.equivFin Sym a).val) = if a ∈ r₁.symSet then 1 else 0) ∧
       (∀ a : Sym, r.1.mem 21 (1 + (Fintype.equivFin Sym a).val) = if a ∈ r₂.symSet then 1 else 0)
     | _ =>
       r.1.regs 3 = 0 ∧
       (∀ a : Sym, r.1.mem 20 (1 + (Fintype.equivFin Sym a).val) = if a ∈ q.symSet then 1 else 0) ∧
       (∀ c, r.1.mem 21 c = 0)) ∧
    r.2.1 ≤ 12 * q.toPrefixTokens.length + 12 ∧
    r.2.2 ≤ max (max D.numVerts D.toGraphDB.edges.card)
      (max (q.toPrefixTokens.length + 1) (K + 25)) := by
  set inp := encodeDBQuery (D, q)
  set K := Fintype.card Sym + 1
  set N := D.numVerts
  set E := D.toGraphDB.edges.card
  set L := q.toPrefixTokens.length
  have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hE_eq : D.toAdjSigmaGraph.toSigmaGraph.edges.card = E := rfl
  have hr0 : inp.read 0 0 = N := by
    have := hspec.2.2.2.1
    rw [show inp.read 0 0 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 0 by
      dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]]
    exact this
  have hr1 : inp.read 0 1 = K := by
    have := hspec.2.2.2.2.1
    rw [show inp.read 0 1 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 1 by
      dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]]
    exact this
  have hr2 : inp.read 0 2 = E := by
    have := hspec.2.2.2.2.2.1
    rw [show inp.read 0 2 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 2 by
      dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]]
    exact this
  have hlen3 : inp.bankLen 3 = L := by
    simp [inp, encodeDBQuery_eq, L]
  have hread3 : ∀ i, inp.read 3 i = q.toPrefixTokens.getD i 0 := fun i ↦ by
    dsimp only [RAMInput.read_eq]
    simp only [inp, encodeDBQuery_eq, show (3 : ℕ) < 4 by omega, show ¬ (3 : ℕ) < 3 by omega,
      ↓reduceIte, List.getD_eq_getElem?_getD]
    by_cases hi : i < q.toPrefixTokens.length
    · simp [hi]
    · simp [hi]
  have hseq : ∀ (p₁ p₂ : RAMProg) (st : RAMState),
      (p₁.seq p₂).exec inp st =
        let r₁ := p₁.exec inp st; let r₂ := p₂.exec inp r₁.1
        (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := fun _ _ _ ↦ rfl
  set B := max (max N E) (max (L + 1) (K + 25))
  have hq' : IsSymAlt q ∨ ∃ r₁ r₂, IsSymAlt r₁ ∧ IsSymAlt r₂ ∧ q = .concat r₁ r₂ := hq
  have hL_pos : 0 < L := by
    rcases hq' with hsa | ⟨_, _, _, _, rfl⟩
    · exact List.length_pos_iff.mpr (isSymAlt_tokens_nonempty hsa)
    · simp [L]
  rcases hq' with hsa | ⟨r₁, r₂, h₁, h₂, rfl⟩
  · -- Case 1: `IsSymAlt q`
    have hnotConcat : ∀ a b, q ≠ .concat a b := by cases hsa <;> simp
    have ht0_ne : inp.read 3 0 ≠ K + 1 := by
      rw [hread3 0]
      have hne := isSymAlt_head_ne_concat hsa
      cases htok : q.toPrefixTokens with
      | nil => exact (isSymAlt_tokens_nonempty hsa htok).elim
      | cons t ts =>
        rw [htok] at hne
        simp only [List.head?_cons, ne_eq, Option.some.injEq] at hne
        simp only [List.getD_cons_zero]
        omega
    have ht0_le : inp.read 3 0 ≤ K + 2 := by
      rw [hread3 0]
      cases htok : q.toPrefixTokens with
      | nil => exact (isSymAlt_tokens_nonempty hsa htok).elim
      | cons t ts =>
        simp only [List.getD_cons_zero]
        have hmem : t ∈ q.toPrefixTokens := by rw [htok]; simp
        rcases hsa.prefixTokens_spec.1 t hmem with rfl | ⟨a, _, rfl⟩
        · omega
        · have := (Fintype.equivFin Sym a).isLt; omega
    set st0 := (((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 11 L).setReg
      12 (inp.read 3 0)).setReg 3 0
    set body := RAMProg.seqList
      [ .readIn 15 3 (.reg 14)
      , .ite (.binOp .lt (.reg 15) (.reg 1)) (.store (.lit 20) (.reg 15) (.lit 1)) .skip ]
    set Inv : ℕ → RAMState → Prop := fun k s ↦
      s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 2 = E ∧ s.regs 3 = 0 ∧
      (∀ b, b ≠ 20 → ∀ a, s.mem b a = 0) ∧
      (∀ a, s.mem 20 a = if a < K ∧ a ∈ q.toPrefixTokens.take k then 1 else 0)
    have hLoop := RAMProg.execFor_inv 14 (body.exec inp) L Inv (fun _ ↦ 8) B
      (fun i hi s ⟨hs0, hs1, hs2, hs3, hmo, hm20⟩ ↦ by
        have htok_i : inp.read 3 i = q.toPrefixTokens[i] := by
          rw [hread3 i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        have hti_le : q.toPrefixTokens[i] ≤ K + 2 := by
          rcases hsa.prefixTokens_spec.1 _ (List.getElem_mem hi) with h | ⟨a, _, h⟩
          · omega
          · have := (Fintype.equivFin Sym a).isLt; omega
        have htake : q.toPrefixTokens.take (i + 1) =
            q.toPrefixTokens.take i ++ [q.toPrefixTokens[i]] := List.take_succ_eq_append_getElem hi
        dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 14), hs1, htok_i]
        by_cases hlt : q.toPrefixTokens[i] < K
        · simp only [hlt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3],
            fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hmo b hb a], fun a ↦ ?_⟩,
            by omega, ?_⟩
          · rw [htake]; simp only [RAMState.setMem_eq, true_and, List.mem_append,
              List.mem_singleton]
            by_cases ha : a = q.toPrefixTokens[i]
            · subst ha; simp [hlt]
            · simp [ha, hm20 a]
          · repeat' first | apply max_le | omega
        · simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false]
          refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3], hmo,
            fun a ↦ ?_⟩, by omega, ?_⟩
          · simp only [RAMState.setReg_mem]
            rw [htake, hm20 a]
            simp only [List.mem_append, List.mem_singleton]
            by_cases ha : a < K
            · have hne : a ≠ q.toPrefixTokens[i] := by omega
              simp [ha, hne]
            · simp [ha]
          · repeat' first | apply max_le | omega)
      st0 ⟨by simp [st0], by simp [st0], by simp [st0], by simp [st0],
        fun b _ a ↦ by simp [st0, RAMState.init_eq], fun a ↦ by simp [st0, RAMState.init_eq]⟩
    rcases hrL : RAMProg.execFor 14 (body.exec inp) L 0 st0 with ⟨stF, sF, mF⟩
    rw [hrL] at hLoop; dsimp only at hLoop
    rcases hLoop with ⟨⟨hF0, hF1, hF2, hF3, hFo, hF20⟩, hsF, hmF⟩
    have hmF' : mF ≤ B := hmF.trans (max_le (by omega) le_rfl)
    have hExec : (srpqParseProg.exec inp .init).1 = stF ∧
        (srpqParseProg.exec inp .init).2.1 ≤ 10 + sF ∧
        (srpqParseProg.exec inp .init).2.2 ≤ B := by
      let pRest : RAMProg := .ite (.reg 3)
        (RAMProg.seqList
          [ .assign 13 (.lit 1)
          , .forRange 14 (.binOp .sub (.reg 11) (.lit 1))
              (RAMProg.seqList
                [ .readIn 15 3 (.binOp .add (.reg 14) (.lit 1))
                , .ite (.reg 13)
                    (.ite (.binOp .lt (.reg 15) (.reg 1))
                      (RAMProg.seqList
                        [ .store (.lit 20) (.reg 15) (.lit 1)
                        , .assign 13 (.binOp .sub (.reg 13) (.lit 1)) ])
                      (.assign 13 (.binOp .add (.reg 13) (.lit 1))))
                    (.ite (.binOp .lt (.reg 15) (.reg 1))
                      (.store (.lit 21) (.reg 15) (.lit 1))
                      .skip) ]) ])
        (.forRange 14 (.reg 11) body)
      let pPre : RAMProg := RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.readIn 1 0 (.lit 1))
        (RAMProg.seq (.readIn 2 0 (.lit 2))
        (RAMProg.seq (.assign 11 (.inLen 3))
        (RAMProg.seq (.readIn 12 3 (.lit 0))
          (.assign 3 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 1))))))))
      have hpeel6 : ∀ (a1 a2 a3 a4 a5 a6 b : RAMProg) (s : RAMState),
          (RAMProg.seq a1 (RAMProg.seq a2 (RAMProg.seq a3
            (RAMProg.seq a4 (RAMProg.seq a5 (RAMProg.seq a6 b)))))).exec inp s =
            let r1 := (RAMProg.seq a1 (RAMProg.seq a2 (RAMProg.seq a3
              (RAMProg.seq a4 (RAMProg.seq a5 a6))))).exec inp s
            let r2 := b.exec inp r1.1
            (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun a1 a2 a3 a4 a5 a6 b s ↦ by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        exact Prod.ext rfl (Prod.ext (by simp only [Nat.add_assoc]) (by simp only [max_assoc]))
      have hsplit : srpqParseProg.exec inp .init =
          let r1 := pPre.exec inp .init
          let r2 := pRest.exec inp r1.1
          (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) :=
        hpeel6 _ _ _ _ _ _ _ .init
      have hpre : (pPre.exec inp .init).1 = st0 ∧ (pPre.exec inp .init).2.1 ≤ 8 ∧
          (pPre.exec inp .init).2.2 ≤ B := by
        dsimp [-ne_eq, pPre, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [hr0, hr1, hr2, hlen3]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 11),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2), ht0_ne, ↓reduceIte]
        exact ⟨rfl, by omega, by repeat' first | apply max_le | omega⟩
      have hpR : (pRest.exec inp st0).1 = stF ∧ (pRest.exec inp st0).2.1 ≤ 2 + sF ∧
          (pRest.exec inp st0).2.2 ≤ B := by
        dsimp [-ne_eq, pRest, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [st0, RAMState.setReg_regs_self, show ((0 : ℕ) ≠ 0) = False by decide,
          RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12), ite_false]
        rw [show (((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 11 L).setReg 12
          (inp.read 3 0)).setReg 3 0 = st0 from rfl, hrL]; dsimp only
        exact ⟨rfl, by omega, by repeat' first | apply max_le | exact hmF' | omega⟩
      rw [hsplit]; dsimp only
      rw [hpre.1, hpR.1]
      exact ⟨rfl, by omega, max_le hpre.2.2 hpR.2.2⟩
    dsimp only; rw [hExec.1]
    have hsum : (Finset.range L).sum (fun _ ↦ 8) = 8 * L := by simp; ring
    rw [hsum] at hsF
    have hF20' : ∀ a, stF.mem 20 a = if a < K ∧ a ∈ q.toPrefixTokens then 1 else 0 := fun a ↦ by
      rw [hF20 a, List.take_of_length_le le_rfl]
    have hF20_0 : stF.mem 20 0 = 0 := by
      rw [hF20' 0]
      have h0 : 0 ∉ q.toPrefixTokens := fun hmem ↦ by
        rcases hsa.prefixTokens_spec.1 0 hmem with h | ⟨a, _, h⟩ <;> omega
      simp [h0]
    refine ⟨hF0, hF1, hF2, fun b hb20 _ a ↦ hFo b hb20 a,
      fun a ↦ by rw [hF20' a]; split_ifs <;> omega,
      fun a ↦ by rw [hFo 21 (by decide) a]; omega, hF20_0, hFo 21 (by decide) 0, ?_, by omega,
      hExec.2.2⟩
    · cases q with
      | concat a b => exact (hnotConcat a b rfl).elim
      | atom _ | alt _ _ | plus _ =>
        refine ⟨hF3, fun a ↦ ?_, fun c ↦ hFo 21 (by decide) c⟩
        rw [hF20' (1 + (Fintype.equivFin Sym a).val)]
        have hlt : 1 + (Fintype.equivFin Sym a).val < K := by
          have := (Fintype.equivFin Sym a).isLt; omega
        simp only [hlt, true_and, hsa.token_mem_symSet_iff a]
  · -- Case 2: `q = .concat r₁ r₂`
    have htoks : (RE.concat r₁ r₂).toPrefixTokens =
        (K + 1) :: (r₁.toPrefixTokens ++ r₂.toPrefixTokens) := by
      simp [K]
    have ht0_eq : inp.read 3 0 = K + 1 := by rw [hread3 0, htoks]; rfl
    set tail := r₁.toPrefixTokens ++ r₂.toPrefixTokens
    have hL_eq : L = tail.length + 1 := by simp [L, htoks, tail]
    have hL_sub : L - 1 = tail.length := by omega
    have htail_le : ∀ t ∈ tail, t ≤ K + 2 := fun t ht ↦ by
      rw [List.mem_append] at ht
      rcases ht with ht1 | ht2
      · rcases h₁.prefixTokens_spec.1 t ht1 with rfl | ⟨a, _, rfl⟩
        · omega
        · have := (Fintype.equivFin Sym a).isLt; omega
      · rcases h₂.prefixTokens_spec.1 t ht2 with rfl | ⟨a, _, rfl⟩
        · omega
        · have := (Fintype.equivFin Sym a).isLt; omega
    set st0 := ((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 11 L).setReg
      12 (K + 1)).setReg 3 1).setReg 13 1
    set body := RAMProg.seqList
      [ .readIn 15 3 (.binOp .add (.reg 14) (.lit 1))
      , .ite (.reg 13)
          (.ite (.binOp .lt (.reg 15) (.reg 1))
            (RAMProg.seqList
              [ .store (.lit 20) (.reg 15) (.lit 1)
              , .assign 13 (.binOp .sub (.reg 13) (.lit 1)) ])
            (.assign 13 (.binOp .add (.reg 13) (.lit 1))))
          (.ite (.binOp .lt (.reg 15) (.reg 1))
            (.store (.lit 21) (.reg 15) (.lit 1))
            .skip) ]
    set Inv : ℕ → RAMState → Prop := fun k s ↦
      let res := srpqScanTokens K (tail.take k) 1 (fun _ ↦ 0) (fun _ ↦ 0)
      s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 2 = E ∧ s.regs 3 = 1 ∧
      s.regs 13 = res.1 ∧ res.1 ≤ k + 1 ∧
      (∀ b, b ≠ 20 → b ≠ 21 → ∀ a, s.mem b a = 0) ∧
      (∀ a, s.mem 20 a = res.2.1 a) ∧ (∀ a, s.mem 21 a = res.2.2 a)
    have hLoop := RAMProg.execFor_inv 14 (body.exec inp) tail.length Inv (fun _ ↦ 11) B
      (fun i hi s hs ↦ by
        rcases hs with ⟨hs0, hs1, hs2, hs3, hs13, hneed_le, hmo, hm20, hm21⟩
        have hi_tok : inp.read 3 (i + 1) = tail[i] := by
          rw [hread3 (i + 1), htoks, List.getD_eq_getElem?_getD]
          simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hi]; rfl
        have hti_le : tail[i] ≤ K + 2 := htail_le _ (List.getElem_mem hi)
        have htake : tail.take (i + 1) = tail.take i ++ [tail[i]] :=
          List.take_succ_eq_append_getElem hi
        have hscan_step : srpqScanTokens K (tail.take (i + 1)) 1 (fun _ ↦ 0) (fun _ ↦ 0) =
            let r := srpqScanTokens K (tail.take i) 1 (fun _ ↦ 0) (fun _ ↦ 0)
            srpqScanTokens K [tail[i]] r.1 r.2.1 r.2.2 := by
          rw [htake, srpqScanTokens_append]
        set cur := srpqScanTokens K (tail.take i) 1 (fun _ ↦ 0) (fun _ ↦ 0)
        change s.regs 13 = cur.1 at hs13
        change cur.1 ≤ i + 1 at hneed_le
        dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 14), hs1, hs13, hi_tok]
        by_cases hzero : cur.1 = 0
        · simp only [hzero, show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
          by_cases hlt : tail[i] < K
          · simp only [hlt, show ((1 : ℕ) ≠ 0) = True by decide, ite_true]
            refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3], ?_, ?_,
              fun b hb20 hb21 a ↦ by simp [RAMState.setMem_eq, hb21, hmo b hb20 hb21 a],
              fun a ↦ ?_, fun a ↦ ?_⟩, by omega, ?_⟩
            · rw [hscan_step]; simp [srpqScanTokens, hzero, hlt, hs13]
            · rw [hscan_step]; simp only [srpqScanTokens, hzero, hlt, lt_self_iff_false,
                ite_false, ite_true]; omega
            · rw [hscan_step]; simp [srpqScanTokens, hzero, hlt, RAMState.setMem_eq, hm20 a]
            · rw [hscan_step]; simp only [srpqScanTokens, hzero, hlt, lt_self_iff_false,
                ite_false, ite_true, RAMState.setReg_mem, RAMState.setMem_eq,
                hm21 a, Function.update]
              by_cases ha : a = tail[i] <;> simp [ha]
            · repeat' first | apply max_le | omega
          · simp only [hlt, show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
            refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3], ?_, ?_,
              hmo, fun a ↦ ?_, fun a ↦ ?_⟩, by omega, ?_⟩
            · rw [hscan_step]; simp [srpqScanTokens, hzero, hlt, hs13]
            · rw [hscan_step]; simp only [srpqScanTokens, hzero, hlt, lt_self_iff_false,
                ite_false]; omega
            · rw [hscan_step]; simp [srpqScanTokens, hzero, hlt, hm20 a]
            · rw [hscan_step]; simp [srpqScanTokens, hzero, hlt, hm21 a]
            · repeat' first | apply max_le | omega
        · have hgt : 0 < cur.1 := Nat.pos_of_ne_zero hzero
          simp only [show (cur.1 ≠ 0) = True from eq_true hzero, ite_true]
          by_cases hlt : tail[i] < K
          · simp only [hlt, show ((1 : ℕ) ≠ 0) = True by decide, ite_true]
            refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3], ?_, ?_,
              fun b hb20 hb21 a ↦ by simp [RAMState.setMem_eq, hb20, hmo b hb20 hb21 a],
              fun a ↦ ?_, fun a ↦ ?_⟩, by omega, ?_⟩
            · rw [hscan_step]; simp [srpqScanTokens, hgt, hlt]
            · rw [hscan_step]; simp only [srpqScanTokens, hgt, hlt, ite_true]; omega
            · rw [hscan_step]; simp only [srpqScanTokens, hgt, hlt, ite_true,
                RAMState.setReg_mem, RAMState.setMem_eq, true_and, hm20 a,
                Function.update]
              by_cases ha : a = tail[i] <;> simp [ha]
            · rw [hscan_step]; simp [srpqScanTokens, hgt, hlt, RAMState.setMem_eq, hm21 a]
            · repeat' first | apply max_le | omega
          · simp only [hlt, show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
            refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3], ?_, ?_,
              hmo, fun a ↦ ?_, fun a ↦ ?_⟩, by omega, ?_⟩
            · rw [hscan_step]; simp [srpqScanTokens, hgt, hlt]
            · rw [hscan_step]; simp only [srpqScanTokens, hgt, hlt, ite_true, ite_false]; omega
            · rw [hscan_step]; simp [srpqScanTokens, hgt, hlt, hm20 a]
            · rw [hscan_step]; simp [srpqScanTokens, hgt, hlt, hm21 a]
            · repeat' first | apply max_le | omega)
      st0 ⟨by simp [st0], by simp [st0], by simp [st0], by simp [st0], by simp [st0,
        srpqScanTokens],
        by simp [srpqScanTokens], fun b _ _ a ↦ by simp [st0, RAMState.init_eq],
        fun a ↦ by simp [st0, srpqScanTokens, RAMState.init_eq],
        fun a ↦ by simp [st0, srpqScanTokens, RAMState.init_eq]⟩
    rcases hrL : RAMProg.execFor 14 (body.exec inp) tail.length 0 st0 with ⟨stF, sF, mF⟩
    rw [hrL] at hLoop; dsimp only at hLoop
    rcases hLoop with ⟨⟨hF0, hF1, hF2, hF3, _, _, hFo, hF20, hF21⟩, hsF, hmF⟩
    have hmF' : mF ≤ B := hmF.trans (max_le (by omega) le_rfl)
    have hExec : (srpqParseProg.exec inp .init).1 = stF ∧
        (srpqParseProg.exec inp .init).2.1 ≤ 18 + sF ∧
        (srpqParseProg.exec inp .init).2.2 ≤ B := by
      let pRest : RAMProg := .ite (.reg 3)
        (RAMProg.seq (.assign 13 (.lit 1))
          (.forRange 14 (.binOp .sub (.reg 11) (.lit 1)) body))
        (.forRange 14 (.reg 11)
          (RAMProg.seqList
            [ .readIn 15 3 (.reg 14)
            , .ite (.binOp .lt (.reg 15) (.reg 1))
                (.store (.lit 20) (.reg 15) (.lit 1))
                .skip ]))
      let pPre : RAMProg := RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.readIn 1 0 (.lit 1))
        (RAMProg.seq (.readIn 2 0 (.lit 2))
        (RAMProg.seq (.assign 11 (.inLen 3))
        (RAMProg.seq (.readIn 12 3 (.lit 0))
          (.assign 3 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 1))))))))
      set stPre : RAMState :=
        ((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 11 L).setReg 12
          (K + 1)).setReg 3 1)
      have hpeel6 : ∀ (a1 a2 a3 a4 a5 a6 b : RAMProg) (s : RAMState),
          (RAMProg.seq a1 (RAMProg.seq a2 (RAMProg.seq a3
            (RAMProg.seq a4 (RAMProg.seq a5 (RAMProg.seq a6 b)))))).exec inp s =
            let r1 := (RAMProg.seq a1 (RAMProg.seq a2 (RAMProg.seq a3
              (RAMProg.seq a4 (RAMProg.seq a5 a6))))).exec inp s
            let r2 := b.exec inp r1.1
            (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun a1 a2 a3 a4 a5 a6 b s ↦ by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        exact Prod.ext rfl (Prod.ext (by simp only [Nat.add_assoc]) (by simp only [max_assoc]))
      have hsplit : srpqParseProg.exec inp .init =
          let r1 := pPre.exec inp .init
          let r2 := pRest.exec inp r1.1
          (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) :=
        hpeel6 _ _ _ _ _ _ _ .init
      have hpre : (pPre.exec inp .init).1 = stPre ∧ (pPre.exec inp .init).2.1 ≤ 12 ∧
          (pPre.exec inp .init).2.2 ≤ B := by
        dsimp [-ne_eq, pPre, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [hr0, hr1, hr2, hlen3, ht0_eq]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 11),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2), ite_true]
        exact ⟨rfl, by omega, by repeat' first | apply max_le | omega⟩
      have hpR : (pRest.exec inp stPre).1 = stF ∧ (pRest.exec inp stPre).2.1 ≤ 6 + sF ∧
          (pRest.exec inp stPre).2.2 ≤ B := by
        dsimp [-ne_eq, pRest, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [stPre, RAMState.setReg_regs_self, show ((1 : ℕ) ≠ 0) = True by decide,
          ite_true, RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12), hL_sub]
        rw [show ((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 11 L).setReg 12
          (K + 1)).setReg 3 1).setReg 13 1 = st0 from rfl, hrL]; dsimp only
        exact ⟨rfl, by omega, by repeat' first | apply max_le | exact hmF' | omega⟩
      rw [hsplit]; dsimp only
      rw [hpre.1, hpR.1]
      exact ⟨rfl, by omega, max_le hpre.2.2 hpR.2.2⟩
    dsimp only; rw [hExec.1]
    have hScanAll :
        let res := srpqScanTokens K tail 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (∀ c, res.2.1 c = if (∃ a ∈ r₁.symSet, c =
          1 + (Fintype.equivFin Sym a).val) then 1 else 0) ∧
        (∀ c, res.2.2 c =
          if (∃ a ∈ r₂.symSet, c = 1 + (Fintype.equivFin Sym a).val) then 1 else 0) := by
      dsimp only [tail]
      rw [srpqScanTokens_append]
      have h1s := srpqScanTokens_isSymAlt_pos h₁ 0 (fun _ ↦ 0) (fun _ ↦ 0)
      rcases hp1 : srpqScanTokens K r₁.toPrefixTokens 1 (fun _ ↦ 0) (fun _ ↦ 0) with ⟨n1, b1_1,
        b2_1⟩
      rw [hp1] at h1s; dsimp only at h1s ⊢
      rw [h1s.1, h1s.2.2]
      have h2s := srpqScanTokens_isSymAlt_zero h₂ b1_1 (fun _ ↦ 0)
      rcases hp2 : srpqScanTokens K r₂.toPrefixTokens 0 b1_1 (fun _ ↦ 0) with ⟨n2, b1_2, b2_2⟩
      rw [hp2] at h2s; dsimp only at h2s ⊢
      exact ⟨fun c ↦ by rw [h2s.2.1]; exact h1s.2.1 c, h2s.2.2⟩
    have hF20' : ∀ c, stF.mem 20 c =
        if (∃ a ∈ r₁.symSet, c = 1 + (Fintype.equivFin Sym a).val) then 1 else 0 := fun c ↦ by
      rw [hF20 c, List.take_of_length_le le_rfl]; exact hScanAll.1 c
    have hF21' : ∀ c, stF.mem 21 c =
        if (∃ a ∈ r₂.symSet, c = 1 + (Fintype.equivFin Sym a).val) then 1 else 0 := fun c ↦ by
      rw [hF21 c, List.take_of_length_le le_rfl]; exact hScanAll.2 c
    have hsum : (Finset.range tail.length).sum (fun _ ↦ 11) = 11 * tail.length := by simp; ring
    rw [hsum] at hsF
    refine ⟨hF0, hF1, hF2, hFo,
      fun a ↦ by rw [hF20' a]; split_ifs <;> omega,
      fun a ↦ by rw [hF21' a]; split_ifs <;> omega,
      by rw [hF20' 0]; split_ifs with h <;> [exact absurd h (by rintro ⟨_, _, h⟩; omega); rfl],
      by rw [hF21' 0]; split_ifs with h <;> [exact absurd h (by rintro ⟨_, _, h⟩; omega); rfl],
      ⟨hF3, fun a ↦ ?_, fun a ↦ ?_⟩, by omega, hExec.2.2⟩
    · rw [hF20' (1 + (Fintype.equivFin Sym a).val)]
      have hiff : (∃ b ∈ r₁.symSet,
          1 + (Fintype.equivFin Sym a).val = 1 + (Fintype.equivFin Sym b).val) ↔ a ∈ r₁.symSet := by
        constructor
        · rintro ⟨b, hb, heq⟩
          have hab : a = b := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
          subst hab; exact hb
        · intro ha; exact ⟨a, ha, rfl⟩
      simp only [hiff]
    · rw [hF21' (1 + (Fintype.equivFin Sym a).val)]
      have hiff : (∃ b ∈ r₂.symSet,
          1 + (Fintype.equivFin Sym a).val = 1 + (Fintype.equivFin Sym b).val) ↔ a ∈ r₂.symSet := by
        constructor
        · rintro ⟨b, hb, heq⟩
          have hab : a = b := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
          subst hab; exact hb
        · intro ha; exact ⟨a, ha, rfl⟩
      simp only [hiff]

/-! ### 3. Degree Bound Helper for Deduplicated Adjacency Lists -/

/-- Any `Nodup` list of `S`-neighbors of `u` in `D` has length at most `D.toGraphDB.maxDegree`. -/
theorem nodup_hasSymEdge_length_le_maxDegree {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (S : Finset Sym) {u : ℕ} (hu : u < D.numVerts)
    {L : List ℕ} (hnd : L.Nodup) (hsub : ∀ v ∈ L, D.hasSymEdge S u v) :
    L.length ≤ D.toGraphDB.maxDegree := by
  have hlt : ∀ v ∈ L, v < D.numVerts := fun v hv ↦ (hsub v hv).2.1
  set Lfin : List (Fin D.numVerts) := L.pmap (fun v hv ↦ ⟨v, hv⟩) hlt
  have hfin_len : Lfin.length = L.length := List.length_pmap
  have hfin_nd : Lfin.Nodup :=
    List.Nodup.pmap (fun a _ b _ h ↦ congrArg Fin.val h) hnd
  have hfin_sub : Lfin.toFinset ⊆ D.toGraphDB.graph.outNeighbors ⟨u, hu⟩ := by
    intro v hv
    rw [List.mem_toFinset, List.mem_pmap] at hv
    rcases hv with ⟨w, hw, rfl⟩
    rcases (D.hasSymEdge_iff_graph S u w).mp (hsub w hw) with ⟨_, _, a, _, he⟩
    rw [SigmaGraph.mem_outNeighbors]
    exact ⟨some a, he⟩
  have hcard := Finset.card_le_card hfin_sub
  rw [List.toFinset_card_of_nodup hfin_nd, hfin_len] at hcard
  exact hcard.trans (D.toGraphDB.graph.outDegree_le_maxDegree (by
    simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq]))

/-! ### 4. Deduplicated CSR Adjacency Builder (`srpqBuildAdj2Prog`, `srpqBuildAdj1Prog`) -/

/-- Builds deduplicated CSR adjacency lists for `B2` (bank `21`) into banks `24` (offsets) and
`25` (targets) using timestamp array bank `28`, when `r3 = 1` (`isConcat = 1`). -/
@[expose] def srpqBuildAdj2Prog : RAMProg :=
  .ite (.reg 3)
    (RAMProg.seqList
      [ .assign 11 (.lit 0)
      , .forRange 12 (.reg 0)
          (RAMProg.seqList
            [ .store (.lit 24) (.reg 12) (.reg 11)
            , .forRange 13 (.reg 1)
                (RAMProg.seqList
                  [ .load 14 (.lit 21) (.reg 13)
                  , .ite (.reg 14)
                      (RAMProg.seqList
                        [ .assign 15 (.binOp .add (.binOp .mul (.reg 12) (.reg 1)) (.reg 13))
                        , .readIn 16 1 (.reg 15)
                        , .readIn 17 1 (.binOp .add (.reg 15) (.lit 1))
                        , .forRange 18 (.binOp .sub (.reg 17) (.reg 16))
                            (RAMProg.seqList
                              [ .readIn 19 2 (.binOp .add (.reg 16) (.reg 18))
                              , .load 20 (.lit 28) (.reg 19)
                              , .ite (.binOp .eq (.reg 20) (.binOp .add (.reg 12) (.lit 1)))
                                  .skip
                                  (RAMProg.seqList
                                    [ .store (.lit 28) (.reg 19) (.binOp .add (.reg 12) (.lit 1))
                                    , .store (.lit 25) (.reg 11) (.reg 19)
                                    , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) ]) ])
                      .skip ]) ])
      , .store (.lit 24) (.reg 0) (.reg 11) ])
    .skip

theorem srpqBuildAdj2Prog_eq :
    srpqBuildAdj2Prog =
      .ite (.reg 3)
        (RAMProg.seqList
          [ .assign 11 (.lit 0)
          , .forRange 12 (.reg 0)
              (RAMProg.seqList
                [ .store (.lit 24) (.reg 12) (.reg 11)
                , .forRange 13 (.reg 1)
                    (RAMProg.seqList
                      [ .load 14 (.lit 21) (.reg 13)
                      , .ite (.reg 14)
                          (RAMProg.seqList
                            [ .assign 15 (.binOp .add (.binOp .mul (.reg 12) (.reg 1)) (.reg 13))
                            , .readIn 16 1 (.reg 15)
                            , .readIn 17 1 (.binOp .add (.reg 15) (.lit 1))
                            , .forRange 18 (.binOp .sub (.reg 17) (.reg 16))
                                (RAMProg.seqList
                                  [ .readIn 19 2 (.binOp .add (.reg 16) (.reg 18))
                                  , .load 20 (.lit 28) (.reg 19)
                                  , .ite (.binOp .eq (.reg 20) (.binOp .add (.reg 12) (.lit 1)))
                                      .skip
                                      (RAMProg.seqList
                                        [ .store (.lit 28) (.reg 19)
                                            (.binOp .add (.reg 12) (.lit 1))
                                        , .store (.lit 25) (.reg 11) (.reg 19)
                                        , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) ]) ])
                          .skip ]) ])
          , .store (.lit 24) (.reg 0) (.reg 11) ])
        .skip := rfl

/-- Builds deduplicated (and for `isConcat = 1`, dead-vertex pruned) CSR adjacency lists for `B1`
(bank `20`) into banks `22` (offsets) and `23` (targets), strictly increasing `ActiveV1` in
bank `26` (length in `r5`), and `Δ_eff = max 1 (max_{u < N} deg1[u])` in `r4`. -/
@[expose] def srpqBuildAdj1Prog : RAMProg :=
  RAMProg.seqList
    [ .assign 11 (.lit 0)
    , .assign 5 (.lit 0)
    , .assign 4 (.lit 1)
    , .forRange 12 (.reg 0)
        (RAMProg.seqList
          [ .store (.lit 22) (.reg 12) (.reg 11)
          , .assign 21 (.reg 11)
          , .forRange 13 (.reg 1)
              (RAMProg.seqList
                [ .load 14 (.lit 20) (.reg 13)
                , .ite (.reg 14)
                    (RAMProg.seqList
                      [ .assign 15 (.binOp .add (.binOp .mul (.reg 12) (.reg 1)) (.reg 13))
                      , .readIn 16 1 (.reg 15)
                      , .readIn 17 1 (.binOp .add (.reg 15) (.lit 1))
                      , .forRange 18 (.binOp .sub (.reg 17) (.reg 16))
                          (RAMProg.seqList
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
                                        [ .store (.lit 27) (.reg 19)
                                            (.binOp .add (.reg 12) (.lit 1))
                                        , .store (.lit 23) (.reg 11) (.reg 19)
                                        , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) ])
                                .skip ]) ])
                    .skip ])
          , .assign 22 (.binOp .sub (.reg 11) (.reg 21))
          , .ite (.reg 22)
              (RAMProg.seqList
                [ .store (.lit 26) (.reg 5) (.reg 12)
                , .assign 5 (.binOp .add (.reg 5) (.lit 1))
                , .ite (.binOp .lt (.reg 4) (.reg 22))
                    (.assign 4 (.reg 22))
                    .skip ])
              .skip ])
    , .store (.lit 22) (.reg 0) (.reg 11) ]

/-- Full preprocessing program for `SRPQ`: parses `q`, builds `adj2`, builds `adj1` + `ActiveV1`
+ `Δ_eff`, and initializes enumeration registers `6..10` to `0`. -/
@[expose] def srpqPrepProg : RAMProg :=
  RAMProg.seqList
    [ srpqParseProg
    , srpqBuildAdj2Prog
    , srpqBuildAdj1Prog
    , .assign 6 (.lit 0)
    , .assign 7 (.lit 0)
    , .assign 8 (.lit 0)
    , .assign 9 (.lit 0)
    , .assign 10 (.lit 0) ]

theorem srpqPrepProg_eq :
    srpqPrepProg =
      RAMProg.seqList
        [ srpqParseProg
        , srpqBuildAdj2Prog
        , srpqBuildAdj1Prog
        , .assign 6 (.lit 0)
        , .assign 7 (.lit 0)
        , .assign 8 (.lit 0)
        , .assign 9 (.lit 0)
        , .assign 10 (.lit 0) ] := rfl

/-- Slice of a memory bank `b` over `[lo, hi)`. -/
@[expose] def bankSlice (st : RAMState) (b lo hi : ℕ) : List ℕ :=
  (List.range (hi - lo)).map (fun p ↦ st.mem b (lo + p))

theorem bankSlice_eq (st : RAMState) (b lo hi : ℕ) :
    bankSlice st b lo hi = (List.range (hi - lo)).map (fun p ↦ st.mem b (lo + p)) := rfl

theorem bankSlice_length (st : RAMState) (b lo hi : ℕ) :
    (bankSlice st b lo hi).length = hi - lo := by
  simp [bankSlice]

theorem mem_bankSlice_iff (st : RAMState) (b lo hi x : ℕ) :
    x ∈ bankSlice st b lo hi ↔ ∃ p < hi - lo, st.mem b (lo + p) = x := by
  simp [bankSlice]

theorem bankSlice_eq_of_agree {s₁ s₂ : RAMState} {b lo hi : ℕ}
    (h : ∀ p < hi - lo, s₁.mem b (lo + p) = s₂.mem b (lo + p)) :
    bankSlice s₁ b lo hi = bankSlice s₂ b lo hi := by
  dsimp only [bankSlice]
  refine List.map_congr_left fun p hp ↦ ?_
  rw [List.mem_range] at hp
  exact h p hp

/-- Helper: CSR monotonicity and per-vertex total out-edge count from `encodeAdjGraph_spec`. -/
theorem csr_mono_and_deg {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let E := D.toGraphDB.edges.card
    (∀ p q', p ≤ q' → q' ≤ N * K → inp.read 1 p ≤ inp.read 1 q') ∧
    inp.read 1 (N * K) = E ∧
    (∀ (u : ℕ) (hu : u < N) (c : ℕ) (hc : c < K),
      inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c) =
        (D.adj ⟨u, hu⟩ (optionCode.symm ⟨c, hc⟩)).length ∧
      ∀ (v : ℕ), (∃ p, inp.read 1 (u * K + c) ≤ p ∧ p < inp.read 1 (u * K + c + 1) ∧
          inp.read 2 p = v) ↔
        ∃ hv : v < N, (⟨u, hu⟩, optionCode.symm ⟨c, hc⟩, ⟨v, hv⟩) ∈ D.toSigmaGraph.edges) := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hr1 : ∀ p, inp.read 1 p = (encodeAdjGraph D.toAdjSigmaGraph).read 1 p := fun p ↦ by
    dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
  have hr2 : ∀ p, inp.read 2 p = (encodeAdjGraph D.toAdjSigmaGraph).read 2 p := fun p ↦ by
    dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
  have hmono_raw : ∀ p q', p ≤ q' → q' ≤ N * K →
      (encodeAdjGraph D.toAdjSigmaGraph).read 1 p ≤
      (encodeAdjGraph D.toAdjSigmaGraph).read 1 q' := by
    intro p q' hpq hq'
    induction q' with
    | zero =>
      have hp0 : p = 0 := by omega
      rw [hp0]
    | succ q' ih =>
      rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans
          (hspec.2.2.2.2.2.2.2.2.1 q' (by dsimp only [N, K] at hq'; omega))
  refine ⟨fun p q' hpq hq' ↦ ?_, ?_, fun u hu c hc ↦ ?_⟩
  · rw [hr1 p, hr1 q']; exact hmono_raw p q' hpq hq'
  · rw [hr1]; exact hspec.2.2.2.2.2.2.2.1
  · have hlen := hspec.2.2.2.2.2.2.2.2.2.2.1 ⟨u, hu⟩ ⟨c, hc⟩
    have hedge := hspec.2.2.2.2.2.2.2.2.2.2.2.1 ⟨u, hu⟩ ⟨c, hc⟩
    dsimp only at hlen hedge
    refine ⟨by rw [hr1, hr1]; exact hlen, fun v ↦ ?_⟩
    constructor
    · rintro ⟨p, hp1, hp2, hpv⟩
      rw [hr1] at hp1 hp2; rw [hr2] at hpv
      have hpM : p < D.toSigmaGraph.edges.card := by
        have hle : (encodeAdjGraph D.toAdjSigmaGraph).read 1 (u * K + c + 1) ≤
            (encodeAdjGraph D.toAdjSigmaGraph).read 1 (N * K) := by
          apply hmono_raw _ _ _ le_rfl
          calc u * K + c + 1 ≤ u * K + K := by omega
            _ = (u + 1) * K := by ring
            _ ≤ N * K := Nat.mul_le_mul_right K hu
        dsimp only [N, K] at hle
        rw [hspec.2.2.2.2.2.2.2.1] at hle; omega
      have hv : v < N := by rw [← hpv]; exact hspec.2.2.2.2.2.2.2.2.2.1 p hpM
      exact ⟨hv, (hedge ⟨v, hv⟩).mpr ⟨p, hp1, hp2, hpv⟩⟩
    · rintro ⟨hv, he⟩
      rcases (hedge ⟨v, hv⟩).mp he with ⟨p, hp1, hp2, hpv⟩
      exact ⟨p, by rwa [hr1], by rwa [hr1], by rwa [hr2]⟩

-- bound.
/-- Reusable inner CSR scan specification: builds deduplicated (optionally filtered by `pred`)
CSR lists in `(bOff, bTgt)` using bitmap `bBmp`, timestamp `bStamp`, for all vertices `0..N-1`.
Here we verify `srpqBuildAdj2Prog` directly. -/
theorem srpqBuildAdj2Prog_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (r₁ r₂ : RE Sym) (st : RAMState)
    (h0 : st.regs 0 = D.numVerts) (h1 : st.regs 1 = Fintype.card Sym + 1)
    (h2 : st.regs 2 = D.toGraphDB.edges.card) (h3 : st.regs 3 = 1)
    (hB2_0 : st.mem 21 0 = 0)
    (hB2 : ∀ a : Sym, st.mem 21 (1 + (Fintype.equivFin Sym a).val) = if a ∈ r₂.symSet then 1 else 0)
    (hzero : ∀ b, b ≠ 20 → b ≠ 21 → ∀ a, st.mem b a = 0) :
    let inp := encodeDBQuery (D, RE.concat r₁ r₂)
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let E := D.toGraphDB.edges.card
    let res := srpqBuildAdj2Prog.exec inp st
    res.1.regs 0 = N ∧ res.1.regs 1 = K ∧ res.1.regs 2 = E ∧ res.1.regs 3 = 1 ∧
    (∀ a, res.1.mem 20 a = st.mem 20 a) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 24 → b ≠ 25 → b ≠ 28 → ∀ a, res.1.mem b a = 0) ∧
    res.1.mem 24 N ≤ E ∧
    (∀ u < N, res.1.mem 24 u ≤ res.1.mem 24 (u + 1) ∧
      res.1.mem 24 (u + 1) ≤ res.1.mem 24 N ∧
      (bankSlice res.1 25 (res.1.mem 24 u) (res.1.mem 24 (u + 1))).Nodup ∧
      (∀ w, w ∈ bankSlice res.1 25 (res.1.mem 24 u) (res.1.mem 24 (u + 1)) ↔
        D.hasSymEdge r₂.symSet u w)) ∧
    res.2.1 ≤ 18 * E + 12 * N * K + 6 * N + 10 ∧
    res.2.2 ≤ max (max (N * K + 1) (E + 1)) 30 := by
  set inp := encodeDBQuery (D, RE.concat r₁ r₂)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set B := max (max (N * K + 1) (E + 1)) 30
  have hK_pos : 0 < K := by dsimp only [K]; omega
  have hN_B : N ≤ B := (Nat.le_mul_of_pos_right N hK_pos).trans (by omega)
  have hcsr := csr_mono_and_deg D (RE.concat r₁ r₂)
  rcases hcsr with ⟨hmono1, htot1, hdeg1⟩
  have hseq : ∀ (p₁ p₂ : RAMProg) (s : RAMState),
      (p₁.seq p₂).exec inp s =
        let r₁ := p₁.exec inp s; let r₂ := p₂.exec inp r₁.1
        (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2 r₂.2.2) := fun _ _ _ ↦ rfl
  set innerBody := RAMProg.seqList
    [ .readIn 19 2 (.binOp .add (.reg 16) (.reg 18))
    , .load 20 (.lit 28) (.reg 19)
    , .ite (.binOp .eq (.reg 20) (.binOp .add (.reg 12) (.lit 1)))
        .skip
        (RAMProg.seqList
          [ .store (.lit 28) (.reg 19) (.binOp .add (.reg 12) (.lit 1))
          , .store (.lit 25) (.reg 11) (.reg 19)
          , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) ]
  set midBody := RAMProg.seqList
    [ .load 14 (.lit 21) (.reg 13)
    , .ite (.reg 14)
        (RAMProg.seqList
          [ .assign 15 (.binOp .add (.binOp .mul (.reg 12) (.reg 1)) (.reg 13))
          , .readIn 16 1 (.reg 15)
          , .readIn 17 1 (.binOp .add (.reg 15) (.lit 1))
          , .forRange 18 (.binOp .sub (.reg 17) (.reg 16)) innerBody ])
        .skip ]
  set outerBody := RAMProg.seqList
    [ .store (.lit 24) (.reg 12) (.reg 11)
    , .forRange 13 (.reg 1) midBody ]
  -- Outer invariant over `u = 0 .. N`
  set OutInv : ℕ → RAMState → Prop := fun u s ↦
    s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 2 = E ∧ s.regs 3 = 1 ∧
    s.regs 11 ≤ inp.read 1 (u * K) ∧
    (∀ a, s.mem 20 a = st.mem 20 a) ∧
    (∀ a, s.mem 21 a = st.mem 21 a) ∧
    (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 24 → b ≠ 25 → b ≠ 28 → ∀ a, s.mem b a = 0) ∧
    (∀ w, s.mem 28 w ≤ u) ∧
    (∀ v < u,
      let hi := if v + 1 < u then s.mem 24 (v + 1) else s.regs 11
      s.mem 24 v ≤ hi ∧ hi ≤ s.regs 11 ∧
      (bankSlice s 25 (s.mem 24 v) hi).Nodup ∧
      (∀ w, w ∈ bankSlice s 25 (s.mem 24 v) hi ↔ D.hasSymEdge r₂.symSet v w))
  have hOut := RAMProg.execFor_inv 12 (outerBody.exec inp) N OutInv
    (fun u ↦ 18 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) + 12 * K + 5) B
    (fun u hu s hs ↦ by
      rcases hs with ⟨hs0, hs1, hs2, hs3, hs11_le, hm20, hm21, hmo, hst28, hprev⟩
      set cur0 := s.regs 11
      have hK_B : K ≤ B := (Nat.le_mul_of_pos_left K (by omega : 0 < N)).trans (by omega)
      have hcur0_E : cur0 ≤ E :=
        hs11_le.trans ((hmono1 (u * K) (N * K) (Nat.mul_le_mul_right K (by omega)) le_rfl).trans
          (le_of_eq htot1))
      set s0 := (s.setReg 12 u).setMem 24 u cur0
      -- Middle invariant over `c = 0 .. K`
      set MidInv : ℕ → RAMState → Prop := fun c t ↦
        t.regs 0 = N ∧ t.regs 1 = K ∧ t.regs 2 = E ∧ t.regs 3 = 1 ∧ t.regs 12 = u ∧
        cur0 ≤ t.regs 11 ∧ t.regs 11 ≤ cur0 + (inp.read 1 (u * K + c) - inp.read 1 (u * K)) ∧
        (∀ a, t.mem 20 a = st.mem 20 a) ∧ (∀ a, t.mem 21 a = st.mem 21 a) ∧
        (∀ a, t.mem 24 a = s0.mem 24 a) ∧
        (∀ a < cur0, t.mem 25 a = s.mem 25 a) ∧
        (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 24 → b ≠ 25 → b ≠ 28 → ∀ a, t.mem b a = 0) ∧
        (∀ w, t.mem 28 w ≤ u + 1) ∧
        (bankSlice t 25 cur0 (t.regs 11)).Nodup ∧
        (∀ w, t.mem 28 w = u + 1 ↔ w ∈ bankSlice t 25 cur0 (t.regs 11)) ∧
        (∀ w, w ∈ bankSlice t 25 cur0 (t.regs 11) ↔
          ∃ (hw : w < N) (a : Sym), a ∈ r₂.symSet ∧ 1 + (Fintype.equivFin Sym a).val < c ∧
            (⟨w, hw⟩ : Fin N) ∈ D.adj ⟨u, hu⟩ (some a))
      have hMid := RAMProg.execFor_inv 13 (midBody.exec inp) K MidInv
        (fun c ↦ 18 * (inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) + 11) B
        (fun c hc t ht ↦ by
          rcases ht with ⟨ht0, ht1, ht2, ht3, ht12, ht11_ge, ht11_le, htm20, htm21, htm24,
            htm25p, htmo, htst28, hnd, hst_iff, hmem_iff⟩
          have hslot_le : u * K + c + 1 ≤ N * K := by
            have : (u + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
            have : (u + 1) * K = u * K + K := by ring
            omega
          have hsOff_le : inp.read 1 (u * K) ≤ inp.read 1 (u * K + c) :=
            hmono1 _ _ (by omega) (by dsimp only [N, K] at hslot_le ⊢; omega)
          have heOff_ge : inp.read 1 (u * K + c) ≤ inp.read 1 (u * K + c + 1) :=
            hmono1 _ _ (by omega) hslot_le
          have heOff_le : inp.read 1 (u * K + c + 1) ≤ E :=
            (hmono1 _ _ hslot_le le_rfl).trans (le_of_eq htot1)
          have hcur_t_le : t.regs 11 ≤ E := by omega
          by_cases hc0 : c = 0
          · subst hc0
            have hbmp0 : t.mem 21 0 = 0 := by rw [htm21 0, hB2_0]
            have hbs : bankSlice ((t.setReg 13 0).setReg 14 0) 25 cur0
                (((t.setReg 13 0).setReg 14 0).regs 11) = bankSlice t 25 cur0 (t.regs 11) := by
              simp [bankSlice]
            dsimp [-ne_eq, midBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self, hbmp0,
              show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
            refine ⟨⟨by simp [ht0], by simp [ht1], by simp [ht2], by simp [ht3], by simp [ht12],
              by simp [ht11_ge],
              by simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
                   RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13)]
                 simp only [Nat.add_zero] at ht11_le heOff_ge ⊢; omega,
              htm20, htm21, htm24, htm25p, htmo, htst28,
              by rw [hbs]; exact hnd,
              fun w ↦ by rw [hbs]; exact hst_iff w,
              fun w ↦ ?_⟩, by omega, ?_⟩
            · rw [hbs, hmem_iff w]; constructor
              · rintro ⟨hw, a, ha, hlt, hm⟩; exact ⟨hw, a, ha, by omega, hm⟩
              · rintro ⟨hw, a, ha, hlt, hm⟩; omega
            · repeat' first | apply max_le | omega
          · set aSym : Sym := (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩
            have ha_code : 1 + (Fintype.equivFin Sym aSym).val = c := by
              simp [aSym]; omega
            have hopt_a : optionCode.symm ⟨c, hc⟩ = some aSym := by
              apply optionCode.injective
              rw [Equiv.apply_symm_apply]
              exact Fin.ext (by dsimp only; rw [optionCode_some]; omega)
            have hbmp_c : t.mem 21 c = if aSym ∈ r₂.symSet then 1 else 0 := by
              rw [htm21 c, ← ha_code, hB2 aSym]
            by_cases ha_mem : aSym ∈ r₂.symSet
            · have hbmp1 : t.mem 21 c = 1 := by simp [hbmp_c, ha_mem]
              set sOff := inp.read 1 (u * K + c)
              set eOff := inp.read 1 (u * K + c + 1)
              set tMid := (((((t.setReg 13 c).setReg 14 1).setReg 15 (u * K + c)).setReg
                16 sOff).setReg 17 eOff)
              set InInv : ℕ → RAMState → Prop := fun j z ↦
                z.regs 0 = N ∧ z.regs 1 = K ∧ z.regs 2 = E ∧ z.regs 3 = 1 ∧ z.regs 12 = u ∧
                z.regs 16 = sOff ∧ z.regs 17 = eOff ∧
                t.regs 11 ≤ z.regs 11 ∧ z.regs 11 ≤ t.regs 11 + j ∧
                (∀ a, z.mem 20 a = st.mem 20 a) ∧ (∀ a, z.mem 21 a = st.mem 21 a) ∧
                (∀ a, z.mem 24 a = s0.mem 24 a) ∧
                (∀ a < cur0, z.mem 25 a = s.mem 25 a) ∧
                (∀ b, b ≠ 20 → b ≠ 21 → b ≠ 24 → b ≠ 25 → b ≠ 28 → ∀ a, z.mem b a = 0) ∧
                (∀ w, z.mem 28 w ≤ u + 1) ∧
                (bankSlice z 25 cur0 (z.regs 11)).Nodup ∧
                (∀ w, z.mem 28 w = u + 1 ↔ w ∈ bankSlice z 25 cur0 (z.regs 11)) ∧
                (∀ w, w ∈ bankSlice z 25 cur0 (z.regs 11) ↔
                  w ∈ bankSlice t 25 cur0 (t.regs 11) ∨
                  ∃ j' < j, inp.read 2 (sOff + j') = w)
              have hsOff_eq : sOff = inp.read 1 (u * (Fintype.card Sym + 1) + c) := rfl
              have heOff_eq : eOff = inp.read 1 (u * (Fintype.card Sym + 1) + c + 1) := rfl
              have hIn := RAMProg.execFor_inv 18 (innerBody.exec inp) (eOff - sOff) InInv
                (fun _ ↦ 17) B
                (fun j hj z hz ↦ by
                  rcases hz with ⟨hz0, hz1, hz2, hz3, hz12, hz16, hz17, hz11_ge, hz11_le,
                    hzm20, hzm21, hzm24, hzm25p, hzmo, hzst28, hznd, hzst_iff, hzmem_iff⟩
                  set w := inp.read 2 (sOff + j)
                  have hw_lt : w < N :=
                    (((hdeg1 u hu c hc).2 w).mp ⟨sOff + j,
                      by rw [← hsOff_eq]; omega,
                      by rw [← heOff_eq]; omega, rfl⟩).1
                  have hz11_E : z.regs 11 ≤ E := by
                    dsimp only [sOff, eOff] at *; omega
                  dsimp [-ne_eq, innerBody, RAMProg.exec_ite, RAMProg.exec_forRange,
                    RAMProg.exec_whileFuel]
                  simp only [RAMState.setReg_regs_self,
                    RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 18),
                    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 20),
                    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 19),
                    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 18),
                    hz16, hz12, show inp.read 2 (sOff + j) = w from rfl]
                  by_cases hseen : z.mem 28 w = u + 1
                  · simp only [hseen, show ((1 : ℕ) ≠ 0) = True by decide, ite_true]
                    have hbsz : bankSlice (((z.setReg 18 j).setReg 19 w).setReg 20 (u + 1)) 25
                        cur0 ((((z.setReg 18 j).setReg 19 w).setReg 20 (u + 1)).regs 11) =
                        bankSlice z 25 cur0 (z.regs 11) := by simp [bankSlice]
                    refine ⟨⟨by simp [hz0], by simp [hz1], by simp [hz2], by simp [hz3],
                      by simp [hz12], by simp [hz16], by simp [hz17], by simp [hz11_ge],
                      by simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 20),
                           RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 19),
                           RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 18)]; omega,
                      hzm20, hzm21, hzm24, hzm25p, hzmo, hzst28,
                      by rw [hbsz]; exact hznd,
                      fun x ↦ by rw [hbsz]; exact hzst_iff x,
                      fun x ↦ ?_⟩, by omega, ?_⟩
                    · rw [hbsz, hzmem_iff x]; constructor
                      · rintro (h1 | ⟨j', hj', h2⟩)
                        · exact Or.inl h1
                        · exact Or.inr ⟨j', by omega, h2⟩
                      · rintro (h1 | ⟨j', hj', h2⟩)
                        · exact Or.inl h1
                        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
                          · exact Or.inr ⟨j', hlt, h2⟩
                          · rw [← h2]; exact (hzmem_iff w).mp ((hzst_iff w).mp hseen)
                    · repeat' first | apply max_le | omega
                  · simp only [hseen, show ((0 : ℕ) ≠ 0) = False by decide, ite_false,
                      RAMState.setReg_regs_self,
                      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
                      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 20),
                      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 19),
                      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 18)]
                    set z' := (((((z.setReg 18 j).setReg 19 w).setReg 20 (z.mem 28 w)).setMem
                      28 w (u + 1)).setMem 25 (z.regs 11) w).setReg 11 (z.regs 11 + 1)
                    have hslice_eq : bankSlice z' 25 cur0 (z.regs 11 + 1) =
                        bankSlice z 25 cur0 (z.regs 11) ++ [w] := by
                      dsimp only [bankSlice]
                      rw [show z.regs 11 + 1 - cur0 = (z.regs 11 - cur0) + 1 by omega,
                        List.range_succ, List.map_append, List.map_singleton]
                      congr 1
                      · refine List.map_congr_left fun p hp ↦ ?_
                        rw [List.mem_range] at hp
                        simp [z', RAMState.setMem_eq, show cur0 + p ≠ z.regs 11 by omega]
                      · simp [z', RAMState.setMem_eq,
                          show cur0 + (z.regs 11 - cur0) = z.regs 11 by
                          omega]
                    have hw_not_mem : w ∉ bankSlice z 25 cur0 (z.regs 11) := fun h ↦
                      hseen ((hzst_iff w).mpr h)
                    refine ⟨⟨by simp [z', hz0], by simp [z', hz1], by simp [z', hz2],
                      by simp [z', hz3], by simp [z', hz12], by simp [z', hz16], by simp [z', hz17],
                      by simp [z']; omega, by simp [z']; omega,
                      fun a ↦ by simp [z', RAMState.setMem_eq, hzm20 a],
                      fun a ↦ by simp [z', RAMState.setMem_eq, hzm21 a],
                      fun a ↦ by simp [z', RAMState.setMem_eq, hzm24 a],
                      fun a ha ↦ by simp [z', RAMState.setMem_eq, show a ≠ z.regs 11 by omega,
                        hzm25p a ha],
                      fun b hb20 hb21 hb24 hb25 hb28 a ↦ by
                        simp [z', RAMState.setMem_eq, hb25, hb28,
                          hzmo b hb20 hb21 hb24 hb25 hb28 a],
                      fun x ↦ by
                        simp only [z', RAMState.setReg_mem, RAMState.setMem_eq,
                          show (28 : ℕ) ≠ 25 by decide, false_and, ↓reduceIte, true_and]
                        split_ifs
                        · exact le_rfl
                        · exact hzst28 x,
                      by simp only [z', RAMState.setReg_regs_self]; rw [hslice_eq]
                         exact List.nodup_append.mpr ⟨hznd, List.nodup_singleton _, fun x hx y hy ↦
                           by simp only [List.mem_singleton] at hy; subst hy; rintro rfl
                              exact hw_not_mem hx⟩,
                      fun x ↦ by
                        simp only [z', RAMState.setReg_regs_self]
                        rw [hslice_eq, List.mem_append, List.mem_singleton]
                        simp only [RAMState.setReg_mem, RAMState.setMem_eq,
                          show (28 : ℕ) ≠ 25 by decide, false_and, ↓reduceIte, true_and]
                        by_cases hxw : x = w
                        · subst hxw; simp
                        · simp [hxw, hzst_iff x],
                      fun x ↦ by
                        simp only [z', RAMState.setReg_regs_self]
                        rw [hslice_eq, List.mem_append, List.mem_singleton, hzmem_iff x]
                        constructor
                        · rintro ((h1 | ⟨j', hj', h2⟩) | rfl)
                          · exact Or.inl h1
                          · exact Or.inr ⟨j', by omega, h2⟩
                          · exact Or.inr ⟨j, by omega, rfl⟩
                        · rintro (h1 | ⟨j', hj', h2⟩)
                          · exact Or.inl (Or.inl h1)
                          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
                            · exact Or.inl (Or.inr ⟨j', hlt, h2⟩)
                            · exact Or.inr h2.symm⟩,
                      by omega, ?_⟩
                    have := hzst28 w
                    repeat' first | apply max_le | omega)
                tMid ⟨by simp [tMid, ht0], by simp [tMid, ht1], by simp [tMid, ht2],
                  by simp [tMid, ht3], by simp [tMid, ht12], by simp [tMid], by simp [tMid],
                  by simp [tMid], by simp [tMid], htm20, htm21, htm24, htm25p, htmo, htst28,
                  by simpa [tMid, bankSlice] using hnd,
                  fun w ↦ by simpa [tMid, bankSlice] using hst_iff w,
                  fun w ↦ by simp [tMid, bankSlice]⟩
              rcases hrIn : RAMProg.execFor 18 (innerBody.exec inp) (eOff - sOff) 0 tMid
                with ⟨tEnd, sIn, mIn⟩
              rw [hrIn] at hIn; dsimp only at hIn
              rcases hIn with ⟨⟨he0, he1, he2, he3, he12, _, _, he11_ge, he11_le, hem20, hem21,
                hem24, hem25p, hemo, hest28, hend, hest_iff, hemem_iff⟩, hsIn, hmIn⟩
              have hmIn' : mIn ≤ B :=
                hmIn.trans (max_le (by dsimp only [sOff, eOff] at *; omega) le_rfl)
              have huK : u * K ≤ N * K := Nat.mul_le_mul_right K hu.le
              have hpeelM : (midBody.exec inp (t.setReg 13 c)).1 = tEnd ∧
                  (midBody.exec inp (t.setReg 13 c)).2.1 ≤ 11 + sIn ∧
                  (midBody.exec inp (t.setReg 13 c)).2.2 ≤ B := by
                dsimp [-ne_eq, midBody, RAMProg.exec_ite, RAMProg.exec_forRange,
                  RAMProg.exec_whileFuel]
                simp only [RAMState.setReg_regs_self, hbmp1,
                  show ((1 : ℕ) ≠ 0) = True by decide, ite_true,
                  RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
                  RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
                  RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 14),
                  RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 13),
                  RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14),
                  RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17), ht12, ht1]
                rw [show (((((t.setReg 13 c).setReg 14 1).setReg 15 (u * K + c)).setReg
                  16 (inp.read 1 (u * K + c))).setReg 17 (inp.read 1 (u * K + c + 1))) = tMid
                  from rfl, show inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c) = eOff - sOff
                  from rfl, hrIn]; dsimp only
                exact ⟨rfl, by omega, by
                  dsimp only [sOff, eOff] at *
                  repeat' first | apply max_le | exact hmIn' | omega⟩
              rcases hM : midBody.exec inp (t.setReg 13 c) with ⟨tEnd', sM', mM'⟩
              rw [hM] at hpeelM; dsimp only at hpeelM ⊢
              rcases hpeelM with ⟨rfl, hsM', hmM'⟩
              have hsumIn : (Finset.range (eOff - sOff)).sum (fun _ ↦ 17) = 17 * (eOff - sOff) := by
                simp; ring
              rw [hsumIn] at hsIn
              refine ⟨⟨he0, he1, he2, he3, he12, by omega,
                by dsimp only [sOff, eOff] at *; rw [← Nat.add_assoc]; omega,
                hem20, hem21, hem24, hem25p, hemo, hest28, hend, hest_iff, fun w ↦ ?_⟩,
                by dsimp only [sOff, eOff] at *; omega, hmM'⟩
              · rw [hemem_iff w, hmem_iff w]
                constructor
                · rintro (⟨hw, a, ha, hlt, hm⟩ | ⟨j', hj', heq⟩)
                  · exact ⟨hw, a, ha, by omega, hm⟩
                  · rcases ((hdeg1 u hu c hc).2 w).mp
                        ⟨sOff + j', by rw [← hsOff_eq]; omega,
                          by rw [← heOff_eq]; omega, heq⟩
                      with ⟨hw, he⟩
                    rw [hopt_a] at he
                    exact ⟨hw, aSym, ha_mem, by omega,
                      (AdjSigmaGraph.mem_toSigmaGraph_edges _ _ _ _).mp he⟩
                · rintro ⟨hw, a, ha, hlt, hm⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_c
                  · exact Or.inl ⟨hw, a, ha, hlt', hm⟩
                  · have ha_eq : a = aSym := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
                    subst ha_eq
                    have he : (⟨u, hu⟩, optionCode.symm ⟨c, hc⟩, ⟨w,
                      hw⟩) ∈ D.toSigmaGraph.edges := by
                      rw [hopt_a]; exact (AdjSigmaGraph.mem_toSigmaGraph_edges _ _ _ _).mpr hm
                    rcases ((hdeg1 u hu c hc).2 w).mpr ⟨hw, he⟩ with ⟨p, hp1, hp2, hpv⟩
                    rw [← hsOff_eq] at hp1; rw [← heOff_eq] at hp2
                    exact Or.inr ⟨p - sOff, by omega,
                      by rw [show sOff + (p - sOff) = p by omega]; exact hpv⟩
            · have hbmp0 : t.mem 21 c = 0 := by simp [hbmp_c, ha_mem]
              have hbs : bankSlice ((t.setReg 13 c).setReg 14 0) 25 cur0
                  (((t.setReg 13 c).setReg 14 0).regs 11) = bankSlice t 25 cur0 (t.regs 11) := by
                simp [bankSlice]
              dsimp [-ne_eq, midBody, RAMProg.exec_ite, RAMProg.exec_forRange,
                RAMProg.exec_whileFuel]
              simp only [RAMState.setReg_regs_self, hbmp0,
                show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
              refine ⟨⟨by simp [ht0], by simp [ht1], by simp [ht2], by simp [ht3], by simp [ht12],
                by simp [ht11_ge],
                by simp only [RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
                     RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13)]
                   rw [← Nat.add_assoc]; omega,
                htm20, htm21, htm24, htm25p, htmo, htst28,
                by rw [hbs]; exact hnd,
                fun w ↦ by rw [hbs]; exact hst_iff w,
                fun w ↦ ?_⟩, by omega, ?_⟩
              · rw [hbs, hmem_iff w]; constructor
                · rintro ⟨hw, a, ha, hlt, hm⟩; exact ⟨hw, a, ha, by omega, hm⟩
                · rintro ⟨hw, a, ha, hlt, hm⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_c
                  · exact ⟨hw, a, ha, hlt', hm⟩
                  · have ha_eq : a = aSym := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
                    subst ha_eq; exact (ha_mem ha).elim
              · repeat' first | apply max_le | omega)
        s0 ⟨by simp [s0, hs0], by simp [s0, hs1], by simp [s0, hs2], by simp [s0, hs3],
          by simp [s0], by simp [s0, cur0], by simp [s0, cur0],
          fun a ↦ by simp [s0, RAMState.setMem_eq, hm20 a],
          fun a ↦ by simp [s0, RAMState.setMem_eq, hm21 a], fun _ ↦ rfl,
          fun a _ ↦ by simp [s0, RAMState.setMem_eq],
          fun b hb20 hb21 hb24 hb25 hb28 a ↦ by
            simp [s0, RAMState.setMem_eq, hb24, hmo b hb20 hb21 hb24 hb25 hb28 a],
          fun w ↦ by simp only [s0, RAMState.setMem_eq, show ((28 : ℕ) = 24) = False by decide,
            false_and, ↓reduceIte, RAMState.setReg_mem]; exact (hst28 w).trans (by omega),
          by simp [s0, bankSlice, cur0],
          fun w ↦ by
            simp only [s0, RAMState.setMem_eq, show ((28 : ℕ) = 24) = False by decide,
              false_and, ↓reduceIte, RAMState.setReg_mem,
              RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12), bankSlice, cur0,
              Nat.sub_self, List.range_zero, List.map_nil, List.mem_nil_iff, iff_false]
            have := hst28 w; omega,
          fun w ↦ by simp [s0, bankSlice, cur0]⟩
      rcases hrM : RAMProg.execFor 13 (midBody.exec inp) K 0 s0 with ⟨sEnd, sM, mM⟩
      rw [hrM] at hMid; dsimp only at hMid
      rcases hMid with ⟨⟨he0, he1, he2, he3, _, he11_ge, he11_le, hem20, hem21, hem24, hem25p,
        hemo, hest28, hend, _, hemem_iff⟩, hsM, hmM⟩
      have hmM' : mM ≤ B := hmM.trans (max_le (by omega) le_rfl)
      have hpeelO : (outerBody.exec inp (s.setReg 12 u)).1 = sEnd ∧
          (outerBody.exec inp (s.setReg 12 u)).2.1 ≤ 4 + sM ∧
          (outerBody.exec inp (s.setReg 12 u)).2.2 ≤ B := by
        dsimp [-ne_eq, outerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12), hs1]
        rw [show ((s.setReg 12 u).setMem 24 u (s.regs 11)) = s0 from rfl, hrM]; dsimp only
        exact ⟨rfl, by omega, by repeat' first | apply max_le | exact hmM' | omega⟩
      rcases hO : outerBody.exec inp (s.setReg 12 u) with ⟨sEnd', sO', mO'⟩
      rw [hO] at hpeelO; dsimp only at hpeelO ⊢
      rcases hpeelO with ⟨hsEnd_eq, hsO', hmO'⟩
      rw [hsEnd_eq]
      have hsumM : (Finset.range K).sum
          (fun c ↦ 18 * (inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) + 11) =
          18 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) + 11 * K := by
        have htele : ∀ m ≤ K, (Finset.range m).sum
            (fun c ↦ inp.read 1 (u * K + c + 1) - inp.read 1 (u * K + c)) =
            inp.read 1 (u * K + m) - inp.read 1 (u * K) := fun m ↦ by
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [Finset.sum_range_succ, ih (by omega)]
            have h1 := hmono1 (u * K) (u * K + m) (by omega) (by
              have : (u + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
              have : (u + 1) * K = u * K + K := by ring
              dsimp only [N, K] at *; omega)
            have h2 := hmono1 (u * K + m) (u * K + m + 1) (by omega) (by
              have : (u + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
              have : (u + 1) * K = u * K + K := by ring
              dsimp only [N, K] at *; omega)
            rw [← Nat.add_assoc]
            exact (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel h2 h1)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele K le_rfl]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [show u * K + K = (u + 1) * K by ring]; ring
      rw [hsumM] at hsM
      have hu1K : u * K + K = (u + 1) * K := by ring
      have hmono_u : inp.read 1 (u * K) ≤ inp.read 1 ((u + 1) * K) :=
        hmono1 _ _ (by rw [← hu1K]; omega) (Nat.mul_le_mul_right K (by omega))
      refine ⟨⟨he0, he1, he2, he3, by rw [hu1K] at he11_le; omega, hem20, hem21, hemo, hest28,
        fun v hv ↦ ?_⟩, by omega, hmO'⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvu | hveq
        · have hpv := hprev v hvu
          have hm24_v : sEnd.mem 24 v = s.mem 24 v := by
            rw [hem24 v]; simp [s0, RAMState.setMem_eq, show v ≠ u by omega]
          have hhi_eq : (if v + 1 < u + 1 then sEnd.mem 24 (v + 1) else sEnd.regs 11) =
              if v + 1 < u then s.mem 24 (v + 1) else cur0 := by
            simp only [show v + 1 < u + 1 by omega, ↓reduceIte, hem24 (v + 1)]
            by_cases hlt' : v + 1 < u
            · simp [hlt', s0, RAMState.setMem_eq, show v + 1 ≠ u by omega]
            · simp [s0, RAMState.setMem_eq, show v + 1 = u by omega]
          have hslice_eq : bankSlice sEnd 25 (sEnd.mem 24 v)
              (if v + 1 < u + 1 then sEnd.mem 24 (v + 1) else sEnd.regs 11) =
              bankSlice s 25 (s.mem 24 v) (if v + 1 < u then s.mem 24 (v + 1) else cur0) := by
            rw [hm24_v, hhi_eq]
            exact bankSlice_eq_of_agree fun p hp ↦ hem25p _ (by omega)
          dsimp only at hpv ⊢
          rw [hslice_eq, hm24_v, hhi_eq]
          exact ⟨hpv.1, hpv.2.1.trans he11_ge, hpv.2.2.1, hpv.2.2.2⟩
        · subst hveq
          have hm24_u : sEnd.mem 24 v = cur0 := by rw [hem24 v]; simp [s0, RAMState.setMem_eq]
          simp only [lt_self_iff_false, ↓reduceIte, hm24_u]
          refine ⟨he11_ge, le_rfl, hend, fun w ↦ ?_⟩
          rw [hemem_iff w]
          constructor
          · rintro ⟨hw, a, ha, _, hm⟩
            exact ⟨hu, hw, a, ha, hm⟩
          · rintro ⟨_, hw, a, ha, hm⟩
            have hlt_K : 1 + (Fintype.equivFin Sym a).val < K := by
              have := (Fintype.equivFin Sym a).isLt; omega
            exact ⟨hw, a, ha, hlt_K, hm⟩)
    (st.setReg 11 0) ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp,
      fun _ ↦ rfl, fun _ ↦ rfl, fun b hb20 hb21 _ _ _ a ↦ hzero b hb20 hb21 a,
      fun w ↦ by simp [hzero 28 (by decide) (by decide) w],
      fun _ hv ↦ (Nat.not_lt_zero _ hv).elim⟩
  rcases hrO : RAMProg.execFor 12 (outerBody.exec inp) N 0 (st.setReg 11 0) with ⟨stO, sO, mO⟩
  rw [hrO] at hOut; dsimp only at hOut
  rcases hOut with ⟨⟨hO0, hO1, hO2, hO3, hO11_le, hOm20, hOm21, hOmo, _, hOprev⟩, hsO, hmO⟩
  rw [htot1] at hO11_le
  set stF := stO.setMem 24 N (stO.regs 11)
  have hmO' : mO ≤ B := hmO.trans (max_le hN_B le_rfl)
  have hExec : (srpqBuildAdj2Prog.exec inp st).1 = stF ∧
      (srpqBuildAdj2Prog.exec inp st).2.1 ≤ 6 + sO ∧
      (srpqBuildAdj2Prog.exec inp st).2.2 ≤ B := by
    let pBody : RAMProg := RAMProg.seq (.assign 11 (.lit 0))
      (RAMProg.seq (.forRange 12 (.reg 0) outerBody)
        (.store (.lit 24) (.reg 0) (.reg 11)))
    have hsplit : srpqBuildAdj2Prog.exec inp st =
        (RAMProg.ite (.reg 3) pBody .skip).exec inp st := rfl
    rw [hsplit]
    dsimp [-ne_eq, pBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [h3, show ((1 : ℕ) ≠ 0) = True by decide, ite_true,
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11), h0, hrO, hO0]
    exact ⟨rfl, by omega, by repeat' first | apply max_le | exact hmO' | omega⟩
  dsimp only; rw [hExec.1]
  have hsumO : (Finset.range N).sum
      (fun u ↦ 18 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) + 12 * K + 5) =
      18 * E + 12 * N * K + 5 * N := by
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
        exact (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel h2 h1)
    have h0_read : inp.read 1 0 = 0 := by
      have := (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.2.2.2.2.1
      dsimp only [RAMInput.read_eq] at this ⊢; simpa [inp, encodeDBQuery_eq,
        encodeAdjGraph_eq] using this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htele N le_rfl,
      htot1, h0_read, Nat.sub_zero]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  rw [hsumO] at hsO
  refine ⟨by simp [stF, hO0, N], by simp [stF, hO1, K], by simp [stF, hO2, E], by simp [stF, hO3],
    fun a ↦ by simp [stF, RAMState.setMem_eq, hOm20 a],
    fun b hb20 hb21 hb24 hb25 hb28 a ↦ by
      simp [stF, RAMState.setMem_eq, hb24, hOmo b hb20 hb21 hb24 hb25 hb28 a],
    (by simp only [stF, RAMState.setMem_eq, true_and, show D.numVerts = N from rfl, ↓reduceIte]
        exact hO11_le),
    fun u hu ↦ ?_,
    by dsimp only [N, K, E] at hsO ⊢; omega, hExec.2.2⟩
  · have hpu := hOprev u hu
    have hm24_u : stF.mem 24 u = stO.mem 24 u := by
      simp [stF, RAMState.setMem_eq, show u ≠ N by omega]
    have hm24_N : stF.mem 24 N = stO.regs 11 := by simp [stF, RAMState.setMem_eq]
    have hm24_u1 : stF.mem 24 (u + 1) =
        if u + 1 < N then stO.mem 24 (u + 1) else stO.regs 11 := by
      by_cases hlt' : u + 1 < N
      · simp [stF, RAMState.setMem_eq, hlt', show u + 1 ≠ N by omega]
      · simp [stF, RAMState.setMem_eq, show u + 1 = N by omega]
    have hslice_eq : bankSlice stF 25 (stF.mem 24 u) (stF.mem 24 (u + 1)) =
        bankSlice stO 25 (stO.mem 24 u) (if u + 1 < N then stO.mem 24 (u +
          1) else stO.regs 11) := by
      rw [hm24_u, hm24_u1]
      exact bankSlice_eq_of_agree fun p _ ↦ by simp [stF, RAMState.setMem_eq]
    dsimp only at hpu
    rw [hslice_eq, hm24_u, hm24_N, hm24_u1]
    exact hpu


end

end Papers.arxiv_2101_01945

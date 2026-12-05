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

public import Papers.arxiv_2101_01945.NonEnumCheckPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Reduction Specifications & Theorems 5.1–5.4)
Combines the Phase 1–3 specifications from `NonEnumCheckPrep` with Phase 4 (prefix-token shift
into bank `13`) and Phase 5 (test-pair bank `14` and register finalization) to prove
`wrapHashPrep_spec`, establishing:
- **Lemma 5.1 (`booleToCheckReduction`)**: `O(|D| + |q|)` reduction `RPQ-Boole → RPQ-Test`.
- **Lemma 5.2 (`checkToBooleReduction`)**: `O(|D| + |q|)` reduction `RPQ-Test → RPQ-Boole`.
- **Theorem 5.3 (`checkAndBooleEquivalentTheorem`)**: equivalence of `RPQ-Test` and `RPQ-Boole`
  under any polynomial-growth bound `f(|D|, |q|) = Ω(|D| + |q|)`, and reduction from `RPQ-Witness`.
- **Theorem 5.4 (`ccCheckUpperBoundsTheorem`)**: `O(|D||q|)` Word-RAM algorithms for `RPQ-Test`,
  `RPQ-Boole`, and `RPQ-Witness`.
-/
namespace Papers.arxiv_2101_01945
public section
/-! ### 1. Full Specification of `wrapHashPrep` -/
private theorem seqList_append_exec (inp : RAMInput) (l₁ l₂ : List RAMProg) (s : RAMState) :
    (RAMProg.seqList (l₁ ++ l₂)).exec inp s =
      let r1 := (RAMProg.seqList l₁).exec inp s
      let r2 := (RAMProg.seqList l₂).exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
  induction l₁ generalizing s with
  | nil => simp
  | cons hd tl ih =>
    cases tl with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b bs =>
        simp only [List.singleton_append, RAMProg.seqList_singleton,
          RAMProg.seqList_cons_cons,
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
private theorem wrapHashTargetDB_edges_card_le {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (u₀ v₀ : ℕ) :
    (wrapHashTargetDB isBTC D u₀ v₀).toGraphDB.edges.card ≤
      D.toGraphDB.edges.card + 2 * D.numVerts + 2 := by
  cases isBTC
  · change (checkToBooleDB D u₀ v₀).toGraphDB.edges.card ≤ _
    dsimp only [checkToBooleDB_eq]
    by_cases huv : u₀ < D.numVerts ∧ v₀ < D.numVerts
    · rw [dite_eq_left_of_eq_true (eq_true huv)]
      have h2 := wrapHashDB_card_edges D [⟨u₀, huv.1⟩] (List.nodup_singleton _)
        (fun u ↦ decide (u.val = v₀))
      have hcard : (Finset.univ.filter (fun u : Fin D.numVerts ↦
          decide (u.val = v₀) = true)).card ≤ 1 := by
        calc (Finset.univ.filter (fun u : Fin D.numVerts ↦
              decide (u.val = v₀) = true)).card
            ≤ ({⟨v₀, huv.2⟩} : Finset (Fin D.numVerts)).card := by
              apply Finset.card_le_card; intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
              simp only [Finset.mem_singleton]; exact Fin.ext hx
          _ = 1 := Finset.card_singleton _
      simp only [List.length_singleton] at h2; rw [h2]; omega
    · rw [dite_eq_right_of_eq_false (eq_false huv)]
      have h2 := wrapHashDB_card_edges D [] List.nodup_nil (fun _ ↦ false)
      simp only [List.length_nil, Bool.false_eq_true, Finset.filter_false,
        Finset.card_empty, add_zero] at h2
      rw [h2]; omega
  · change (booleToCheckDB D).toGraphDB.edges.card ≤ _
    dsimp only [booleToCheckDB_eq]
    have h2 := wrapHashDB_card_edges D (List.finRange D.numVerts)
      (List.nodup_finRange D.numVerts) (fun _ ↦ true)
    simp only [List.length_finRange, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h2
    rw [h2]; omega
private theorem toPrefixTokens_le_card_add_three {Sym : Type*} [Fintype Sym]
    (r : RE Sym) (t : ℕ) (ht : t ∈ r.toPrefixTokens) : t ≤ Fintype.card Sym + 3 := by
  induction r with
  | atom x =>
    cases x with
    | none => simp at ht; omega
    | some a => simp at ht; have := (Fintype.equivFin Sym a).isLt; omega
  | plus _ ih =>
    simp only [RE.toPrefixTokens_plus,
      List.mem_cons] at ht
    rcases ht with rfl | ht' <;> [omega; exact ih ht']
  | concat _ _ ih₁ ih₂ =>
    simp only [
      RE.toPrefixTokens_concat, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht' | ht' <;> [omega; exact ih₁ ht'; exact ih₂ ht']
  | alt _ _ ih₁ ih₂ =>
    simp only [
      RE.toPrefixTokens_alt, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht' | ht' <;> [omega; exact ih₁ ht'; exact ih₂ ht']
private theorem wrapHashInp2_read_lt3 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ b a : ℕ) (hb : b < 3) :
    (if isBTC then encodeTestInst (wrapHashTargetDB isBTC D u₀ v₀, wrapHashRE q, D.numVerts,
        D.numVerts + 1)
      else encodeDBQuery (wrapHashTargetDB isBTC D u₀ v₀, wrapHashRE q)).read b a =
      (encodeAdjGraph (wrapHashTargetDB isBTC D u₀ v₀).toAdjSigmaGraph).read b a := by
  cases isBTC
  · simp only [Bool.false_eq_true, ↓reduceIte, RAMInput.read_eq, encodeDBQuery_eq,
      encodeAdjGraph_eq, hb, show b < 4 by omega]
  · simp only [↓reduceIte]; rw [encodeTestInst_read_lt4 _ _ _ _ b (by omega)]
    simp only [RAMInput.read_eq, encodeDBQuery_eq, encodeAdjGraph_eq, hb, show b < 4 by omega,
      ↓reduceIte]
private theorem wrapHashInput_baseBound_le {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ Z : ℕ)
    (h5B : 5 * wrapHashWordBound isBTC D q u₀ v₀ + 2 ≤ Z ^ 4) :
    let D' := wrapHashTargetDB isBTC D u₀ v₀
    let inp₂ : RAMInput :=
      if isBTC then encodeTestInst (D', wrapHashRE q, D.numVerts, D.numVerts + 1)
      else encodeDBQuery (D', wrapHashRE q)
    inp₂.baseBound + 2 ≤ Z ^ 4 := by
  set D' := wrapHashTargetDB isBTC D u₀ v₀
  set inp₂ : RAMInput :=
    if isBTC then encodeTestInst (D', wrapHashRE q, D.numVerts, D.numVerts + 1)
    else encodeDBQuery (D', wrapHashRE q)
  set N := D.numVerts; set K := Fintype.card Sym + 1; set K' := K + 1
  set E := D.toGraphDB.edges.card; set L := q.nodeCount
  set B := wrapHashWordBound isBTC D q u₀ v₀
  set curF := D'.toGraphDB.edges.card
  have hK'_eq : Fintype.card (Option Sym) + 1 = K' := by simp [K', K, Fintype.card_option]
  have hD'_N : D'.numVerts = N + 2 := wrapHashTargetDB_numVerts isBTC D u₀ v₀
  have hspecD' := encodeAdjGraph_spec D'.toAdjSigmaGraph
  have hL_len : q.toPrefixTokens.length = L := RE.length_toPrefixTokens q
  have hB_off : (N + 2) * K' + 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB_E : E + 2 * N + 2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB_K : K + 4 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hB_L : L + 4 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hB_30 : 30 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN_le_off : N + 2 ≤ (N + 2) * K' := Nat.le_mul_of_pos_right _ (by omega)
  have hcurF_le : curF ≤ E + 2 * N + 2 := wrapHashTargetDB_edges_card_le isBTC D u₀ v₀
  have hN2_B : N + 2 ≤ B := by omega
  have hK'_B : K' ≤ B := by dsimp only [K']; omega
  have hK2_B : K + 2 ≤ B := by omega
  have hcurF_B : curF ≤ B := by omega
  have hN_B : N ≤ B := by omega
  have hN1_B : N + 1 ≤ B := by omega
  have hwtK : (wrapHashRE q).toPrefixTokens =
      [K + 2, K, K + 2] ++ q.toPrefixTokens.map (fun t ↦ if K ≤ t then t + 1 else t) ++ [K] :=
    wrapHashRE_toPrefixTokens q
  have htok_le : ∀ j, q.toPrefixTokens.getD j 0 ≤ K + 3 := fun j ↦ by
    by_cases hj : j < q.toPrefixTokens.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have := toPrefixTokens_le_card_add_three q _ (List.getElem_mem hj); omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hl0 : (encodeAdjGraph D'.toAdjSigmaGraph).len 0 = 3 := by simp [encodeAdjGraph_eq]
  have hl1 : (encodeAdjGraph D'.toAdjSigmaGraph).len 1 = (N + 2) * K' + 1 := by
    have := hspecD'.2.1; simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq, hD'_N, hK'_eq] using this
  have hl2 : (encodeAdjGraph D'.toAdjSigmaGraph).len 2 = curF := by
    have h2 := hspecD'.2.2.1
    simp only [RAMInput.bankLen_eq, encodeAdjGraph_eq, show (2 : ℕ) < 3 by decide, ↓reduceIte] at h2
    exact h2
  have hread2_lt3 : ∀ b < 3, ∀ a, inp₂.read b a = (encodeAdjGraph D'.toAdjSigmaGraph).read b a :=
    fun b hb a ↦ wrapHashInp2_read_lt3 isBTC D q u₀ v₀ b a hb
  have hmonoD' : ∀ a b, a ≤ b → b ≤ (N + 2) * K' →
      (encodeAdjGraph D'.toAdjSigmaGraph).read 1 a ≤
        (encodeAdjGraph D'.toAdjSigmaGraph).read 1 b := by
    intro a b hab hb
    have : ∀ d, a + d ≤ (N + 2) * K' → (encodeAdjGraph D'.toAdjSigmaGraph).read 1 a ≤
        (encodeAdjGraph D'.toAdjSigmaGraph).read 1 (a + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans
          (hspecD'.2.2.2.2.2.2.2.2.1 (a + d) (by rw [hD'_N, hK'_eq]; omega))
    simpa [Nat.add_sub_of_le hab] using this (b - a) (by omega)
  have hread_zero : ∀ b a, (encodeAdjGraph D'.toAdjSigmaGraph).len b ≤ a →
      (encodeAdjGraph D'.toAdjSigmaGraph).read b a = 0 := fun b a ha ↦ by
    simp only [RAMInput.read_eq, show ¬ a < (encodeAdjGraph D'.toAdjSigmaGraph).len b by omega,
      and_false, ↓reduceIte]
  have hlen2_sum : inp₂.totalWords ≤ 3 + ((N + 2) * K' + 1) + curF + (L + 4) + 2 := by
    have htl : (wrapHashRE q).toPrefixTokens.length = L + 4 := by
      rw [RE.length_toPrefixTokens, wrapHashRE_nodeCount]
    cases hbtc : isBTC
    · simp only [inp₂, hbtc, Bool.false_eq_true, ↓reduceIte, RAMInput.totalWords_eq,
        encodeDBQuery_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
        show ¬ (3 : ℕ) < 3 by decide, htl, hl0, hl1, hl2]; omega
    · simp only [inp₂, hbtc, ↓reduceIte, RAMInput.totalWords_eq, encodeTestInst_eq,
        encodeDBQuery_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
        show (3 : ℕ) < 4 by decide, show ¬ (4 : ℕ) < 4 by decide, show (0 : ℕ) < 3 by decide,
        show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, show ¬ (3 : ℕ) < 3 by decide,
        htl, hl0, hl1, hl2]
      omega
  have hmax2 : inp₂.maxWord ≤ B := by
    apply Finset.sup_le; intro b hb; apply Finset.sup_le; intro a ha
    have hread_eq : inp₂.data b a = inp₂.read b a := by
      simp only [RAMInput.read_eq, Finset.mem_range.mp hb, Finset.mem_range.mp ha, and_self,
        ↓reduceIte]
    rw [hread_eq]
    by_cases hb0 : b = 0
    · subst hb0; rw [hread2_lt3 0 (by decide)]
      by_cases ha0 : a = 0
      · subst ha0; rw [hspecD'.2.2.2.1, hD'_N]; exact hN2_B
      · by_cases ha1 : a = 1
        · subst ha1; rw [hspecD'.2.2.2.2.1, hK'_eq]; exact hK'_B
        · by_cases ha2 : a = 2
          · subst ha2; rw [hspecD'.2.2.2.2.2.1]; exact hcurF_B
          · rw [hread_zero 0 a (by omega)]; exact Nat.zero_le _
    · by_cases hb1 : b = 1
      · subst hb1; rw [hread2_lt3 1 (by decide)]
        by_cases ha' : a ≤ (N + 2) * K'
        · have hle := hmonoD' a ((N + 2) * K') ha' le_rfl
          have hend : (encodeAdjGraph D'.toAdjSigmaGraph).read 1 ((N + 2) * K') = curF := by
            have := hspecD'.2.2.2.2.2.2.2.1
            rw [← hD'_N, ← hK'_eq]; exact this
          rw [hend] at hle; exact hle.trans hcurF_B
        · rw [hread_zero 1 a (by omega)]; exact Nat.zero_le _
      · by_cases hb2 : b = 2
        · subst hb2; rw [hread2_lt3 2 (by decide)]
          by_cases ha' : a < curF
          · have hlt := hspecD'.2.2.2.2.2.2.2.2.2.1 a ha'; rw [hD'_N] at hlt
            exact (Nat.le_of_lt hlt).trans hN2_B
          · rw [hread_zero 2 a (by omega)]; exact Nat.zero_le _
        · by_cases hb3 : b = 3
          · subst hb3
            have h3 : inp₂.read 3 a = (wrapHashRE q).toPrefixTokens.getD a 0 := by
              cases hbtc : isBTC
              · simp [inp₂, hbtc, read_encodeDBQuery_3]
              · simp [inp₂, hbtc, encodeTestInst_read_lt4, read_encodeDBQuery_3]
            rw [h3, hwtK]
            by_cases ha0 : a = 0
            · subst ha0; simp only [List.getD_cons_zero, List.cons_append]; exact hK2_B
            · by_cases ha1 : a = 1
              · subst ha1; simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
                exact (Nat.le_add_right K 2).trans hK2_B
              · by_cases ha2 : a = 2
                · subst ha2; simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
                  exact hK2_B
                · by_cases hmid : a < L + 3
                  · have hlt : a < ([K + 2, K, K + 2] ++
                        q.toPrefixTokens.map (fun t ↦ if K ≤ t then t + 1 else t) ++ [K]).length :=
                      by simp [hL_len]; omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
                      List.getElem_append_left (by simp [hL_len]; omega),
                      List.getElem_append_right (by simp; omega)]
                    simp only [List.length_cons, List.length_nil,
                      show (0 + 1 + 1 + 1 : ℕ) = 3 by decide, List.getElem_map]
                    have hle : q.toPrefixTokens[a - 3]'(by omega) ≤ K + 3 := by
                      have h := htok_le (a - 3)
                      rwa [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by omega : a - 3 < q.toPrefixTokens.length),
                        Option.getD_some] at h
                    dsimp only [K] at hle hB_K; split_ifs <;> omega
                  · by_cases hend : a = L + 3
                    · subst hend
                      have hlen_m : ([K + 2, K, K + 2] ++
                          q.toPrefixTokens.map (fun t ↦ if K ≤ t then t + 1 else t)).length =
                          L + 3 := by simp [hL_len]
                      rw [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by rw [List.length_append, hlen_m]; simp),
                        Option.getD_some, List.getElem_append_right (by omega)]
                      simp only [hlen_m, Nat.sub_self, List.getElem_singleton]
                      exact (Nat.le_add_right K 2).trans hK2_B
                    · rw [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_none (by simp [hL_len]; omega)]
                      exact Nat.zero_le _
          · cases hbtc : isBTC
            · have : b < 4 := by
                simpa [inp₂, hbtc, encodeDBQuery_eq] using Finset.mem_range.mp hb
              omega
            · have hb4 : b = 4 := by
                have : b < 5 := by
                  simpa [inp₂, hbtc, encodeTestInst_eq] using Finset.mem_range.mp hb
                omega
              subst hb4; simp only [inp₂, hbtc, ↓reduceIte, encodeTestInst_read_4]
              split_ifs <;> first | exact hN_B | exact hN1_B | exact Nat.zero_le _
  have hnb : inp₂.numBanks ≤ 5 := by
    dsimp only [inp₂]; cases isBTC <;> simp [encodeDBQuery_eq, encodeTestInst_eq]
  change inp₂.baseBound + 2 ≤ Z ^ 4
  simp only [RAMInput.baseBound_eq]; omega
private theorem wrapHashPrep_phase4_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) (st3s : RAMState)
    (h3_0 : st3s.regs 0 = D.numVerts)
    (h3_1 : st3s.regs 1 = Fintype.card Sym + 1)
    (h3_3 : st3s.regs 3 = q.nodeCount)
    (h3_4 : st3s.regs 4 = Fintype.card Sym + 2)
    (h3_5 : st3s.regs 5 = (wrapHashTargetDB isBTC D u₀ v₀).toGraphDB.edges.card)
    (h3_r30 : ∀ r ≥ 30, st3s.regs r = 0)
    (h3_m13 : ∀ a, st3s.mem 13 a = 0) :
    let inp₁ := wrapHashInput isBTC D q u₀ v₀
    let c4 : List RAMProg :=
      [ .store (.lit 13) (.lit 0) (.binOp .add (.reg 1) (.lit 2))
      , .store (.lit 13) (.lit 1) (.reg 1)
      , .store (.lit 13) (.lit 2) (.binOp .add (.reg 1) (.lit 2))
      , .forRange 22 (.reg 3) wrapHashTokBody
      , .store (.lit 13) (.binOp .add (.reg 3) (.lit 3)) (.reg 1) ]
    let (st4b, s4', m4') := (RAMProg.seqList c4).exec inp₁ st3s
    st4b.regs 0 = D.numVerts ∧ st4b.regs 1 = Fintype.card Sym + 1 ∧
    st4b.regs 3 = q.nodeCount ∧ st4b.regs 4 = Fintype.card Sym + 2 ∧
    st4b.regs 5 = (wrapHashTargetDB isBTC D u₀ v₀).toGraphDB.edges.card ∧
    (∀ r ≥ 30, st4b.regs r = 0) ∧
    (∀ b, b ≠ 13 → ∀ a, st4b.mem b a = st3s.mem b a) ∧
    (∀ a, st4b.mem 13 a = (wrapHashRE q).toPrefixTokens.getD a 0) ∧
    s4' ≤ 10 * q.nodeCount + 8 ∧ m4' ≤ wrapHashWordBound isBTC D q u₀ v₀ := by
  set inp₁ := wrapHashInput isBTC D q u₀ v₀
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set K' := K + 1
  set curF := (wrapHashTargetDB isBTC D u₀ v₀).toGraphDB.edges.card
  set B := wrapHashWordBound isBTC D q u₀ v₀
  have hL_len : q.toPrefixTokens.length = L := RE.length_toPrefixTokens q
  have hr_3 : ∀ i, inp₁.read 3 i = q.toPrefixTokens.getD i 0 := by
    intro i; cases isBTC
    · simp only [inp₁, wrapHashInput_eq, Bool.false_eq_true, ↓reduceIte]
      rw [encodeTestInst_read_lt4 D q u₀ v₀ 3 (by omega), read_encodeDBQuery_3]
    · simp only [inp₁, wrapHashInput_eq, ↓reduceIte, read_encodeDBQuery_3]
  have hB_K : K + 4 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hB_L : L + 4 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hB_30 : 30 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set st4a := (((st3s.setMem 13 0 (K + 2)).setMem 13 1 K).setMem 13 2 (K + 2))
  let TokInv : ℕ → RAMState → Prop := fun k s ↦
    s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 3 = L ∧ s.regs 4 = K' ∧ s.regs 5 = curF ∧
    (∀ r ≥ 30, s.regs r = 0) ∧
    (∀ b, b ≠ 13 → ∀ a, s.mem b a = st3s.mem b a) ∧
    s.mem 13 0 = K + 2 ∧ s.mem 13 1 = K ∧ s.mem 13 2 = K + 2 ∧
    (∀ i < k, s.mem 13 (i + 3) =
      (fun t ↦ if K ≤ t then t + 1 else t) (q.toPrefixTokens.getD i 0)) ∧
    (∀ a ≥ k + 3, s.mem 13 a = 0)
  have htok_le : ∀ i, q.toPrefixTokens.getD i 0 ≤ K + 3 := fun i ↦ by
    by_cases hi : i < q.toPrefixTokens.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have := toPrefixTokens_le_card_add_three q _ (List.getElem_mem hi); omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hP4 := RAMProg.execFor_inv 22 (wrapHashTokBody.exec inp₁) L TokInv (fun _ ↦ 9) B
    (fun i hi s hs ↦ by
      rcases hs with ⟨a0, a1, a3, a4, a5, ar30, amoth, am0, am1, am2, amk, amz⟩
      have htv : inp₁.read 3 i = q.toPrefixTokens.getD i 0 := hr_3 i
      have htv_le : q.toPrefixTokens.getD i 0 ≤ K + 3 := htok_le i
      have hi_B : i ≤ B := Nat.le_trans (by omega) hB_L
      have hi3_B : i + 3 ≤ B := Nat.le_trans (by omega) hB_L
      have hK_B : K ≤ B := Nat.le_trans (by omega) hB_K
      have htv_B : q.toPrefixTokens.getD i 0 ≤ B := Nat.le_trans (by omega) hB_K
      have htv1_B : q.toPrefixTokens.getD i 0 + 1 ≤ B := Nat.le_trans (by omega) hB_K
      have h30_B : ∀ n ≤ 30, n ≤ B := fun _ hn ↦ hn.trans hB_30
      dsimp [-ne_eq, TokInv, wrapHashTokBody_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 22),
        RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 29), a1, htv]
      by_cases hle : K ≤ q.toPrefixTokens.getD i 0
      · simp only [hle, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
          RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 29), RAMState.setReg_regs_self]
        refine ⟨⟨by simp [a0], by simp [a1], by simp [a3], by simp [a4], by simp [a5],
          fun r hr ↦ by
            rw [RAMState.setReg_regs_ne _ (by omega), RAMState.setReg_regs_ne _ (by omega),
              RAMState.setReg_regs_ne _ (by omega)]; exact ar30 r hr,
          fun b hb a ↦ by simp [RAMState.setMem_eq, hb, amoth b hb a],
          by simp [RAMState.setMem_eq, am0], by simp [RAMState.setMem_eq, am1],
          by simp [RAMState.setMem_eq, am2],
          fun j hj ↦ ?_,
          fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ i + 3 by omega, amz a (by omega)]⟩,
          by omega, by
            repeat' first
              | apply max_le
              | exact hi_B | exact hi3_B | exact hK_B | exact htv_B | exact htv1_B
              | exact h30_B _ (by decide)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · simp [RAMState.setMem_eq, show j ≠ i by omega, amk j hlt]
        · simp only [RAMState.setMem_eq, true_and, ↓reduceIte, hle]
      · simp only [hle, ite_false, show ((0 : ℕ) ≠ 0) = False by decide,
          RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 29), RAMState.setReg_regs_self]
        refine ⟨⟨by simp [a0], by simp [a1], by simp [a3], by simp [a4], by simp [a5],
          fun r hr ↦ by
            rw [RAMState.setReg_regs_ne _ (by omega), RAMState.setReg_regs_ne _ (by omega)]
            exact ar30 r hr,
          fun b hb a ↦ by simp [RAMState.setMem_eq, hb, amoth b hb a],
          by simp [RAMState.setMem_eq, am0], by simp [RAMState.setMem_eq, am1],
          by simp [RAMState.setMem_eq, am2],
          fun j hj ↦ ?_,
          fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ i + 3 by omega, amz a (by omega)]⟩,
          by omega, by
            repeat' first
              | apply max_le
              | exact hi_B | exact hi3_B | exact hK_B | exact htv_B
              | exact h30_B _ (by decide)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · simp [RAMState.setMem_eq, show j ≠ i by omega, amk j hlt]
        · simp only [RAMState.setMem_eq, true_and, ↓reduceIte, hle])
    st4a ⟨by simpa [st4a] using h3_0, by simpa [st4a] using h3_1, by simpa [st4a] using h3_3,
      by simpa [st4a] using h3_4, by simpa [st4a] using h3_5,
      fun r hr ↦ by simpa [st4a] using h3_r30 r hr,
      fun b hb a ↦ by simp [st4a, RAMState.setMem_eq, hb],
      by simp [st4a, RAMState.setMem_eq], by simp [st4a, RAMState.setMem_eq],
      by simp [st4a, RAMState.setMem_eq], fun _ h ↦ by omega,
      fun a ha ↦ by
        simp only [st4a, RAMState.setMem_eq, show a ≠ 2 by omega, show a ≠ 1 by omega,
          show a ≠ 0 by omega, and_false, ↓reduceIte]
        exact h3_m13 a⟩
  rcases hrP4 : RAMProg.execFor 22 (wrapHashTokBody.exec inp₁) L 0 st4a with ⟨st4, s4, m4⟩
  rw [hrP4] at hP4; dsimp only at hP4
  rcases hP4 with ⟨⟨h4_0, h4_1, h4_3, h4_4, h4_5, h4_r30, h4_moth, h4_m0, h4_m1, h4_m2,
    h4_mk, h4_mz⟩, hs4, hm4⟩
  have hm4_le : m4 ≤ B := hm4.trans (max_le (by omega) le_rfl)
  have hs4_le : s4 ≤ 10 * L := by
    have : (Finset.range L).sum (fun _ ↦ 9) = 9 * L := by simp; ring
    omega
  set st4b := st4.setMem 13 (L + 3) K
  let c4a : List RAMProg :=
    [ .store (.lit 13) (.lit 0) (.binOp .add (.reg 1) (.lit 2))
    , .store (.lit 13) (.lit 1) (.reg 1)
    , .store (.lit 13) (.lit 2) (.binOp .add (.reg 1) (.lit 2)) ]
  let c4b : List RAMProg := [.forRange 22 (.reg 3) wrapHashTokBody]
  let c4c : List RAMProg := [.store (.lit 13) (.binOp .add (.reg 3) (.lit 3)) (.reg 1)]
  have hc4_exec : ∃ s m, (RAMProg.seqList (c4a ++ (c4b ++ c4c))).exec inp₁ st3s = (st4b, s, m) ∧
      s ≤ s4 + 8 ∧ m ≤ B := by
    rw [seqList_append_exec]
    have h4a : (RAMProg.seqList c4a).exec inp₁ st3s =
        (st4a, 5, max (max 13 (max 0 (max (K + 2) (max K 2))))
          (max (max 13 (max 1 K)) (max 13 (max 2 (max (K + 2) (max K 2)))))) := by
      dsimp [-ne_eq, c4a, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [h3_1]; rfl
    rw [h4a]; dsimp only; rw [seqList_append_exec]
    have hf1 : (RAMProg.seqList c4b).exec inp₁ st4a = (st4, 1 + s4, max L m4) := by
      dsimp [-ne_eq, c4b, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [show st4a.regs 3 = L from by simp [st4a, RAMState.setMem_regs, h3_3, L], hrP4]
    rw [hf1]; dsimp only
    dsimp [-ne_eq, c4c, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [h4_3, h4_1]
    have hK2_B : K + 2 ≤ B := by omega
    have hK_B : K ≤ B := by omega
    have hL3_B : L + 3 ≤ B := by omega
    have hL_B : L ≤ B := by omega
    have h30_B : ∀ c ≤ 30, c ≤ B := fun _ hc ↦ hc.trans hB_30
    refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
    repeat first
      | apply max_le | exact hm4_le | exact hK2_B | exact hK_B
      | exact hL3_B | exact hL_B | exact h30_B _ (by decide)
  rcases hc4_exec with ⟨s4', m4', h4e, hs4', hm4'⟩
  dsimp only [c4a, c4b, c4c, List.cons_append, List.nil_append] at h4e
  dsimp only; rw [h4e]; dsimp only
  refine ⟨h4_0, h4_1, h4_3, h4_4, h4_5, h4_r30, fun b hb a ↦ by
      simp only [st4b, RAMState.setMem_eq, hb, false_and, ↓reduceIte]; exact h4_moth b hb a,
    fun a ↦ ?_, by omega, hm4'⟩
  rw [wrapHashRE_toPrefixTokens q]
  by_cases h0 : a = 0
  · subst h0; simp [st4b, RAMState.setMem_eq, h4_m0, K]
  · by_cases h1 : a = 1
    · subst h1; simp [st4b, RAMState.setMem_eq, h4_m1, K]
    · by_cases h2 : a = 2
      · subst h2; simp [st4b, RAMState.setMem_eq, h4_m2, K]
      · by_cases hmid : a < L + 3
        · have hi : a - 3 < L := by omega
          have ha_eq : (a - 3) + 3 = a := by omega
          have hmem13 : st4b.mem 13 a = st4.mem 13 ((a - 3) + 3) := by
            simp [st4b, RAMState.setMem_eq, show a ≠ L + 3 by omega, ha_eq]
          rw [hmem13, h4_mk (a - 3) hi]
          have hlen_m : (q.toPrefixTokens.map fun t ↦ if K ≤ t then t + 1 else t).length = L := by
            simp [hL_len]
          have hlt_tot : a < ([K + 2, K, K + 2] ++
              q.toPrefixTokens.map (fun t ↦ if K ≤ t then t + 1 else t) ++ [K]).length := by
            simp [hlen_m]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : a - 3 < q.toPrefixTokens.length),
            List.getElem?_eq_getElem hlt_tot, Option.getD_some, Option.getD_some,
            List.getElem_append_left (by simp [hlen_m]; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil, List.getElem_map]
        · by_cases hend : a = L + 3
          · subst hend
            simp only [st4b, RAMState.setMem_eq, and_self, ↓reduceIte]
            have hlen_m : ([K + 2, K, K + 2] ++
                q.toPrefixTokens.map (fun t ↦ if K ≤ t then t + 1 else t)).length = L + 3 := by
              simp [hL_len]
            have hlt_end : L + 3 < ([K + 2, K, K + 2] ++
                q.toPrefixTokens.map (fun t ↦ if K ≤ t then t + 1 else t) ++ [K]).length := by
              rw [List.length_append, hlen_m, List.length_singleton]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_end,
              Option.getD_some, List.getElem_append_right (by omega)]
            simp
          · simp only [st4b, RAMState.setMem_eq, hend, and_false, ↓reduceIte, h4_mz a (by omega)]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hL_len]; omega)]; rfl
theorem wrapHashPrep_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (isBTC : Bool) (D : AdjGraphDB Sym) (q : RE Sym) (u₀ v₀ : ℕ) :
    let inp₁ : RAMInput := wrapHashInput isBTC D q u₀ v₀
    let D' : AdjGraphDB (Option Sym) := wrapHashTargetDB isBTC D u₀ v₀
    let inp₂ : RAMInput :=
      if isBTC then encodeTestInst (D', wrapHashRE q, D.numVerts, D.numVerts + 1)
      else encodeDBQuery (D', wrapHashRE q)
    let res := (wrapHashPrep isBTC).exec inp₁ .init
    (∀ r, res.1.regs (40 + r) = 0) ∧
    (∀ b a, 400 ≤ b → res.1.mem b a = 0) ∧
    (∀ b, res.1.regs (wrapHashLenReg isBTC b) = inp₂.bankLen b) ∧
    (∀ b a, res.1.mem (res.1.regs (wrapHashBankReg isBTC b)) a = inp₂.read b a) ∧
    (∀ b, res.1.regs (wrapHashBankReg isBTC b) < 400) ∧
    (∀ b, res.1.regs (wrapHashBankReg isBTC b) ≤ 20 + inp₂.baseBound) ∧
    res.2.1 ≤ 50 * D.numVerts * (Fintype.card Sym + 1) + 12 * D.toGraphDB.edges.card +
      10 * q.nodeCount + 40 * (Fintype.card Sym + 1) + 80 ∧
    res.2.2 ≤ (inp₁.baseBound + res.2.1 + 2) ^ 4 ∧
    inp₂.baseBound + 2 ≤ (inp₁.baseBound + res.2.1 + 2) ^ 4 := by
  set inp₁ := wrapHashInput isBTC D q u₀ v₀
  set D' := wrapHashTargetDB isBTC D u₀ v₀
  set inp₂ : RAMInput :=
    if isBTC then encodeTestInst (D', wrapHashRE q, D.numVerts, D.numVerts + 1)
    else encodeDBQuery (D', wrapHashRE q)
  set N := D.numVerts; set K := Fintype.card Sym + 1; set E := D.toGraphDB.edges.card
  set L := q.nodeCount; set K' := K + 1
  set uVal := if isBTC then 0 else u₀
  set vVal := if isBTC then 0 else v₀
  set flg := if isBTC then 1 else if u₀ < N ∧ v₀ < N then 1 else 0
  set B := wrapHashWordBound isBTC D q u₀ v₀
  have hK_pos : 0 < K := by omega
  have hK'_eq : Fintype.card (Option Sym) + 1 = K' := by simp [K', K, Fintype.card_option]
  have hD'_N : D'.numVerts = N + 2 := wrapHashTargetDB_numVerts isBTC D u₀ v₀
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hspecD' := encodeAdjGraph_spec D'.toAdjSigmaGraph
  have hL_len : q.toPrefixTokens.length = L := RE.length_toPrefixTokens q
  have hr_lt3 : ∀ b < 3, ∀ i, inp₁.read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i :=
    fun b hb i ↦ wrapHashInput_read_lt3 isBTC D q u₀ v₀ b hb i
  have hlen_3 : inp₁.bankLen 3 = L := by
    cases isBTC
    · simp [inp₁, wrapHashInput_eq, encodeTestInst_eq, encodeDBQuery_eq,
        hL_len]
    · simp [inp₁, wrapHashInput_eq, encodeDBQuery_eq, hL_len]
  have hr00 : inp₁.read 0 0 = N := by rw [hr_lt3 0 (by omega)]; exact hspecD.2.2.2.1
  have hr01 : inp₁.read 0 1 = K := by rw [hr_lt3 0 (by omega)]; exact hspecD.2.2.2.2.1
  have hr02 : inp₁.read 0 2 = E := by rw [hr_lt3 0 (by omega)]; exact hspecD.2.2.2.2.2.1
  have hB_off : (N + 2) * K' + 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB_E : E + 2 * N + 2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB_K : K + 4 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hB_L : L + 4 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hB_u : uVal ≤ B :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB_v : vVal ≤ B :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB_30 : 30 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN_le_off : N + 2 ≤ (N + 2) * K' := Nat.le_mul_of_pos_right _ (by omega)
  set st0 := ((((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 3 L).setReg
    4 K').setReg 5 0).setReg 6 uVal).setReg 7 vVal).setReg 8 flg
  have hst0_base : wrapHashBaseInv isBTC D q u₀ v₀ st0 := by
    refine ⟨by simp [st0, RAMState.setReg_eq, N], by simp [st0, RAMState.setReg_eq, K],
      by simp [st0, RAMState.setReg_eq, E], by simp [st0, RAMState.setReg_eq, L],
      by simp [st0, RAMState.setReg_eq, K', K], by simp [st0, RAMState.setReg_eq, uVal],
      by simp [st0, RAMState.setReg_eq, vVal], by simp [st0, RAMState.setReg_eq, flg, N],
      fun r hr ↦ by simp [st0, RAMState.setReg_eq, show r ≠ 8 by omega, show r ≠ 7 by omega,
        show r ≠ 6 by omega, show r ≠ 5 by omega, show r ≠ 4 by omega,
        show r ≠ 3 by omega, show r ≠ 2 by omega, show r ≠ 1 by omega,
        show r ≠ 0 by omega, RAMState.init_eq],
      fun _ _ _ _ ↦ rfl⟩
  have hst0_r5 : st0.regs 5 = 0 := by simp [st0, RAMState.setReg_eq]
  have hP1 := wrapHashPrep_phase1_spec isBTC D q u₀ v₀ st0 hst0_base hst0_r5
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  dsimp only at hP1
  rcases hrP1 : RAMProg.execFor 22 ((wrapHashOuterUBody isBTC).exec inp₁) N 0 st0 with ⟨st1, s1, m1⟩
  rw [show RAMProg.execFor 22 ((wrapHashOuterUBody isBTC).exec (wrapHashInput isBTC D q u₀ v₀))
    D.numVerts 0 st0 = (st1, s1, m1) from hrP1] at hP1; dsimp only at hP1
  rcases hP1 with ⟨h1Base, h1cur_E, h1blk, hs1_le, hm1_le⟩
  let c23 : List RAMProg :=
    [ .forRange 23 (.reg 1) wrapHashFillNBody
    , .store (.lit 11) (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 1)) (.reg 5)
    , wrapHashEmitSrcProg isBTC
    , .forRange 23 (.reg 4) wrapHashFillSinkBody
    , .store (.lit 11) (.binOp .mul (.binOp .add (.reg 0) (.lit 2)) (.reg 4)) (.reg 5)
    , .store (.lit 10) (.lit 0) (.binOp .add (.reg 0) (.lit 2))
    , .store (.lit 10) (.lit 1) (.reg 4)
    , .store (.lit 10) (.lit 2) (.reg 5) ]
  have hP23 := wrapHashPrep_phase23_spec isBTC D q u₀ v₀ st1 h1Base h1cur_E h1blk
  rcases hrP23 : (RAMProg.seqList c23).exec inp₁ st1 with ⟨st3s, s23, m23⟩
  dsimp only at hP23
  rw [show (RAMProg.seqList c23).exec inp₁ st1 = (st3s, s23, m23) from hrP23] at hP23
  dsimp only at hP23
  rcases hP23 with ⟨h3_0, h3_1, h3_3, h3_4, h3_5, h3_r30, h3_m10, h3_m11, h3_m12, h3_mo,
    hs23_le, hm23_le⟩
  set curF := D'.toGraphDB.edges.card
  have hcurF_le : curF ≤ E + 2 * N + 2 := wrapHashTargetDB_edges_card_le isBTC D u₀ v₀
  let c4 : List RAMProg :=
    [ .store (.lit 13) (.lit 0) (.binOp .add (.reg 1) (.lit 2))
    , .store (.lit 13) (.lit 1) (.reg 1)
    , .store (.lit 13) (.lit 2) (.binOp .add (.reg 1) (.lit 2))
    , .forRange 22 (.reg 3) wrapHashTokBody
    , .store (.lit 13) (.binOp .add (.reg 3) (.lit 3)) (.reg 1) ]
  have hP4 := wrapHashPrep_phase4_spec isBTC D q u₀ v₀ st3s h3_0 h3_1 h3_3 h3_4 h3_5 h3_r30
    (fun a ↦ h3_mo 13 (by decide) (by decide) (by decide) a)
  rcases hrP4 : (RAMProg.seqList c4).exec inp₁ st3s with ⟨st4b, s4', m4'⟩
  dsimp only at hP4
  rw [show (RAMProg.seqList c4).exec inp₁ st3s = (st4b, s4', m4') from hrP4] at hP4
  dsimp only at hP4
  rcases hP4 with ⟨h4_0, h4_1, h4_3, h4_4, h4_5, h4_r30, h4_moth, h4_m13, hs4'_le, hm4'_le⟩
  set st4c := if isBTC then (st4b.setMem 14 0 N).setMem 14 1 (N + 1) else st4b
  set stF := (((((((((((st4c.setReg 10 3).setReg 11 ((N + 2) * K' + 1)).setReg 12 curF).setReg
    13 (L + 4)).setReg 14 (if isBTC then 2 else 0)).setReg 15 0).setReg 16 10).setReg
    17 11).setReg 18 12).setReg 19 13).setReg 20 14).setReg 21 15
  have hFull : ∃ sTot mTot, (wrapHashPrep isBTC).exec inp₁ .init = (stF, sTot, mTot) ∧
      sTot ≤ s1 + s23 + s4' + 37 ∧ mTot ≤ B := by
    let c0 : List RAMProg :=
      [ .readIn 0 0 (.lit 0), .readIn 1 0 (.lit 1), .readIn 2 0 (.lit 2), .assign 3 (.inLen 3)
      , .assign 4 (.binOp .add (.reg 1) (.lit 1)), .assign 5 (.lit 0)
      , if isBTC then .assign 6 (.lit 0) else .readIn 6 4 (.lit 0)
      , if isBTC then .assign 7 (.lit 0) else .readIn 7 4 (.lit 1)
      , if isBTC then .assign 8 (.lit 1)
        else .assign 8 (.binOp .mul (.binOp .lt (.reg 6) (.reg 0)) (.binOp .lt (.reg 7) (.reg 0))) ]
    let c1 : List RAMProg := [.forRange 22 (.reg 0) (wrapHashOuterUBody isBTC)]
    let c5 : List RAMProg :=
      [ if isBTC then
          RAMProg.seqList [.store (.lit 14) (.lit 0) (.reg 0),
            .store (.lit 14) (.lit 1) (.binOp .add (.reg 0) (.lit 1))]
        else .skip
      , .assign 10 (.lit 3)
      , .assign 11 (.binOp .add (.binOp .mul (.binOp .add (.reg 0) (.lit 2)) (.reg 4)) (.lit 1))
      , .assign 12 (.reg 5), .assign 13 (.binOp .add (.reg 3) (.lit 4))
      , .assign 14 (.lit (if isBTC then 2 else 0)), .assign 15 (.lit 0)
      , .assign 16 (.lit 10), .assign 17 (.lit 11), .assign 18 (.lit 12)
      , .assign 19 (.lit 13), .assign 20 (.lit 14), .assign 21 (.lit 15) ]
    have hsplit : wrapHashPrep isBTC = RAMProg.seqList (c0 ++ (c1 ++ (c23 ++ (c4 ++ c5)))) := by
      cases isBTC <;> rfl
    have hc0 : ∃ s m, (RAMProg.seqList c0).exec inp₁ .init = (st0, s, m) ∧ s ≤ 13 ∧ m ≤ B := by
      let c0a : List RAMProg :=
        [ .readIn 0 0 (.lit 0), .readIn 1 0 (.lit 1), .readIn 2 0 (.lit 2), .assign 3 (.inLen 3)
        , .assign 4 (.binOp .add (.reg 1) (.lit 1)), .assign 5 (.lit 0) ]
      let c0b : List RAMProg :=
        [ if isBTC then .assign 6 (.lit 0) else .readIn 6 4 (.lit 0)
        , if isBTC then .assign 7 (.lit 0) else .readIn 7 4 (.lit 1)
        , if isBTC then .assign 8 (.lit 1)
          else .assign 8 (.binOp .mul (.binOp .lt (.reg 6) (.reg 0))
            (.binOp .lt (.reg 7) (.reg 0))) ]
      set st0a := (((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 3 L).setReg
        4 K').setReg 5 0
      have hc0_app : (RAMProg.seqList c0).exec inp₁ .init =
          (RAMProg.seqList (c0a ++ c0b)).exec inp₁ .init := rfl
      rw [hc0_app, seqList_append_exec]
      have hN_B : N ≤ B := by clear * - hN_le_off hB_off; omega
      have hK_B : K ≤ B := by clear * - hB_K; omega
      have hK'_B : K' ≤ B := by clear * - hB_K; dsimp only [K']; omega
      have hE_B : E ≤ B := by clear * - hB_E; omega
      have hL_B : L ≤ B := by clear * - hB_L; omega
      have hc_B : ∀ c ≤ 30, c ≤ B := fun _ hc ↦ hc.trans hB_30
      have ha : ∃ s m, (RAMProg.seqList c0a).exec inp₁ .init = (st0a, s, m) ∧ s ≤ 7 ∧ m ≤ B := by
        simp only [c0a, RAMProg.seqList_singleton,
          RAMProg.seqList_cons_cons, RAMProg.exec_assign,
          RAMProg.exec_readIn, RAMProg.exec_seq,
          RAMExpr.eval_lit,
          RAMExpr.eval_reg, RAMExpr.eval_inLen, RAMExpr.eval_binOp, RAMExpr.ops_lit,
          RAMExpr.ops_reg, RAMExpr.ops_inLen, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
          RAMExpr.maxVal_reg, RAMExpr.maxVal_inLen, RAMExpr.maxVal_binOp, RAMBinOp.eval_def,
          hr00, hr01, hr02, hlen_3, RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2), RAMState.setReg_regs_self]
        refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
        repeat' first
          | apply max_le | exact hN_B | exact hK_B | exact hK'_B | exact hE_B
          | exact hL_B | exact hc_B _ (by decide)
      rcases ha with ⟨sa, ma, hra, hsa, hma⟩
      rw [hra]; dsimp only
      have hst0a0 : st0a.regs 0 = N := by
        simp only [st0a, RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 5),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1), RAMState.setReg_regs_self]
      cases hbtc : isBTC
      · have hr40 : inp₁.read 4 0 = u₀ := by
          simp [inp₁, wrapHashInput_eq, hbtc, encodeTestInst_read_4]
        have hr41 : inp₁.read 4 1 = v₀ := by
          simp [inp₁, wrapHashInput_eq, hbtc, encodeTestInst_read_4]
        simp only [c0b, hbtc, Bool.false_eq_true, ↓reduceIte,
          RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
          RAMProg.exec_assign, RAMProg.exec_readIn,
          RAMProg.exec_seq,
          RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.eval_binOp,
          RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
          RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
          RAMBinOp.eval_def, hr40, hr41, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 6),
          RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7), hst0a0]
        have hflg' : (if u₀ < N then 1 else 0) * (if v₀ < N then 1 else 0) = flg := by
          simp only [flg, hbtc, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : u₀ < N <;> by_cases h2 : v₀ < N <;> simp [h1, h2]
        rw [hflg']
        have hu' : u₀ ≤ B := by simpa [uVal, hbtc] using hB_u
        have hv' : v₀ ≤ B := by simpa [vVal, hbtc] using hB_v
        have hst0_eq : ((st0a.setReg 6 u₀).setReg 7 v₀).setReg 8 flg = st0 := by
          simp [st0, st0a, uVal, vVal, hbtc, K']
        rw [hst0_eq]
        have hflg_B : flg ≤ B := (by dsimp only [flg]; split_ifs <;> omega : flg ≤ 30).trans hB_30
        refine ⟨_, _, rfl, by omega, max_le hma ?_⟩
        by_cases h1 : u₀ < N <;> by_cases h2 : v₀ < N <;> simp only [h1, h2, ↓reduceIte] <;>
          repeat' first
            | apply max_le | exact hu' | exact hv' | exact hN_B | exact hflg_B
            | exact hc_B _ (by decide)
      · simp only [c0b, hbtc, ↓reduceIte, RAMProg.seqList_singleton,
          RAMProg.seqList_cons_cons, RAMProg.exec_assign,
          RAMProg.exec_seq,
          RAMExpr.eval_lit,
          RAMExpr.ops_lit,
          RAMExpr.maxVal_lit]
        have hst0_eq : ((st0a.setReg 6 0).setReg 7 0).setReg 8 1 = st0 := by
          simp [st0, st0a, uVal, vVal, flg, hbtc, K']
        rw [hst0_eq]
        refine ⟨_, _, rfl, by omega, max_le hma ?_⟩
        repeat' first | apply max_le | exact hc_B _ (by decide)
    have hc1 : (RAMProg.seqList c1).exec inp₁ st0 = (st1, 1 + s1, max N m1) := by
      dsimp [-ne_eq, c1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hst0_base.1, hrP1]
    have hc5 : ∃ s m, (RAMProg.seqList c5).exec inp₁ st4b = (stF, s, m) ∧
        s ≤ 20 ∧ m ≤ B := by
      let c5a : List RAMProg :=
        [ if isBTC then
            RAMProg.seqList [.store (.lit 14) (.lit 0) (.reg 0),
              .store (.lit 14) (.lit 1) (.binOp .add (.reg 0) (.lit 1))]
          else .skip ]
      let c5b : List RAMProg :=
        [ .assign 10 (.lit 3)
        , .assign 11 (.binOp .add (.binOp .mul (.binOp .add (.reg 0) (.lit 2)) (.reg 4)) (.lit 1))
        , .assign 12 (.reg 5), .assign 13 (.binOp .add (.reg 3) (.lit 4))
        , .assign 14 (.lit (if isBTC then 2 else 0)), .assign 15 (.lit 0)
        , .assign 16 (.lit 10), .assign 17 (.lit 11), .assign 18 (.lit 12)
        , .assign 19 (.lit 13), .assign 20 (.lit 14), .assign 21 (.lit 15) ]
      have hmid : (RAMProg.seqList c5a).exec inp₁ st4b =
          (st4c, if isBTC then 3 else 0,
            if isBTC then max (max 14 (max 0 N)) (max 14 (max 1 (max (N + 1) (max N 1))))
            else 0) := by
        dsimp [-ne_eq, c5a]
        cases hbtc : isBTC
        · simp [hbtc, st4c]
        · simp only [↓reduceIte,
            RAMProg.exec_store, RAMProg.exec_seq,
            RAMExpr.eval_lit, RAMExpr.eval_reg,
            RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
            RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
            RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMState.setMem_regs,
            h4_0]
          refine Prod.ext (by simp [st4c, hbtc, N]) (Prod.ext rfl rfl)
      have hc5_split : (RAMProg.seqList c5).exec inp₁ st4b =
          (RAMProg.seqList (c5a ++ c5b)).exec inp₁ st4b := rfl
      rw [hc5_split, seqList_append_exec, hmid]; dsimp only
      dsimp [-ne_eq, c5b, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      have hc_r0 : st4c.regs 0 = N := by
        cases isBTC <;> simp [st4c, RAMState.setMem_regs, h4_0, N]
      have hc_r3 : st4c.regs 3 = L := by
        cases isBTC <;> simp [st4c, RAMState.setMem_regs, h4_3, L]
      have hc_r4 : st4c.regs 4 = K' := by
        cases isBTC <;> simp [st4c, RAMState.setMem_regs, h4_4, K', K]
      have hc_r5 : st4c.regs 5 = curF := by
        cases isBTC <;> simp [st4c, RAMState.setMem_regs, h4_5, curF, D']
      simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 10),
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 10),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 10),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 10),
        hc_r0, hc_r3, hc_r4, hc_r5]
      have hcurF_B : curF ≤ B := hcurF_le.trans hB_E
      have hN2K_B : (N + 2) * K' ≤ B := by clear * - hB_off; omega
      have hN2_B : N + 2 ≤ B := by clear * - hN_le_off hB_off; omega
      have hN1_B : N + 1 ≤ B := by clear * - hN2_B; omega
      have hN_B : N ≤ B := by clear * - hN2_B; omega
      have hK'_B : K' ≤ B := by clear * - hB_K; dsimp only [K']; omega
      have hL_B : L ≤ B := by clear * - hB_L; omega
      have hc_B : ∀ c ≤ 30, c ≤ B := fun _ hc ↦ hc.trans hB_30
      refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by split_ifs <;> omega, ?_⟩
      cases isBTC <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        repeat first
          | apply max_le | exact hB_off | exact hB_L | exact hcurF_B
          | exact hN2K_B | exact hN2_B | exact hN1_B | exact hN_B | exact hK'_B | exact hL_B
          | exact hc_B _ (by decide)
    rcases hc0 with ⟨s0, m0, h0e, hs0, hm0⟩
    rcases hc5 with ⟨s5', m5', h5e, hs5', hm5'⟩
    rw [hsplit, seqList_append_exec, h0e]; dsimp only
    rw [seqList_append_exec, hc1]; dsimp only
    rw [seqList_append_exec, hrP23]; dsimp only
    rw [seqList_append_exec, hrP4]; dsimp only
    rw [h5e]; dsimp only
    refine ⟨_, _, rfl, by omega, ?_⟩
    have hN_B : N ≤ B := by clear * - hN_le_off hB_off; omega
    repeat first
      | apply max_le | exact hm0 | exact hm1_le | exact hm23_le | exact hm4'_le
      | exact hm5' | exact hN_B
  rcases hFull with ⟨sTot, mTot, hFull_eq, hsTot_le, hmTot_le⟩
  dsimp only; rw [hFull_eq]; dsimp only
  have hsTot_bound : sTot ≤ 50 * N * K + 12 * E + 10 * L + 40 * K + 80 := by
    have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N hK_pos
    have hNK' : (N + 2) * K' = N * K + N + 2 * K + 2 := by dsimp only [K']; ring
    have h26 : 26 * N * K = 26 * (N * K) := mul_assoc _ _ _
    have h50 : 50 * N * K = 50 * (N * K) := mul_assoc _ _ _
    clear * - hs1_le hs23_le hs4'_le hsTot_le hN_le_NK hNK' h26 h50
    dsimp only [N, K, E, L] at hs1_le hs23_le hs4'_le hsTot_le hN_le_NK hNK' h26 h50 ⊢
    omega
  have hstF_mem : ∀ b a, stF.mem b a = st4c.mem b a := fun _ _ ↦ rfl
  have hstF_b10 : ∀ a, stF.mem 10 a = if a = 0 then N + 2 else if a = 1 then K'
      else if a = 2 then curF else 0 := fun a ↦ by
    rw [hstF_mem]
    have h4c : st4c.mem 10 a = st4b.mem 10 a := by cases isBTC <;> simp [st4c, RAMState.setMem_eq]
    rw [h4c, h4_moth 10 (by decide) a, h3_m10 a]
  have hstF_b11 : ∀ a, stF.mem 11 a =
      if a ≤ (N + 2) * K' then (encodeAdjGraph D'.toAdjSigmaGraph).read 1 a else 0 := fun a ↦ by
    rw [hstF_mem]
    have h4c : st4c.mem 11 a = st4b.mem 11 a := by cases isBTC <;> simp [st4c, RAMState.setMem_eq]
    rw [h4c, h4_moth 11 (by decide) a, h3_m11 a]
  have hstF_b12 : ∀ a, stF.mem 12 a =
      if a < curF then (encodeAdjGraph D'.toAdjSigmaGraph).read 2 a else 0 := fun a ↦ by
    rw [hstF_mem]
    have h4c : st4c.mem 12 a = st4b.mem 12 a := by cases isBTC <;> simp [st4c, RAMState.setMem_eq]
    rw [h4c, h4_moth 12 (by decide) a, h3_m12 a]
  have hstF_b13 : ∀ a, stF.mem 13 a = (wrapHashRE q).toPrefixTokens.getD a 0 := fun a ↦ by
    rw [hstF_mem]
    have h4c : st4c.mem 13 a = st4b.mem 13 a := by cases isBTC <;> simp [st4c, RAMState.setMem_eq]
    rw [h4c, h4_m13 a]
  have hstF_b14 : ∀ a, stF.mem 14 a =
      if isBTC then (if a = 0 then N else if a = 1 then N + 1 else 0) else 0 := fun a ↦ by
    rw [hstF_mem]
    have h4b14 : st4b.mem 14 a = 0 := by
      rw [h4_moth 14 (by decide) a]; exact h3_mo 14 (by decide) (by decide) (by decide) a
    cases hbtc : isBTC
    · simp [st4c, hbtc, h4b14]
    · simp only [st4c, hbtc, ↓reduceIte, RAMState.setMem_eq]
      by_cases h0 : a = 0
      · subst h0; simp
      · by_cases h1 : a = 1
        · subst h1; simp
        · simp [h0, h1, h4b14]
  have hstF_otherB : ∀ b a, 15 ≤ b → stF.mem b a = 0 := fun b a hb ↦ by
    rw [hstF_mem]
    have h4c : st4c.mem b a = st4b.mem b a := by
      cases isBTC <;> simp [st4c, RAMState.setMem_eq, show b ≠ 14 by omega]
    rw [h4c, h4_moth b (by omega) a]
    exact h3_mo b (by omega) (by omega) (by omega) a
  set Z := inp₁.baseBound + sTot + 2
  have hZ_ge : inp₁.baseBound + 2 ≤ Z := by dsimp only [Z]; omega
  have hZ4 : 4 ≤ Z := by have := inp₁.two_le_baseBound; omega
  have hN_bd : N ≤ inp₁.baseBound := by rw [← hr00]; exact inp₁.read_le_baseBound 0 0
  have hK_bd : K ≤ inp₁.baseBound := by rw [← hr01]; exact inp₁.read_le_baseBound 0 1
  have hE_bd : E ≤ inp₁.baseBound := by rw [← hr02]; exact inp₁.read_le_baseBound 0 2
  have hL_bd : L ≤ inp₁.baseBound := by rw [← hlen_3]; exact inp₁.bankLen_le_baseBound 3
  have huV_bd : uVal ≤ inp₁.baseBound := by
    cases hbtc : isBTC
    · have : inp₁.read 4 0 = u₀ := by simp [inp₁, wrapHashInput_eq, hbtc, encodeTestInst_read_4]
      simpa [uVal, hbtc, ← this] using inp₁.read_le_baseBound 4 0
    · simp [uVal, hbtc]
  have hvV_bd : vVal ≤ inp₁.baseBound := by
    cases hbtc : isBTC
    · have : inp₁.read 4 1 = v₀ := by simp [inp₁, wrapHashInput_eq, hbtc, encodeTestInst_read_4]
      simpa [vVal, hbtc, ← this] using inp₁.read_le_baseBound 4 1
    · simp [vVal, hbtc]
  have hZ2_16 : 16 ≤ Z ^ 2 := by clear * - hZ4; nlinarith
  have hB_le2 : B ≤ 2 * Z ^ 2 := by
    have hK'_le : K' ≤ Z - 1 := by dsimp only [K']; clear * - hK_bd hZ_ge hZ4; omega
    have hN2_le : N + 2 ≤ Z := by clear * - hN_bd hZ_ge; omega
    have h1 : (N + 2) * K' + 1 ≤ Z ^ 2 := by
      have hNK_le : (N + 2) * K' ≤ (Z - 1) * Z := by
        calc (N + 2) * K' ≤ Z * (Z - 1) := Nat.mul_le_mul hN2_le hK'_le
          _ = (Z - 1) * Z := by ring
      have hsq : (Z - 1) * Z + Z = Z ^ 2 := by
        clear * - hZ4; cases hZ : Z with | zero => omega | succ z => simp [pow_two]; ring
      clear * - hNK_le hsq hZ4; omega
    have h4Z : 4 * Z ≤ Z ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_right Z hZ4
    have h2 : E + 2 * N + 2 ≤ 2 * Z ^ 2 := by clear * - hE_bd hN_bd hZ_ge h4Z hZ4; omega
    have h3 : K + 4 ≤ 2 * Z ^ 2 := by clear * - hK_bd hZ_ge h4Z hZ4; omega
    have h4 : L + 4 ≤ 2 * Z ^ 2 := by clear * - hL_bd hZ_ge h4Z hZ4; omega
    have h5 : uVal ≤ 2 * Z ^ 2 := by clear * - huV_bd hZ_ge h4Z hZ4; omega
    have h6 : vVal ≤ 2 * Z ^ 2 := by clear * - hvV_bd hZ_ge h4Z hZ4; omega
    have h7 : 30 ≤ 2 * Z ^ 2 := by clear * - hZ2_16; omega
    exact max_le (max_le (h1.trans (by omega)) h2)
      (max_le (max_le h3 h4) (max_le (max_le h5 h6) h7))
  have h5B : 5 * B + 2 ≤ Z ^ 4 := by
    have h16Z2 : 16 * Z ^ 2 ≤ Z ^ 4 := by
      calc 16 * Z ^ 2 ≤ Z ^ 2 * Z ^ 2 := Nat.mul_le_mul_right _ hZ2_16
        _ = Z ^ 4 := by ring
    clear * - hB_le2 h16Z2 hZ2_16; omega
  have hB_le_Z4 : B ≤ Z ^ 4 := by clear * - h5B; omega
  have hinp2_bd : inp₂.baseBound + 2 ≤ Z ^ 4 := wrapHashInput_baseBound_le isBTC D q u₀ v₀ Z h5B
  have hcard : D'.toSigmaGraph.edges.card = curF := rfl
  refine ⟨fun r ↦ ?_, fun b a hb ↦ hstF_otherB b a (by omega), fun b ↦ ?_, fun b a ↦ ?_,
    fun b ↦ ?_, fun b ↦ ?_, hsTot_bound, hmTot_le.trans hB_le_Z4, hinp2_bd⟩
  · simp only [stF, RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 21),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 20),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 19),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 18),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 17),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 16),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 15),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 14),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 13),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 12),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 11),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 10)]
    cases isBTC <;> simp only [st4c, Bool.false_eq_true, ↓reduceIte, RAMState.setMem_regs] <;>
      exact h4_r30 (40 + r) (by omega)
  · have htl : (wrapHashRE q).toPrefixTokens.length = L + 4 := by
      rw [RE.length_toPrefixTokens, wrapHashRE_nodeCount]
    dsimp only [wrapHashLenReg_eq]
    by_cases hb0 : b = 0
    · subst hb0
      have hst : stF.regs 10 = 3 := by simp [stF]
      simp only [↓reduceIte, hst]
      cases isBTC <;> simp [encodeDBQuery_eq, encodeTestInst_eq,
        encodeAdjGraph_eq]
    · by_cases hb1 : b = 1
      · subst hb1
        have hst : stF.regs 11 = (N + 2) * K' + 1 := by simp [stF]
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hst]
        have hlen1 := hspecD'.2.1; rw [hD'_N, hK'_eq] at hlen1
        cases isBTC <;> simp [encodeDBQuery_eq, encodeTestInst_eq] <;>
          simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using hlen1.symm
      · by_cases hb2 : b = 2
        · subst hb2
          have hst : stF.regs 12 = curF := by simp [stF]
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hst]
          have hlen2 := hspecD'.2.2.1; rw [hcard] at hlen2
          cases isBTC <;> simp [encodeDBQuery_eq, encodeTestInst_eq] <;>
            simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using hlen2.symm
        · by_cases hb3 : b = 3
          · subst hb3
            have hst : stF.regs 13 = L + 4 := by simp [stF]
            simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hst]
            cases isBTC <;> simp [encodeDBQuery_eq, encodeTestInst_eq, htl]
          · by_cases hb4 : isBTC = true ∧ b = 4
            · rcases hb4 with ⟨hbtc, rfl⟩
              have hst : stF.regs 14 = 2 := by simp [stF, hbtc]
              simp only [hb0, hb1, hb2, hb3, hbtc, and_self, ↓reduceIte, hst]
              simp [encodeTestInst_eq]
            · have hst : stF.regs 15 = 0 := by simp [stF]
              simp only [hb0, hb1, hb2, hb3, hb4, ↓reduceIte, hst]
              cases hbtc : isBTC
              · simp [encodeDBQuery_eq, RAMInput.bankLen_eq, show ¬ b < 4 by omega]
              · have hbne4 : b ≠ 4 := fun h4 ↦ hb4 ⟨hbtc, h4⟩
                simp [encodeTestInst_eq, RAMInput.bankLen_eq, show ¬ b < 5 by omega]
  · have hread2_lt3 : ∀ c < 3, ∀ x, inp₂.read c x = (encodeAdjGraph D'.toAdjSigmaGraph).read c x :=
      fun c hc x ↦ wrapHashInp2_read_lt3 isBTC D q u₀ v₀ c x hc
    dsimp only [wrapHashBankReg_eq]
    by_cases hb0 : b = 0
    · subst hb0
      have hst : stF.regs 16 = 10 := by simp [stF]
      simp only [↓reduceIte, hst]; rw [hstF_b10 a, hread2_lt3 0 (by decide)]
      by_cases ha0 : a = 0
      · subst ha0; simp [hspecD'.2.2.2.1, hD'_N]
      · by_cases ha1 : a = 1
        · subst ha1; simp [hspecD'.2.2.2.2.1, K', K]
        · by_cases ha2 : a = 2
          · subst ha2; simp [hspecD'.2.2.2.2.2.1, hcard]
          · simp [ha0, ha1, ha2, RAMInput.read_eq, encodeAdjGraph_eq, show ¬ a < 3 by omega]
    · by_cases hb1 : b = 1
      · subst hb1
        have hst : stF.regs 17 = 11 := by simp [stF]
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hst]
        rw [hstF_b11 a, hread2_lt3 1 (by decide)]
        by_cases ha : a ≤ (N + 2) * K'
        · simp only [ha, ↓reduceIte]
        · simp only [ha, ↓reduceIte]
          have hlen1 : (encodeAdjGraph D'.toAdjSigmaGraph).len 1 = (N + 2) * K' + 1 := by
            have h := hspecD'.2.1; rw [hD'_N, hK'_eq] at h
            simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using h
          simp only [RAMInput.read_eq,
            show ¬ a < (encodeAdjGraph D'.toAdjSigmaGraph).len 1 by omega, and_false, ↓reduceIte]
      · by_cases hb2 : b = 2
        · subst hb2
          have hst : stF.regs 18 = 12 := by simp [stF]
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hst]
          rw [hstF_b12 a, hread2_lt3 2 (by decide)]
          by_cases ha : a < curF
          · simp only [ha, ↓reduceIte]
          · simp only [ha, ↓reduceIte]
            have hlen2 : (encodeAdjGraph D'.toAdjSigmaGraph).len 2 = curF := by
              have h := hspecD'.2.2.1; rw [hcard] at h
              simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using h
            simp only [RAMInput.read_eq,
              show ¬ a < (encodeAdjGraph D'.toAdjSigmaGraph).len 2 by omega, and_false,
              ↓reduceIte]
        · by_cases hb3 : b = 3
          · subst hb3
            have hst : stF.regs 19 = 13 := by simp [stF]
            simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hst]; rw [hstF_b13 a]
            cases isBTC
            · simp [read_encodeDBQuery_3]
            · simp [encodeTestInst_read_lt4, read_encodeDBQuery_3]
          · by_cases hb4 : isBTC = true ∧ b = 4
            · rcases hb4 with ⟨hbtc, rfl⟩
              have hst : stF.regs 20 = 14 := by simp [stF]
              simp only [hb0, hb1, hb2, hb3, hbtc, and_self, ↓reduceIte, hst]; rw [hstF_b14 a]
              simp [hbtc, encodeTestInst_read_4, N]
            · have hst : stF.regs 21 = 15 := by simp [stF]
              simp only [hb0, hb1, hb2, hb3, hb4, ↓reduceIte, hst]; rw [hstF_otherB 15 a le_rfl]
              cases hbtc : isBTC
              · simp [encodeDBQuery_eq, RAMInput.read_eq, show ¬ b < 4 by omega]
              · have hbne4 : b ≠ 4 := fun h4 ↦ hb4 ⟨hbtc, h4⟩
                simp [encodeTestInst_eq, RAMInput.read_eq, show ¬ b < 5 by omega]
  · dsimp only [wrapHashBankReg_eq]; split_ifs <;> simp [stF]
  · have : stF.regs (wrapHashBankReg isBTC b) ≤ 15 := by
      dsimp only [wrapHashBankReg_eq]; split_ifs <;> simp [stF]
    omega
/-! ### 2. Lemma 5.1 (`Boole → Test`), Lemma 5.2 (`Test → Boole`), Theorem 5.3, Theorem 5.4 -/
/-- **Lemma 5.1** (`BooleToCheckReduction`): `O(|D| + |q|)` Word-RAM reduction from `RPQ-Boole`
over `Sym` to `RPQ-Test` over `Option Sym`, preserving size `|D'| = O(|D|)` and `|q'| = O(|q|)`. -/
theorem booleToCheckReduction {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (M : WordRAM)
    (hM : M.Decides (encodeTestInst (Sym := Option Sym)) rpqTestPred) :
    (booleToCheckWrap M).Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
    ∀ (D : AdjGraphDB Sym) (q : RE Sym),
      (booleToCheckDB D).toGraphDB.graph.size ≤ 3 * D.toGraphDB.graph.size + 2 ∧
      (wrapHashRE q).size = q.size + 8 ∧
      (booleToCheckWrap M).time (encodeDBQuery (D, q)) ≤
        3 * M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts, D.numVerts + 1)) +
          (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size + 10 * q.size +
          40 * (Fintype.card Sym + 1) + 82 := by
  have hmain : ∀ (D : AdjGraphDB Sym) (q : RE Sym),
      (booleToCheckWrap M).WordBounded (encodeDBQuery (D, q)) ∧
      ((booleToCheckWrap M).evalRaw (encodeDBQuery (D, q))).bankLen 0 = 1 ∧
      (((booleToCheckWrap M).evalRaw (encodeDBQuery (D, q))).read 0 0 = 1 ↔ rpqBoolePred (D, q)) ∧
      (booleToCheckDB D).toGraphDB.graph.size ≤ 3 * D.toGraphDB.graph.size + 2 ∧
      (wrapHashRE q).size = q.size + 8 ∧
      (booleToCheckWrap M).time (encodeDBQuery (D, q)) ≤
        3 * M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts, D.numVerts + 1)) +
          (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size + 10 * q.size +
          40 * (Fintype.card Sym + 1) + 82 := by
    intro D q
    have hp := wrapHashPrep_spec true D q 0 0
    simp only [wrapHashInput_eq, wrapHashTargetDB_eq, ↓reduceIte] at hp
    rcases hp with ⟨hreg, hmem, hlen, hdat, hblt, hbbd, hsP, hmP, hbd2⟩
    have hMinst := hM (booleToCheckDB D, wrapHashRE q, D.numVerts, D.numVerts + 1)
    have hcomp := WordRAM.composeReduce_spec (wrapHashPrep true) 40 39 (by omega)
      (wrapHashLenReg true) (wrapHashBankReg true)
      (fun b ↦ by dsimp only [wrapHashLenReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [wrapHashBankReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [wrapHashLenReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [wrapHashBankReg_eq]; split_ifs <;> omega)
      3 M (encodeDBQuery (D, q))
      (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts, D.numVerts + 1))
      hreg hmem hlen hdat hblt hbbd hMinst.1 hmP hbd2
    rcases hcomp with ⟨heval, htime, hwb⟩
    have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
      simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
        D.toGraphDB.graph.card_verts_le_size
    have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
      D.toGraphDB.graph.card_edges_le_size
    have hnc : q.nodeCount ≤ q.size := RE.nodeCount_le_size q
    have hNK : 50 * D.numVerts * (Fintype.card Sym + 1) ≤
        50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size := by
      calc 50 * D.numVerts * (Fintype.card Sym + 1)
          = 50 * (Fintype.card Sym + 1) * D.numVerts := by ring
        _ ≤ 50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size := Nat.mul_le_mul_left _ hv
    have hlin : 50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size + 12 * D.toGraphDB.graph.size =
        (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size := by ring
    refine ⟨hwb, by dsimp only [booleToCheckWrap_eq]; rw [heval]; exact hMinst.2.1,
      by dsimp only [booleToCheckWrap_eq]; rw [heval, hMinst.2.2, booleToCheck_semantic],
      (booleToCheckDB_size D).2, wrapHashRE_size q, ?_⟩
    dsimp only [booleToCheckWrap_eq] at htime ⊢
    clear * - htime hsP he hnc hNK hlin; omega
  exact ⟨fun ⟨D, q⟩ ↦ ⟨(hmain D q).1, (hmain D q).2.1, (hmain D q).2.2.1⟩,
    fun D q ↦ ⟨(hmain D q).2.2.2.1, (hmain D q).2.2.2.2.1, (hmain D q).2.2.2.2.2⟩⟩
private theorem checkToBooleReduction_inst {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (M : WordRAM) (hM : M.Decides (encodeDBQuery (Sym := Option Sym)) rpqBoolePred)
    (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ) :
    (checkToBooleWrap M).WordBounded (encodeTestInst (D, q, u, v)) ∧
    ((checkToBooleWrap M).evalRaw (encodeTestInst (D, q, u, v))).bankLen 0 = 1 ∧
    (((checkToBooleWrap M).evalRaw (encodeTestInst (D, q, u, v))).read 0 0 = 1 ↔
      rpqTestPred (D, q, u, v)) ∧
    (checkToBooleDB D u v).toGraphDB.graph.size ≤ D.toGraphDB.graph.size + 2 ∧
    (wrapHashRE q).size = q.size + 8 ∧
    (checkToBooleWrap M).time (encodeTestInst (D, q, u, v)) ≤
      3 * M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) +
        (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size + 10 * q.size +
        40 * (Fintype.card Sym + 1) + 82 := by
  have hp := wrapHashPrep_spec false D q u v
  simp only [wrapHashInput_eq, wrapHashTargetDB_eq, Bool.false_eq_true, ↓reduceIte] at hp
  rcases hp with ⟨hreg, hmem, hlen, hdat, hblt, hbbd, hsP, hmP, hbd2⟩
  have hMinst := hM (checkToBooleDB D u v, wrapHashRE q)
  have hcomp := WordRAM.composeReduce_spec (wrapHashPrep false) 40 39 (by omega)
    (wrapHashLenReg false) (wrapHashBankReg false)
    (fun b ↦ by dsimp only [wrapHashLenReg_eq]; split_ifs <;> omega)
    (fun b ↦ by dsimp only [wrapHashBankReg_eq]; split_ifs <;> omega)
    (fun b ↦ by dsimp only [wrapHashLenReg_eq]; split_ifs <;> omega)
    (fun b ↦ by dsimp only [wrapHashBankReg_eq]; split_ifs <;> omega)
    3 M (encodeTestInst (D, q, u, v))
    (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q))
    hreg hmem hlen hdat hblt hbbd hMinst.1 hmP hbd2
  rcases hcomp with ⟨heval, htime, hwb⟩
  have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
    simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
      D.toGraphDB.graph.card_verts_le_size
  have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
    D.toGraphDB.graph.card_edges_le_size
  have hnc : q.nodeCount ≤ q.size := RE.nodeCount_le_size q
  have hNK : 50 * D.numVerts * (Fintype.card Sym + 1) ≤
      50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size := by
    calc 50 * D.numVerts * (Fintype.card Sym + 1)
        = 50 * (Fintype.card Sym + 1) * D.numVerts := by ring
      _ ≤ 50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size := Nat.mul_le_mul_left _ hv
  have hlin : 50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size + 12 * D.toGraphDB.graph.size =
      (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size := by ring
  refine ⟨hwb, by dsimp only [checkToBooleWrap_eq]; rw [heval]; exact hMinst.2.1,
    by dsimp only [checkToBooleWrap_eq]; rw [heval, hMinst.2.2, checkToBoole_semantic],
    (checkToBooleDB_size D u v).2, wrapHashRE_size q, ?_⟩
  dsimp only [checkToBooleWrap_eq] at htime ⊢
  clear * - htime hsP he hnc hNK hlin; omega
/-- **Lemma 5.2** (`CheckToBooleReduction`): `O(|D| + |q|)` Word-RAM reduction from `RPQ-Test`
over `Sym` to `RPQ-Boole` over `Option Sym`, preserving size `|D'| = O(|D|)` and `|q'| = O(|q|)`. -/
theorem checkToBooleReduction {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (M : WordRAM)
    (hM : M.Decides (encodeDBQuery (Sym := Option Sym)) rpqBoolePred) :
    (checkToBooleWrap M).Decides (encodeTestInst (Sym := Sym)) rpqTestPred ∧
    ∀ (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ),
      (checkToBooleDB D u v).toGraphDB.graph.size ≤ D.toGraphDB.graph.size + 2 ∧
      (wrapHashRE q).size = q.size + 8 ∧
      (checkToBooleWrap M).time (encodeTestInst (D, q, u, v)) ≤
        3 * M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) +
          (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size + 10 * q.size +
          40 * (Fintype.card Sym + 1) + 82 :=
  ⟨fun ⟨D, q, u, v⟩ ↦
      let h := checkToBooleReduction_inst M hM D q u v; ⟨h.1, h.2.1, h.2.2.1⟩,
    fun D q u v ↦
      let h := checkToBooleReduction_inst M hM D q u v; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
/-- Admissible polynomial-growth complexity bound `f(n₁, n₂) = Ω(n₁ + n₂)` for Theorem 5.3:
monotone in both arguments, closed under linear rescaling `(3 a + 2, b + 8)`, and at least linear
in `a + b`. -/
@[expose] def PolyLinearBound (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → f a₁ b₁ ≤ f a₂ b₂) ∧
  (∃ c > 0, ∀ a b, f (3 * a + 2) (b + 8) ≤ c * max 1 (f a b)) ∧
  (∃ c > 0, ∀ a b : ℕ, (a : ℝ) + (b : ℝ) ≤ c * max 1 (f a b))
/-- **Theorem 5.3** (`CheckAndBooleEquivalentTheorem`): for any polynomial-growth bound
`f(n₁, n₂) = Ω(n₁ + n₂)`:
1. `RPQ-Test` is solvable in `O(f(|D|, |q|))` iff `RPQ-Boole` is solvable in `O(f(|D|, |q|))`.
2. If `RPQ-Witness` is solvable in `O(f(|D|, |q|))`, then so are `RPQ-Boole` and `RPQ-Test`. -/
theorem checkAndBooleEquivalentTheorem (f : ℕ → ℕ → ℝ) (hf : PolyLinearBound f) :
    ((∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
        ∃ M : WordRAM, M.Decides (encodeTestInst (Sym := Sym)) rpqTestPred ∧
          M.RunsInTime (encodeTestInst (Sym := Sym))
            (fun p ↦ f p.1.toGraphDB.graph.size p.2.1.size)) ↔
     (∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
        ∃ M : WordRAM, M.Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
          M.RunsInTime (encodeDBQuery (Sym := Sym))
            (fun p ↦ f p.1.toGraphDB.graph.size p.2.size))) ∧
    ((∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
        ∃ M : WordRAM, M.Computes (encodeDBQuery (Sym := Sym)) IsRPQWitnessOutput ∧
          M.RunsInTime (encodeDBQuery (Sym := Sym))
            (fun p ↦ f p.1.toGraphDB.graph.size p.2.size)) →
     (∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
        ∃ M : WordRAM, M.Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
          M.RunsInTime (encodeDBQuery (Sym := Sym))
            (fun p ↦ f p.1.toGraphDB.graph.size p.2.size)) ∧
     (∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
        ∃ M : WordRAM, M.Decides (encodeTestInst (Sym := Sym)) rpqTestPred ∧
          M.RunsInTime (encodeTestInst (Sym := Sym))
            (fun p ↦ f p.1.toGraphDB.graph.size p.2.1.size))) := by
  rcases hf with ⟨hmono, ⟨cs, hcs, hscale⟩, ⟨cl, hcl, hlin⟩⟩
  have heq : (∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
        ∃ M : WordRAM, M.Decides (encodeTestInst (Sym := Sym)) rpqTestPred ∧
          M.RunsInTime (encodeTestInst (Sym := Sym))
            (fun p ↦ f p.1.toGraphDB.graph.size p.2.1.size)) ↔
      (∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
        ∃ M : WordRAM, M.Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
          M.RunsInTime (encodeDBQuery (Sym := Sym))
            (fun p ↦ f p.1.toGraphDB.graph.size p.2.size)) := by
    constructor
    · intro hTest Sym _ _
      obtain ⟨M, hMdec, cM, hcM, hMtime⟩ := hTest (Option Sym)
      obtain ⟨hdec, hred⟩ := booleToCheckReduction (Sym := Sym) M hMdec
      refine ⟨booleToCheckWrap M, hdec,
        3 * cM * max 1 cs + ((50 * (Fintype.card Sym + 1) + 12 : ℕ) + 10 : ℝ) * cl +
          (40 * (Fintype.card Sym + 1) + 82 : ℕ), by positivity, fun ⟨D, q⟩ ↦ ?_⟩
      obtain ⟨hD', hq', htime⟩ := hred D q
      set Mf : ℝ := max 1 (f D.toGraphDB.graph.size q.size)
      have hge1 : (1 : ℝ) ≤ Mf := le_max_left _ _
      have hMt : (M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts,
          D.numVerts + 1)) : ℝ) ≤ cM * (max 1 cs * Mf) := by
        have h1 := hMtime (booleToCheckDB D, wrapHashRE q, D.numVerts, D.numVerts + 1)
        have hf_le : f (booleToCheckDB D).toGraphDB.graph.size (wrapHashRE q).size ≤ cs * Mf :=
          (hmono _ _ _ _ hD' (le_of_eq hq')).trans (hscale _ _)
        have h1_le : (1 : ℝ) ≤ max 1 cs * Mf := by
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ max 1 cs * Mf :=
              mul_le_mul (le_max_left _ _) hge1 (by positivity)
                (le_trans zero_le_one (le_max_left _ _))
        have hmax_le : max 1 (f (booleToCheckDB D).toGraphDB.graph.size (wrapHashRE q).size) ≤
            max 1 cs * Mf :=
          max_le h1_le
            (hf_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
        exact h1.trans (mul_le_mul_of_nonneg_left hmax_le (le_of_lt hcM))
      have hlin' : (D.toGraphDB.graph.size : ℝ) + (q.size : ℝ) ≤ cl * Mf :=
        hlin D.toGraphDB.graph.size q.size
      have htimeR : ((booleToCheckWrap M).time (encodeDBQuery (D, q)) : ℝ) ≤
          3 * (M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts,
            D.numVerts + 1)) : ℝ) +
          ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) * (D.toGraphDB.graph.size : ℝ) +
          10 * (q.size : ℝ) + ((40 * (Fintype.card Sym + 1) + 82 : ℕ) : ℝ) := by
        exact_mod_cast htime
      set A : ℝ := ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ)
      set B : ℝ := ((40 * (Fintype.card Sym + 1) + 82 : ℕ) : ℝ)
      have hA_nn : 0 ≤ A := by positivity
      have hB_nn : 0 ≤ B := by positivity
      have hD_nn : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by positivity
      have hq_nn : (0 : ℝ) ≤ (q.size : ℝ) := by positivity
      have hlinA : A * (D.toGraphDB.graph.size : ℝ) + 10 * (q.size : ℝ) ≤ (A + 10) * (cl * Mf) := by
        have h1 : A * (D.toGraphDB.graph.size : ℝ) ≤ (A + 10) * (D.toGraphDB.graph.size : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hD_nn
        have h2 : 10 * (q.size : ℝ) ≤ (A + 10) * (q.size : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hq_nn
        have h3 : A * (D.toGraphDB.graph.size : ℝ) + 10 * (q.size : ℝ) ≤
            (A + 10) * ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) := by linarith
        exact h3.trans (mul_le_mul_of_nonneg_left hlin' (by linarith))
      have hB_le : B ≤ B * Mf := by
        calc B = B * 1 := (mul_one B).symm
          _ ≤ B * Mf := mul_le_mul_of_nonneg_left hge1 hB_nn
      calc ((booleToCheckWrap M).time (encodeDBQuery (D, q)) : ℝ)
          ≤ 3 * (cM * (max 1 cs * Mf)) + (A + 10) * (cl * Mf) + B * Mf := by linarith
        _ = (3 * cM * max 1 cs + (A + 10) * cl + B) * Mf := by ring
    · intro hBoole Sym _ _
      obtain ⟨M, hMdec, cM, hcM, hMtime⟩ := hBoole (Option Sym)
      obtain ⟨hdec, hred⟩ := checkToBooleReduction (Sym := Sym) M hMdec
      refine ⟨checkToBooleWrap M, hdec,
        3 * cM * max 1 cs + ((50 * (Fintype.card Sym + 1) + 12 : ℕ) + 10 : ℝ) * cl +
          (40 * (Fintype.card Sym + 1) + 82 : ℕ), by positivity, fun ⟨D, q, u, v⟩ ↦ ?_⟩
      obtain ⟨hD', hq', htime⟩ := hred D q u v
      set Mf : ℝ := max 1 (f D.toGraphDB.graph.size q.size)
      have hge1 : (1 : ℝ) ≤ Mf := le_max_left _ _
      have hMt : (M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) : ℝ) ≤
          cM * (max 1 cs * Mf) := by
        have h1 := hMtime (checkToBooleDB D u v, wrapHashRE q)
        have hf_le : f (checkToBooleDB D u v).toGraphDB.graph.size (wrapHashRE q).size ≤
            cs * Mf :=
          (hmono _ _ _ _ (by omega) (le_of_eq hq')).trans (hscale _ _)
        have h1_le : (1 : ℝ) ≤ max 1 cs * Mf := by
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ max 1 cs * Mf :=
              mul_le_mul (le_max_left _ _) hge1 (by positivity)
                (le_trans zero_le_one (le_max_left _ _))
        have hmax_le : max 1 (f (checkToBooleDB D u v).toGraphDB.graph.size (wrapHashRE q).size) ≤
            max 1 cs * Mf :=
          max_le h1_le
            (hf_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
        exact h1.trans (mul_le_mul_of_nonneg_left hmax_le (le_of_lt hcM))
      have hlin' : (D.toGraphDB.graph.size : ℝ) + (q.size : ℝ) ≤ cl * Mf :=
        hlin D.toGraphDB.graph.size q.size
      have htimeR : ((checkToBooleWrap M).time (encodeTestInst (D, q, u, v)) : ℝ) ≤
          3 * (M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) : ℝ) +
          ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) * (D.toGraphDB.graph.size : ℝ) +
          10 * (q.size : ℝ) + ((40 * (Fintype.card Sym + 1) + 82 : ℕ) : ℝ) := by
        exact_mod_cast htime
      set A : ℝ := ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ)
      set B : ℝ := ((40 * (Fintype.card Sym + 1) + 82 : ℕ) : ℝ)
      have hA_nn : 0 ≤ A := by positivity
      have hB_nn : 0 ≤ B := by positivity
      have hD_nn : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by positivity
      have hq_nn : (0 : ℝ) ≤ (q.size : ℝ) := by positivity
      have hlinA : A * (D.toGraphDB.graph.size : ℝ) + 10 * (q.size : ℝ) ≤ (A + 10) * (cl * Mf) := by
        have h1 : A * (D.toGraphDB.graph.size : ℝ) ≤ (A + 10) * (D.toGraphDB.graph.size : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hD_nn
        have h2 : 10 * (q.size : ℝ) ≤ (A + 10) * (q.size : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hq_nn
        have h3 : A * (D.toGraphDB.graph.size : ℝ) + 10 * (q.size : ℝ) ≤
            (A + 10) * ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) := by linarith
        exact h3.trans (mul_le_mul_of_nonneg_left hlin' (by linarith))
      have hB_le : B ≤ B * Mf := by
        calc B = B * 1 := (mul_one B).symm
          _ ≤ B * Mf := mul_le_mul_of_nonneg_left hge1 hB_nn
      calc ((checkToBooleWrap M).time (encodeTestInst (D, q, u, v)) : ℝ)
          ≤ 3 * (cM * (max 1 cs * Mf)) + (A + 10) * (cl * Mf) + B * Mf := by linarith
        _ = (3 * cM * max 1 cs + (A + 10) * cl + B) * Mf := by ring
  refine ⟨heq, fun hWit ↦ ?_⟩
  have hBoole : ∀ (Sym : Type) [Fintype Sym] [DecidableEq Sym],
      ∃ M : WordRAM, M.Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
        M.RunsInTime (encodeDBQuery (Sym := Sym))
          (fun p ↦ f p.1.toGraphDB.graph.size p.2.size) := by
    intro Sym _ _
    obtain ⟨M, hMc, cM, hcM, hMt⟩ := hWit Sym
    obtain ⟨hdec, htb⟩ := booleOfWitnessWrap_spec (Sym := Sym) M hMc
    refine ⟨booleOfWitnessWrap M, hdec, cM + 1, by positivity, fun p ↦ ?_⟩
    have h1 : ((booleOfWitnessWrap M).time (encodeDBQuery p) : ℝ) ≤
        (M.time (encodeDBQuery p) : ℝ) + 1 := by exact_mod_cast htb p
    have h2 := hMt p
    have hge1 : (1 : ℝ) ≤ max 1 (f p.1.toGraphDB.graph.size p.2.size) := le_max_left _ _
    linarith
  exact ⟨hBoole, heq.mpr hBoole⟩
/-- `O(|D| |q|)` Word-RAM deciding `RPQ-Test`: guards empty databases `|V_D| = 0` in `O(1)` time
and otherwise delegates to `checkToBooleWrap rpqBooleRAM`. -/
@[expose] def rpqTestRAM : WordRAM where
  wExp := (checkToBooleWrap rpqBooleRAM).wExp
  hwExp := (checkToBooleWrap rpqBooleRAM).hwExp
  outBanks := 1
  outLenReg := fun _ ↦ (checkToBooleWrap rpqBooleRAM).outLenReg 0
  outBank := fun _ ↦ (checkToBooleWrap rpqBooleRAM).outBank 0
  prog := RAMProg.seq (.readIn 0 0 (.lit 0))
    (.ite (.reg 0)
      (RAMProg.seq (.assign 0 (.lit 0)) (checkToBooleWrap rpqBooleRAM).prog)
      (RAMProg.seq (.store (.lit ((checkToBooleWrap rpqBooleRAM).outBank 0)) (.lit 0) (.lit 0))
        (.assign ((checkToBooleWrap rpqBooleRAM).outLenReg 0) (.lit 1))))
theorem rpqTestRAM_spec (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    rpqTestRAM.Decides (encodeTestInst (Sym := Sym)) rpqTestPred ∧
    rpqTestRAM.RunsInTime (encodeTestInst (Sym := Sym))
      (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.1.size : ℝ)) := by
  have hB := rpqBooleRAM_spec (Option Sym)
  obtain ⟨hdec, hred⟩ := checkToBooleReduction (Sym := Sym) rpqBooleRAM hB.1
  rcases hB.2 with ⟨cB, hcB, hBtime⟩
  set M0 := checkToBooleWrap rpqBooleRAM
  have hreset : ∀ N, (RAMState.init.setReg 0 N).setReg 0 0 = RAMState.init := fun N ↦ by
    change RAMState.mk _ _ = RAMState.mk _ _
    congr 1; funext x; by_cases hx : x = 0 <;> simp [RAMState.setReg_eq, RAMState.init_eq, hx]
  have hread00 : ∀ (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ),
      (encodeTestInst (D, q, u, v)).read 0 0 = D.numVerts := fun D q u v ↦ by
    have h1 := wrapHashInput_read_lt3 false D q u v 0 (by decide) 0
    simp only [wrapHashInput_eq, Bool.false_eq_true, ↓reduceIte] at h1
    rw [h1]
    exact (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.2.1
  have hrun_pos : ∀ (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ), D.numVerts ≠ 0 →
      let inp := encodeTestInst (D, q, u, v)
      rpqTestRAM.runInit inp =
        let r := M0.runInit inp
        (r.1, 3 + r.2.1, max (max 0 D.numVerts) (max D.numVerts (max 0 r.2.2))) := by
    intro D q u v hN0
    set inp := encodeTestInst (D, q, u, v)
    have hr00 : inp.read 0 0 = D.numVerts := hread00 D q u v
    dsimp [-ne_eq, WordRAM.runInit_eq, rpqTestRAM, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    rw [hr00]
    simp only [RAMState.setReg_regs_self, ne_eq, hN0, not_false_eq_true, ↓reduceIte, hreset]
    rcases hp : (checkToBooleWrap rpqBooleRAM).prog.exec inp .init with ⟨stM, sM, mM⟩
    dsimp only [M0]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  have hrun_zero : ∀ (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ), D.numVerts = 0 →
      let inp := encodeTestInst (D, q, u, v)
      rpqTestRAM.runInit inp =
        (((RAMState.init.setMem (M0.outBank 0) 0 0).setReg (M0.outLenReg 0) 1),
          4, max (M0.outBank 0) 1) := by
    intro D q u v hN0
    set inp := encodeTestInst (D, q, u, v)
    have hr00 : inp.read 0 0 = 0 := by rw [hread00 D q u v, hN0]
    dsimp [-ne_eq, WordRAM.runInit_eq, rpqTestRAM, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    rw [hr00]
    have hz : RAMState.init.setReg 0 0 = RAMState.init := by
      change RAMState.mk _ _ = RAMState.mk _ _
      congr 1; funext x; by_cases hx : x = 0 <;> simp [RAMState.init_eq, hx]
    rw [hz]
    simp only [RAMState.init_eq, ne_self_iff_false, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl rfl)
  have hdec_test : rpqTestRAM.Decides (encodeTestInst (Sym := Sym)) rpqTestPred := by
    intro ⟨D, q, u, v⟩
    set inp := encodeTestInst (D, q, u, v)
    by_cases hN0 : D.numVerts = 0
    · have hr := hrun_zero D q u v hN0
      dsimp only at hr
      refine ⟨?_, ?_, ?_⟩
      · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hr]; dsimp only
        have hZ : 4 ≤ inp.baseBound + (1 + 4) + 2 := by have := inp.two_le_baseBound; omega
        have houtB : M0.outBank 0 = Nat.pair 20 0 := rfl
        have hpair : Nat.pair 20 0 ≤ 4 ^ 5 := by decide
        have hw : 5 ≤ rpqTestRAM.wExp := by decide
        have h1 : max (M0.outBank 0) 1 ≤ 4 ^ 5 := by rw [houtB]; exact max_le hpair (by omega)
        exact h1.trans ((Nat.pow_le_pow_left hZ 5).trans (Nat.pow_le_pow_right (by omega) hw))
      · dsimp only [WordRAM.evalRaw_eq, RAMInput.bankLen_eq]
        rw [hr]; dsimp only [rpqTestRAM, M0]
        simp only [Nat.zero_lt_one, ↓reduceIte, RAMState.setReg_regs_self]
      · dsimp only [WordRAM.evalRaw_eq, RAMInput.read_eq]
        rw [hr]; dsimp only [rpqTestRAM, M0]
        simp only [Nat.zero_lt_one, ↓reduceIte, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setMem_eq, and_self, zero_ne_one, false_iff]
        rw [rpqTestPred_iff, AdjGraphDB.mem_rpqEvalNat_iff]
        rintro ⟨hu, _⟩; dsimp only at hu; omega
    · have hr := hrun_pos D q u v hN0
      dsimp only at hr
      have hM0 := hdec (D, q, u, v)
      rcases hMrun : M0.runInit inp with ⟨stM, sM, mM⟩
      have heval_eq : rpqTestRAM.evalRaw inp = M0.evalRaw inp := by
        dsimp only [WordRAM.evalRaw_eq]
        rw [hr, hMrun]; rfl
      refine ⟨?_, by rw [heval_eq]; exact hM0.2.1, by rw [heval_eq]; exact hM0.2.2⟩
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hr, hMrun]; dsimp only
      have hw_eq : rpqTestRAM.wExp = M0.wExp := rfl
      rw [hw_eq]
      have hwb0 : mM ≤ (inp.baseBound + (1 + sM) + 2) ^ M0.wExp := by
        have h := hM0.1
        rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hMrun] at h
        exact h
      have hN_bd : D.numVerts ≤ inp.baseBound := by
        rw [← hread00 D q u v]; exact inp.read_le_baseBound 0 0
      set Z' := inp.baseBound + (1 + (3 + sM)) + 2
      have hmono : (inp.baseBound + (1 + sM) + 2) ^ M0.wExp ≤ Z' ^ M0.wExp :=
        Nat.pow_le_pow_left (by omega) _
      have hN_pow : D.numVerts ≤ Z' ^ M0.wExp := by
        have h1 : D.numVerts ≤ Z' := by omega
        exact h1.trans (Nat.le_self_pow (by have := M0.hwExp; omega) Z')
      exact max_le (max_le (Nat.zero_le _) hN_pow)
        (max_le hN_pow (max_le (Nat.zero_le _) (hwb0.trans hmono)))
  refine ⟨hdec_test, 81 * cB + (50 * (Fintype.card Sym + 1) + 12 : ℕ) +
      (40 * (Fintype.card Sym + 1) + 100 : ℕ), by positivity, fun ⟨D, q, u, v⟩ ↦ ?_⟩
  dsimp only
  by_cases hN0 : D.numVerts = 0
  · have ht : rpqTestRAM.time (encodeTestInst (D, q, u, v)) = 5 := by
      rw [WordRAM.time_eq, hrun_zero D q u v hN0]; rfl
    rw [ht]
    have hge1 : (1 : ℝ) ≤ max 1 ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) := le_max_left _ _
    have hc1 : (0 : ℝ) ≤ ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) := by positivity
    have hc2 : (100 : ℝ) ≤ ((40 * (Fintype.card Sym + 1) + 100 : ℕ) : ℝ) := by
      have : 100 ≤ 40 * (Fintype.card Sym + 1) + 100 := by omega
      exact_mod_cast this
    have hcoef : (5 : ℝ) ≤ 81 * cB + ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) +
        ((40 * (Fintype.card Sym + 1) + 100 : ℕ) : ℝ) := by linarith
    calc ((5 : ℕ) : ℝ) = 5 := by norm_num
      _ ≤ (81 * cB + ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) +
          ((40 * (Fintype.card Sym + 1) + 100 : ℕ) : ℝ)) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hge1 (by linarith)
  · have ht_eq : rpqTestRAM.time (encodeTestInst (D, q, u, v)) =
        M0.time (encodeTestInst (D, q, u, v)) + 3 := by
      rw [WordRAM.time_eq, WordRAM.time_eq, hrun_pos D q u v hN0]; dsimp only; omega
    obtain ⟨hD', hq', htime⟩ := hred D q u v
    have hBt := hBtime (checkToBooleDB D u v, wrapHashRE q)
    dsimp only at hBt
    have hD1 : 1 ≤ D.toGraphDB.graph.size := by
      have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
        simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
          D.toGraphDB.graph.card_verts_le_size
      omega
    have hq1 : 1 ≤ q.size := by cases q <;> simp <;> omega
    have hDq_prod : ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) *
        ((wrapHashRE q).size : ℝ) ≤
        27 * ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) := by
      have hnat : (checkToBooleDB D u v).toGraphDB.graph.size * (wrapHashRE q).size ≤
          27 * (D.toGraphDB.graph.size * q.size) := by
        calc (checkToBooleDB D u v).toGraphDB.graph.size * (wrapHashRE q).size
            ≤ (D.toGraphDB.graph.size + 2) * (q.size + 8) := Nat.mul_le_mul hD' (le_of_eq hq')
          _ ≤ (3 * D.toGraphDB.graph.size) * (9 * q.size) :=
            Nat.mul_le_mul (by omega) (by omega)
          _ = 27 * (D.toGraphDB.graph.size * q.size) := by ring
      exact_mod_cast hnat
    have hD_le_Dq : (D.toGraphDB.graph.size : ℝ) ≤
        (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right D.toGraphDB.graph.size hq1
    have hq_le_Dq : (q.size : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left q.size hD1
    set M_sz : ℝ := max 1 ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ))
    have hge1 : (1 : ℝ) ≤ M_sz := le_max_left _ _
    have hgeP : (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ) ≤ M_sz := le_max_right _ _
    have hmax_le : max 1 (((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) *
        ((wrapHashRE q).size : ℝ)) ≤ 27 * M_sz :=
      max_le (by linarith) (hDq_prod.trans (mul_le_mul_of_nonneg_left hgeP (by norm_num)))
    have htimeR : (rpqTestRAM.time (encodeTestInst (D, q, u, v)) : ℝ) ≤
        3 * (rpqBooleRAM.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) : ℝ) +
        ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) * (D.toGraphDB.graph.size : ℝ) +
        10 * (q.size : ℝ) + ((40 * (Fintype.card Sym + 1) + 85 : ℕ) : ℝ) := by
      exact_mod_cast (show rpqTestRAM.time (encodeTestInst (D, q, u, v)) ≤
        3 * rpqBooleRAM.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) +
          (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size + 10 * q.size +
          (40 * (Fintype.card Sym + 1) + 85) by dsimp only [M0] at ht_eq htime; omega)
    have h3B : 3 * (rpqBooleRAM.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) : ℝ) ≤
        81 * cB * M_sz := by
      have h1 := mul_le_mul_of_nonneg_left hBt (by norm_num : (0 : ℝ) ≤ 3)
      have h2 := mul_le_mul_of_nonneg_left hmax_le (by linarith : (0 : ℝ) ≤ 3 * cB)
      linarith
    have hC1 : ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) * (D.toGraphDB.graph.size : ℝ) ≤
        ((50 * (Fintype.card Sym + 1) + 12 : ℕ) : ℝ) * M_sz :=
      mul_le_mul_of_nonneg_left (hD_le_Dq.trans hgeP) (by positivity)
    have hC2 : 10 * (q.size : ℝ) + ((40 * (Fintype.card Sym + 1) + 85 : ℕ) : ℝ) ≤
        ((40 * (Fintype.card Sym + 1) + 100 : ℕ) : ℝ) * M_sz := by
      have hqM : 10 * (q.size : ℝ) ≤ 10 * M_sz :=
        mul_le_mul_of_nonneg_left (hq_le_Dq.trans hgeP) (by norm_num)
      have h85M : ((40 * (Fintype.card Sym + 1) + 85 : ℕ) : ℝ) ≤
          ((40 * (Fintype.card Sym + 1) + 85 : ℕ) : ℝ) * M_sz := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg _)
      have hC85 : ((40 * (Fintype.card Sym + 1) + 85 : ℕ) : ℝ) + 10 ≤
          ((40 * (Fintype.card Sym + 1) + 100 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 40 * (Fintype.card Sym + 1) + 85 + 10 ≤
          40 * (Fintype.card Sym + 1) + 100)
      have hsum := mul_le_mul_of_nonneg_right hC85 (by linarith : (0 : ℝ) ≤ M_sz)
      linarith
    linarith
/-- **Theorem 5.4** (`CCCheckUpperBoundsTheorem`): `RPQ-Test`, `RPQ-Boole`, and `RPQ-Witness` can
each be solved in `O(|D| |q|)` time on the Word-RAM. -/
theorem ccCheckUpperBoundsTheorem (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    (∃ M : WordRAM, M.Decides (encodeTestInst (Sym := Sym)) rpqTestPred ∧
      M.RunsInTime (encodeTestInst (Sym := Sym))
        (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.1.size : ℝ))) ∧
    (∃ M : WordRAM, M.Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
      M.RunsInTime (encodeDBQuery (Sym := Sym))
        (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ))) ∧
    (∃ M : WordRAM, M.Computes (encodeDBQuery (Sym := Sym)) IsRPQWitnessOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Sym))
        (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ))) :=
  ⟨⟨rpqTestRAM, rpqTestRAM_spec Sym⟩,
   ⟨rpqBooleRAM, rpqBooleRAM_spec Sym⟩,
   ⟨rpqWitnessRAM, rpqWitnessRAM_spec Sym⟩⟩
end
end Papers.arxiv_2101_01945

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

public import Papers.arxiv_2101_01945.RestrictedRPQBTRPQCore
public import Papers.arxiv_2101_01945.CSRHelpers

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.3: Basic Transitive RPQs (`BTRPQ`) — Theorem 7.8

Completes **Theorem 7.8 (`BTRPQTheorem`)** and the zero-preprocessing impossibility proof for
`BTRPQPlus`, building on `RestrictedRPQBTRPQCore`:
- `btrpqNextProg_spec` and `btrpqEnumRAM_spec`: per-step `O(max 1 Δ(D))` delay and semi-sortedness.
- **Theorem 7.8a (`btrpqStarTheorem`)** and **Theorem 7.8b (`btrpqTheorem`)**.
- **Zero-preprocessing impossibility for `BTRPQPlus` (`not_btrpqPlus_without_preproc`)**.
-/

namespace Papers.arxiv_2101_01945

public section

-- Verifies one `next` step of `btrpqEnumRAM`: either emits a new semi-sorted pair or halts.
private theorem btrpqNextProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (r : RE Sym) (isStar : Bool) (emitted : List (ℕ × ℕ)) (st : RAMState)
    (hInv : btrpqInv D r.symSet isStar emitted st) :
    let q := if isStar then RE.star r else .plus r
    let inp := encodeDBQuery (D, q)
    let res := btrpqNextProg.exec inp st
    (res.1.regs 9 = 0 ∨ res.1.regs 9 = 1) ∧
    (res.1.regs 9 = 0 →
      ∀ u v, (u, v) ∈ emitted ↔ btrpqReach D r.symSet isStar u v) ∧
    (res.1.regs 9 = 1 →
      let p := (res.1.regs 10, res.1.regs 11)
      btrpqInv D r.symSet isStar (emitted ++ [p]) res.1) ∧
    res.2.1 ≤ 2 * (Fintype.card Sym + 1) * (16 * D.toGraphDB.maxDegree + 14) + 30 ∧
    res.2.2 ≤ max (D.numVerts * (Fintype.card Sym + 1) + 1)
      (max D.toGraphDB.edges.card (max (Fintype.card Sym + 1) (max D.numVerts 10))) := by
  dsimp only
  set q := if isStar then RE.star r else .plus r
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set srcs := btrpqActiveSrcs D r.symSet isStar
  set B := max (N * K + 1) (max E (max K (max N 10)))
  have hB_NK : N * K + 1 ≤ B := le_max_left _ _
  have hB_E : E ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_K : K ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB_N : N ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB_10 : 10 ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hsrcs_len : srcs.length ≤ N := btrpqActiveSrcs_length_le D r.symSet isStar
  have hsrcs_sort : srcs.Pairwise (· < ·) := btrpqActiveSrcs_sorted D r.symSet isStar
  have ⟨hr0, hr1, hr2, hr3, hr4le, hr5_01, hAct, hSrcM, hVle, hNd, hPw, hPh0, hPh1⟩ := hInv
  have hseq : ∀ p₁ p₂ s, (RAMProg.seq p₁ p₂).exec inp s =
      let r1 := p₁.exec inp s; let r2 := p₂.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  -- Helper: given a state `sA` with `sA.regs 5 = 1` satisfying the phase-1 invariant, run part 2
  have hPart2 : ∀ (sA : RAMState),
      btrpqInv D r.symSet isStar emitted sA → sA.regs 5 = 1 →
      let p2 := RAMProg.ite (.reg 5)
        (RAMProg.seqList
          [ .assign 10 (.reg 6), .load 11 (.lit 3) (.reg 7)
          , .assign 7 (.binOp .add (.reg 7) (.lit 1)), .assign 9 (.lit 1)
          , btrpqExpandProg 11
          , .ite (.binOp .eq (.reg 7) (.reg 8))
              (RAMProg.seqList [.assign 5 (.lit 0), .assign 4 (.binOp .add (.reg 4) (.lit 1))])
              .skip ])
        .skip
      let r2 := p2.exec inp sA
      r2.1.regs 9 = 1 ∧
      btrpqInv D r.symSet isStar (emitted ++ [(r2.1.regs 10, r2.1.regs 11)]) r2.1 ∧
      r2.2.1 ≤ K * (16 * D.toGraphDB.maxDegree + 14) + 15 ∧
      r2.2.2 ≤ B := by
    intro sA hInvA hA5
    obtain ⟨hA0, hA1, hA2, hA3, hA4le, _, hAAct, hASrcM, hAVle, hANd, hAPw, _, hAPh1⟩ := hInvA
    obtain ⟨h4lt, hA6, h7lt8, h8leN, hQlt, hQvis, hQinj, hQreach, hVex, hExpDone, hSeed, hEmIff⟩ :=
      hAPh1 hA5
    set srcIdx := sA.regs 4
    set u := sA.regs 6
    set qH := sA.regs 7
    set qT := sA.regs 8
    set x := sA.mem 3 qH
    have h4lt' : srcIdx < srcs.length := h4lt
    have hx_lt : x < N := hQlt qH h7lt8
    have hu_lt : u < N := by
      rw [hA6]; exact btrpqActiveSrcs_lt D r.symSet isStar (List.getElem_mem _)
    have hs1_le_B : srcIdx + 1 ≤ B := by omega
    set sPre := (((sA.setReg 10 u).setReg 11 x).setReg 7 (qH + 1)).setReg 9 1
    have hExp := btrpqExpandProg_spec D q r.symSet 11 (by omega) (by decide) (by decide) (by decide)
      sPre srcIdx qT (by simp [sPre, hA1]) (by simp [sPre, srcIdx]) (by simp [sPre, qT])
      (by simp only [sPre, RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 9),
        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠
          7), RAMState.setReg_regs_self]; exact hx_lt)
      hAAct (fun v ↦ by simpa [sPre, hA5, srcIdx] using hAVle v) hVex hQlt hQvis hQinj h8leN
    dsimp only at hExp
    rcases hrE : (btrpqExpandProg 11).exec inp sPre with ⟨sE, sEs, mE⟩
    rw [show encodeDBQuery (D, q) = inp from rfl, hrE] at hExp; dsimp only at hExp
    obtain ⟨hEfr, hEfm, hEq0, hEqN, hEQpre, hEQlt, hEQvis, hEQinj, hEViff, hEVex, hEVle, hsE_le,
      hmE_le⟩ := hExp
    have hEQpre' : ∀ idx < qT, sE.mem 3 idx = sA.mem 3 idx := hEQpre
    set qT1 := sE.regs 8
    have hE0 : sE.regs 0 = N := (hEfr 0 (by omega) (by omega)).trans (by simp [sPre, hA0, N])
    have hE1 : sE.regs 1 = K := (hEfr 1 (by omega) (by omega)).trans (by simp [sPre, hA1, K])
    have hE2 : sE.regs 2 = (if isStar then 1 else 0) :=
      (hEfr 2 (by omega) (by omega)).trans (by simp [sPre, hA2])
    have hE3 : sE.regs 3 = srcs.length :=
      (hEfr 3 (by omega) (by omega)).trans (by simp [sPre, hA3, srcs])
    have hE4 : sE.regs 4 = srcIdx := (hEfr 4 (by omega) (by omega)).trans (by simp [sPre, srcIdx])
    have hE5 : sE.regs 5 = 1 := (hEfr 5 (by omega) (by omega)).trans (by simp [sPre, hA5])
    have hE6 : sE.regs 6 = u := (hEfr 6 (by omega) (by omega)).trans (by simp [sPre, u])
    have hE7 : sE.regs 7 = qH + 1 := (hEfr 7 (by omega) (by omega)).trans (by simp [sPre])
    have hE9 : sE.regs 9 = 1 := (hEfr 9 (by omega) (by omega)).trans (by simp [sPre])
    have hE10 : sE.regs 10 = u := (hEfr 10 (by omega) (by omega)).trans (by simp [sPre])
    have hE11 : sE.regs 11 = x := (hEfr 11 (by omega) (by omega)).trans (by simp [sPre])
    -- Key BFS invariants after expanding `x = Q[qH]`
    have hx_reach : btrpqReach D r.symSet isStar u x := hQreach qH h7lt8
    have hEQreach : ∀ idx < qT1, btrpqReach D r.symSet isStar u (sE.mem 3 idx) := by
      intro idx hidx
      have hv := (hEViff (sE.mem 3 idx) (hEQlt idx hidx)).mp (hEQvis idx hidx)
      rcases hv with hold | hedge
      · obtain ⟨j, hj, hjeq⟩ := hVex (sE.mem 3 idx) (hEQlt idx hidx) hold
        rw [← hjeq]; exact hQreach j hj
      · simp only [btrpqReach_iff] at hx_reach ⊢
        cases isStar
        · simp only [Bool.false_eq_true, ↓reduceIte] at hx_reach ⊢
          exact Relation.TransGen.tail hx_reach hedge
        · simp only [↓reduceIte] at hx_reach ⊢
          exact ⟨hx_reach.1, Relation.ReflTransGen.tail hx_reach.2 hedge⟩
    have hEExpDone : ∀ idx < qH + 1, ∀ w, D.hasSymEdge r.symSet (sE.mem 3 idx) w →
        sE.mem 2 w = srcIdx + 1 := by
      intro idx hidx w hw
      have hw_lt : w < N := hw.2.1
      rw [hEQpre' idx (by omega)] at hw
      by_cases hlt : idx < qH
      · exact (hEViff w hw_lt).mpr (Or.inl (hExpDone idx hlt w hw))
      · have heq : idx = qH := by omega
        subst heq; exact (hEViff w hw_lt).mpr (Or.inr hw)
    have hESeed : if isStar then sE.mem 2 u = srcIdx + 1
        else ∀ w, D.hasSymEdge r.symSet u w → sE.mem 2 w = srcIdx + 1 := by
      cases isStar
      · simp only [Bool.false_eq_true, ↓reduceIte] at hSeed ⊢
        intro w hw; exact (hEViff w hw.2.1).mpr (Or.inl (hSeed w hw))
      · simp only [↓reduceIte] at hSeed ⊢
        exact (hEViff u hu_lt).mpr (Or.inl hSeed)
    -- `(u, x)` is fresh and `≥` all previously emitted first coords
    have hux_not_mem : (u, x) ∉ emitted := by
      intro hmem
      rw [hEmIff u x] at hmem
      rcases hmem with ⟨i, hi, hiu, _⟩ | ⟨_, idx, hidx, hget⟩
      · have hlt_u : srcs[i]'(by omega) < srcs[srcIdx]'h4lt :=
          List.pairwise_iff_getElem.mp hsrcs_sort i srcIdx (by omega) h4lt hi
        have hu_eq : u = srcs[srcIdx]'h4lt := hA6
        rw [hiu, ← hu_eq] at hlt_u; omega
      · have := hQinj idx qH (by omega) h7lt8 hget; omega
    have hNd' : (emitted ++ [(u, x)]).Nodup := by
      rw [List.nodup_append]; exact ⟨hANd, List.nodup_singleton _, fun p hp q' hq' h_eq ↦ by
        rw [List.mem_singleton] at hq'; subst hq'; subst h_eq; exact hux_not_mem hp⟩
    have hPw' : (emitted ++ [(u, x)]).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
      rw [List.pairwise_append]; refine ⟨hAPw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rw [hEmIff a.1 a.2] at ha
      rcases ha with ⟨i, hi, hia, _⟩ | ⟨ha1, _⟩
      · have hlt_a : srcs[i]'(by omega) < srcs[srcIdx]'h4lt :=
          List.pairwise_iff_getElem.mp hsrcs_sort i srcIdx (by omega) h4lt hi
        have hu_eq : u = srcs[srcIdx]'h4lt := hA6
        rw [hia, ← hu_eq] at hlt_a; dsimp only; omega
      · dsimp only; omega
    have hEmIff' : ∀ a b, (a, b) ∈ emitted ++ [(u, x)] ↔
        (∃ (i : ℕ) (hi : i < srcIdx), srcs[i]'(by omega) = a ∧ btrpqReach D r.symSet isStar a b) ∨
        (a = u ∧ ∃ idx < qH + 1, sE.mem 3 idx = b) := by
      intro a b
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hEmIff a b]
      constructor
      · rintro ((hprev | ⟨rfl, idx, hidx, hget⟩) | ⟨rfl, rfl⟩)
        · exact Or.inl hprev
        · exact Or.inr ⟨rfl, idx, by omega, by rw [hEQpre' idx (by omega), hget]⟩
        · exact Or.inr ⟨rfl, qH, by omega, by rw [hEQpre' qH h7lt8]⟩
      · rintro (hprev | ⟨rfl, idx, hidx, hget⟩)
        · exact Or.inl (Or.inl hprev)
        · by_cases hlt : idx < qH
          · exact Or.inl (Or.inr ⟨rfl, idx, hlt, by rw [← hEQpre' idx (by omega)]; exact hget⟩)
          · have heq : idx = qH := by omega
            subst heq; rw [hEQpre' qH h7lt8] at hget; exact Or.inr ⟨rfl, hget.symm⟩
    -- Peel execution of `p2`
    have hmE_B : mE ≤ B := hmE_le.trans (max_le hB_NK (max_le hB_E
      (max_le hs1_le_B (max_le hB_K (max_le hB_N hB_10)))))
    have hp2_peel : (RAMProg.ite (.reg 5)
        (RAMProg.seqList
          [ .assign 10 (.reg 6), .load 11 (.lit 3) (.reg 7)
          , .assign 7 (.binOp .add (.reg 7) (.lit 1)), .assign 9 (.lit 1)
          , btrpqExpandProg 11
          , .ite (.binOp .eq (.reg 7) (.reg 8))
              (RAMProg.seqList [.assign 5 (.lit 0), .assign 4 (.binOp .add (.reg 4) (.lit 1))])
              .skip ]) .skip).exec inp sA =
        let rIf := (RAMProg.ite (.binOp .eq (.reg 7) (.reg 8))
          (RAMProg.seqList [.assign 5 (.lit 0), .assign 4 (.binOp .add (.reg 4) (.lit 1))])
          .skip).exec inp sE
        (rIf.1, 1 + (1 + (1 + (2 + (1 + (sEs + rIf.2.1))))),
          max 1 (max u (max (max 3 (max qH x)) (max (max (qH + 1) (max qH 1))
            (max 1 (max mE rIf.2.2)))))) := by
      have hite : ∀ (pT : RAMProg), (RAMProg.ite (.reg 5) pT .skip).exec inp sA =
          let r := pT.exec inp sA; (r.1, 1 + r.2.1, max 1 r.2.2) := fun pT ↦ by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [hA5, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      have hpre4 : (RAMProg.seq (.assign 10 (.reg 6))
          (RAMProg.seq (.load 11 (.lit 3) (.reg 7))
          (RAMProg.seq (.assign 7 (.binOp .add (.reg 7) (.lit 1))) (.assign 9 (.lit 1))))).exec inp
            sA =
          (sPre, 5, max u (max (max 3 (max qH x)) (max (max (qH + 1) (max qH 1)) 1))) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 11),
          RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 10)]
        exact Prod.ext rfl (Prod.ext rfl (by simp only [max_assoc, u, qH, x]))
      have hass : ∀ (a b c d e f : RAMProg) (s0 : RAMState),
          (RAMProg.seq a (RAMProg.seq b (RAMProg.seq c (RAMProg.seq d (RAMProg.seq e f))))).exec
            inp s0 =
          (RAMProg.seq (RAMProg.seq a (RAMProg.seq b (RAMProg.seq c d)))
            (RAMProg.seq e f)).exec inp s0 := fun _ _ _ _ _ _ _ ↦ by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; simp only [max_assoc]))
      rw [hite]; dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hass, hseq, hpre4]; dsimp only
      rw [hseq, hrE]; dsimp only
      exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; simp only [max_assoc]))
    dsimp only; rw [hp2_peel]; dsimp only
    have hE8 : sE.regs 8 = qT1 := rfl
    have hsE_le' : sEs ≤ K * (16 * D.toGraphDB.maxDegree + 14) + 2 := hsE_le
    by_cases hdone_q : qH + 1 = qT1
    · -- BFS for `u` just finished! All reachable vertices from `u` have been visited!
      have hAllVis : ∀ v, btrpqReach D r.symSet isStar u v → sE.mem 2 v = srcIdx + 1 := by
        intro v hv
        simp only [btrpqReach_iff] at hv
        cases isStar
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv hESeed
          induction hv with
          | single he => exact hESeed _ he
          | tail _ he ih =>
            obtain ⟨idx, hidx, hget⟩ := hEVex _ he.1 ih
            rw [← hget] at he
            exact hEExpDone idx (by omega) _ he
        · simp only [↓reduceIte] at hv hESeed
          rcases hv with ⟨_, hr⟩
          induction hr with
          | refl => exact hESeed
          | tail _ he ih =>
            obtain ⟨idx, hidx, hget⟩ := hEVex _ he.1 ih
            rw [← hget] at he
            exact hEExpDone idx (by omega) _ he
      have hFinish : (RAMProg.ite (.binOp .eq (.reg 7) (.reg 8))
          (RAMProg.seqList [.assign 5 (.lit 0), .assign 4 (.binOp .add (.reg 4) (.lit 1))])
          .skip).exec inp sE =
          ((sE.setReg 5 0).setReg 4 (srcIdx + 1), 5,
            max (max 1 (max (qH + 1) qT1)) (max 0 (max (srcIdx + 1) (max srcIdx 1)))) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [hE7, hE8, hdone_q, ↓reduceIte, ne_eq, one_ne_zero,
          not_false_eq_true, RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5), hE4]
      rw [hFinish]; dsimp only
      have h1011 : (((sE.setReg 5 0).setReg 4 (srcIdx + 1)).regs 10,
          ((sE.setReg 5 0).setReg 4 (srcIdx + 1)).regs 11) = (u, x) := by simp [hE10, hE11]
      refine ⟨by simp [hE9],
        ⟨by simp [hE0, N], by simp [hE1, K], by simp [hE2], by simp [hE3, srcs],
        by simp; omega, Or.inl (by simp),
        fun c ↦ by
          simp only [RAMState.setReg_mem]; rw [hEfm 0 c (by decide) (by decide)]; exact hAAct c,
        fun hf i hi ↦ by
          simp only [RAMState.setReg_mem]; rw [hEfm 1 i (by decide) (by decide)]
          exact hASrcM hf i hi,
        fun v ↦ by simp [hEVle v], by rw [h1011]; exact hNd', by rw [h1011]; exact hPw',
        fun _ a b ↦ ?_, fun h ↦ by simp at h⟩,
        by omega, ?_⟩
      · rw [h1011, hEmIff' a b]; simp only [RAMState.setReg_regs_self,
          Nat.min_eq_left (show srcIdx + 1 ≤ (btrpqActiveSrcs D r.symSet isStar).length by omega)]
        constructor
        · rintro (⟨i, hi, hia, hreach⟩ | ⟨rfl, idx, hidx, rfl⟩)
          · exact ⟨i, by omega, hia, hreach⟩
          · exact ⟨srcIdx, by omega, hA6.symm, hEQreach idx (by omega)⟩
        · rintro ⟨i, hi, hia, hreach⟩
          by_cases hlt : i < srcIdx
          · exact Or.inl ⟨i, hlt, hia, hreach⟩
          · have hieq : i = srcIdx := by omega
            subst hieq
            have hau : a = u := by rw [← hia, hA6]
            subst hau
            obtain ⟨idx, hidx, hget⟩ := hEVex b (btrpqReach_lt_right hreach) (hAllVis b hreach)
            exact Or.inr ⟨rfl, idx, by omega, hget⟩
      · repeat' first | apply max_le | exact hmE_B | omega
    · -- BFS for `u` still has items in `Q`: `qH + 1 < qT1`
      have hSkip : (RAMProg.ite (.binOp .eq (.reg 7) (.reg 8))
          (RAMProg.seqList [.assign 5 (.lit 0), .assign 4 (.binOp .add (.reg 4) (.lit 1))])
          .skip).exec inp sE = (sE, 2, max (max 0 (max (qH + 1) qT1)) 0) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [hE7, hE8, hdone_q, ↓reduceIte, ne_self_iff_false]
      rw [hSkip]; dsimp only
      refine ⟨hE9, ⟨hE0, hE1, hE2, hE3, by omega, Or.inr hE5,
        fun c ↦ by rw [hEfm 0 c (by decide) (by decide)]; exact hAAct c,
        fun hf i hi ↦ by rw [hEfm 1 i (by decide) (by decide)]; exact hASrcM hf i hi,
        fun v ↦ by simp [hE5, hE4, hEVle v],
        by rwa [hE10, hE11], by rwa [hE10, hE11], fun h ↦ by omega, fun _ ↦ ?_⟩,
        by omega, ?_⟩
      · refine ⟨by rw [hE4]; exact h4lt', by simp only [hE6, hE4]; exact hA6, by omega, hEqN, hEQlt,
          by simpa [hE4] using hEQvis, hEQinj, by simpa [hE6] using hEQreach,
          by simpa [hE4] using hEVex, by simpa [hE7, hE4] using hEExpDone,
          by simpa [hE6, hE4] using hESeed, fun a b ↦ ?_⟩
        simp only [hE10, hE11, hEmIff' a b, hE4, hE6, hE7, srcs]
      · repeat' first | apply max_le | exact hmE_B | omega
  -- Now dispatch on `st.regs 5` (`0` vs `1`)
  rcases hr5_01 with h5z | h5o
  · by_cases h4lt : st.regs 4 < srcs.length
    · set srcIdx := st.regs 4
      have h4lt' : srcIdx < srcs.length := h4lt
      set u := srcs[srcIdx]'h4lt
      have hu_lt : u < N := btrpqActiveSrcs_lt D r.symSet isStar (List.getElem_mem _)
      have hs1_le_B : srcIdx + 1 ≤ B := by omega
      cases isStar
      · -- `isStar = false`: load `u = ActiveSrc[srcIdx]`, expand 1-step neighbors of `u`
        have hu_mem : st.mem 1 srcIdx = u := hSrcM rfl srcIdx h4lt
        set sInit := (((st.setReg 6 u).setReg 7 0).setReg 8 0)
        have hExp0 := btrpqExpandProg_spec D q r.symSet 6 (by omega) (by decide) (by decide)
          (by decide) sInit srcIdx 0 (by simp [sInit, hr1]) (by simp [sInit, srcIdx])
          (by simp [sInit])
          (by simp only [sInit, RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 8),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠
              7), RAMState.setReg_regs_self]; exact hu_lt)
          hAct
          (fun v ↦ by
            have := hVle v; simp only [h5z, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at this
            simp only [sInit, RAMState.setReg_mem]; change st.mem 2 v ≤ srcIdx at this; omega)
          (fun v _ hv ↦ by
            have := hVle v; simp only [h5z, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at this
            simp only [sInit, RAMState.setReg_mem] at hv; change st.mem 2 v ≤ srcIdx at this; omega)
          (fun _ h ↦ by omega) (fun _ h ↦ by omega) (fun _ _ h ↦ by omega) (Nat.zero_le _)
        dsimp only at hExp0
        rcases hrE0 : (btrpqExpandProg 6).exec inp sInit with ⟨sE0, sE0s, mE0⟩
        rw [show encodeDBQuery (D, q) = inp from rfl, hrE0] at hExp0; dsimp only at hExp0
        obtain ⟨h0fr, h0fm, _, h0qN, _, h0Qlt, h0Qvis, h0Qinj, h0Viff, h0Vex, h0Vle, hs0_le,
          hm0_le⟩ := hExp0
        have h0fm' : ∀ b a, b ≠ 2 → b ≠ 3 → sE0.mem b a = st.mem b a := h0fm
        have h0qPos : 0 < sE0.regs 8 := by
          obtain ⟨w, hw⟩ := btrpqActiveSrcs_has_edge D r.symSet (List.getElem_mem h4lt)
          have hmv : sE0.mem 2 w = srcIdx + 1 := (h0Viff w hw.2.1).mpr (Or.inr hw)
          obtain ⟨idx, hidx, _⟩ := h0Vex w hw.2.1 hmv
          omega
        set sA := sE0.setReg 5 1
        have hrA4 : sA.regs 4 = srcIdx := by simp [sA, h0fr 4 (by omega) (by omega), sInit, srcIdx]
        have hrA6 : sA.regs 6 = u := by simp [sA, h0fr 6 (by omega) (by omega), sInit]
        have hrA7 : sA.regs 7 = 0 := by simp [sA, h0fr 7 (by omega) (by omega), sInit]
        have hrA8 : sA.regs 8 = sE0.regs 8 := by simp [sA]
        have hInvA : btrpqInv D r.symSet false emitted sA := by
          refine ⟨by simp [sA, h0fr 0 (by omega) (by omega), sInit, hr0],
            by simp [sA, h0fr 1 (by omega) (by omega), sInit, hr1],
            by simp [sA, h0fr 2 (by omega) (by omega), sInit, hr2],
            by simp [sA, h0fr 3 (by omega) (by omega), sInit, hr3],
            by rw [hrA4]; omega,
            Or.inr (by simp [sA]),
            fun c ↦ by simp only [sA, RAMState.setReg_mem,
              h0fm' 0 c (by decide) (by decide)]; exact hAct c,
            fun hf i hi ↦ by
              simp only [sA, RAMState.setReg_mem, h0fm' 1 i (by decide) (by decide)]
              exact hSrcM hf i hi,
            fun v ↦ by
              rw [show sA.regs 5 = 1 from by simp [sA], hrA4]
              simp only [↓reduceIte, sA, RAMState.setReg_mem]; exact h0Vle v,
            hNd, hPw, fun h ↦ by simp [sA] at h, fun _ ↦ ?_⟩
          refine ⟨by rw [hrA4]; exact h4lt', by simp only [hrA6, hrA4]; rfl,
            by rw [hrA7, hrA8]; exact h0qPos, by rw [hrA8]; exact h0qN,
            fun idx hidx ↦ by rw [hrA8] at hidx; exact h0Qlt idx hidx,
            fun idx hidx ↦ by rw [hrA8] at hidx; rw [hrA4]; exact h0Qvis idx hidx,
            fun i j hi hj ↦ by rw [hrA8] at hi hj; exact h0Qinj i j hi hj, fun idx hidx ↦ ?_,
            fun v hv hmv ↦ by
              rw [hrA4] at hmv
              obtain ⟨idx, hidx, hq⟩ := h0Vex v hv hmv
              exact ⟨idx, by rw [hrA8]; exact hidx, hq⟩,
            fun idx hidx ↦ by rw [hrA7] at hidx; omega,
            fun w hw ↦ by rw [hrA6] at hw; rw [hrA4]; exact (h0Viff w hw.2.1).mpr (Or.inr hw),
            fun a b ↦ by
              simp only [hrA4, hrA7, Nat.not_lt_zero, false_and, exists_false, and_false, or_false]
              simpa [Nat.min_eq_left hr4le, srcIdx] using hPh0 h5z a b⟩
          · rw [hrA8] at hidx
            have hmv := (h0Viff (sE0.mem 3 idx) (h0Qlt idx hidx)).mp (h0Qvis idx hidx)
            rcases hmv with hold | hedge
            · have := hVle (sE0.mem 3 idx)
              simp only [h5z, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at this
              dsimp only [sInit, RAMState.setReg_mem] at hold
              change st.mem 2 (sE0.mem 3 idx) ≤ srcIdx at this; omega
            · rw [hrA6]; exact Relation.TransGen.single hedge
        have hP2 := hPart2 sA hInvA (by simp [sA])
        have hm0_B : mE0 ≤ B := hm0_le.trans (max_le hB_NK (max_le hB_E
          (max_le hs1_le_B (max_le hB_K (max_le hB_N hB_10)))))
        have hP1 : ∃ sP1 mP1, (RAMProg.ite (.reg 5) .skip (.ite (.binOp .lt (.reg 4) (.reg 3))
            (RAMProg.seqList [.ite (.reg 2) (RAMProg.seqList [.assign 6 (.reg 4),
              .store (.lit 2) (.reg 6) (.binOp .add (.reg 4) (.lit 1)),
              .store (.lit 3) (.lit 0) (.reg 6), .assign 7 (.lit 0), .assign 8 (.lit 1)])
              (RAMProg.seqList [.load 6 (.lit 1) (.reg 4), .assign 7 (.lit 0), .assign 8 (.lit 0),
                btrpqExpandProg 6]), .assign 5 (.lit 1)]) (.assign 9 (.lit 0)))).exec inp st =
            (sA, sP1, mP1) ∧ sP1 ≤ 9 + sE0s ∧ mP1 ≤ B := by
          have hite5 : ∀ p, (RAMProg.ite (.reg 5) .skip p).exec inp st =
              let r := p.exec inp st; (r.1, 1 + r.2.1, max 0 r.2.2) := fun p ↦ by
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [h5z, ne_self_iff_false, ↓reduceIte]
          have hiteLt : ∀ p₁ p₂, (RAMProg.ite (.binOp .lt (.reg 4) (.reg 3)) p₁ p₂).exec inp st =
              let r := p₁.exec inp st
              (r.1, 2 + r.2.1, max (max 1 (max srcIdx srcs.length)) r.2.2) := fun p₁ p₂ ↦ by
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            have hlt_raw : st.regs 4 < (btrpqActiveSrcs D r.symSet false).length := h4lt
            simp only [hr3, hlt_raw, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]; rfl
          have hite2 : ∀ p₁ p₂, (RAMProg.ite (.reg 2) p₁ p₂).exec inp st =
              let r := p₂.exec inp st; (r.1, 1 + r.2.1, max 0 r.2.2) := fun p₁ p₂ ↦ by
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [hr2, Bool.false_eq_true, ↓reduceIte, ne_self_iff_false]
          have hpre : (RAMProg.seqList [.load 6 (.lit 1) (.reg 4), .assign 7 (.lit 0),
              .assign 8 (.lit 0), btrpqExpandProg 6]).exec inp st =
              (sE0, 3 + sE0s, max (max 1 (max srcIdx u)) (max 0 (max 0 mE0))) := by
            have h1 : (RAMProg.load 6 (.lit 1) (.reg 4)).exec inp st =
                (st.setReg 6 u, 1, max (max 1 srcIdx) u) := by
              dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
              rw [hu_mem]
            have h2 : (RAMProg.assign 7 (.lit 0)).exec inp (st.setReg 6 u) =
                ((st.setReg 6 u).setReg 7 0, 1, 0) := rfl
            have h3 : (RAMProg.assign 8 (.lit 0)).exec inp ((st.setReg 6 u).setReg 7 0) =
                (sInit, 1, 0) := rfl
            dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
            rw [hseq, h1]; dsimp only
            rw [hseq, h2]; dsimp only
            rw [hseq, h3]; dsimp only
            rw [hrE0]; dsimp only
            exact Prod.ext rfl
              (Prod.ext (by dsimp only; omega) (by dsimp only; simp only [max_assoc]))
          rw [hite5]; dsimp only
          rw [hiteLt]; dsimp only
          have hseq2 : ∀ p a, RAMProg.seqList [p, a] = RAMProg.seq p a := fun _ _ ↦ rfl
          rw [hseq2, hseq, hite2]; dsimp only
          rw [hpre]; dsimp only
          have h5 : (RAMProg.assign 5 (.lit 1)).exec inp sE0 = (sA, 1, 1) := rfl
          rw [h5]; dsimp only
          refine ⟨_, _, rfl, by omega, ?_⟩
          repeat' first | apply max_le | exact hm0_B | omega
        rcases hP1 with ⟨sP1, mP1, hP1_eq, hsP1_le, hmP1_le⟩
        have hFull : btrpqNextProg.exec inp st = _ := hseq _ _ st
        rw [hFull, hP1_eq]; dsimp [-ne_eq] at hP2 ⊢
        have hs0_le' : sE0s ≤ K * (16 * D.toGraphDB.maxDegree + 14) + 2 := hs0_le
        have h2K : 2 * K * (16 * D.toGraphDB.maxDegree + 14) =
            K * (16 * D.toGraphDB.maxDegree + 14) + K * (16 * D.toGraphDB.maxDegree + 14) := by
          ring
        obtain ⟨hP2_9, hP2_inv, hP2_s, hP2_m⟩ := hP2
        refine ⟨Or.inr hP2_9, fun h ↦ absurd (hP2_9.symm.trans h) one_ne_zero,
          fun _ ↦ hP2_inv, by omega, max_le hmP1_le hP2_m⟩
      · -- `isStar = true`: seed `Q[0] = srcIdx`, `Vis[srcIdx] = srcIdx + 1`
        have hu_eq : u = srcIdx := by simp [u, srcs, btrpqActiveSrcs_eq]
        have hsrc_lt_N : srcIdx < N := hu_eq ▸ hu_lt
        set sA := (((((st.setReg 6 srcIdx).setMem 2 srcIdx (srcIdx + 1)).setMem 3 0
          srcIdx).setReg 7 0).setReg 8 1).setReg 5 1
        have hrA4 : sA.regs 4 = srcIdx := by simp [sA, srcIdx]
        have hrA6 : sA.regs 6 = srcIdx := by simp [sA]
        have hrA7 : sA.regs 7 = 0 := by simp [sA]
        have hrA8 : sA.regs 8 = 1 := by simp [sA]
        have hInvA : btrpqInv D r.symSet true emitted sA := by
          refine ⟨by simp [sA, hr0], by simp [sA, hr1], by simp [sA, hr2], by simp [sA, hr3],
            by rw [hrA4]; omega, Or.inr (by simp [sA]),
            fun c ↦ by simp [sA, RAMState.setMem_eq, hAct c], fun h ↦ by simp at h,
            fun v ↦ by
              rw [show sA.regs 5 = 1 from by simp [sA], hrA4]
              simp only [↓reduceIte, sA, RAMState.setReg_mem, RAMState.setMem_eq,
                show ((2 : ℕ) = 3) = False by decide, false_and, eq_self, true_and]
              split_ifs
              · exact le_rfl
              · have := hVle v; simp only [h5z, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at this
                change st.mem 2 v ≤ srcIdx at this; omega,
            hNd, hPw, fun h ↦ by simp [sA] at h, fun _ ↦ ?_⟩
          refine ⟨by simpa [hrA4] using h4lt', by simp [hrA6, hrA4, btrpqActiveSrcs_eq],
            by rw [hrA7, hrA8]; omega, by rw [hrA8]; omega,
            fun idx hidx ↦ by
              rw [hrA8] at hidx
              simp only [sA, RAMState.setReg_mem, RAMState.setMem_eq, show idx = 0 by omega,
                eq_self, and_self, ↓reduceIte]; exact hsrc_lt_N,
            fun idx hidx ↦ by
              rw [hrA8] at hidx; rw [hrA4]
              simp only [sA, RAMState.setReg_mem, RAMState.setMem_eq, show idx = 0 by omega,
                show ((2 : ℕ) = 3) = False by decide, false_and, eq_self, and_self, ↓reduceIte],
            fun i j hi hj _ ↦ by rw [hrA8] at hi hj; omega,
            fun idx hidx ↦ by
              rw [hrA8] at hidx; rw [hrA6]
              simp only [sA, RAMState.setReg_mem, RAMState.setMem_eq, show idx = 0 by omega,
                eq_self, and_self, ↓reduceIte, btrpqReach_iff]
              exact ⟨hsrc_lt_N, Relation.ReflTransGen.refl⟩,
            fun v hv hmv ↦ by
              rw [hrA4] at hmv
              simp only [sA, RAMState.setReg_mem, RAMState.setMem_eq,
                show ((2 : ℕ) = 3) =
                  False by decide, false_and, eq_self, true_and, ↓reduceIte] at hmv
              by_cases hveq : v = srcIdx
              · subst hveq; exact ⟨0, by rw [hrA8]; omega, by simp [sA, RAMState.setMem_eq]⟩
              · simp only [hveq, ↓reduceIte] at hmv
                have := hVle v; simp only [h5z, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at this
                change st.mem 2 v ≤ srcIdx at this; omega,
            fun idx hidx ↦ by rw [hrA7] at hidx; omega,
            by rw [hrA6, hrA4]; simp only [↓reduceIte, sA, RAMState.setReg_mem,
              RAMState.setMem_eq, show ((2 : ℕ) = 3) = False by decide,
              false_and, eq_self, and_self],
            fun a b ↦ by
              simp only [hrA4, hrA7, Nat.not_lt_zero, false_and, exists_false, and_false, or_false]
              simpa [Nat.min_eq_left hr4le, srcIdx] using hPh0 h5z a b⟩
        have hP2 := hPart2 sA hInvA (by simp [sA])
        have hP1 : ∃ sP1 mP1, (RAMProg.ite (.reg 5) .skip (.ite (.binOp .lt (.reg 4) (.reg 3))
            (RAMProg.seqList [.ite (.reg 2) (RAMProg.seqList [.assign 6 (.reg 4),
              .store (.lit 2) (.reg 6) (.binOp .add (.reg 4) (.lit 1)),
              .store (.lit 3) (.lit 0) (.reg 6), .assign 7 (.lit 0), .assign 8 (.lit 1)])
              (RAMProg.seqList [.load 6 (.lit 1) (.reg 4), .assign 7 (.lit 0), .assign 8 (.lit 0),
                btrpqExpandProg 6]), .assign 5 (.lit 1)]) (.assign 9 (.lit 0)))).exec inp st =
            (sA, sP1, mP1) ∧ sP1 ≤ 12 ∧ mP1 ≤ B := by
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          have hlt_raw : st.regs 4 < (btrpqActiveSrcs D r.symSet true).length := h4lt
          simp only [h5z, hr3, hlt_raw, hr2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
            not_true_eq_false, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 6)]
          refine ⟨_, _, rfl, by omega, ?_⟩
          have hsrcs_B : (btrpqActiveSrcs D r.symSet true).length ≤ B := hsrcs_len.trans hB_N
          change max _ _ ≤ B
          repeat' first | apply max_le | exact hsrcs_B | omega
        rcases hP1 with ⟨sP1, mP1, hP1_eq, hsP1_le, hmP1_le⟩
        have hFull : btrpqNextProg.exec inp st = _ := hseq _ _ st
        rw [hFull, hP1_eq]; dsimp [-ne_eq] at hP2 ⊢
        have h2K : 2 * K * (16 * D.toGraphDB.maxDegree + 14) =
            K * (16 * D.toGraphDB.maxDegree + 14) + K * (16 * D.toGraphDB.maxDegree + 14) := by
          ring
        obtain ⟨hP2_9, hP2_inv, hP2_s, hP2_m⟩ := hP2
        refine ⟨Or.inr hP2_9, fun h ↦ absurd (hP2_9.symm.trans h) one_ne_zero,
          fun _ ↦ hP2_inv, by omega, max_le hmP1_le hP2_m⟩
    · -- All active sources exhausted (`st.regs 4 = srcs.length`): halt with `r9 = 0`
      have h4eq : st.regs 4 = srcs.length := by dsimp only [srcs] at h4lt ⊢; omega
      have hFull : ∃ sF mF, btrpqNextProg.exec inp st = (st.setReg 9 0, sF, mF) ∧
          sF ≤ 5 ∧ mF ≤ B := by
        dsimp [-ne_eq, btrpqNextProg_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        have h4eq_raw : st.regs 4 = (btrpqActiveSrcs D r.symSet isStar).length := h4eq
        simp only [h5z, hr3, h4eq_raw, lt_self_iff_false, ↓reduceIte, ne_self_iff_false,
          RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 9)]
        refine ⟨_, _, rfl, by omega, ?_⟩
        repeat' first | apply max_le | omega
      rcases hFull with ⟨sF, mF, hFull_eq, hsF_le, hmF_le⟩
      rw [hFull_eq]; dsimp only
      refine ⟨Or.inl (by simp), fun _ u v ↦ ?_, fun h ↦ by simp at h, by omega, hmF_le⟩
      · have hP := hPh0 h5z u v
        have h4eq_raw : st.regs 4 = (btrpqActiveSrcs D r.symSet isStar).length := h4eq
        simp only [h4eq_raw, min_self] at hP
        rw [hP]
        constructor
        · rintro ⟨_, _, _, hreach⟩; exact hreach
        · intro hreach
          have hu := btrpqReach_mem_activeSrcs hreach
          obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hu
          exact ⟨i, hi, hiu, hreach⟩
  · -- `st.regs 5 = 1`: continue current BFS phase
    have hP2 := hPart2 st hInv h5o
    have hFull : btrpqNextProg.exec inp st = _ := hseq _ _ st
    rw [hFull]; dsimp only
    have hP1 : ∀ p₂, (RAMProg.ite (.reg 5) .skip p₂).exec inp st = (st, 1, 1) := fun _ ↦ by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]; simp [h5o]
    rw [hP1]; dsimp [-ne_eq] at hP2 ⊢
    obtain ⟨hP2_9, hP2_inv, hP2_s, hP2_m⟩ := hP2
    have hK2 : (2 * K) * (16 * D.toGraphDB.maxDegree + 14) =
        2 * (K * (16 * D.toGraphDB.maxDegree + 14)) := by ring
    refine ⟨Or.inr hP2_9, fun h ↦ by omega, fun _ ↦ hP2_inv, by omega,
      max_le (by omega) hP2_m⟩

/-! ### 5. Full Trace Induction & Theorem 7.8 (`btrpqStarTheorem`, `btrpqTheorem`) -/

private theorem btrpqEnumRAM_spec_gen {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator)
    (hwExp : E.wExp = 2) (hhas : E.hasItemReg = 9)
    (hfst : E.outFstReg = 10) (hsnd : E.outSndReg = 11)
    (hprep : E.prep = btrpqPrepProg) (hnext : E.next = btrpqNextProg)
    (D : AdjGraphDB Sym) (r : RE Sym) (hr : IsSymAlt r) (isStar : Bool) :
    let q := if isStar then RE.star r else .plus r
    let inp := encodeDBQuery (D, q)
    let target := D.rpqEvalNat q
    let fuel := target.card + 1
    let (st0, sp, mp) := E.prep.exec inp .init
    let (items, dMax, _, done) := E.runTrace inp fuel st0
    done = true ∧
    items.Nodup ∧
    (∀ p, p ∈ items ↔ p ∈ target) ∧
    items.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
    E.TraceWordBounded inp fuel (1 + sp) st0 ∧
    1 + sp ≤ (if isStar then 12 * q.nodeCount + 26
              else 12 * q.nodeCount + (15 * (Fintype.card Sym + 1) + 18) * D.numVerts + 31) ∧
    dMax ≤ 2 * (Fintype.card Sym + 1) * (16 * D.toGraphDB.maxDegree + 14) + 31 := by
  set q := if isStar then RE.star r else .plus r
  set inp := encodeDBQuery (D, q)
  set target := D.rpqEvalNat q
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set Ecard := D.toGraphDB.edges.card
  have htarget_iff : ∀ u v, (u, v) ∈ target ↔ btrpqReach D r.symSet isStar u v := by
    intro u v
    cases isStar
    · simpa [target, q, btrpqReach_iff] using rpqEvalNat_btrpqPlus D hr u v
    · simpa [target, q, btrpqReach_iff] using rpqEvalNat_btrpqStar D hr u v
  have hPrep := btrpqPrepProg_spec D r hr isStar
  dsimp only at hPrep
  rcases hP : btrpqPrepProg.exec inp .init with ⟨st0, sp, mp⟩
  rw [show encodeDBQuery (D, q) = inp from rfl, hP] at hPrep; dsimp only at hPrep
  obtain ⟨hInv0, hsp_le, hmp_le⟩ := hPrep
  have hB_le_sq : ∀ t, max (N * K + 1) (max Ecard (max K (max N 10))) ≤
      (inp.baseBound + t + 2) ^ 2 := by
    intro t
    have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
    have h1 : N * K + 1 ≤ inp.baseBound := by
      have := inp.bankLen_le_baseBound 1
      have hbl1 : inp.bankLen 1 = N * K + 1 := by
        simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq, N, K] using hspec.2.1
      omega
    have h2 : Ecard ≤ inp.baseBound := by
      have := inp.bankLen_le_baseBound 2
      have hbl2 : inp.bankLen 2 = Ecard := by
        simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq, Ecard,
          AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq] using hspec.2.2.1
      omega
    have h3 : K ≤ inp.baseBound := by
      have h := inp.read_le_baseBound 0 1
      have hr01 : inp.read 0 1 = K := by
        simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, K]
      omega
    have h4 : N ≤ inp.baseBound := by
      have h := inp.read_le_baseBound 0 0
      have hr00 : inp.read 0 0 = N := by
        simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, N]
      omega
    set Z := inp.baseBound + t + 2
    have hZ4 : 4 ≤ Z := by have := inp.two_le_baseBound; omega
    have h10 : 10 ≤ Z * Z := by
      have : 4 * 4 ≤ Z * Z := Nat.mul_le_mul hZ4 hZ4
      omega
    have hZ : inp.baseBound ≤ Z * Z :=
      le_trans (by omega : inp.baseBound ≤ Z) (Nat.le_mul_of_pos_right Z (by omega))
    simpa [sq] using max_le (h1.trans hZ) (max_le (h2.trans hZ)
      (max_le (h3.trans hZ) (max_le (h4.trans hZ) h10)))
  have hTrace : ∀ (fuel : ℕ) (t0 : ℕ) (emitted : List (ℕ × ℕ)) (st : RAMState),
      btrpqInv D r.symSet isStar emitted st →
      target.card - emitted.length < fuel →
      let (items, dMax, _, done) := E.runTrace inp fuel st
      done = true ∧
      (emitted ++ items).Nodup ∧
      (∀ p, p ∈ emitted ++ items ↔ p ∈ target) ∧
      (emitted ++ items).Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      E.TraceWordBounded inp fuel t0 st ∧
      dMax ≤ 2 * K * (16 * D.toGraphDB.maxDegree + 14) + 31 := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro t0 emitted st hInv hlt
      have hNext := btrpqNextProg_spec D r isStar emitted st hInv
      dsimp only at hNext
      rcases hN : btrpqNextProg.exec inp st with ⟨st1, s1, m1⟩
      rw [show encodeDBQuery (D, if isStar then RE.star r else .plus r) = inp from rfl, hN] at hNext
      dsimp only at hNext
      obtain ⟨h9_01, h9z, h9o, hs1_le, hm1_le⟩ := hNext
      simp only [RAMEnumerator.runTrace_succ, RAMEnumerator.TraceWordBounded_succ]
      rw [hnext, hhas, hfst, hsnd, hwExp, hN]; dsimp only
      have hs1_le' : s1 ≤ 2 * K * (16 * D.toGraphDB.maxDegree + 14) + 30 := by
        dsimp only [K]; exact hs1_le
      rcases h9_01 with h9_0 | h9_1
      · simp only [h9_0, ↓reduceIte, List.append_nil]
        refine ⟨True.intro, hInv.2.2.2.2.2.2.2.2.2.1, fun ⟨u, v⟩ ↦ by rw [h9z h9_0, htarget_iff],
          hInv.2.2.2.2.2.2.2.2.2.2.1, ⟨hm1_le.trans (hB_le_sq _), Or.inl True.intro⟩, by omega⟩
      · simp only [h9_1, one_ne_zero, ↓reduceIte]
        set p := (st1.regs 10, st1.regs 11)
        have hInv1 := h9o h9_1
        have hlen_le : (emitted ++ [p]).length ≤ target.card := by
          have hsub : (emitted ++ [p]).toFinset ⊆ target := by
            intro ⟨a, b⟩ hab
            rw [htarget_iff]
            have hmem := List.mem_toFinset.mp hab
            rcases hInv1.2.2.2.2.2.1 with h5z | h5o
            · obtain ⟨_, _, _, hreach⟩ := (hInv1.2.2.2.2.2.2.2.2.2.2.2.1 h5z a b).mp hmem
              exact hreach
            · obtain ⟨_, _, _, _, _, _, _, hQreach, _, _, _, hEm⟩ :=
                hInv1.2.2.2.2.2.2.2.2.2.2.2.2 h5o
              rcases (hEm a b).mp hmem with ⟨_, _, _, hreach⟩ | ⟨rfl, idx, hidx, rfl⟩
              · exact hreach
              · exact hQreach idx (by omega)
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hInv1.2.2.2.2.2.2.2.2.2.1] at hcard
          exact hcard
        have hrec := ih (t0 + 1 + s1) (emitted ++ [p]) st1 hInv1 (by simp at hlen_le ⊢; omega)
        rcases hT : E.runTrace inp fuel st1 with ⟨items', dMax', mMax', done'⟩
        rw [hT] at hrec; dsimp only at hrec
        obtain ⟨hd', hnd', hiff', hpw', htwb', hdmax'⟩ := hrec
        have happ : emitted ++ p :: items' = (emitted ++ [p]) ++ items' := by simp
        refine ⟨hd', by rwa [happ], fun x ↦ by rw [happ]; exact hiff' x, by rwa [happ],
          ⟨hm1_le.trans (hB_le_sq _), Or.inr htwb'⟩, max_le (by omega) hdmax'⟩
  have hRun := hTrace (target.card + 1) (1 + sp) [] st0 hInv0 (by simp)
  rcases hT : E.runTrace inp (target.card + 1) st0 with ⟨items, dMax, mMax, done⟩
  rw [hT] at hRun; dsimp only at hRun
  obtain ⟨hdone, hnd, hiff, hpw, htwb, hdmax⟩ := hRun
  dsimp only
  rw [hprep, hP, hT, hwExp]; dsimp only
  exact ⟨hdone, hnd, hiff, hpw, hmp_le, htwb,
    by cases isStar <;> simp [q, K] at hsp_le ⊢ <;> omega, hdmax⟩

private theorem btrpqStarTheorem_gen {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator)
    (hwExp : E.wExp = 2) (hhas : E.hasItemReg = 9)
    (hfst : E.outFstReg = 10) (hsnd : E.outSndReg = 11)
    (hprep : E.prep = btrpqPrepProg) (hnext : E.next = btrpqNextProg) :
    E.EnumeratesSemiSortedOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQStar)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2) ∧
    E.HasPrepAndDelayOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQStar)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2)
      (fun p ↦ (p.2.size : ℝ))
      (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨D, q⟩ ⟨r, hr, rfl⟩
    have h := btrpqEnumRAM_spec_gen E hwExp hhas hfst hsnd hprep hnext D r hr true
    simp only [↓reduceIte] at h
    rcases hP : E.prep.exec (encodeDBQuery (D, RE.star r)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, RE.star r))
        ((D.rpqEvalNat (RE.star r)).card + 1) st0 with ⟨items, dMax, mMax, done⟩
    rw [hP, hT] at h; dsimp only at h
    dsimp only [RAMEnumerator.EnumeratesOn_iff]
    rw [hP, hT]; dsimp only
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · rintro ⟨D, q⟩ ⟨r, hr, rfl⟩
    have h := btrpqEnumRAM_spec_gen E hwExp hhas hfst hsnd hprep hnext D r hr true
    simp only [↓reduceIte] at h
    dsimp only [RAMEnumerator.runAll_eq] at h ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, RE.star r)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, RE.star r))
        ((D.rpqEvalNat (RE.star r)).card + 1) st0 with ⟨items, dMax, mMax, done⟩
    rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢; exact h.2.2.2.1
  · refine ⟨38, by norm_num, ?_⟩
    rintro ⟨D, q⟩ ⟨r, hr, rfl⟩
    have h := btrpqEnumRAM_spec_gen E hwExp hhas hfst hsnd hprep hnext D r hr true
    simp only [↓reduceIte] at h
    dsimp only [RAMEnumerator.runAll_eq] at h ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, RE.star r)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, RE.star r))
        ((D.rpqEvalNat (RE.star r)).card + 1) st0 with ⟨items, dMax, mMax, done⟩
    rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢
    have h1 : ((1 + sp : ℕ) : ℝ) ≤ 12 * ((RE.star r).nodeCount : ℝ) + 26 := by
      exact_mod_cast h.2.2.2.2.2.2.1
    have hnc : ((RE.star r).nodeCount : ℝ) ≤ ((RE.star r).size : ℝ) :=
      Nat.cast_le.mpr (RE.nodeCount_le_size _)
    have hmax1 : (1 : ℝ) ≤ max 1 ((RE.star r).size : ℝ) := le_max_left _ _
    have hmax2 : ((RE.star r).size : ℝ) ≤ max 1 ((RE.star r).size : ℝ) := le_max_right _ _
    linarith
  · refine ⟨32 * (Fintype.card Sym + 1 : ℝ) + 28 * (Fintype.card Sym + 1 : ℝ) + 31, by positivity,
      ?_⟩
    rintro ⟨D, q⟩ ⟨r, hr, rfl⟩
    have h := btrpqEnumRAM_spec_gen E hwExp hhas hfst hsnd hprep hnext D r hr true
    simp only [↓reduceIte] at h
    dsimp only [RAMEnumerator.runAll_eq] at h ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, RE.star r)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, RE.star r))
        ((D.rpqEvalNat (RE.star r)).card + 1) st0 with ⟨items, dMax, mMax, done⟩
    rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢
    have h1 : (dMax : ℝ) ≤
        2 * ((Fintype.card Sym + 1 : ℕ) : ℝ) * (16 * (D.toGraphDB.maxDegree : ℝ) + 14) + 31 := by
      exact_mod_cast h.2.2.2.2.2.2.2
    have hmax1 : (1 : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_left _ _
    have hmax2 : (D.toGraphDB.maxDegree : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_right _ _
    push_cast at h1
    nlinarith

/-- **Theorem 7.8a (`btrpqStarTheorem`)**: Semi-sorted `RPQ-Enum(BTRPQStar)` is solved by
`btrpqEnumRAM` with `O(|q|)` preprocessing (i.e., `O(1)` in data complexity, without scanning `D`)
and `O(max 1 Δ(D))` delay. -/
theorem btrpqStarTheorem {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    btrpqEnumRAM.EnumeratesSemiSortedOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQStar)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2) ∧
    btrpqEnumRAM.HasPrepAndDelayOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQStar)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2)
      (fun p ↦ (p.2.size : ℝ))
      (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ)) :=
  btrpqStarTheorem_gen btrpqEnumRAM rfl rfl rfl rfl rfl rfl

private theorem btrpqTheorem_gen {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator)
    (hwExp : E.wExp = 2) (hhas : E.hasItemReg = 9)
    (hfst : E.outFstReg = 10) (hsnd : E.outSndReg = 11)
    (hprep : E.prep = btrpqPrepProg) (hnext : E.next = btrpqNextProg) :
    E.EnumeratesSemiSortedOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQ)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2) ∧
    E.HasPrepAndDelayOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQ)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2)
      (fun p ↦ (p.1.numVerts : ℝ) + (p.2.size : ℝ))
      (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ)) := by
  have hboth : ∀ (D : AdjGraphDB Sym) (q : RE Sym), q ∈ BTRPQ →
      let inp := encodeDBQuery (D, q)
      let target := D.rpqEvalNat q
      let (st0, sp, mp) := E.prep.exec inp .init
      let (items, dMax, _, done) := E.runTrace inp (target.card + 1) st0
      done = true ∧ items.Nodup ∧ (∀ p, p ∈ items ↔ p ∈ target) ∧
      items.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
      E.TraceWordBounded inp (target.card + 1) (1 + sp) st0 ∧
      1 + sp ≤ 12 * q.nodeCount + (15 * (Fintype.card Sym + 1) + 18) * D.numVerts + 31 ∧
      dMax ≤ 2 * (Fintype.card Sym + 1) * (16 * D.toGraphDB.maxDegree + 14) + 31 := by
    intro D q hq
    rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have h := btrpqEnumRAM_spec_gen E hwExp hhas hfst hsnd hprep hnext D r hr true
      simp only [↓reduceIte] at h
      dsimp only at h ⊢
      rcases hP : E.prep.exec (encodeDBQuery (D, RE.star r)) .init with ⟨st0, sp, mp⟩
      rcases hT : E.runTrace (encodeDBQuery (D, RE.star r))
          ((D.rpqEvalNat (RE.star r)).card + 1) st0 with ⟨items, dMax, mMax, done⟩
      rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        by have := h.2.2.2.2.2.2.1; omega, h.2.2.2.2.2.2.2⟩
    · have h := btrpqEnumRAM_spec_gen E hwExp hhas hfst hsnd hprep hnext D r hr false
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      dsimp only at h ⊢
      rcases hP : E.prep.exec (encodeDBQuery (D, .plus r)) .init with ⟨st0, sp, mp⟩
      rcases hT : E.runTrace (encodeDBQuery (D, .plus r))
          ((D.rpqEvalNat (.plus r)).card + 1) st0 with ⟨items, dMax, mMax, done⟩
      rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢
      exact h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨D, q⟩ hq
    have h := hboth D q hq
    dsimp only [RAMEnumerator.EnumeratesOn_iff] at h ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · rintro ⟨D, q⟩ hq
    have h := hboth D q hq
    dsimp only [RAMEnumerator.runAll_eq] at h ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢; exact h.2.2.2.1
  · refine ⟨15 * (Fintype.card Sym + 1 : ℝ) + 61, by positivity, ?_⟩
    rintro ⟨D, q⟩ hq
    have h := hboth D q hq
    dsimp only [RAMEnumerator.runAll_eq] at h ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢
    have h1 : ((1 + sp : ℕ) : ℝ) ≤
        12 * (q.nodeCount : ℝ) + (15 * ((Fintype.card Sym + 1 : ℕ) : ℝ) + 18) * (D.numVerts : ℝ) +
          31 := by
      exact_mod_cast h.2.2.2.2.2.2.1
    have hnc : (q.nodeCount : ℝ) ≤ (q.size : ℝ) := Nat.cast_le.mpr q.nodeCount_le_size
    have hmax1 : (1 : ℝ) ≤ max 1 ((D.numVerts : ℝ) + (q.size : ℝ)) := le_max_left _ _
    have hmax2 : (D.numVerts : ℝ) + (q.size : ℝ) ≤ max 1 ((D.numVerts : ℝ) + (q.size : ℝ)) :=
      le_max_right _ _
    push_cast at h1 ⊢
    have hDnn : (0 : ℝ) ≤ (D.numVerts : ℝ) := Nat.cast_nonneg _
    have hqnn : (0 : ℝ) ≤ (q.size : ℝ) := Nat.cast_nonneg _
    nlinarith
  · refine ⟨32 * (Fintype.card Sym + 1 : ℝ) + 28 * (Fintype.card Sym + 1 : ℝ) + 31, by positivity,
      ?_⟩
    rintro ⟨D, q⟩ hq
    have h := hboth D q hq
    dsimp only [RAMEnumerator.runAll_eq] at h ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : E.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    rw [hP] at h; dsimp only at h ⊢; rw [hT] at h; dsimp only at h ⊢
    have h1 : (dMax : ℝ) ≤
        2 * ((Fintype.card Sym + 1 : ℕ) : ℝ) * (16 * (D.toGraphDB.maxDegree : ℝ) + 14) + 31 := by
      exact_mod_cast h.2.2.2.2.2.2.2
    have hmax1 : (1 : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_left _ _
    have hmax2 : (D.toGraphDB.maxDegree : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_right _ _
    push_cast at h1
    nlinarith

/-- **Theorem 7.8b (`btrpqTheorem`)**: Semi-sorted `RPQ-Enum(BTRPQ)` is solved by `btrpqEnumRAM`
with `O(|V_D| + |q|)` preprocessing and `O(max 1 Δ(D))` delay. -/
theorem btrpqTheorem {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    btrpqEnumRAM.EnumeratesSemiSortedOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQ)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2) ∧
    btrpqEnumRAM.HasPrepAndDelayOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQ)
      encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2)
      (fun p ↦ (p.1.numVerts : ℝ) + (p.2.size : ℝ))
      (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ)) :=
  btrpqTheorem_gen btrpqEnumRAM rfl rfl rfl rfl rfl rfl

/-! ### 6. Zero-Preprocessing Impossibility Witness for `BTRPQPlus` -/

/-- First canonical symbol (`a`) in `Fin 2` aligned with `Fintype.equivFin (Fin 2)`. -/
@[expose] noncomputable def btrpqSymA : Fin 2 := (Fintype.equivFin (Fin 2)).symm 0

/-- Second canonical symbol (`b`) in `Fin 2` aligned with `Fintype.equivFin (Fin 2)`. -/
@[expose] noncomputable def btrpqSymB : Fin 2 := (Fintype.equivFin (Fin 2)).symm 1

private theorem btrpqSymA_ne_B : btrpqSymA ≠ btrpqSymB := by
  intro h
  have := congrArg (Fintype.equivFin (Fin 2)) h
  simp [btrpqSymA, btrpqSymB] at this

/-- Family of `N`-vertex graph databases over `Fin 2` (`btrpqSymA = a`, `btrpqSymB = b`) with
`Δ(D) = 1`:
- `btrpqPlusAdvDB N none`: every vertex `v < N` has a single `b`-self-loop `(v, b, v)`.
- `btrpqPlusAdvDB N (some u)`: vertex `u` has `(u, a, u)` while all `v ≠ u` have `(v, b, v)`.
In CSR encoding `encodeDBQuery (D, a⁺)`, `none` and `some u` have identical bank lengths and
agree on EVERY input word except the single offset cell `(1, 3 * u + 2)`! -/
@[expose] noncomputable def btrpqPlusAdvDB (N : ℕ) (spot : Option (Fin N)) :
    AdjGraphDB (Fin 2) where
  numVerts := N
  adj := fun v c ↦ match c with
    | none => []
    | some x =>
      if spot = some v then (if x = btrpqSymA then [v] else [])
      else (if x = btrpqSymB then [v] else [])
  adj_nodup := fun v c ↦ by
    cases c with
    | none => simp
    | some x => by_cases h1 : spot = some v <;> simp [h1] <;> split_ifs <;> simp
  adj_none_empty := fun _ ↦ rfl

private theorem btrpqPlusAdvDB_maxDegree_le (N : ℕ) (spot : Option (Fin N)) :
    (btrpqPlusAdvDB N spot).toGraphDB.maxDegree ≤ 1 := by
  dsimp only [GraphDB.maxDegree_eq, SigmaGraph.maxDegree_eq]
  refine Finset.sup_le fun u _ ↦ ?_
  have hsub : (btrpqPlusAdvDB N spot).toGraphDB.graph.outNeighbors u ⊆ {u} := by
    intro v hv
    rw [SigmaGraph.mem_outNeighbors] at hv
    rcases hv with ⟨c, he⟩
    rw [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.mem_toSigmaGraph_edges] at he
    cases c with
    | none => dsimp only [btrpqPlusAdvDB] at he; cases he
    | some x =>
      dsimp only [btrpqPlusAdvDB] at he
      split_ifs at he
      · exact Finset.mem_singleton.mpr (List.mem_singleton.mp he)
      · cases he
      · exact Finset.mem_singleton.mpr (List.mem_singleton.mp he)
      · cases he
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem btrpqPlusAdvDB_eval_none (N : ℕ) :
    (btrpqPlusAdvDB N none).rpqEvalNat (.plus (.atom (some btrpqSymA))) = ∅ := by
  ext ⟨u, v⟩
  simp only [Finset.notMem_empty, iff_false]
  rw [rpqEvalNat_btrpqPlus _ (.sym btrpqSymA)]
  intro htr
  cases htr with
  | single h =>
    rcases h with ⟨_, _, a, ha, hadj⟩
    simp only [RE.symSet_atom_some,
      Finset.mem_singleton] at ha
    subst ha
    dsimp only [btrpqPlusAdvDB] at hadj
    simp only [reduceCtorEq, ↓reduceIte, btrpqSymA_ne_B] at hadj
    cases hadj
  | tail _ h =>
    rcases h with ⟨_, _, a, ha, hadj⟩
    simp only [RE.symSet_atom_some,
      Finset.mem_singleton] at ha
    subst ha
    dsimp only [btrpqPlusAdvDB] at hadj
    simp only [reduceCtorEq, ↓reduceIte, btrpqSymA_ne_B] at hadj
    cases hadj

private theorem btrpqPlusAdvDB_eval_some (N : ℕ) (u : Fin N) :
    (u.val, u.val) ∈ (btrpqPlusAdvDB N (some u)).rpqEvalNat (.plus (.atom (some btrpqSymA))) := by
  rw [rpqEvalNat_btrpqPlus _ (.sym btrpqSymA)]
  refine Relation.TransGen.single ⟨u.isLt, u.isLt, btrpqSymA, by simp, ?_⟩
  dsimp only [btrpqPlusAdvDB]
  simp only [Fin.eta, eq_self, ↓reduceIte]
  exact List.mem_singleton_self u

private theorem btrpqPlusAdvDB_csr_agree (N : ℕ) (u : Fin N) :
    let q : RE (Fin 2) := .plus (.atom (some btrpqSymA))
    let inp0 := encodeDBQuery (btrpqPlusAdvDB N none, q)
    let inpu := encodeDBQuery (btrpqPlusAdvDB N (some u), q)
    (∀ b, inpu.bankLen b = inp0.bankLen b) ∧
    (∀ p : ℕ × ℕ, p ≠ (1, 3 * u.val + 2) → inp0.read p.1 p.2 = inpu.read p.1 p.2) := by
  set q : RE (Fin 2) := .plus (.atom (some btrpqSymA))
  set D0 := btrpqPlusAdvDB N none
  set Du := btrpqPlusAdvDB N (some u)
  set inp0 := encodeDBQuery (D0, q)
  set inpu := encodeDBQuery (Du, q)
  have hK : Fintype.card (Fin 2) + 1 = 3 := by decide
  have hc0 : optionCode.symm (⟨0, by omega⟩ : Fin (Fintype.card (Fin 2) + 1)) = none := by
    apply optionCode.injective; apply Fin.ext; simp
  have hc1 : optionCode.symm (⟨1, by omega⟩ : Fin (Fintype.card (Fin 2) + 1)) =
      some btrpqSymA := by
    apply optionCode.injective; apply Fin.ext
    simp [optionCode_some, btrpqSymA]
  have hc2 : optionCode.symm (⟨2, by omega⟩ : Fin (Fintype.card (Fin 2) + 1)) =
      some btrpqSymB := by
    apply optionCode.injective; apply Fin.ext
    simp [optionCode_some, btrpqSymB]
  have hstep0 : ∀ (v : Fin D0.numVerts) (c : Fin (Fintype.card (Fin 2) + 1)),
      let K := Fintype.card (Fin 2) + 1
      let lst := (D0.adj v (optionCode.symm c)).map Fin.val
      (v.val * K + c.val + 1) / 3 = (v.val * K + c.val) / 3 + lst.length ∧
      ∀ k (hk : k < lst.length),
        ((v.val * K + c.val) / 3 + k) = lst[k] := by
    intro v ⟨c, hc⟩
    have hc3 : c < 3 := by omega
    interval_cases c
    · have hopt : optionCode.symm ⟨0, hc⟩ = none := hc0
      dsimp only [D0, btrpqPlusAdvDB] at v ⊢
      simp only [hK, hopt, List.map_nil, List.length_nil]
      exact ⟨by omega, fun k hk ↦ by omega⟩
    · have hopt : optionCode.symm ⟨1, hc⟩ = some btrpqSymA := hc1
      dsimp only [D0, btrpqPlusAdvDB] at v ⊢
      simp only [hK, hopt, reduceCtorEq, ↓reduceIte, btrpqSymA_ne_B, List.map_nil, List.length_nil]
      exact ⟨by omega, fun k hk ↦ by omega⟩
    · have hopt : optionCode.symm ⟨2, hc⟩ = some btrpqSymB := hc2
      dsimp only [D0, btrpqPlusAdvDB] at v ⊢
      simp only [hK, hopt, reduceCtorEq, eq_self, ↓reduceIte, List.map_singleton,
        List.length_singleton]
      refine ⟨by omega, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0; simp; omega
  have hres0 := csrLists_eq_of_blocks D0.toAdjSigmaGraph (fun i ↦ i / 3) (fun p ↦ p) rfl hstep0
  have hCSR0 : ∀ i ≤ 3 * N, (encodeAdjGraph D0.toAdjSigmaGraph).read 1 i = i / 3 := fun i hi ↦
    (hres0.1 i (by simpa [D0, btrpqPlusAdvDB, hK, mul_comm] using hi)).symm
  have hE0 : D0.toSigmaGraph.edges.card = N := by
    have h1 := (encodeAdjGraph_spec D0.toAdjSigmaGraph).2.2.2.2.2.2.2.1
    have h2 := hCSR0 (3 * N) le_rfl
    rw [show D0.numVerts * (Fintype.card (Fin 2) + 1) = 3 * N by
      simp [D0, btrpqPlusAdvDB]; ring] at h1
    rw [h2] at h1; omega
  have hDst0 : ∀ p < N, (encodeAdjGraph D0.toAdjSigmaGraph).read 2 p = p := fun p hp ↦
    (hres0.2 p (by rw [hE0]; exact hp)).symm
  set offU : ℕ → ℕ := fun i ↦ if i = 3 * u.val + 2 then u.val + 1 else i / 3
  have hCSRu_both :
      (∀ i ≤ 3 * N, (encodeAdjGraph Du.toAdjSigmaGraph).read 1 i = offU i) ∧
      (∀ p < N, (encodeAdjGraph Du.toAdjSigmaGraph).read 2 p = p) ∧
      Du.toSigmaGraph.edges.card = N := by
    have h0 : offU 0 = 0 := by simp [offU]
    have hstep : ∀ (v : Fin Du.numVerts) (c : Fin (Fintype.card (Fin 2) + 1)),
        let K := Fintype.card (Fin 2) + 1
        let lst := (Du.adj v (optionCode.symm c)).map Fin.val
        offU (v.val * K + c.val + 1) = offU (v.val * K + c.val) + lst.length ∧
        ∀ k (hk : k < lst.length),
          (offU (v.val * K + c.val) + k) = lst[k] := by
      intro v ⟨c, hc⟩
      have hc3 : c < 3 := by omega
      dsimp only [Du, btrpqPlusAdvDB] at v ⊢
      by_cases hvu : u = v
      · subst hvu
        interval_cases c
        · simp only [hK, hc0, List.map_nil, List.length_nil, offU]
          exact ⟨by split_ifs <;> omega, fun k hk ↦ by omega⟩
        · simp only [hK, hc1, eq_self, ↓reduceIte, List.map_singleton,
            List.length_singleton, offU]
          refine ⟨by split_ifs <;> omega, fun k hk ↦ ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0; split_ifs <;> (simp; omega)
        · simp only [hK, hc2, eq_self, btrpqSymA_ne_B.symm, ↓reduceIte,
            List.map_nil, List.length_nil, offU]
          exact ⟨by split_ifs <;> omega, fun k hk ↦ by omega⟩
      · have hne_val : u.val ≠ v.val := fun h ↦ hvu (Fin.ext h)
        interval_cases c
        · simp only [hK, hc0, List.map_nil, List.length_nil, offU]
          exact ⟨by split_ifs <;> omega, fun k hk ↦ by omega⟩
        · simp only [hK, hc1, Option.some.injEq, hvu, btrpqSymA_ne_B, ↓reduceIte,
            List.map_nil, List.length_nil, offU]
          exact ⟨by split_ifs <;> omega, fun k hk ↦ by omega⟩
        · simp only [hK, hc2, Option.some.injEq, hvu, eq_self, ↓reduceIte,
            List.map_singleton, List.length_singleton, offU]
          refine ⟨by split_ifs <;> omega, fun k hk ↦ ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0; split_ifs <;> (simp; omega)
    have hres := csrLists_eq_of_blocks Du.toAdjSigmaGraph offU (fun p ↦ p) h0 hstep
    have hEu : Du.toSigmaGraph.edges.card = N := by
      have h1 := (encodeAdjGraph_spec Du.toAdjSigmaGraph).2.2.2.2.2.2.2.1
      have h2 := hres.1 (3 * N) (by simp [Du, btrpqPlusAdvDB]; ring_nf; exact le_rfl)
      rw [show Du.numVerts * (Fintype.card (Fin 2) + 1) = 3 * N by
        simp [Du, btrpqPlusAdvDB]; ring] at h1
      rw [← h2] at h1
      have hne : 3 * N ≠ 3 * u.val + 2 := by have := u.isLt; omega
      simp [offU, hne] at h1; omega
    exact ⟨fun i hi ↦ (hres.1 i (by simpa [Du, btrpqPlusAdvDB, hK, mul_comm] using hi)).symm,
      fun p hp ↦ (hres.2 p (by rw [hEu]; exact hp)).symm, hEu⟩
  have hlen_eq : ∀ b, inpu.bankLen b = inp0.bankLen b := by
    intro b
    by_cases hb : b < 4
    · interval_cases b
      · simp [inpu, inp0, encodeDBQuery_eq, encodeAdjGraph_eq]
      · have h1 := (encodeAdjGraph_spec D0.toAdjSigmaGraph).2.1
        have h2 := (encodeAdjGraph_spec Du.toAdjSigmaGraph).2.1
        simp only [inpu, inp0, RAMInput.bankLen_eq, encodeDBQuery_eq,
          show (1 : ℕ) < 4 by omega, show (1 : ℕ) < 3 by omega, ↓reduceIte]
        change (encodeAdjGraph Du.toAdjSigmaGraph).bankLen 1 =
          (encodeAdjGraph D0.toAdjSigmaGraph).bankLen 1
        rw [h1, h2]; rfl
      · have h1 := (encodeAdjGraph_spec D0.toAdjSigmaGraph).2.2.1
        have h2 := (encodeAdjGraph_spec Du.toAdjSigmaGraph).2.2.1
        simp only [inpu, inp0, RAMInput.bankLen_eq, encodeDBQuery_eq,
          show (2 : ℕ) < 4 by omega, show (2 : ℕ) < 3 by omega, ↓reduceIte]
        change (encodeAdjGraph Du.toAdjSigmaGraph).bankLen 2 =
          (encodeAdjGraph D0.toAdjSigmaGraph).bankLen 2
        rw [h1, h2, hE0, hCSRu_both.2.2]
      · simp [inpu, inp0, encodeDBQuery_eq]
    · simp [inpu, inp0, RAMInput.bankLen_eq, encodeDBQuery_eq, hb]
  refine ⟨hlen_eq, fun ⟨b, i⟩ hne ↦ ?_⟩
  by_cases hb : b < 4
  · interval_cases b
    · have hlt3 : ∀ (G : AdjGraphDB (Fin 2)),
          (encodeDBQuery (G, q)).read 0 i = (encodeAdjGraph G.toAdjSigmaGraph).read 0 i :=
        fun _ ↦ by simp [RAMInput.read_eq, encodeDBQuery_eq, encodeAdjGraph_eq]
      rw [hlt3 D0, hlt3 Du]
      by_cases hi : i < 3
      · interval_cases i
        · rw [(encodeAdjGraph_spec D0.toAdjSigmaGraph).2.2.2.1,
            (encodeAdjGraph_spec Du.toAdjSigmaGraph).2.2.2.1]; rfl
        · rw [(encodeAdjGraph_spec D0.toAdjSigmaGraph).2.2.2.2.1,
            (encodeAdjGraph_spec Du.toAdjSigmaGraph).2.2.2.2.1]
        · rw [(encodeAdjGraph_spec D0.toAdjSigmaGraph).2.2.2.2.2.1,
            (encodeAdjGraph_spec Du.toAdjSigmaGraph).2.2.2.2.2.1, hE0, hCSRu_both.2.2]
      · simp [RAMInput.read_eq, encodeAdjGraph_eq, hi]
    · by_cases hi : i ≤ 3 * N
      · have hlt3 : ∀ (G : AdjGraphDB (Fin 2)),
            (encodeDBQuery (G, q)).read 1 i = (encodeAdjGraph G.toAdjSigmaGraph).read 1 i :=
          fun _ ↦ by simp [RAMInput.read_eq, encodeDBQuery_eq, encodeAdjGraph_eq]
        rw [hlt3 D0, hlt3 Du, hCSR0 i hi, hCSRu_both.1 i hi]
        have hi_ne : i ≠ 3 * u.val + 2 := fun h ↦ hne (Prod.ext rfl h)
        simp [offU, hi_ne]
      · have hbl0 : inp0.len 1 = 3 * N + 1 := by
          have := (encodeAdjGraph_spec D0.toAdjSigmaGraph).2.1
          simpa [inp0, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq, D0,
            btrpqPlusAdvDB, hK, mul_comm] using this
        have hblu : inpu.len 1 = 3 * N + 1 := by
          have h := hlen_eq 1
          simp only [RAMInput.bankLen_eq, inpu, inp0, encodeDBQuery_eq,
            show (1 : ℕ) < 4 by omega, ↓reduceIte] at h
          change inpu.len 1 = inp0.len 1 at h
          rw [h, hbl0]
        simp [RAMInput.read_eq, inp0, inpu, hbl0, hblu, show ¬ i < 3 * N + 1 by omega]
    · by_cases hi : i < N
      · have hlt3 : ∀ (G : AdjGraphDB (Fin 2)),
            (encodeDBQuery (G, q)).read 2 i = (encodeAdjGraph G.toAdjSigmaGraph).read 2 i :=
          fun _ ↦ by simp [RAMInput.read_eq, encodeDBQuery_eq, encodeAdjGraph_eq]
        rw [hlt3 D0, hlt3 Du, hDst0 i hi, hCSRu_both.2.1 i hi]
      · have hbl0 : inp0.len 2 = N := by
          have := (encodeAdjGraph_spec D0.toAdjSigmaGraph).2.2.1
          simpa [inp0, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq, hE0] using this
        have hblu : inpu.len 2 = N := by
          have h := hlen_eq 2
          simp only [RAMInput.bankLen_eq, inpu, inp0, encodeDBQuery_eq,
            show (2 : ℕ) < 4 by omega, ↓reduceIte] at h
          change inpu.len 2 = inp0.len 2 at h
          rw [h, hbl0]
        simp [RAMInput.read_eq, inp0, inpu, hbl0, hblu, hi]
    · simp [RAMInput.read_eq, encodeDBQuery_eq]
  · simp [RAMInput.read_eq, encodeDBQuery_eq, hb]

/-- **Unconditional zero-preprocessing impossibility for `BTRPQPlus`** (Theorem 7.8 edge case):
over `Fin 2`, no `RAMEnumerator` can enumerate `BTRPQPlus` with `O(1)` preprocessing (independent
of `|V_D|`) and `O(max 1 Δ(D))` delay. -/
theorem not_btrpqPlus_without_preproc :
    ¬ ∃ E : RAMEnumerator,
      E.EnumeratesOn (fun p : AdjGraphDB (Fin 2) × RE (Fin 2) ↦ p.2 ∈ BTRPQPlus)
        encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2) ∧
      E.HasPrepAndDelayOn (fun p : AdjGraphDB (Fin 2) × RE (Fin 2) ↦ p.2 ∈ BTRPQPlus)
        encodeDBQuery (fun p ↦ p.1.rpqEvalNat p.2)
        (fun p ↦ (p.2.size : ℝ))
        (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ)) := by
  rintro ⟨E, hEnum, ⟨C₁, hC₁, hP⟩, ⟨C₂, hC₂, hD⟩⟩
  set q : RE (Fin 2) := .plus (.atom (some btrpqSymA))
  have hq : q ∈ BTRPQPlus := ⟨.atom (some btrpqSymA), .sym btrpqSymA, rfl⟩
  set N : ℕ := Nat.ceil (C₁ * max 1 (q.size : ℝ) + C₂ * 1 + 6) + 2
  set D0 := btrpqPlusAdvDB N none
  set inp0 := encodeDBQuery (D0, q)
  set M := E.toNonemptyDecider
  -- Bound `M.time inp0 ≤ N`
  have hP0 := hP (D0, q) hq
  have hD0 := hD (D0, q) hq
  have hdeg0 : (D0.toGraphDB.maxDegree : ℝ) ≤ 1 := by
    exact_mod_cast btrpqPlusAdvDB_maxDegree_le N none
  have hmax_deg : max 1 (D0.toGraphDB.maxDegree : ℝ) = 1 := max_eq_left hdeg0
  rw [hmax_deg] at hD0
  have hMtime : M.time inp0 ≤
      (E.runAll inp0 ((D0.rpqEvalNat q).card + 1)).2.1 +
      (E.runAll inp0 ((D0.rpqEvalNat q).card + 1)).2.2.1 + 4 := by
    have hE0 := hEnum (D0, q) hq
    rcases hPr : E.prep.exec inp0 .init with ⟨st0, sp, mp⟩
    rcases hNx : E.next.exec inp0 st0 with ⟨st1, sn, mn⟩
    have hrun_all : (E.runAll inp0 ((D0.rpqEvalNat q).card + 1)).2.1 = 1 + sp ∧
        1 + sn ≤ (E.runAll inp0 ((D0.rpqEvalNat q).card + 1)).2.2.1 := by
      dsimp only [RAMEnumerator.runAll_eq]
      rw [hPr]; dsimp only [RAMEnumerator.runTrace_zero, RAMEnumerator.runTrace_succ]
      rw [hNx]; dsimp only
      split_ifs <;> simp
    have hMexec : M.time inp0 = 1 + (sp + sn + 3) := by
      dsimp [-ne_eq, M, RAMEnumerator.toNonemptyDecider_eq, WordRAM.time_eq,
        WordRAM.runInit_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hPr]; dsimp only; rw [hNx]; dsimp only
      by_cases hc : st1.regs E.hasItemReg = 0 <;> simp [hc, Nat.add_assoc]
    omega
  have hMtime_lt : M.time inp0 < N := by
    have hR : (M.time inp0 : ℝ) ≤ C₁ * max 1 (q.size : ℝ) + C₂ * 1 + 4 := by
      have h1 : (M.time inp0 : ℝ) ≤
          ((E.runAll inp0 ((D0.rpqEvalNat q).card + 1)).2.1 : ℝ) +
          ((E.runAll inp0 ((D0.rpqEvalNat q).card + 1)).2.2.1 : ℝ) + 4 := by
        exact_mod_cast hMtime
      linarith
    have hNge : C₁ * max 1 (q.size : ℝ) + C₂ * 1 + 6 ≤
        (Nat.ceil (C₁ * max 1 (q.size : ℝ) + C₂ * 1 + 6) : ℝ) :=
      Nat.le_ceil _
    have hNgt : (M.time inp0 : ℝ) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    exact_mod_cast hNgt
  -- Pigeonhole over the `N` single-cell flip positions `(1, 3 * u + 2)`
  set S : Finset (ℕ × ℕ) := (Finset.range N).image (fun u ↦ (1, 3 * u + 2))
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h ↦ by
      have := congrArg Prod.snd h; dsimp at this; omega), Finset.card_range]
  have hcard : (M.prog.reads inp0 .init).card < S.card := by
    have h1 := M.prog.card_reads_le_steps inp0 .init
    change (M.prog.reads inp0 .init).card ≤ (M.runInit inp0).2.1 at h1
    simp only [WordRAM.time_eq] at hMtime_lt
    omega
  obtain ⟨cell, hcellS, hnot_read⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rcases Finset.mem_image.mp hcellS with ⟨u, huN, rfl⟩
  have hu_lt : u < N := Finset.mem_range.mp huN
  set Du := btrpqPlusAdvDB N (some ⟨u, hu_lt⟩)
  set inpu := encodeDBQuery (Du, q)
  obtain ⟨hlen_eq, hagree⟩ := btrpqPlusAdvDB_csr_agree N ⟨u, hu_lt⟩
  have hrun := M.prog.exec_eq_of_agree_on_reads inp0 inpu (fun b ↦ (hlen_eq b).symm) .init
    (fun q' hq' ↦ hagree q' (fun h ↦ hnot_read (h ▸ hq')))
  -- Compare `M.evalRaw` on `inp0` (where `q(D0) = ∅`) vs `inpu` (where `(u, u) ∈ q(Du)`)
  have hMout : ∀ (D : AdjGraphDB (Fin 2)),
      ((M.evalRaw (encodeDBQuery (D, q))).read 0 0 = 1 ↔ (D.rpqEvalNat q).Nonempty) := by
    intro D
    have hED := hEnum (D, q) hq
    dsimp only [RAMEnumerator.EnumeratesOn_iff] at hED
    rcases hPr : E.prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hNx : E.next.exec (encodeDBQuery (D, q)) st0 with ⟨st1, sn, mn⟩
    rw [hPr] at hED; dsimp only [RAMEnumerator.runTrace_zero, RAMEnumerator.runTrace_succ] at hED
    rw [hNx] at hED; dsimp only at hED
    have heval : (M.evalRaw (encodeDBQuery (D, q))).read 0 0 =
        if st1.regs E.hasItemReg ≠ 0 then 1 else 0 := by
      dsimp only [M, RAMEnumerator.toNonemptyDecider_eq, WordRAM.evalRaw_eq, WordRAM.runInit_eq,
        RAMInput.read_eq]
      have hseq : ∀ p₁ p₂ s, (RAMProg.seq p₁ p₂).exec (encodeDBQuery (D, q)) s =
          let r1 := p₁.exec (encodeDBQuery (D, q)) s
          let r2 := p₂.exec (encodeDBQuery (D, q)) r1.1
          (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
      change (if 0 < 1 ∧ 0 < ((RAMProg.seq (.seq E.prep E.next)
          (.seq (.ite (.reg E.hasItemReg) (.store (.lit 0) (.lit 0) (.lit 1))
            (.store (.lit 0) (.lit 0) (.lit 0))) (.assign _ (.lit 1)))).exec
            (encodeDBQuery (D, q)) .init).1.regs _ then _ else 0) = _
      simp only [hseq, hPr, hNx]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      by_cases hne : st1.regs E.hasItemReg ≠ 0
      · simp [hne, RAMState.setMem_eq]
      · simp [hne, RAMState.setMem_eq]
    rw [heval]
    by_cases hne : st1.regs E.hasItemReg ≠ 0
    · simp only [eq_true hne, ↓reduceIte, true_iff]
      have h0 : ¬ st1.regs E.hasItemReg = 0 := hne
      simp only [h0, ↓reduceIte] at hED
      exact ⟨(st1.regs E.outFstReg, st1.regs E.outSndReg), (hED.2.2.1 _).mp (by simp)⟩
    · have h0 : st1.regs E.hasItemReg = 0 := Classical.not_not.mp hne
      simp only [hne, ↓reduceIte, zero_ne_one, false_iff]
      simp only [h0, ↓reduceIte] at hED
      rintro ⟨p, hp⟩
      exact List.not_mem_nil ((hED.2.2.1 p).mpr hp)
  have heval_eq : M.evalRaw inpu = M.evalRaw inp0 := by
    simp only [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hrun]
  have hne_u : (Du.rpqEvalNat q).Nonempty := ⟨(u, u), btrpqPlusAdvDB_eval_some N ⟨u, hu_lt⟩⟩
  have h1u : (M.evalRaw inpu).read 0 0 = 1 := (hMout Du).mpr hne_u
  rw [heval_eq] at h1u
  have hne_0 : (D0.rpqEvalNat q).Nonempty := (hMout D0).mp h1u
  rw [btrpqPlusAdvDB_eval_none N] at hne_0
  exact Finset.not_nonempty_empty hne_0

end

end Papers.arxiv_2101_01945

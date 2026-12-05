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

public import Papers.arxiv_2101_01945.RestrictedRPQAlt
public import Papers.arxiv_2101_01945.RestrictedRPQBTRPQ
public import Papers.arxiv_2101_01945.RestrictedRPQSRPQ

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.3: Combined `SRPQ ∪ BTRPQ` Enumerator & Theorem 7.10 (`restrictedRPQEnumTheorem`)

Combines `srpqEnumRAM` and `btrpqEnumRAM` via an `O(1)` prefix-token dispatcher into
`srpqBtrpqEnumRAM`, then applies **Lemma 7.7** (`alternationConstructionLemma`) to prove
**Theorem 7.10** (`restrictedRPQEnumTheorem`) for `AltClosure (SRPQ ∪ BTRPQ)`.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Prefix-token distinction: every `IsSymAlt r` has first token `≠ K` (where `K = |Σ| + 1`),
since its tokens contain only symbol atoms (`1 .. K - 1`) and alternations (`K + 2`). -/
private theorem IsSymAlt.prefixToken0_ne_plus {Sym : Type*} [Fintype Sym] {r : RE Sym}
    (hr : IsSymAlt r) : r.toPrefixTokens.getD 0 0 ≠ Fintype.card Sym + 1 := by
  induction hr with
  | sym a =>
    simp only [RE.toPrefixTokens_atom_some,
      List.getD_cons_zero]
    have := (Fintype.equivFin Sym a).isLt; omega
  | alt _ _ _ _ =>
    simp only [
      RE.toPrefixTokens_alt, List.getD_cons_zero]; omega

/-- Combined semi-sorted Word-RAM enumerator for `SRPQ ∪ BTRPQ`: checks in `O(1)` whether the
query prefix tokens start with `K` (`BTRPQPlus`) or `[K + 2, K]` (`BTRPQStar`), then dispatches to
`btrpqEnumRAM` or `srpqEnumRAM` shifted to registers `≥ 10`. -/
@[expose] def srpqBtrpqEnumRAM : RAMEnumerator where
  wExp := max btrpqEnumRAM.wExp srpqEnumRAM.wExp + 2
  hwExp := by have := btrpqEnumRAM.hwExp; omega
  prep := RAMProg.seqList
    [ .readIn 4 0 (.lit 1)
    , .readIn 5 3 (.lit 0)
    , .readIn 6 3 (.lit 1)
    , .assign 0 (.lit 0)
    , .ite (.binOp .eq (.reg 5) (.reg 4))
        (.assign 0 (.lit 1))
        (.ite (.binOp .eq (.reg 5) (.binOp .add (.reg 4) (.lit 2)))
          (.ite (.binOp .eq (.reg 6) (.reg 4))
            (.assign 0 (.lit 1))
            .skip)
          .skip)
    , .ite (.reg 0)
        (btrpqEnumRAM.prep.shiftRegs 10)
        (srpqEnumRAM.prep.shiftRegs 10) ]
  next := .ite (.reg 0)
    (RAMProg.seqList
      [ btrpqEnumRAM.next.shiftRegs 10
      , .assign 1 (.reg (10 + btrpqEnumRAM.hasItemReg))
      , .assign 2 (.reg (10 + btrpqEnumRAM.outFstReg))
      , .assign 3 (.reg (10 + btrpqEnumRAM.outSndReg)) ])
    (RAMProg.seqList
      [ srpqEnumRAM.next.shiftRegs 10
      , .assign 1 (.reg (10 + srpqEnumRAM.hasItemReg))
      , .assign 2 (.reg (10 + srpqEnumRAM.outFstReg))
      , .assign 3 (.reg (10 + srpqEnumRAM.outSndReg)) ])
  hasItemReg := 1
  outFstReg := 2
  outSndReg := 3

private theorem srpqBtrpq_with_triple {α β γ : Type*} (t : α × β × γ) {P : Prop}
    (h : ∀ a b c, t = (a, b, c) → P) : P :=
  h t.1 t.2.1 t.2.2 rfl

private theorem srpqBtrpq_with_quad {α β γ δ : Type*} (t : α × β × γ × δ) {P : Prop}
    (h : ∀ a b c d, t = (a, b, c, d) → P) : P :=
  h t.1 t.2.1 t.2.2.1 t.2.2.2 rfl

private theorem srpqBtrpq_exec_seqList_append (xs ys : List RAMProg) (inp : RAMInput)
    (st : RAMState) :
    (RAMProg.seqList (xs ++ ys)).exec inp st =
      (RAMProg.seq (RAMProg.seqList xs) (RAMProg.seqList ys)).exec inp st := by
  induction xs generalizing st with
  | nil =>
    dsimp [-ne_eq, List.nil_append, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact Prod.ext rfl (Prod.ext (Nat.zero_add _).symm (Nat.zero_max _).symm)
  | cons p xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        dsimp [-ne_eq, List.append_nil, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        exact Prod.ext rfl (Prod.ext (Nat.add_zero _).symm (Nat.max_zero _).symm)
      | cons y ys =>
        dsimp [-ne_eq, List.cons_append, List.nil_append]
    | cons p2 xs' =>
      dsimp [-ne_eq, List.cons_append, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      rw [← List.cons_append, ih]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      exact Prod.ext rfl (Prod.ext (Nat.add_assoc _ _ _).symm (max_assoc _ _ _).symm)

/-- Monotonicity of `TraceWordBounded` in the starting time offset. -/
private theorem srpqBtrpq_twb_mono (inp : RAMInput) :
    ∀ (g a b : ℕ) (z : RAMState), a ≤ b →
      srpqBtrpqEnumRAM.TraceWordBounded inp g a z →
      srpqBtrpqEnumRAM.TraceWordBounded inp g b z := by
  intro g
  induction g with
  | zero => intro _ _ _ _ _; trivial
  | succ g ihg =>
    intro a b z hab hz
    simp only [RAMEnumerator.TraceWordBounded_succ] at hz ⊢
    apply srpqBtrpq_with_triple (srpqBtrpqEnumRAM.next.exec inp z)
    intro z1 sz mz hnx
    rw [hnx] at hz ⊢; dsimp only at hz ⊢
    refine ⟨hz.1.trans (Nat.pow_le_pow_left (by omega) _), ?_⟩
    rcases hz.2 with h | h
    · exact Or.inl h
    · exact Or.inr (ihg (a + 1 + sz) (b + 1 + sz) z1 (by omega) h)

/-- Trace simulation for a shifted sub-enumerator dispatched via `reg 0 = tag`. -/
private theorem srpqBtrpq_trace_sim (inp : RAMInput) (useBtrpq : Bool) :
    let sub := if useBtrpq then btrpqEnumRAM else srpqEnumRAM
    ∀ (fuel t0 bSub : ℕ) (stSub stHost : RAMState),
      stHost.regs 0 = (if useBtrpq then 1 else 0) →
      (∀ r, stHost.regs (10 + r) = stSub.regs r) →
      stHost.mem = stSub.mem →
      (∀ r, stSub.regs r ≤ bSub) →
      (∀ b a, stSub.mem b a ≤ bSub) →
      bSub ≤ (inp.baseBound + t0 + 2) ^ sub.wExp →
      sub.TraceWordBounded inp fuel t0 stSub →
      let (itemsS, dS, _, doneS) := sub.runTrace inp fuel stSub
      let (itemsH, dH, _, doneH) := srpqBtrpqEnumRAM.runTrace inp fuel stHost
      itemsH = itemsS ∧ doneH = doneS ∧ dH ≤ dS + 5 ∧
      srpqBtrpqEnumRAM.TraceWordBounded inp fuel t0 stHost := by
  intro sub fuel
  induction fuel with
  | zero =>
    intro t0 bSub stSub stHost _ _ _ _ _ _ _
    simp [RAMEnumerator.runTrace_zero,
      RAMEnumerator.TraceWordBounded_zero]
  | succ f ih =>
    intro t0 bSub stSub stHost h0 hregs hmem hsr hsm hbSub htwb
    simp only [RAMEnumerator.runTrace_succ, RAMEnumerator.TraceWordBounded_succ] at htwb ⊢
    apply srpqBtrpq_with_triple (sub.next.exec inp stSub)
    intro stSub1 s1 m1 hnx
    rw [hnx] at htwb ⊢; dsimp only at htwb ⊢
    have hsh := sub.next.exec_shiftRegs 10 inp stSub stHost hregs hmem
    apply srpqBtrpq_with_triple ((sub.next.shiftRegs 10).exec inp stHost)
    intro stH1 sH1 mH1 hshE
    rw [hnx, hshE] at hsh; dsimp only at hsh
    obtain ⟨hH1_r, hH1_lo, hH1_m, hsEq, hmEq⟩ := hsh
    have hHostNx : srpqBtrpqEnumRAM.next.exec inp stHost =
        ((((stH1.setReg 1 (stSub1.regs sub.hasItemReg)).setReg 2
          (stSub1.regs sub.outFstReg)).setReg 3 (stSub1.regs sub.outSndReg)),
         s1 + 4,
         max (if useBtrpq then 1 else 0)
           (max m1 (max (stSub1.regs sub.hasItemReg)
             (max (stSub1.regs sub.outFstReg) (stSub1.regs sub.outSndReg))))) := by
      cases useBtrpq
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0
        simp only [sub, Bool.false_eq_true, ↓reduceIte] at hshE hH1_r ⊢
        dsimp [-ne_eq, srpqBtrpqEnumRAM, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [h0, ne_self_iff_false, ↓reduceIte, hshE,
          RAMState.setReg_regs_ne _ (by omega : 10 + srpqEnumRAM.outFstReg ≠ 1),
          RAMState.setReg_regs_ne _ (by omega : 10 + srpqEnumRAM.outSndReg ≠ 2),
          RAMState.setReg_regs_ne _ (by omega : 10 + srpqEnumRAM.outSndReg ≠ 1), hH1_r, hsEq, hmEq]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      · simp only [↓reduceIte] at h0
        simp only [sub, ↓reduceIte] at hshE hH1_r ⊢
        dsimp [-ne_eq, srpqBtrpqEnumRAM, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [h0, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hshE,
          RAMState.setReg_regs_ne _ (by omega : 10 + btrpqEnumRAM.outFstReg ≠ 1),
          RAMState.setReg_regs_ne _ (by omega : 10 + btrpqEnumRAM.outSndReg ≠ 2),
          RAMState.setReg_regs_ne _ (by omega : 10 + btrpqEnumRAM.outSndReg ≠ 1), hH1_r, hsEq, hmEq]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    rw [hHostNx]; dsimp only
    set stHF := (((stH1.setReg 1 (stSub1.regs sub.hasItemReg)).setReg 2
      (stSub1.regs sub.outFstReg)).setReg 3 (stSub1.regs sub.outSndReg))
    have hHF1 : stHF.regs 1 = stSub1.regs sub.hasItemReg := by simp [stHF]
    have hHF2 : stHF.regs 2 = stSub1.regs sub.outFstReg := by simp [stHF]
    have hHF3 : stHF.regs 3 = stSub1.regs sub.outSndReg := by simp [stHF]
    have hHF0 : stHF.regs 0 = (if useBtrpq then 1 else 0) := by
      simp [stHF, hH1_lo 0 (by omega), h0]
    have hHFr : ∀ r, stHF.regs (10 + r) = stSub1.regs r := fun r ↦ by
      simp [stHF, show 10 + r ≠ 3 by omega, show 10 + r ≠ 2 by omega, show 10 + r ≠ 1 by omega,
        hH1_r r]
    have hst1_bd := RAMProg.state_le_max_exec sub.next inp stSub bSub hsr hsm
    rw [hnx] at hst1_bd; dsimp only at hst1_bd
    set bSub1 := max bSub m1
    have hbSub1 : bSub1 ≤ (inp.baseBound + (t0 + 1 + s1) + 2) ^ sub.wExp :=
      max_le (hbSub.trans (Nat.pow_le_pow_left (by omega) _)) htwb.1
    have hwExp_le : sub.wExp ≤ max btrpqEnumRAM.wExp srpqEnumRAM.wExp + 2 := by
      cases useBtrpq <;> dsimp only [sub] <;> simp <;> omega
    have hpow_le : (inp.baseBound + (t0 + 1 + s1) + 2) ^ sub.wExp ≤
        (inp.baseBound + (t0 + 1 + (s1 + 4)) + 2) ^
          (max btrpqEnumRAM.wExp srpqEnumRAM.wExp + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hwExp_le)
    have h1_le : 1 ≤ (inp.baseBound + (t0 + 1 + (s1 + 4)) + 2) ^
        (max btrpqEnumRAM.wExp srpqEnumRAM.wExp + 2) := Nat.one_le_pow _ _ (by omega)
    have hmH_wb : max (if useBtrpq then 1 else 0)
        (max m1 (max (stSub1.regs sub.hasItemReg)
          (max (stSub1.regs sub.outFstReg) (stSub1.regs sub.outSndReg)))) ≤
        (inp.baseBound + (t0 + 1 + (s1 + 4)) + 2) ^
          (max btrpqEnumRAM.wExp srpqEnumRAM.wExp + 2) := by
      have hflag_le : (if useBtrpq = true then 1 else 0) ≤
          (inp.baseBound + (t0 + 1 + (s1 + 4)) + 2) ^
            (max btrpqEnumRAM.wExp srpqEnumRAM.wExp + 2) := by
        cases useBtrpq
        · exact Nat.zero_le _
        · exact Nat.one_le_pow _ _ (by omega)
      refine max_le hflag_le (max_le (htwb.1.trans hpow_le)
        (max_le ((hst1_bd.1 _).trans (hbSub1.trans hpow_le))
          (max_le ((hst1_bd.1 _).trans (hbSub1.trans hpow_le))
            ((hst1_bd.1 _).trans (hbSub1.trans hpow_le)))))
    have hHostItem : stHF.regs srpqBtrpqEnumRAM.hasItemReg = stSub1.regs sub.hasItemReg := hHF1
    have hHostFst : stHF.regs srpqBtrpqEnumRAM.outFstReg = stSub1.regs sub.outFstReg := hHF2
    have hHostSnd : stHF.regs srpqBtrpqEnumRAM.outSndReg = stSub1.regs sub.outSndReg := hHF3
    by_cases hdone0 : stSub1.regs sub.hasItemReg = 0
    · have hdoneH : stHF.regs srpqBtrpqEnumRAM.hasItemReg = 0 := hHostItem.trans hdone0
      simp only [hdone0, hdoneH, ↓reduceIte]
      exact ⟨trivial, trivial, by omega,
        ⟨by have h := hmH_wb; rw [hdone0] at h; exact h, Or.inl trivial⟩⟩
    · have hdoneH : stHF.regs srpqBtrpqEnumRAM.hasItemReg ≠ 0 := by rw [hHostItem]; exact hdone0
      simp only [hdone0, hdoneH, ↓reduceIte, hHostFst, hHostSnd]
      have htwb' : sub.TraceWordBounded inp f (t0 + 1 + s1) stSub1 :=
        htwb.2.resolve_left hdone0
      have hRec := ih (t0 + 1 + s1) bSub1 stSub1 stHF hHF0 hHFr hH1_m
        hst1_bd.1 hst1_bd.2 hbSub1 htwb'
      apply srpqBtrpq_with_quad (sub.runTrace inp f stSub1)
      intro itS dS' mS' dnS htS
      apply srpqBtrpq_with_quad (srpqBtrpqEnumRAM.runTrace inp f stHF)
      intro itH dH' mH' dnH htH
      rw [htS, htH] at hRec ⊢; dsimp only at hRec ⊢
      refine ⟨congrArg _ hRec.1, hRec.2.1, max_le (by omega) (by omega),
        ⟨hmH_wb, Or.inr (srpqBtrpq_twb_mono inp f _ _ stHF (by omega) hRec.2.2.2)⟩⟩

/-- Preprocessing dispatch for `srpqBtrpqEnumRAM`: executes the `O(1)` prefix-token classifier and
routes to `btrpqEnumRAM.prep` or `srpqEnumRAM.prep` shifted to registers `≥ 10`. -/
private theorem srpqBtrpq_prep_dispatch {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (useBtrpq : Bool)
    (hB : useBtrpq = true → q ∈ BTRPQ) (hS : useBtrpq = false → q ∈ SRPQ)
    (stSub : RAMState) (spS mpS : ℕ)
    (hpS : (if useBtrpq then btrpqEnumRAM else srpqEnumRAM).prep.exec (encodeDBQuery (D, q)) .init =
      (stSub, spS, mpS))
    (stH : RAMState) (spH mpH : ℕ)
    (hpH : srpqBtrpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init = (stH, spH, mpH)) :
    let inp := encodeDBQuery (D, q)
    stH.regs 0 = (if useBtrpq then 1 else 0) ∧
    (∀ r, stH.regs (10 + r) = stSub.regs r) ∧
    stH.mem = stSub.mem ∧
    spS ≤ spH ∧ spH ≤ spS + 14 ∧
    mpH ≤ max (inp.baseBound + 3) mpS := by
  classical
  dsimp only
  set inp := encodeDBQuery (D, q)
  set K := Fintype.card Sym + 1
  have hK_read : inp.read 0 1 = K := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).read 0 1 = K :=
      (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.2.2.1
    have h2 : inp.read 0 1 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 1 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    exact h2.trans h1
  have hK_le : K ≤ inp.baseBound := by rw [← hK_read]; exact inp.read_le_baseBound 0 1
  have ht0_le : inp.read 3 0 ≤ inp.baseBound := inp.read_le_baseBound 3 0
  have ht1_le : inp.read 3 1 ≤ inp.baseBound := inp.read_le_baseBound 3 1
  have htok_eq : ∀ j, inp.read 3 j = q.toPrefixTokens.getD j 0 := fun j ↦ by
    simp only [inp, encodeDBQuery_eq, RAMInput.read_eq, show (3 : ℕ) < 4 by decide,
      show ¬ ((3 : ℕ) < 3) by decide, ↓reduceIte, true_and]
    by_cases h : j < q.toPrefixTokens.length
    · simp [h]
    · simp [h, List.getD_eq_getElem?_getD]
  have hcond : (inp.read 3 0 = K ∨ (inp.read 3 0 = K + 2 ∧ inp.read 3 1 = K)) ↔
      useBtrpq = true := by
    cases useBtrpq
    · simp only [Bool.false_eq_true, iff_false, not_or, not_and]
      rcases hS rfl with hr | ⟨r₁, r₂, hr₁, _, rfl⟩
      · refine ⟨by rw [htok_eq 0]; exact hr.prefixToken0_ne_plus, fun h0 ↦ ?_⟩
        cases hr with
        | sym a =>
          rw [htok_eq 0] at h0; simp only [
            RE.toPrefixTokens_atom_some,
            List.getD_cons_zero] at h0
          have := (Fintype.equivFin Sym a).isLt; omega
        | @alt α₁ β₁ hα _ =>
          rw [htok_eq 1]; simp only [
            RE.toPrefixTokens_alt, List.getD_cons_succ]
          have hne := hα.prefixToken0_ne_plus
          have hpos : 0 < α₁.toPrefixTokens.length := by
            rw [RE.length_toPrefixTokens]; exact RE.one_le_nodeCount α₁
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpos,
            ← List.getD_eq_getElem?_getD]
          exact hne
      · rw [htok_eq 0]; simp only [
          RE.toPrefixTokens_concat,
          List.getD_cons_zero]; omega
    · simp only [iff_true]
      rcases hB rfl with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
      · right; rw [htok_eq 0, htok_eq 1]; simp [RE.star_eq, K]
      · left; rw [htok_eq 0]; simp [K]
  let pPreList : List RAMProg :=
    [ .readIn 4 0 (.lit 1), .readIn 5 3 (.lit 0), .readIn 6 3 (.lit 1), .assign 0 (.lit 0)
    , .ite (.binOp .eq (.reg 5) (.reg 4))
        (.assign 0 (.lit 1))
        (.ite (.binOp .eq (.reg 5) (.binOp .add (.reg 4) (.lit 2)))
          (.ite (.binOp .eq (.reg 6) (.reg 4)) (.assign 0 (.lit 1)) .skip)
          .skip) ]
  have hprefix :
      let (stP, sP, mP) := (RAMProg.seqList pPreList).exec inp .init
      stP.regs 0 = (if useBtrpq then 1 else 0) ∧
      (∀ r, stP.regs (10 + r) = 0) ∧
      stP.mem = RAMState.init.mem ∧ sP ≤ 12 ∧ mP ≤ inp.baseBound + 3 := by
    dsimp [-ne_eq, pPreList, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [hK_read, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 0),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 0),
      RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 0)]
    by_cases h1 : inp.read 3 0 = K
    · have hu : useBtrpq = true := hcond.mp (Or.inl h1)
      subst hu
      simp only [h1, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
      refine ⟨by simp, fun r ↦ by simp [show 10 + r ≠ 6 by omega, show 10 + r ≠ 5 by omega,
        show 10 + r ≠ 4 by omega, RAMState.init_eq], rfl, by omega,
        by repeat' first | apply max_le | omega⟩
    · simp only [h1, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
      by_cases h2 : inp.read 3 0 = K + 2
      · simp only [h2, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
        by_cases h3 : inp.read 3 1 = K
        · have hu : useBtrpq = true := hcond.mp (Or.inr ⟨h2, h3⟩)
          subst hu
          simp only [h3, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
          refine ⟨by simp, fun r ↦ by simp [show 10 + r ≠ 6 by omega, show 10 + r ≠ 5 by omega,
            show 10 + r ≠ 4 by omega, RAMState.init_eq], rfl, by omega,
            by repeat' first | apply max_le | omega⟩
        · have hu : useBtrpq = false := Bool.eq_false_iff.mpr fun ht ↦ by
            rcases hcond.mpr ht with h | ⟨_, h⟩ <;> [exact h1 h; exact h3 h]
          subst hu
          simp only [h3, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
          refine ⟨by simp, fun r ↦ by simp [show 10 + r ≠ 6 by omega, show 10 + r ≠ 5 by omega,
            show 10 + r ≠ 4 by omega, RAMState.init_eq], rfl, by omega,
            by repeat' first | apply max_le | omega⟩
      · have hu : useBtrpq = false := Bool.eq_false_iff.mpr fun ht ↦ by
          rcases hcond.mpr ht with h | ⟨h, _⟩ <;> [exact h1 h; exact h2 h]
        subst hu
        simp only [h2, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        refine ⟨by simp, fun r ↦ by simp [show 10 + r ≠ 6 by omega, show 10 + r ≠ 5 by omega,
          show 10 + r ≠ 4 by omega, RAMState.init_eq], rfl, by omega,
          by repeat' first | apply max_le | omega⟩
  have hsplit : srpqBtrpqEnumRAM.prep.exec inp .init =
      (RAMProg.seq (RAMProg.seqList pPreList)
        (.ite (.reg 0) (btrpqEnumRAM.prep.shiftRegs 10)
          (srpqEnumRAM.prep.shiftRegs 10))).exec inp .init :=
    srpqBtrpq_exec_seqList_append pPreList
      [.ite (.reg 0) (btrpqEnumRAM.prep.shiftRegs 10) (srpqEnumRAM.prep.shiftRegs 10)] inp .init
  rw [hsplit] at hpH; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel] at hpH
  apply srpqBtrpq_with_triple ((RAMProg.seqList pPreList).exec inp .init)
  intro stP sP mP hrPre
  rw [hrPre] at hprefix hpH; dsimp only at hprefix hpH
  obtain ⟨hP0, hP10, hPm, hsP, hmP⟩ := hprefix
  set sub := if useBtrpq then btrpqEnumRAM else srpqEnumRAM
  have hsh := sub.prep.exec_shiftRegs 10 inp .init stP hP10 hPm
  apply srpqBtrpq_with_triple ((sub.prep.shiftRegs 10).exec inp stP)
  intro stSh spSh mpSh hpSh
  rw [hpS, hpSh] at hsh; dsimp only at hsh
  obtain ⟨hHr, hHlo, hHm, hspEq, hmpEq⟩ := hsh
  cases useBtrpq
  · simp only [Bool.false_eq_true, ↓reduceIte] at hP0
    simp only [sub, Bool.false_eq_true, ↓reduceIte] at hpSh hspEq hmpEq ⊢
    simp only [hP0, ne_self_iff_false, ↓reduceIte, hpSh] at hpH
    cases hpH
    exact ⟨by rw [hHlo 0 (by omega), hP0], hHr, hHm, by omega, by omega, by omega⟩
  · simp only [↓reduceIte] at hP0
    simp only [sub, ↓reduceIte] at hpSh hspEq hmpEq ⊢
    simp only [hP0, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hpSh] at hpH
    cases hpH
    exact ⟨by rw [hHlo 0 (by omega), hP0], hHr, hHm, by omega, by omega, by omega⟩

private theorem srpqBtrpq_enumeratesOn_elim {I : Type*} (E : RAMEnumerator) {dom : I → Prop}
    {enc : I → RAMInput} {target : I → Finset (ℕ × ℕ)}
    (hE : E.EnumeratesOn dom enc target) (x : I) (hx : dom x)
    {st0 : RAMState} {sp mp : ℕ} (hp : E.prep.exec (enc x) .init = (st0, sp, mp))
    {items : List (ℕ × ℕ)} {d m : ℕ} {done : Bool}
    (ht : E.runTrace (enc x) ((target x).card + 1) st0 = (items, d, m, done)) :
    done = true ∧ items.Nodup ∧ (∀ p, p ∈ items ↔ p ∈ target x) ∧
    mp ≤ ((enc x).baseBound + (1 + sp) + 2) ^ E.wExp ∧
    E.TraceWordBounded (enc x) ((target x).card + 1) (1 + sp) st0 := by
  have h := hE x hx
  dsimp only at h
  rw [hp] at h; dsimp only at h
  rw [ht] at h; exact h

private theorem srpqBtrpq_runAll_elim {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) (x : I)
    {st0 : RAMState} {sp mp : ℕ} (hp : E.prep.exec (enc x) .init = (st0, sp, mp))
    {items : List (ℕ × ℕ)} {d m : ℕ} {done : Bool}
    (ht : E.runTrace (enc x) ((target x).card + 1) st0 = (items, d, m, done)) :
    E.runAll (enc x) ((target x).card + 1) = (items, 1 + sp, d, max mp m, done) := by
  dsimp only [RAMEnumerator.runAll_eq]
  rw [hp]; dsimp only; rw [ht]

/-- Per-instance correctness and complexity of `srpqBtrpqEnumRAM` on `SRPQ ∪ BTRPQ`. -/
private theorem srpqBtrpq_main {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (C₁B C₂B : ℝ)
    (hB1_all : btrpqEnumRAM.EnumeratesSemiSortedOn
      (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ BTRPQ)
      (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2))
    (hC₁B : 0 < C₁B)
    (hBpB : ∀ x : AdjGraphDB Sym × RE Sym, (fun p ↦ p.2 ∈ BTRPQ) x →
      ((btrpqEnumRAM.runAll (encodeDBQuery x)
          (((fun p : AdjGraphDB Sym × RE Sym ↦ p.1.rpqEvalNat p.2) x).card + 1)).2.1 : ℝ) ≤
        C₁B * max 1 ((fun p : AdjGraphDB Sym × RE Sym ↦ (p.1.numVerts : ℝ) + (p.2.size : ℝ)) x))
    (hBdB : ∀ x : AdjGraphDB Sym × RE Sym, (fun p ↦ p.2 ∈ BTRPQ) x →
      ((btrpqEnumRAM.runAll (encodeDBQuery x)
          (((fun p : AdjGraphDB Sym × RE Sym ↦ p.1.rpqEvalNat p.2) x).card + 1)).2.2.1 : ℝ) ≤
        C₂B * max 1 ((fun p : AdjGraphDB Sym × RE Sym ↦ (p.1.toGraphDB.maxDegree : ℝ)) x))
    (D : AdjGraphDB Sym) (q : RE Sym) (hq : q ∈ SRPQ ∪ BTRPQ)
    (stH : RAMState) (spH mpH : ℕ)
    (hpH : srpqBtrpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init = (stH, spH, mpH))
    (itH : List (ℕ × ℕ)) (dH mH : ℕ) (dnH : Bool)
    (htH : srpqBtrpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) stH =
      (itH, dH, mH, dnH)) :
    let inp := encodeDBQuery (D, q)
    let target := D.rpqEvalNat q
    let C₁S : ℝ := 46 + 24 * (Fintype.card Sym + 1 : ℝ) + 24 + 12 + 46
    let C₂S : ℝ := 63
    let C₁ : ℝ := max C₁B C₁S + 14
    let C₂ : ℝ := max C₂B C₂S + 5
    dnH = true ∧ itH.Nodup ∧ (∀ x, x ∈ itH ↔ x ∈ target) ∧
    itH.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
    mpH ≤ (inp.baseBound + (1 + spH) + 2) ^ srpqBtrpqEnumRAM.wExp ∧
    srpqBtrpqEnumRAM.TraceWordBounded inp (target.card + 1) (1 + spH) stH ∧
    ((1 + spH : ℕ) : ℝ) ≤ C₁ * max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) ∧
    (dH : ℝ) ≤ C₂ * max 1 (D.toGraphDB.maxDegree : ℝ) := by
  dsimp only
  set inp := encodeDBQuery (D, q)
  set target := D.rpqEvalNat q
  set C₁S : ℝ := 46 + 24 * (Fintype.card Sym + 1 : ℝ) + 24 + 12 + 46
  set C₂S : ℝ := 63
  set C₁ : ℝ := max C₁B C₁S + 14
  set C₂ : ℝ := max C₂B C₂S + 5
  have hbase3 : ∀ t, inp.baseBound + 3 ≤ (inp.baseBound + (1 + t) + 2) ^ srpqBtrpqEnumRAM.wExp :=
    fun t ↦ (by omega : inp.baseBound + 3 ≤ inp.baseBound + (1 + t) + 2).trans
      (Nat.le_self_pow (by have := srpqBtrpqEnumRAM.hwExp; omega) _)
  rcases hq with hS | hB
  · apply srpqBtrpq_with_triple (srpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro stSub spS mpS hpS
    apply srpqBtrpq_with_quad
      (srpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) stSub)
    intro itS dS mS dnS htS
    have hDsp := srpqBtrpq_prep_dispatch D q false (by simp) (fun _ ↦ hS) stSub spS mpS hpS
      stH spH mpH hpH
    have hSpec := srpqEnumRAM_spec_eq D q hS stSub spS mpS hpS itS dS mS dnS htS
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hDsp hSpec
    have hstSub_bd := RAMProg.state_le_max_exec srpqEnumRAM.prep inp .init 0
      (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    rw [hpS] at hstSub_bd; simp only [Nat.zero_max] at hstSub_bd
    have hSim := srpqBtrpq_trace_sim inp false (target.card + 1) (1 + spS) mpS stSub stH
      hDsp.1 hDsp.2.1 hDsp.2.2.1 hstSub_bd.1 hstSub_bd.2 hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at hSim
    rw [htS, htH] at hSim; dsimp only at hSim
    obtain ⟨h0, h10, hm, hspLe, hspHi, hmpH⟩ := hDsp
    obtain ⟨hSdn, hSnd, hSmem, hSpw, hSmp, _, hSsp, hSd⟩ := hSpec
    obtain ⟨hHit, hHdn, hHd, hHtwb⟩ := hSim
    have hwS : srpqEnumRAM.wExp ≤ srpqBtrpqEnumRAM.wExp := by dsimp [srpqBtrpqEnumRAM]; omega
    have hmpH_wb : mpH ≤ (inp.baseBound + (1 + spH) + 2) ^ srpqBtrpqEnumRAM.wExp :=
      hmpH.trans (max_le (hbase3 spH)
        (hSmp.trans ((Nat.pow_le_pow_left (by dsimp only [inp]; omega) _).trans
          (Nat.pow_le_pow_right (by omega) hwS))))
    have hSspR : ((1 + spS : ℕ) : ℝ) ≤
        C₁S * max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) := by
      have h1 : ((1 + spS : ℕ) : ℝ) ≤
          46 * (D.toGraphDB.edges.card : ℝ) +
          24 * (D.numVerts : ℝ) * ((Fintype.card Sym + 1 : ℕ) : ℝ) +
          24 * (D.numVerts : ℝ) + 12 * (q.toPrefixTokens.length : ℝ) + 46 := by
        exact_mod_cast hSsp
      have htok : (q.toPrefixTokens.length : ℝ) ≤ (q.size : ℝ) := by
        rw [q.length_toPrefixTokens]; exact Nat.cast_le.mpr q.nodeCount_le_size
      have hN_sz : (D.numVerts : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
        have : D.numVerts ≤ D.toGraphDB.graph.size := by
          simp [SigmaGraph.size_eq, AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq]
        exact_mod_cast this
      have hE_sz : (D.toGraphDB.edges.card : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
        have : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size := by
          simp [SigmaGraph.size_eq, AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq,
            GraphDB.edges_eq]
        exact_mod_cast this
      have hmax1 : (1 : ℝ) ≤ max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) :=
        le_max_left _ _
      have hmax2 : (D.toGraphDB.graph.size : ℝ) + (q.size : ℝ) ≤
          max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) := le_max_right _ _
      have hDnn : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := Nat.cast_nonneg _
      have hqnn : (0 : ℝ) ≤ (q.size : ℝ) := Nat.cast_nonneg _
      have hKnn : (0 : ℝ) ≤ (Fintype.card Sym : ℝ) + 1 := by positivity
      push_cast at h1 ⊢; dsimp only [C₁S]; nlinarith
    have hSdR : (dS : ℝ) ≤ C₂S * max 1 (D.toGraphDB.maxDegree : ℝ) := by
      have h1 : (dS : ℝ) ≤ 27 * ((max 1 D.toGraphDB.maxDegree : ℕ) : ℝ) + 36 := by
        exact_mod_cast hSd
      push_cast at h1
      have hmax1 : (1 : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_left _ _
      dsimp only [C₂S]; linarith
    have hspHR : ((1 + spH : ℕ) : ℝ) ≤ ((1 + spS : ℕ) : ℝ) + 14 := by
      exact_mod_cast (by omega : 1 + spH ≤ 1 + spS + 14)
    have hdHR : (dH : ℝ) ≤ (dS : ℝ) + 5 := by exact_mod_cast hHd
    have hmax1P : (1 : ℝ) ≤ max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) := le_max_left _ _
    have hmax1D : (1 : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_left _ _
    have hC1S : C₁S ≤ max C₁B C₁S := le_max_right _ _
    have hC2S : C₂S ≤ max C₂B C₂S := le_max_right _ _
    refine ⟨hHdn.trans hSdn, hHit ▸ hSnd, fun x ↦ by rw [hHit]; exact hSmem x, hHit ▸ hSpw,
      hmpH_wb, srpqBtrpq_twb_mono inp (target.card + 1) (1 + spS) (1 + spH) stH (by omega) hHtwb,
      by dsimp only [C₁]; nlinarith, by dsimp only [C₂]; nlinarith⟩
  · apply srpqBtrpq_with_triple (btrpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro stSub spS mpS hpS
    apply srpqBtrpq_with_quad
      (btrpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) stSub)
    intro itS dS mS dnS htS
    have hDsp := srpqBtrpq_prep_dispatch D q true (fun _ ↦ hB) (by simp) stSub spS mpS hpS
      stH spH mpH hpH
    have hB1 := srpqBtrpq_enumeratesOn_elim btrpqEnumRAM hB1_all.1 (D, q) hB hpS htS
    have hRunAll := srpqBtrpq_runAll_elim btrpqEnumRAM (encodeDBQuery (Sym := Sym))
      (fun p ↦ p.1.rpqEvalNat p.2) (D, q) hpS htS
    have hB2 : itS.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
      have h := hB1_all.2 (D, q) hB; rw [hRunAll] at h; exact h
    have hB3 : ((1 + spS : ℕ) : ℝ) ≤ C₁B * max 1 ((D.numVerts : ℝ) + (q.size : ℝ)) := by
      have h := hBpB (D, q) hB; rw [hRunAll] at h; exact h
    have hB4 : (dS : ℝ) ≤ C₂B * max 1 (D.toGraphDB.maxDegree : ℝ) := by
      have h := hBdB (D, q) hB; rw [hRunAll] at h; exact h
    simp only [↓reduceIte] at hDsp
    have hstSub_bd := RAMProg.state_le_max_exec btrpqEnumRAM.prep inp .init 0
      (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    rw [hpS] at hstSub_bd; simp only [Nat.zero_max] at hstSub_bd
    have hSim := srpqBtrpq_trace_sim inp true (target.card + 1) (1 + spS) mpS stSub stH
      hDsp.1 hDsp.2.1 hDsp.2.2.1 hstSub_bd.1 hstSub_bd.2 hB1.2.2.2.1 hB1.2.2.2.2
    simp only [↓reduceIte] at hSim
    rw [htS, htH] at hSim; dsimp only at hSim
    obtain ⟨h0, h10, hm, hspLe, hspHi, hmpH⟩ := hDsp
    obtain ⟨hSdn, hSnd, hSmem, hSmp, _⟩ := hB1
    obtain ⟨hHit, hHdn, hHd, hHtwb⟩ := hSim
    have hwB : btrpqEnumRAM.wExp ≤ srpqBtrpqEnumRAM.wExp := by dsimp [srpqBtrpqEnumRAM]; omega
    have hmpH_wb : mpH ≤ (inp.baseBound + (1 + spH) + 2) ^ srpqBtrpqEnumRAM.wExp :=
      hmpH.trans (max_le (hbase3 spH)
        (hSmp.trans ((Nat.pow_le_pow_left (by dsimp only [inp]; omega) _).trans
          (Nat.pow_le_pow_right (by omega) hwB))))
    have hN_le_sz : (D.numVerts : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
      have : D.numVerts ≤ D.toGraphDB.graph.size := by
        simp [SigmaGraph.size_eq, AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq]
      exact_mod_cast this
    have hBspR : ((1 + spS : ℕ) : ℝ) ≤
        C₁B * max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) :=
      hB3.trans (mul_le_mul_of_nonneg_left (max_le_max_left 1 (by linarith)) hC₁B.le)
    have hspHR : ((1 + spH : ℕ) : ℝ) ≤ ((1 + spS : ℕ) : ℝ) + 14 := by
      exact_mod_cast (by omega : 1 + spH ≤ 1 + spS + 14)
    have hdHR : (dH : ℝ) ≤ (dS : ℝ) + 5 := by exact_mod_cast hHd
    have hmax1P : (1 : ℝ) ≤ max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) := le_max_left _ _
    have hmax1D : (1 : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_left _ _
    have hC1B : C₁B ≤ max C₁B C₁S := le_max_left _ _
    have hC2B : C₂B ≤ max C₂B C₂S := le_max_left _ _
    refine ⟨hHdn.trans hSdn, hHit ▸ hSnd, fun x ↦ by rw [hHit]; exact hSmem x, hHit ▸ hB2,
      hmpH_wb, srpqBtrpq_twb_mono inp (target.card + 1) (1 + spS) (1 + spH) stH (by omega) hHtwb,
      by dsimp only [C₁]; nlinarith, by dsimp only [C₂]; nlinarith⟩

/-- Combined specification of `srpqBtrpqEnumRAM` on `SRPQ ∪ BTRPQ`: semi-sorted enumeration with
`O(|D| + |q|)` preprocessing and `O(max 1 Δ(D))` delay. -/
theorem srpqBtrpqEnumRAM_spec (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    srpqBtrpqEnumRAM.EnumeratesSemiSortedOn
      (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ SRPQ ∪ BTRPQ)
      (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
    srpqBtrpqEnumRAM.HasPrepAndDelayOn
      (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ SRPQ ∪ BTRPQ)
      (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
      (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) + (p.2.size : ℝ))
      (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ)) := by
  have hBtrpq := btrpqTheorem (Sym := Sym)
  obtain ⟨C₁B, hC₁B, hBpB⟩ := hBtrpq.2.1
  obtain ⟨C₂B, hC₂B, hBdB⟩ := hBtrpq.2.2
  set C₁S : ℝ := 46 + 24 * (Fintype.card Sym + 1 : ℝ) + 24 + 12 + 46
  set C₂S : ℝ := 63
  set C₁ : ℝ := max C₁B C₁S + 14
  set C₂ : ℝ := max C₂B C₂S + 5
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨C₁, hC₁_pos, ?_⟩, ⟨C₂, hC₂_pos, ?_⟩⟩
  · rintro ⟨D, q⟩ hq
    dsimp only
    apply srpqBtrpq_with_triple (srpqBtrpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply srpqBtrpq_with_quad
      (srpqBtrpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    rw [hT]; dsimp only
    have h := srpqBtrpq_main C₁B C₂B hBtrpq.1 hC₁B hBpB hBdB D q hq st0 sp mp hP items dMax
      mMax done hT
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    apply srpqBtrpq_with_triple (srpqBtrpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply srpqBtrpq_with_quad
      (srpqBtrpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    rw [hT]; dsimp only
    exact (srpqBtrpq_main C₁B C₂B hBtrpq.1 hC₁B hBpB hBdB D q hq st0 sp mp hP items dMax
      mMax done hT).2.2.2.1
  · rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    apply srpqBtrpq_with_triple (srpqBtrpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply srpqBtrpq_with_quad
      (srpqBtrpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    exact (srpqBtrpq_main C₁B C₂B hBtrpq.1 hC₁B hBpB hBdB D q hq st0 sp mp hP items dMax
      mMax done hT).2.2.2.2.2.2.1
  · rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    apply srpqBtrpq_with_triple (srpqBtrpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply srpqBtrpq_with_quad
      (srpqBtrpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    rw [hT]; dsimp only
    exact (srpqBtrpq_main C₁B C₂B hBtrpq.1 hC₁B hBpB hBdB D q hq st0 sp mp hP items dMax
      mMax done hT).2.2.2.2.2.2.2

/-- **Theorem 7.10** (`restrictedRPQEnumTheorem`): Semi-sorted `RPQ-Enum(⋁(SRPQ ∪ BTRPQ))` can be
solved on a Word-RAM with `O(|q| * (|D| + |q|))` preprocessing (hence `O(|q|² * max 1 |D|)`) and
`O(|q| * max 1 Δ(D))` worst-case delay (hence `O(|q|² * max 1 Δ(D))`). -/
theorem restrictedRPQEnumTheorem (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ E : RAMEnumerator,
      E.EnumeratesSemiSortedOn
        (fun p : AdjGraphDB Sym × RE Sym ↦ AltClosure (SRPQ ∪ BTRPQ) p.2)
        (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
      E.HasPrepAndDelayOn
        (fun p : AdjGraphDB Sym × RE Sym ↦ AltClosure (SRPQ ∪ BTRPQ) p.2)
        (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
        (fun p ↦ (p.2.size : ℝ) * max 1 ((p.1.toGraphDB.graph.size : ℝ) + (p.2.size : ℝ)))
        (fun p ↦ (p.2.size : ℝ) * max 1 (p.1.toGraphDB.maxDegree : ℝ)) := by
  have hBase := srpqBtrpqEnumRAM_spec Sym
  exact ⟨altJoinRAM srpqBtrpqEnumRAM,
    alternationConstructionLemma (SRPQ ∪ BTRPQ) srpqBtrpqEnumRAM
      (fun _ hq ↦ RE.splitAlt_mem_srpq_btrpq hq) hBase.1
      (fun D m ↦ (D.toGraphDB.graph.size : ℝ) + (m : ℝ))
      (fun D _ ↦ (D.toGraphDB.maxDegree : ℝ))
      (fun _ _ _ h ↦ add_le_add le_rfl (Nat.cast_le.mpr h))
      (fun _ _ _ _ ↦ le_rfl)
      hBase.2⟩

/-- Paper-form corollary of **Theorem 7.10** (`restrictedRPQEnumTheorem`): `O(|q|² * max 1 |D|)`
preprocessing and `O(|q|² * max 1 Δ(D))` worst-case delay. -/
theorem restrictedRPQEnumTheorem_paperBounds (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ E : RAMEnumerator,
      E.EnumeratesSemiSortedOn
        (fun p : AdjGraphDB Sym × RE Sym ↦ AltClosure (SRPQ ∪ BTRPQ) p.2)
        (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
      E.HasPrepAndDelayOn
        (fun p : AdjGraphDB Sym × RE Sym ↦ AltClosure (SRPQ ∪ BTRPQ) p.2)
        (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
        (fun p ↦ (p.2.size : ℝ) ^ 2 * max 1 (p.1.toGraphDB.graph.size : ℝ))
        (fun p ↦ (p.2.size : ℝ) ^ 2 * max 1 (p.1.toGraphDB.maxDegree : ℝ)) := by
  obtain ⟨E, hEnum, ⟨C₁, hC₁, hBp⟩, ⟨C₂, hC₂, hBd⟩⟩ := restrictedRPQEnumTheorem Sym
  refine ⟨E, hEnum, ⟨2 * C₁, by positivity, ?_⟩, ⟨C₂, hC₂, ?_⟩⟩
  · rintro ⟨D, q⟩ hq
    have h1 := hBp (D, q) hq
    have hq1 : (1 : ℝ) ≤ (q.size : ℝ) := by
      have : 1 ≤ q.size := by have := q.one_le_nodeCount; have := q.nodeCount_le_size; omega
      exact_mod_cast this
    have hD1 : (1 : ℝ) ≤ max 1 (D.toGraphDB.graph.size : ℝ) := le_max_left _ _
    have hD2 : (D.toGraphDB.graph.size : ℝ) ≤ max 1 (D.toGraphDB.graph.size : ℝ) := le_max_right _ _
    have h1m : (1 : ℝ) ≤ max 1 ((q.size : ℝ) ^ 2 * max 1 (D.toGraphDB.graph.size : ℝ)) :=
      le_max_left _ _
    have hle : max 1 ((q.size : ℝ) * max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ))) ≤
        2 * max 1 ((q.size : ℝ) ^ 2 * max 1 (D.toGraphDB.graph.size : ℝ)) := by
      have hsq : (q.size : ℝ) * max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) ≤
          2 * ((q.size : ℝ) ^ 2 * max 1 (D.toGraphDB.graph.size : ℝ)) := by
        have hsum : max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ)) ≤
            2 * ((q.size : ℝ) * max 1 (D.toGraphDB.graph.size : ℝ)) :=
          max_le (by nlinarith) (by nlinarith)
        calc (q.size : ℝ) * max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ))
            ≤ (q.size : ℝ) * (2 * ((q.size : ℝ) * max 1 (D.toGraphDB.graph.size : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum (by linarith)
          _ = 2 * ((q.size : ℝ) ^ 2 * max 1 (D.toGraphDB.graph.size : ℝ)) := by ring
      exact max_le (by linarith)
        (hsq.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    calc _ ≤ C₁ * max 1 ((q.size : ℝ) * max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ))) := h1
      _ ≤ C₁ * (2 * max 1 ((q.size : ℝ) ^ 2 * max 1 (D.toGraphDB.graph.size : ℝ))) :=
          mul_le_mul_of_nonneg_left hle hC₁.le
      _ = 2 * C₁ * max 1 ((q.size : ℝ) ^ 2 * max 1 (D.toGraphDB.graph.size : ℝ)) := by ring
  · rintro ⟨D, q⟩ hq
    have h1 := hBd (D, q) hq
    have hq1 : (1 : ℝ) ≤ (q.size : ℝ) := by
      have : 1 ≤ q.size := by have := q.one_le_nodeCount; have := q.nodeCount_le_size; omega
      exact_mod_cast this
    have hΔ1 : (1 : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_left _ _
    have hsq : (q.size : ℝ) ≤ (q.size : ℝ) ^ 2 := by nlinarith
    have hle : max 1 ((q.size : ℝ) * max 1 (D.toGraphDB.maxDegree : ℝ)) ≤
        max 1 ((q.size : ℝ) ^ 2 * max 1 (D.toGraphDB.maxDegree : ℝ)) :=
      max_le_max_left 1 (mul_le_mul_of_nonneg_right hsq (by linarith))
    exact h1.trans (mul_le_mul_of_nonneg_left hle hC₂.le)

end

end Papers.arxiv_2101_01945

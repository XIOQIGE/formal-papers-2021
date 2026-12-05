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

public import Papers.arxiv_2101_01945.RestrictedRPQAltEmbed
public import Papers.arxiv_2101_01945.RestrictedRPQAltSplit
public import Papers.arxiv_2101_01945.RestrictedRPQSRPQParse

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.3: Alternation Join Definitions, Invariants, and Drain Step

Provides general RAM register/trace helpers, the Word-RAM construction `altJoinRAM E` for Lemma 7.7
(merging `m` semi-sorted sub-enumerators into a single semi-sorted enumerator), the invariant
structures `AltSubState` / `AltJoinInv`, and the verification of `altJoinPopDrainProg`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. General RAM Helpers & Word-Bound Utilities -/

/-- Executing `p` preserves every register `r ≥ p.regBound`. -/
theorem RAMProg.exec_preserves_regs_ge (p : RAMProg) (inp : RAMInput) (st : RAMState) (R : ℕ)
    (hR : p.regBound ≤ R) :
    ∀ r ≥ R, (p.exec inp st).1.regs r = st.regs r := by
  induction p generalizing st with
  | skip => intro _ _; rfl
  | assign r₀ e =>
    intro r hr; dsimp [-ne_eq] at hR
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]; rw [RAMState.setReg_regs_ne _ (by omega)]
  | readIn r₀ b idx =>
    intro r hr; dsimp [-ne_eq] at hR
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]; rw [RAMState.setReg_regs_ne _ (by omega)]
  | load r₀ bank addr =>
    intro r hr; dsimp [-ne_eq] at hR
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]; rw [RAMState.setReg_regs_ne _ (by omega)]
  | store bank addr val =>
    intro r hr; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  | seq p₁ p₂ ih₁ ih₂ =>
    intro r hr; dsimp [-ne_eq] at hR
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [ih₂ _ (by omega) r hr, ih₁ _ (by omega) r hr]
  | ite cond p₁ p₂ ih₁ ih₂ =>
    intro r hr; dsimp [-ne_eq] at hR
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    split_ifs
    · exact ih₁ _ (by omega) r hr
    · exact ih₂ _ (by omega) r hr
  | forRange rIdx bound body ih =>
    intro r hr; dsimp [-ne_eq] at hR
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    suffices ∀ rem i s, (RAMProg.execFor rIdx (body.exec inp) rem i s).1.regs r = s.regs r from
      this _ 0 st
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ihrem =>
      intro i s
      dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      rw [ihrem, ih _ (by omega) r hr, RAMState.setReg_regs_ne _ (by omega)]
  | whileFuel fuel cond body ih =>
    intro r hr; dsimp [-ne_eq] at hR
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    suffices ∀ f s, (RAMProg.execWhile cond inp (body.exec inp) f s).1.regs r = s.regs r from
      this _ st
    intro f
    induction f with
    | zero => intro _; rfl
    | succ f ihf =>
      intro s
      dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      split_ifs
      · rfl
      · rw [ihf, ih _ (by omega) r hr]

/-- Frame-preserving simulation for `p.shiftRegs rOff` (no memory slicing, exact step & word
preservation). -/
theorem RAMProg.exec_shiftRegs (p : RAMProg) (rOff : ℕ) (inp : RAMInput) (st₁ st₂ : RAMState)
    (hregs : ∀ r, st₂.regs (rOff + r) = st₁.regs r)
    (hmem : st₂.mem = st₁.mem) :
    let (t₁, s₁, m₁) := p.exec inp st₁
    let (t₂, s₂, m₂) := (p.shiftRegs rOff).exec inp st₂
    (∀ r, t₂.regs (rOff + r) = t₁.regs r) ∧
    (∀ r < rOff, t₂.regs r = st₂.regs r) ∧
    t₂.mem = t₁.mem ∧ s₂ = s₁ ∧ m₂ = m₁ := by
  let Inv : RAMState → RAMState → Prop := fun a₁ a₂ ↦
    (∀ r, a₂.regs (rOff + r) = a₁.regs r) ∧ (∀ r < rOff, a₂.regs r = st₂.regs r) ∧ a₂.mem = a₁.mem
  suffices h : ∀ (q : RAMProg) (a₁ a₂ : RAMState), Inv a₁ a₂ →
      let (t₁, s₁, m₁) := q.exec inp a₁
      let (t₂, s₂, m₂) := (q.shiftRegs rOff).exec inp a₂
      Inv t₁ t₂ ∧ s₂ = s₁ ∧ m₂ = m₁ by
    obtain ⟨⟨h1, h2, h3⟩, hs, hm⟩ := h p st₁ st₂ ⟨hregs, fun _ _ ↦ rfl, hmem⟩
    exact ⟨h1, h2, h3, hs, hm⟩
  intro q
  induction q with
  | skip => intro _ _ hinv; exact ⟨hinv, rfl, rfl⟩
  | assign r e =>
    intro a₁ a₂ ⟨hr, hfr, hm⟩
    have he : (e.shiftRegs rOff).eval inp a₂.regs = e.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hm' : (e.shiftRegs rOff).maxVal inp a₂.regs = e.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [he, hm', RAMExpr.ops_shiftRegs]
    refine ⟨⟨fun x ↦ ?_, fun x hx ↦ ?_, hm⟩, rfl, rfl⟩
    · by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, hr x]
    · simp [show x ≠ rOff + r by omega, hfr x hx]
  | readIn r b idx =>
    intro a₁ a₂ ⟨hr, hfr, hm⟩
    have hi : (idx.shiftRegs rOff).eval inp a₂.regs = idx.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hm' : (idx.shiftRegs rOff).maxVal inp a₂.regs = idx.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hi, hm', RAMExpr.ops_shiftRegs]
    refine ⟨⟨fun x ↦ ?_, fun x hx ↦ ?_, hm⟩, rfl, rfl⟩
    · by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, hr x]
    · simp [show x ≠ rOff + r by omega, hfr x hx]
  | load r bank addr =>
    intro a₁ a₂ ⟨hr, hfr, hm⟩
    have hb : (bank.shiftRegs rOff).eval inp a₂.regs = bank.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hbm : (bank.shiftRegs rOff).maxVal inp a₂.regs = bank.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have ha : (addr.shiftRegs rOff).eval inp a₂.regs = addr.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have ham : (addr.shiftRegs rOff).maxVal inp a₂.regs = addr.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hb, hbm, ha, ham, RAMExpr.ops_shiftRegs, RAMExpr.ops_shiftRegs, hm]
    refine ⟨⟨fun x ↦ ?_, fun x hx ↦ ?_, hm⟩, rfl, rfl⟩
    · by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, hr x]
    · simp [show x ≠ rOff + r by omega, hfr x hx]
  | store bank addr val =>
    intro a₁ a₂ ⟨hr, hfr, hm⟩
    have hb : (bank.shiftRegs rOff).eval inp a₂.regs = bank.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hbm : (bank.shiftRegs rOff).maxVal inp a₂.regs = bank.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have ha : (addr.shiftRegs rOff).eval inp a₂.regs = addr.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have ham : (addr.shiftRegs rOff).maxVal inp a₂.regs = addr.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have hv : (val.shiftRegs rOff).eval inp a₂.regs = val.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hvm : (val.shiftRegs rOff).maxVal inp a₂.regs = val.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hb, hbm, ha, ham, hv, hvm, RAMExpr.ops_shiftRegs, RAMExpr.ops_shiftRegs,
      RAMExpr.ops_shiftRegs]
    refine ⟨⟨hr, hfr, ?_⟩, rfl, rfl⟩
    funext b a; simp [RAMState.setMem_eq, hm]
  | seq p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    obtain ⟨h1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
    obtain ⟨h2, hs2, hm2⟩ := ih₂ _ _ h1
    exact ⟨h2, by rw [hs1, hs2], by rw [hm1, hm2]⟩
  | ite cond p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    have hc : (cond.shiftRegs rOff).eval inp a₂.regs = cond.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hinv.1 x
    have hcm : (cond.shiftRegs rOff).maxVal inp a₂.regs = cond.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hinv.1 x
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hc, hcm, RAMExpr.ops_shiftRegs]
    split_ifs
    · obtain ⟨h1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
      exact ⟨h1, by rw [hs1], by rw [hm1]⟩
    · obtain ⟨h2, hs2, hm2⟩ := ih₂ a₁ a₂ hinv
      exact ⟨h2, by rw [hs2], by rw [hm2]⟩
  | forRange rIdx bound body ih =>
    intro a₁ a₂ hinv
    have hb : (bound.shiftRegs rOff).eval inp a₂.regs = bound.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hinv.1 x
    have hbm : (bound.shiftRegs rOff).maxVal inp a₂.regs = bound.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hinv.1 x
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hb, hbm, RAMExpr.ops_shiftRegs]
    suffices hfor : ∀ rem i b₁ b₂, Inv b₁ b₂ →
        let r₁ := RAMProg.execFor rIdx (body.exec inp) rem i b₁
        let r₂ := RAMProg.execFor (rOff + rIdx) ((body.shiftRegs rOff).exec inp) rem i b₂
        Inv r₁.1 r₂.1 ∧ r₂.2.1 = r₁.2.1 ∧ r₂.2.2 = r₁.2.2 by
      obtain ⟨h1, hs1, hm1⟩ := hfor (bound.eval inp a₁.regs) 0 a₁ a₂ hinv
      exact ⟨h1, by rw [hs1], by rw [hm1]⟩
    intro rem
    induction rem with
    | zero => intro _ _ _ h; exact ⟨h, rfl, rfl⟩
    | succ rem ihrem =>
      intro i b₁ b₂ ⟨hbr, hbfr, hbm'⟩
      dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      have hset : Inv (b₁.setReg rIdx i) (b₂.setReg (rOff + rIdx) i) :=
        ⟨fun x ↦ by
          by_cases hx : x = rIdx
          · subst hx; simp
          · simp [hx, hbr x],
         fun x hx ↦ by simp [show x ≠ rOff + rIdx by omega, hbfr x hx], hbm'⟩
      obtain ⟨h1, hs1, hm1⟩ := ih _ _ hset
      obtain ⟨h2, hs2, hm2⟩ := ihrem (i + 1) _ _ h1
      exact ⟨h2, by rw [hs1, hs2], by rw [hm1, hm2]⟩
  | whileFuel fuel cond body ih =>
    intro a₁ a₂ hinv
    have hf : (fuel.shiftRegs rOff).eval inp a₂.regs = fuel.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hinv.1 x
    have hfm : (fuel.shiftRegs rOff).maxVal inp a₂.regs = fuel.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hinv.1 x
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hf, hfm, RAMExpr.ops_shiftRegs]
    suffices hwh : ∀ f b₁ b₂, Inv b₁ b₂ →
        let r₁ := RAMProg.execWhile cond inp (body.exec inp) f b₁
        let r₂ := RAMProg.execWhile (cond.shiftRegs rOff) inp ((body.shiftRegs rOff).exec inp) f b₂
        Inv r₁.1 r₂.1 ∧ r₂.2.1 = r₁.2.1 ∧ r₂.2.2 = r₁.2.2 by
      obtain ⟨h1, hs1, hm1⟩ := hwh (fuel.eval inp a₁.regs) a₁ a₂ hinv
      exact ⟨h1, by rw [hs1], by rw [hm1]⟩
    intro f
    induction f with
    | zero => intro _ _ h; exact ⟨h, rfl, rfl⟩
    | succ f ihf =>
      intro b₁ b₂ hinv'
      have hc : (cond.shiftRegs rOff).eval inp b₂.regs = cond.eval inp b₁.regs := by
        rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hinv'.1 x
      have hcm : (cond.shiftRegs rOff).maxVal inp b₂.regs = cond.maxVal inp b₁.regs := by
        rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hinv'.1 x
      dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      rw [hc, hcm, RAMExpr.ops_shiftRegs]
      split_ifs
      · exact ⟨hinv', rfl, rfl⟩
      · obtain ⟨h1, hs1, hm1⟩ := ih b₁ b₂ hinv'
        obtain ⟨h2, hs2, hm2⟩ := ihf _ _ h1
        exact ⟨h2, by rw [hs1, hs2], by rw [hm1, hm2]⟩

/-- Register bound of a `RAMEnumerator` (strictly greater than every register it accesses). -/
@[expose] def RAMEnumerator.regBound (E : RAMEnumerator) : ℕ :=
  max (max E.prep.regBound E.next.regBound)
    (max (E.hasItemReg + 1) (max (E.outFstReg + 1) (E.outSndReg + 1)))

/-- Every leaf `q' ∈ q.splitAlt` satisfies `q'.nodeCount ≤ q.nodeCount`. -/
theorem RE.splitAlt_nodeCount_le {Sym : Type*} {q q' : RE Sym} (hq' : q' ∈ q.splitAlt) :
    q'.nodeCount ≤ q.nodeCount := by
  induction q with
  | atom _ => simp only [RE.splitAlt_atom,
                List.mem_singleton] at hq'; subst hq'; exact le_rfl
  | concat _ _ => simp only [RE.splitAlt_concat,
                    List.mem_singleton] at hq'; subst hq'; exact le_rfl
  | plus _ => simp only [RE.splitAlt_plus,
                List.mem_singleton] at hq'; subst hq'; exact le_rfl
  | alt α β ih₁ ih₂ =>
    cases β with
    | atom a =>
      cases a with
      | none => simp only [
                RE.splitAlt_alt_none,
                  List.mem_singleton] at hq'; subst hq'; exact le_rfl
      | some _ =>
        simp only [RE.splitAlt_atom,
          RE.splitAlt_alt_some,
          List.mem_append] at hq'
        rcases hq' with h1 | h2
        · exact (ih₁ h1).trans (by dsimp [-ne_eq]; omega)
        · exact (ih₂ h2).trans (by dsimp [-ne_eq]; omega)
    | concat _ _ | alt _ _ | plus _ =>
      simp only [RE.splitAlt_concat, RE.splitAlt_plus,
        RE.splitAlt_alt_concat, RE.splitAlt_alt_alt, RE.splitAlt_alt_plus,
        List.mem_append] at hq'
      rcases hq' with h1 | h2
      · exact (ih₁ h1).trans (by dsimp [-ne_eq]; omega)
      · exact (ih₂ h2).trans (by dsimp [-ne_eq]; omega)

/-- Every token in `q'.toPrefixTokens` for `q' ∈ q.splitAlt` occurs in `q.toPrefixTokens`. -/
theorem RE.splitAlt_token_mem {Sym : Type*} [Fintype Sym] {q q' : RE Sym}
    (hq' : q' ∈ q.splitAlt) {t : ℕ} (ht : t ∈ q'.toPrefixTokens) :
    t ∈ q.toPrefixTokens := by
  induction q with
  | atom _ | concat _ _ | plus _ =>
    simp only [RE.splitAlt_atom, RE.splitAlt_concat, RE.splitAlt_plus,
      List.mem_singleton] at hq'; subst hq'; exact ht
  | alt α β ih₁ ih₂ =>
    cases β with
    | atom a =>
      cases a with
      | none => simp only [
                RE.splitAlt_alt_none,
                  List.mem_singleton] at hq'; subst hq'; exact ht
      | some _ =>
        simp only [RE.splitAlt_atom,
          RE.splitAlt_alt_some,
          List.mem_append] at hq'
        rw [RE.toPrefixTokens_alt]
        simp only [List.mem_cons, List.mem_append]
        rcases hq' with h1 | h2
        · exact Or.inr (Or.inl (ih₁ h1))
        · exact Or.inr (Or.inr (ih₂ h2))
    | concat _ _ | alt _ _ | plus _ =>
      simp only [RE.splitAlt_concat, RE.splitAlt_plus,
        RE.splitAlt_alt_concat, RE.splitAlt_alt_alt, RE.splitAlt_alt_plus,
        List.mem_append] at hq'
      rw [RE.toPrefixTokens_alt]
      simp only [List.mem_cons, List.mem_append]
      rcases hq' with h1 | h2
      · exact Or.inr (Or.inl (ih₁ h1))
      · exact Or.inr (Or.inr (ih₂ h2))

/-- Base word bound monotonicity: for any `q' ∈ q.splitAlt`,
`(encodeDBQuery (D, q')).baseBound ≤ (encodeDBQuery (D, q)).baseBound`. -/
theorem encodeDBQuery_splitAlt_baseBound_le {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) {q q' : RE Sym} (hq' : q' ∈ q.splitAlt) :
    (encodeDBQuery (D, q')).baseBound ≤ (encodeDBQuery (D, q)).baseBound := by
  have hlen : q'.toPrefixTokens.length ≤ q.toPrefixTokens.length := by
    rw [RE.length_toPrefixTokens, RE.length_toPrefixTokens]
    exact RE.splitAlt_nodeCount_le hq'
  have htw : (encodeDBQuery (D, q')).totalWords ≤ (encodeDBQuery (D, q)).totalWords := by
    simp only [RAMInput.totalWords_eq, encodeDBQuery_eq]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact hlen; exact le_rfl]
  have hmw : (encodeDBQuery (D, q')).maxWord ≤ (encodeDBQuery (D, q)).maxWord := by
    simp only [RAMInput.maxWord_eq, encodeDBQuery_eq]
    refine Finset.sup_le fun b hb ↦ ?_
    refine le_trans ?_ (Finset.le_sup
      (f := fun b' ↦ (Finset.range (if b' < 3 then (encodeAdjGraph D.toAdjSigmaGraph).len b'
        else if b' = 3 then q.toPrefixTokens.length else 0)).sup
        (fun i ↦ if b' < 3 then (encodeAdjGraph D.toAdjSigmaGraph).data b' i
          else if b' = 3 then q.toPrefixTokens.getD i 0 else 0)) hb)
    by_cases hb3 : b < 3
    · simp only [hb3, ↓reduceIte]; exact le_rfl
    · by_cases hbe : b = 3
      · subst hbe
        simp only [show ¬ (3 : ℕ) < 3 by decide, ↓reduceIte]
        refine Finset.sup_le fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hmem : q'.toPrefixTokens[i] ∈ q.toPrefixTokens :=
          RE.splitAlt_token_mem hq' (List.getElem_mem hi)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
        have hj_eq : q.toPrefixTokens.getD j 0 = q'.toPrefixTokens[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjeq]
        rw [← hj_eq]
        exact Finset.le_sup (f := fun k ↦ q.toPrefixTokens.getD k 0) (Finset.mem_range.mpr hj)
      · simp only [hb3, hbe, ↓reduceIte]; exact le_rfl
  dsimp only [RAMInput.baseBound_eq]
  exact max_le (le_max_left 2 _) ((Nat.add_le_add htw hmw).trans (le_max_right 2 _))

/-- One-step unfolding of `RAMEnumerator.runTrace` together with `TraceWordBounded`. -/
theorem RAMEnumerator.runTrace_step_spec (E : RAMEnumerator) (inp : RAMInput)
    (fuel t0 : ℕ) (st : RAMState) (hfuel : 1 ≤ fuel)
    (htwb : E.TraceWordBounded inp fuel t0 st) :
    let (items, dMax, _, done) := E.runTrace inp fuel st
    let (st1, s1, m1) := E.next.exec inp st
    1 + s1 ≤ dMax ∧
    m1 ≤ (inp.baseBound + (t0 + 1 + s1) + 2) ^ E.wExp ∧
    (done = true →
      (items = [] → st1.regs E.hasItemReg = 0) ∧
      (∀ p rest, items = p :: rest →
        st1.regs E.hasItemReg ≠ 0 ∧
        (st1.regs E.outFstReg, st1.regs E.outSndReg) = p ∧
        (E.runTrace inp (fuel - 1) st1).1 = rest ∧
        (E.runTrace inp (fuel - 1) st1).2.1 ≤ dMax ∧
        (E.runTrace inp (fuel - 1) st1).2.2.2 = true ∧
        E.TraceWordBounded inp (fuel - 1) (t0 + 1 + s1) st1)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  simp only [RAMEnumerator.runTrace_succ,
    RAMEnumerator.TraceWordBounded_succ] at htwb ⊢
  rcases hnx : E.next.exec inp st with ⟨st1, s1, m1⟩
  rw [hnx] at htwb; dsimp only at htwb
  have hsub : f + 1 - 1 = f := by omega
  by_cases h0 : st1.regs E.hasItemReg = 0
  · simp only [h0, ↓reduceIte]
    refine ⟨le_rfl, htwb.1, fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ h ↦ by simp at h⟩⟩
  · simp only [h0, ↓reduceIte]
    rcases htr : E.runTrace inp f st1 with ⟨rest, dRest, mRest, doneR⟩
    dsimp only
    have htwb' : E.TraceWordBounded inp f (t0 + 1 + s1) st1 :=
      htwb.2.resolve_left h0
    refine ⟨le_max_left _ _, htwb.1, fun hdone ↦ ⟨fun h ↦ by simp at h, fun p r heq ↦ ?_⟩⟩
    simp only [List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rw [hsub, htr]
    exact ⟨h0, rfl, rfl, le_max_right _ _, hdone, htwb'⟩

/-- If `runTrace` emits `items` with `done = true`, then `items.length < fuel`. -/
theorem RAMEnumerator.runTrace_length_lt (E : RAMEnumerator) (inp : RAMInput) :
    ∀ fuel st, (E.runTrace inp fuel st).2.2.2 = true →
      (E.runTrace inp fuel st).1.length < fuel := by
  intro fuel
  induction fuel with
  | zero => intro st h; simp [RAMEnumerator.runTrace_zero] at h
  | succ f ih =>
    intro st h
    dsimp only [RAMEnumerator.runTrace_zero, RAMEnumerator.runTrace_succ] at h ⊢
    rcases hnx : E.next.exec inp st with ⟨st1, s1, m1⟩
    rw [hnx] at h; dsimp only at h ⊢
    split_ifs at h ⊢ with h0
    · simp
    · have := ih st1 h
      simp only [List.length_cons]; omega

/-- Elementary power inequality for word-bound arithmetic: for `base ≥ 3`, `k ≤ base ^ k`. -/
theorem nat_le_pow_of_three_le {base : ℕ} (hb : 3 ≤ base) : ∀ k, k ≤ base ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ base ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith

/-- Helper bounding `(max (max s m) (base + 1) + 2) ^ 2` by `base ^ wExp`. -/
theorem embed_word_bound {base eExp R s m : ℕ} (hb : 3 ≤ base)
    (hs : s ≤ 2 * base + 100) (hm : m ≤ base ^ eExp) :
    (max (max s m) (base + 1) + 2) ^ 2 ≤ base ^ (2 * max eExp (R + 6) + 4) := by
  set E := max eExp (R + 6)
  have hE1 : eExp ≤ E := le_max_left _ _
  have hE6 : 6 ≤ E := le_trans (by omega) (le_max_right _ _)
  have hbE : base ^ eExp ≤ base ^ E := Nat.pow_le_pow_right (by omega) hE1
  have hb6 : base ^ 6 ≤ base ^ E := Nat.pow_le_pow_right (by omega) hE6
  have hs_le : s ≤ base ^ E := by
    have h35 : 3 ^ 5 ≤ base ^ 5 := Nat.pow_le_pow_left hb 5
    have hmul : base ^ 6 = base ^ 5 * base := by ring
    have : 2 * base + 100 ≤ base ^ 6 := by nlinarith
    exact hs.trans (this.trans hb6)
  have hb1 : base + 1 ≤ base ^ E := by
    have h1 : base + 1 ≤ base ^ 2 := by nlinarith
    have h2 : base ^ 2 ≤ base ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact h1.trans h2
  have hinner : max (max s m) (base + 1) + 2 ≤ base ^ (E + 1) := by
    have hm' : m ≤ base ^ E := hm.trans hbE
    have hmax : max (max s m) (base + 1) ≤ base ^ E := max_le (max_le hs_le hm') hb1
    have hpos : 1 ≤ base ^ E := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have hsq : (max (max s m) (base + 1) + 2) ^ 2 ≤ (base ^ (E + 1)) ^ 2 :=
    Nat.pow_le_pow_left hinner 2
  rw [← pow_mul] at hsq
  exact hsq.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- Helper bounding `a ≤ base ^ (2 * max eExp (R + 6) + 4)` from
`a ≤ (base + 2) * (R + 1) + 105`. -/
theorem host_word_bound {base eExp R a : ℕ} (hb : 3 ≤ base)
    (ha : a ≤ (base + 2) * (R + 1) + 105) :
    a ≤ base ^ (2 * max eExp (R + 6) + 4) := by
  set W := 2 * max eExp (R + 6) + 4
  have hW : R + 6 ≤ W := by omega
  have hR : R + 1 ≤ base ^ (R + 1) := nat_le_pow_of_three_le hb (R + 1)
  have h1 : (base + 2) * (R + 1) ≤ base ^ 2 * base ^ (R + 1) := by
    have : base + 2 ≤ base ^ 2 := by nlinarith
    exact Nat.mul_le_mul this hR
  have h2 : base ^ 2 * base ^ (R + 1) = base ^ (R + 3) := by rw [← pow_add]; congr 1; omega
  have h105 : 105 ≤ base ^ 5 := by
    have : 3 ^ 5 ≤ base ^ 5 := Nat.pow_le_pow_left hb 5
    omega
  have h3 : base ^ (R + 3) ≤ base ^ (R + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : base ^ 5 ≤ base ^ (R + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : base ^ (R + 5) + base ^ (R + 5) ≤ base ^ (R + 6) := by
    calc base ^ (R + 5) + base ^ (R + 5) = 2 * base ^ (R + 5) := by ring
      _ ≤ base * base ^ (R + 5) := Nat.mul_le_mul_right _ (by omega)
      _ = base ^ (R + 6) := by rw [← pow_succ']
  have h6 : base ^ (R + 6) ≤ base ^ W := Nat.pow_le_pow_right (by omega) hW
  omega

/-! ### 2. `altJoinRAM`: Generic Alternation Join Construction (Lemma 7.7) -/

/-- Pop one element `v` from `X` (`mem[15][0..xLen-1]`), clear `X_flag[v]`, stamp `Y_stamp[v] := c`,
emit `(c - 1, v)`, and if `X` is now empty advance `c := minL` and transition to `mode = 2`
(if `c = N + 1`) or `mode = 3` (new phase ready for Step 3+4), else stay in `mode = 1`. -/
@[expose] def altJoinPopDrainProg : RAMProg :=
  RAMProg.seqList
    [ .assign 26 (.binOp .sub (.reg 26) (.lit 1))
    , .load 39 (.lit 15) (.reg 26)
    , .store (.lit 14) (.reg 39) (.lit 0)
    , .store (.lit 16) (.reg 39) (.reg 25)
    , .assign 27 (.lit 1)
    , .assign 28 (.binOp .sub (.reg 25) (.lit 1))
    , .assign 29 (.reg 39)
    , .ite (.reg 26)
        (.assign 30 (.lit 1))
        (RAMProg.seqList
          [ .assign 25 (.reg 31)
          , .ite (.binOp .eq (.reg 25) (.binOp .add (.reg 0) (.lit 1)))
              (.assign 30 (.lit 2))
              (.assign 30 (.lit 3)) ]) ]

/-- Steps 3 and 4 of Lemma 7.7: for every `i < m` with `L[i] = c`, insert `R[i]` into `X` if
`Y_stamp[R[i]] ≠ c` and `X_flag[R[i]] = 0`; then pop one `v` from `X`, clear `X_flag[v]`, set
`Y_stamp[v] := c`, emit `(c - 1, v)`, and set `mode := 0`. -/
@[expose] def altJoinStep34Prog : RAMProg :=
  RAMProg.seqList
    [ .forRange 32 (.reg 3)
        (RAMProg.seqList
          [ .load 37 (.lit 12) (.reg 32)
          , .ite (.binOp .eq (.reg 37) (.reg 25))
              (RAMProg.seqList
                [ .load 37 (.lit 13) (.reg 32)
                , .load 38 (.lit 16) (.reg 37)
                , .ite (.binOp .eq (.reg 38) (.reg 25))
                    .skip
                    (RAMProg.seqList
                      [ .load 38 (.lit 14) (.reg 37)
                      , .ite (.reg 38)
                          .skip
                          (RAMProg.seqList
                            [ .store (.lit 14) (.reg 37) (.lit 1)
                            , .store (.lit 15) (.reg 26) (.reg 37)
                            , .assign 26 (.binOp .add (.reg 26) (.lit 1)) ]) ]) ])
              .skip ])
    , .assign 26 (.binOp .sub (.reg 26) (.lit 1))
    , .load 39 (.lit 15) (.reg 26)
    , .store (.lit 14) (.reg 39) (.lit 0)
    , .store (.lit 16) (.reg 39) (.reg 25)
    , .assign 27 (.lit 1)
    , .assign 28 (.binOp .sub (.reg 25) (.lit 1))
    , .assign 29 (.reg 39)
    , .assign 30 (.lit 0) ]

/-- Step 1 + minimum scan of Lemma 7.7: advance every sub-enumerator `i < m` with `L[i] = c` and
compute `reg 31 := min { L[i] | i < m }` (or `N + 1` if all exhausted). -/
@[expose] def altJoinStep1Prog (E : RAMEnumerator) : RAMProg :=
  let R := E.regBound
  let rOff := 60
  let embNext := E.next.embedSubBank3 rOff (.reg 34) 36 (.reg 35)
  RAMProg.seqList
    [ .forRange 32 (.reg 3)
        (RAMProg.seqList
          [ .load 37 (.lit 12) (.reg 32)
          , .ite (.binOp .eq (.reg 37) (.reg 25))
              (RAMProg.seqList
                [ .assign 33 (.binOp .mul (.reg 32) (.lit R))
                , .assign 34 (.binOp .add (.binOp .add (.reg 3) (.lit 100)) (.reg 32))
                , .assign 35 (.binOp .add (.lit 100) (.reg 32))
                , .load 36 (.lit 11) (.reg 32)
                , loadRegsProg rOff 33 10 R
                , embNext
                , saveRegsProg rOff 33 10 R
                , .ite (.reg (rOff + E.hasItemReg))
                    (RAMProg.seqList
                      [ .store (.lit 12) (.reg 32)
                          (.binOp .add (.reg (rOff + E.outFstReg)) (.lit 1))
                      , .store (.lit 13) (.reg 32) (.reg (rOff + E.outSndReg)) ])
                    (RAMProg.seqList
                      [ .store (.lit 12) (.reg 32) (.binOp .add (.reg 0) (.lit 1))
                      , .store (.lit 13) (.reg 32) (.lit 0) ]) ])
              .skip ])
    , .assign 31 (.binOp .add (.reg 0) (.lit 1))
    , .forRange 32 (.reg 3)
        (RAMProg.seqList
          [ .load 37 (.lit 12) (.reg 32)
          , .ite (.binOp .lt (.reg 37) (.reg 31))
              (.assign 31 (.reg 37))
              .skip ]) ]

/-- `next` program of `altJoinRAM E`: dispatches on `mode = reg 30 ∈ {0, 1, 2, 3}`. -/
@[expose] def altJoinNextProg (E : RAMEnumerator) : RAMProg :=
  .ite (.binOp .eq (.reg 30) (.lit 2))
    (.assign 27 (.lit 0))
    (.ite (.binOp .eq (.reg 30) (.lit 1))
      altJoinPopDrainProg
      (.ite (.binOp .eq (.reg 30) (.lit 3))
        altJoinStep34Prog
        (RAMProg.seqList
          [ altJoinStep1Prog E
          , .ite (.binOp .lt (.reg 25) (.reg 31))
              (.ite (.reg 26)
                altJoinPopDrainProg
                (RAMProg.seqList
                  [ .assign 25 (.reg 31)
                  , .ite (.binOp .eq (.reg 25) (.binOp .add (.reg 0) (.lit 1)))
                      (RAMProg.seqList [.assign 27 (.lit 0), .assign 30 (.lit 2)])
                      altJoinStep34Prog ]))
              altJoinStep34Prog ])))

theorem altJoinNextProg_eq (E : RAMEnumerator) :
    altJoinNextProg E =
      .ite (.binOp .eq (.reg 30) (.lit 2))
        (.assign 27 (.lit 0))
        (.ite (.binOp .eq (.reg 30) (.lit 1))
          altJoinPopDrainProg
          (.ite (.binOp .eq (.reg 30) (.lit 3))
            altJoinStep34Prog
            (RAMProg.seqList
              [ altJoinStep1Prog E
              , .ite (.binOp .lt (.reg 25) (.reg 31))
                  (.ite (.reg 26)
                    altJoinPopDrainProg
                    (RAMProg.seqList
                      [ .assign 25 (.reg 31)
                      , .ite (.binOp .eq (.reg 25) (.binOp .add (.reg 0) (.lit 1)))
                          (RAMProg.seqList [.assign 27 (.lit 0), .assign 30 (.lit 2)])
                          altJoinStep34Prog ]))
                  altJoinStep34Prog ]))) := rfl

/-- `prep` program of `altJoinRAM E`: splits `q` via `altSplitProg`, initializes host registers,
and runs `E.prep` on every sub-query `q_i` (`i < m`) in its own disjoint memory slice. -/
@[expose] def altJoinPrepProg (E : RAMEnumerator) : RAMProg :=
  let R := E.regBound
  let rOff := 60
  let embPrep := E.prep.embedSubBank3 rOff (.reg 34) 36 (.reg 35)
  RAMProg.seqList
    [ altSplitProg
    , .readIn 0 0 (.lit 0)
    , .assign 25 (.lit 0)
    , .assign 26 (.lit 0)
    , .assign 27 (.lit 0)
    , .assign 28 (.lit 0)
    , .assign 29 (.lit 0)
    , .assign 30 (.lit 0)
    , .assign 31 (.lit 0)
    , .forRange 32 (.reg 3)
        (RAMProg.seqList
          [ .assign 33 (.binOp .mul (.reg 32) (.lit R))
          , .assign 34 (.binOp .add (.binOp .add (.reg 3) (.lit 100)) (.reg 32))
          , .assign 35 (.binOp .add (.lit 100) (.reg 32))
          , .load 36 (.lit 11) (.reg 32)
          , clearRegsProg rOff R
          , embPrep
          , saveRegsProg rOff 33 10 R ]) ]

/-- Generic alternation-closure Word-RAM enumerator `altJoinRAM E` (Lemma 7.7). -/
@[expose] def altJoinRAM (E : RAMEnumerator) : RAMEnumerator where
  wExp := 2 * max E.wExp (E.regBound + 6) + 4
  hwExp := by omega
  prep := altJoinPrepProg E
  next := altJoinNextProg E
  hasItemReg := 27
  outFstReg := 28
  outSndReg := 29

theorem altJoinRAM_wExp (E : RAMEnumerator) :
    (altJoinRAM E).wExp = 2 * max E.wExp (E.regBound + 6) + 4 := rfl
theorem altJoinRAM_prep (E : RAMEnumerator) :
    (altJoinRAM E).prep = altJoinPrepProg E := rfl
theorem altJoinRAM_next (E : RAMEnumerator) :
    (altJoinRAM E).next = altJoinNextProg E := rfl
theorem altJoinRAM_hasItemReg (E : RAMEnumerator) :
    (altJoinRAM E).hasItemReg = 27 := rfl
theorem altJoinRAM_outFstReg (E : RAMEnumerator) :
    (altJoinRAM E).outFstReg = 28 := rfl
theorem altJoinRAM_outSndReg (E : RAMEnumerator) :
    (altJoinRAM E).outSndReg = 29 := rfl

/-! ### 3. Invariant Structures & Basic Helpers -/

/-- Sub-enumerator state record for a single disjunct `q_i = q.splitAlt[i]`. Trace invariants are
guarded by `st.mem 12 i ≤ D.numVerts` because once `L[i] = N + 1` (exhausted), `E.next` is never
invoked on disjunct `i` again. -/
structure AltSubState {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (i : ℕ) (hi : i < q.splitAlt.length) (st : RAMState) (tHost : ℕ) where
  /-- Current sub-enumerator RAM state. -/
  subSt : RAMState
  /-- Pairs already produced by disjunct `i`. -/
  prod : List (ℕ × ℕ)
  /-- Pairs remaining to be produced by disjunct `i`. -/
  rem : List (ℕ × ℕ)
  /-- Remaining `runTrace` fuel. -/
  remFuel : ℕ
  /-- Elapsed sub-enumerator time. -/
  tSub : ℕ
  /-- Upper bound on all registers and memory cells of `subSt`. -/
  bSub : ℕ
  /-- `prod ++ rem` equals the full `runAll` output list of disjunct `i`. -/
  hsplit : prod ++ rem =
    (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
      ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
  /-- Saved registers `0 .. R - 1` match `subSt`. -/
  hregs_saved : ∀ r < E.regBound, st.mem 10 (i * E.regBound + r) = subSt.regs r
  /-- Registers `≥ R` of `subSt` are zero. -/
  hregs_zero : ∀ r ≥ E.regBound, subSt.regs r = 0
  /-- Embedded memory slice `Nat.pair (m + 100 + i) b` matches `subSt.mem b`. -/
  hmem_slice : ∀ b a, st.mem (Nat.pair (q.splitAlt.length + 100 + i) b) a = subSt.mem b a
  /-- All registers of `subSt` are bounded by `bSub`. -/
  hsub_regs_le : ∀ r, subSt.regs r ≤ bSub
  /-- All memory cells of `subSt` are bounded by `bSub`. -/
  hsub_mem_le : ∀ b a, subSt.mem b a ≤ bSub
  /-- `bSub` satisfies the sub-enumerator word bound at `tHost`. -/
  hbSub_le : bSub ≤ ((encodeDBQuery (D, q)).baseBound + tHost + 2) ^ E.wExp
  /-- `tSub ≤ tHost`. -/
  htSub_le : tSub ≤ tHost
  /-- Active trace produces `rem`. -/
  htrace_items : st.mem 12 i ≤ D.numVerts →
    (E.runTrace (encodeDBQuery (D, q.splitAlt[i]'hi)) remFuel subSt).1 = rem
  /-- Active trace terminates cleanly. -/
  htrace_done : st.mem 12 i ≤ D.numVerts →
    (E.runTrace (encodeDBQuery (D, q.splitAlt[i]'hi)) remFuel subSt).2.2.2 = true
  /-- Active trace delay is at most `dSubMax`. -/
  htrace_delay : st.mem 12 i ≤ D.numVerts →
    (E.runTrace (encodeDBQuery (D, q.splitAlt[i]'hi)) remFuel subSt).2.1 ≤ dSubMax
  /-- Active trace is word-bounded. -/
  htrace_wb : st.mem 12 i ≤ D.numVerts →
    E.TraceWordBounded (encodeDBQuery (D, q.splitAlt[i]'hi)) remFuel tSub subSt
  /-- `L[i] ≤ N + 1`. -/
  hL_le : st.mem 12 i ≤ D.numVerts + 1
  /-- `R[i] ≤ N`. -/
  hR_le : st.mem 13 i ≤ D.numVerts
  /-- Active disjuncts have positive remaining fuel. -/
  hfuel_pos : st.mem 12 i ≤ D.numVerts → 1 ≤ remFuel
  /-- Exhausted disjuncts (`L[i] = N + 1`) have empty `rem`. -/
  hdone_rem : st.mem 12 i = D.numVerts + 1 → rem = []
  /-- Unstarted disjuncts (`L[i] = 0`) have empty `prod`. -/
  hzero_prod : st.mem 12 i = 0 → prod = []
  /-- Active started disjuncts end `prod` with `(L[i] - 1, R[i])`, with earlier pairs `< c`. -/
  hpos_prod : 1 ≤ st.mem 12 i → st.mem 12 i ≤ D.numVerts →
    ∃ init, prod = init ++ [(st.mem 12 i - 1, st.mem 13 i)] ∧
      ∀ p ∈ init, p.1 < st.regs 25
  /-- Exhausted disjuncts have all produced pairs `< c`. -/
  hdone_prod : st.mem 12 i = D.numVerts + 1 → ∀ p ∈ prod, p.1 < st.regs 25

/-- `AltSubState` is preserved when banks `10, 12, 13` and slice `m + 100 + i` are unchanged and
`tHost` and `reg 25` do not decrease. -/
@[expose] def AltSubState.mono {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {E : RAMEnumerator} {D : AdjGraphDB Sym} {q : RE Sym} {dSubMax i : ℕ}
    {hi : i < q.splitAlt.length} {st st' : RAMState} {tHost tHost' : ℕ}
    (h : AltSubState E D q dSubMax i hi st tHost)
    (ht : tHost ≤ tHost') (hc : st.regs 25 ≤ st'.regs 25)
    (hm10 : ∀ r < E.regBound, st'.mem 10 (i * E.regBound + r) = st.mem 10 (i * E.regBound + r))
    (hm12 : st'.mem 12 i = st.mem 12 i) (hm13 : st'.mem 13 i = st.mem 13 i)
    (hmsl : ∀ b a, st'.mem (Nat.pair (q.splitAlt.length + 100 + i) b) a =
      st.mem (Nat.pair (q.splitAlt.length + 100 + i) b) a) :
    AltSubState E D q dSubMax i hi st' tHost' where
  subSt := h.subSt
  prod := h.prod
  rem := h.rem
  remFuel := h.remFuel
  tSub := h.tSub
  bSub := h.bSub
  hsplit := h.hsplit
  hregs_saved := fun r hr ↦ by rw [hm10 r hr]; exact h.hregs_saved r hr
  hregs_zero := h.hregs_zero
  hmem_slice := fun b a ↦ by rw [hmsl b a]; exact h.hmem_slice b a
  hsub_regs_le := h.hsub_regs_le
  hsub_mem_le := h.hsub_mem_le
  hbSub_le := h.hbSub_le.trans (Nat.pow_le_pow_left (by omega) _)
  htSub_le := h.htSub_le.trans ht
  htrace_items := fun hle ↦ h.htrace_items (by rwa [← hm12])
  htrace_done := fun hle ↦ h.htrace_done (by rwa [← hm12])
  htrace_delay := fun hle ↦ h.htrace_delay (by rwa [← hm12])
  htrace_wb := fun hle ↦ h.htrace_wb (by rwa [← hm12])
  hL_le := by rw [hm12]; exact h.hL_le
  hR_le := by rw [hm13]; exact h.hR_le
  hfuel_pos := fun hle ↦ h.hfuel_pos (by rwa [← hm12])
  hdone_rem := fun heq ↦ h.hdone_rem (by rwa [← hm12])
  hzero_prod := fun h0 ↦ h.hzero_prod (by rwa [← hm12])
  hpos_prod := fun h1 h2 ↦ by
    rw [hm12, hm13]
    obtain ⟨init, hpeq, hlt⟩ := h.hpos_prod (by rwa [← hm12]) (by rwa [← hm12])
    exact ⟨init, hpeq, fun p hp ↦ (hlt p hp).trans_le hc⟩
  hdone_prod := fun heq p hp ↦ (h.hdone_prod (by rwa [← hm12]) p hp).trans_le hc

/-- Full global invariant of `altJoinRAM E` between `next` calls. -/
structure AltJoinInv {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (st : RAMState) (tHost : ℕ) (emitted : Finset (ℕ × ℕ)) : Prop where
  /-- `reg 0 = N`. -/
  hr0 : st.regs 0 = D.numVerts
  /-- `reg 1 = |Σ| + 1`. -/
  hr1 : st.regs 1 = Fintype.card Sym + 1
  /-- `reg 2 = q.nodeCount`. -/
  hr2 : st.regs 2 = q.nodeCount
  /-- `reg 3 = q.splitAlt.length`. -/
  hr3 : st.regs 3 = q.splitAlt.length
  /-- Sub-query lengths (bank 11) and tokens (banks `100 + i`) match `encodeDBQuery (D, q_i)`. -/
  hsubIn : ∀ i (hi : i < q.splitAlt.length),
    st.mem 11 i = (encodeDBQuery (D, q.splitAlt[i]'hi)).bankLen 3 ∧
    ∀ a, st.mem (100 + i) a = (encodeDBQuery (D, q.splitAlt[i]'hi)).read 3 a
  /-- Registers `60 + r` (`r ≥ E.regBound`) remain zero. -/
  hhi_zero : ∀ r ≥ E.regBound, st.regs (60 + r) = 0
  /-- Every disjunct `i < m` satisfies `AltSubState`. -/
  hsubs : ∀ i (hi : i < q.splitAlt.length), Nonempty (AltSubState E D q dSubMax i hi st tHost)
  /-- `c = reg 25 ≤ N + 1`. -/
  hc_le : st.regs 25 ≤ D.numVerts + 1
  /-- `xLen = reg 26 ≤ N`. -/
  hxLen_le : st.regs 26 ≤ D.numVerts
  /-- `mode = reg 30 ∈ {0, 1, 2, 3}`. -/
  hmode : st.regs 30 = 0 ∨ st.regs 30 = 1 ∨ st.regs 30 = 2 ∨ st.regs 30 = 3
  /-- `minL = reg 31 ≤ N + 1`. -/
  hminL_le : st.regs 31 ≤ D.numVerts + 1
  /-- Buffer `X` has no duplicates. -/
  hxNd : (bankSlice st 15 0 (st.regs 26)).Nodup
  /-- Every element in `X` is `< N`. -/
  hxLt : ∀ v ∈ bankSlice st 15 0 (st.regs 26), v < D.numVerts
  /-- `X_flag` (bank 14) is the indicator of `X`. -/
  hxFlag : ∀ v, st.mem 14 v = if v ∈ bankSlice st 15 0 (st.regs 26) then 1 else 0
  /-- Every `Y_stamp[v]` (bank 16) is `≤ c`. -/
  hyLe : ∀ v, st.mem 16 v ≤ st.regs 25
  /-- Emitted pairs are a subset of `q(D)`. -/
  hemSub : emitted ⊆ D.rpqEvalNat q
  /-- When `c = 0`, nothing has been emitted. -/
  hem_c0 : st.regs 25 = 0 → emitted = ∅
  /-- All pairs with `u + 1 < c` have been completely emitted. -/
  hem_lt : ∀ u v, u + 1 < st.regs 25 → ((u, v) ∈ emitted ↔ (u, v) ∈ D.rpqEvalNat q)
  /-- No pair with `c ≤ u` has been emitted yet. -/
  hem_gt : ∀ u v, st.regs 25 ≤ u → (u, v) ∉ emitted
  /-- During phase `c ∈ [1..N]`, `(c - 1, v) ∈ emitted ↔ Y_stamp[v] = c`. -/
  hem_eq : 1 ≤ st.regs 25 → st.regs 25 ≤ D.numVerts →
    ∀ v, (st.regs 25 - 1, v) ∈ emitted ↔ st.mem 16 v = st.regs 25
  /-- Elements of `X` during phase `c ∈ [1..N]` are unemitted answers for `c - 1`. -/
  hxMem : 1 ≤ st.regs 25 → st.regs 25 ≤ D.numVerts →
    ∀ v ∈ bankSlice st 15 0 (st.regs 26),
      (st.regs 25 - 1, v) ∈ D.rpqEvalNat q ∧ st.mem 16 v < st.regs 25
  /-- Mode 0 (ready for Step 1): either initial (`c = 0`) or mid-phase with exact phase-`c`
  counts. -/
  hmode0 : st.regs 30 = 0 →
    (st.regs 25 = 0 ∧ st.regs 26 = 0 ∧
      ∀ i < q.splitAlt.length, st.mem 12 i = 0) ∨
    (1 ≤ st.regs 25 ∧ st.regs 25 ≤ D.numVerts ∧
      (∀ i < q.splitAlt.length, st.regs 25 ≤ st.mem 12 i) ∧
      (∀ i (hi : i < q.splitAlt.length) (s : AltSubState E D q dSubMax i hi st tHost),
        (∀ v, (st.regs 25 - 1, v) ∈ s.prod →
          v ∈ bankSlice st 15 0 (st.regs 26) ∨ (st.regs 25 - 1, v) ∈ emitted) ∧
        (st.mem 12 i = st.regs 25 →
          (s.prod.filter (fun p ↦ p.1 == st.regs 25 - 1)).length =
            (emitted.filter (fun p ↦ p.1 = st.regs 25 - 1)).card)))
  /-- Mode 1 (draining `X` after all disjuncts passed phase `c`). -/
  hmode1 : st.regs 30 = 1 →
    1 ≤ st.regs 25 ∧ st.regs 25 ≤ D.numVerts ∧ 1 ≤ st.regs 26 ∧
    st.regs 25 < st.regs 31 ∧
    (∀ i < q.splitAlt.length, st.regs 31 ≤ st.mem 12 i) ∧
    (st.regs 31 ≤ D.numVerts → ∃ i < q.splitAlt.length, st.mem 12 i = st.regs 31) ∧
    (∀ v, (st.regs 25 - 1, v) ∈ D.rpqEvalNat q →
      v ∈ bankSlice st 15 0 (st.regs 26) ∨ (st.regs 25 - 1, v) ∈ emitted)
  /-- Mode 2 (exhausted: all answers emitted). -/
  hmode2 : st.regs 30 = 2 →
    st.regs 25 = D.numVerts + 1 ∧ st.regs 26 = 0 ∧
    (∀ i < q.splitAlt.length, st.mem 12 i = D.numVerts + 1) ∧
    emitted = D.rpqEvalNat q
  /-- Mode 3 (fresh phase `c` ready for Step 3+4). -/
  hmode3 : st.regs 30 = 3 →
    1 ≤ st.regs 25 ∧ st.regs 25 ≤ D.numVerts ∧ st.regs 26 = 0 ∧
    (∀ v, st.mem 16 v < st.regs 25) ∧
    (∀ i < q.splitAlt.length, st.regs 25 ≤ st.mem 12 i) ∧
    (∃ i < q.splitAlt.length, st.mem 12 i = st.regs 25) ∧
    (∀ i (hi : i < q.splitAlt.length), ∃ s : AltSubState E D q dSubMax i hi st tHost,
      (st.mem 12 i = D.numVerts + 1 → ∀ p ∈ s.prod, p.1 + 1 < st.regs 25) ∧
      (1 ≤ st.mem 12 i → st.mem 12 i ≤ D.numVerts →
        ∃ init, s.prod = init ++ [(st.mem 12 i - 1, st.mem 13 i)] ∧
          ∀ p ∈ init, p.1 + 1 < st.regs 25))

/-- Every `Nat.pair (m + 100 + i) b` is strictly greater than `100 + m` (hence disjoint from all
host banks `< 100` and sub-query banks `100 .. 100 + m - 1`). -/
theorem pair_slice_gt (m i b : ℕ) : 100 + m < Nat.pair (m + 100 + i) b := by
  have h1 : (m + 100 + i) ^ 2 ≤ Nat.pair (m + 100 + i) b := by
    unfold Nat.pair
    split_ifs <;> nlinarith
  have h2 : 100 + m < (m + 100 + i) ^ 2 := by rw [sq]; nlinarith
  exact h2.trans_le h1

/-- `bankSlice` after popping the last element (`xLen = k + 1 → k`). -/
theorem bankSlice_pop (st : RAMState) (bank k : ℕ) :
    bankSlice st bank 0 (k + 1) = bankSlice st bank 0 k ++ [st.mem bank k] := by
  simp only [bankSlice_eq, Nat.sub_zero, Nat.zero_add, List.range_succ, List.map_append,
    List.map_singleton]

/-- If `(l ++ [v]).Nodup`, then `l.Nodup` and `v ∉ l`. -/
theorem nodup_snoc_mem {α : Type*} {l : List α} {v : α} (h : (l ++ [v]).Nodup) :
    l.Nodup ∧ v ∉ l := by
  rw [List.nodup_append] at h
  exact ⟨h.1, fun hv ↦ h.2.2 v hv v (by simp) rfl⟩

/-- If `full = prod ++ rem` is semi-sorted and `prod = init ++ [(u, w)]`, then every element
`p ∈ rem` has `u ≤ p.1` and every `p ∈ init` has `p.1 ≤ u`. -/
theorem semiSorted_bounds_of_snoc {prod init rem : List (ℕ × ℕ)} {u w : ℕ}
    (hpw : (prod ++ rem).Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hprod : prod = init ++ [(u, w)]) :
    (∀ p ∈ rem, u ≤ p.1) ∧ (∀ p ∈ init, p.1 ≤ u) := by
  subst hprod
  rw [List.append_assoc, List.pairwise_append] at hpw
  obtain ⟨_, hpw2, hrel1⟩ := hpw
  rw [List.pairwise_append] at hpw2
  exact ⟨fun p hp ↦ hpw2.2.2 (u, w) (by simp) p hp,
    fun p hp ↦ hrel1 p hp (u, w) (by simp)⟩

/-- If all sub-enumerators satisfy `minL ≤ L[i]` and `∀ p ∈ init_i, p.1 < c`, then no disjunct
has any answer with first coordinate `u` satisfying `c ≤ u` and `u + 1 < minL`. -/
theorem no_answers_in_gap {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {E : RAMEnumerator} {D : AdjGraphDB Sym} {q : RE Sym} {dSubMax : ℕ}
    {st : RAMState} {tHost : ℕ}
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi))
    (hsubs : ∀ i (hi : i < q.splitAlt.length), Nonempty (AltSubState E D q dSubMax i hi st tHost))
    {minL u v : ℕ} (hmin : ∀ i < q.splitAlt.length, minL ≤ st.mem 12 i)
    (hu1 : st.regs 25 ≤ u) (hu2 : u + 1 < minL) :
    (u, v) ∉ D.rpqEvalNat q := by
  intro hmem
  rw [RE.mem_rpqEvalNat_splitAlt] at hmem
  rcases hmem with ⟨q', hq', hp⟩
  rcases List.mem_iff_getElem.mp hq' with ⟨i, hi, rfl⟩
  obtain ⟨s⟩ := hsubs i hi
  have ⟨hpw, hiff⟩ := hFull i hi
  have hmemFull : (u, v) ∈ s.prod ++ s.rem := by rw [s.hsplit]; exact (hiff _).mpr hp
  have hLi : minL ≤ st.mem 12 i := hmin i hi
  rw [List.mem_append] at hmemFull
  by_cases hdone : st.mem 12 i = D.numVerts + 1
  · rcases hmemFull with hp' | hr'
    · have := s.hdone_prod hdone _ hp'; omega
    · rw [s.hdone_rem hdone] at hr'; simp at hr'
  · have hpos : 1 ≤ st.mem 12 i := by omega
    have hle : st.mem 12 i ≤ D.numVerts := by have := s.hL_le; omega
    obtain ⟨init, hpeq, hlt⟩ := s.hpos_prod hpos hle
    have hpw' : (s.prod ++ s.rem).Pairwise (fun a b ↦ a.1 ≤ b.1) := by rw [s.hsplit]; exact hpw
    have ⟨hrem_ge, _⟩ := semiSorted_bounds_of_snoc hpw' hpeq
    rcases hmemFull with hp' | hr'
    · rw [hpeq, List.mem_append, List.mem_singleton] at hp'
      rcases hp' with hi' | heq
      · have := hlt _ hi'; omega
      · have : u = st.mem 12 i - 1 := congrArg Prod.fst heq; omega
    · have := hrem_ge _ hr'; omega

/-! ### 4. Specification of `altJoinPopDrainProg` -/

/-- Specification of `altJoinPopDrainProg` when `mode = 1` (or entered from `mode = 0` with
`c < minL` and `1 ≤
  xLen`). Emits one element from `X` in `O(1)` steps and preserves `AltJoinInv`. -/
theorem altJoinPopDrainProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi))
    (st : RAMState) (tHost : ℕ) (emitted : Finset (ℕ × ℕ))
    (hr0 : st.regs 0 = D.numVerts) (hr1 : st.regs 1 = Fintype.card Sym + 1)
    (hr2 : st.regs 2 = q.nodeCount) (hr3 : st.regs 3 = q.splitAlt.length)
    (hsubIn : ∀ i (hi : i < q.splitAlt.length),
      st.mem 11 i = (encodeDBQuery (D, q.splitAlt[i]'hi)).bankLen 3 ∧
      ∀ a, st.mem (100 + i) a = (encodeDBQuery (D, q.splitAlt[i]'hi)).read 3 a)
    (hhi_zero : ∀ r ≥ E.regBound, st.regs (60 + r) = 0)
    (hsubs : ∀ i (hi : i < q.splitAlt.length), Nonempty (AltSubState E D q dSubMax i hi st tHost))
    (hc1 : 1 ≤ st.regs 25) (hcN : st.regs 25 ≤ D.numVerts)
    (hx1 : 1 ≤ st.regs 26) (hxN : st.regs 26 ≤ D.numVerts)
    (hminL_gt : st.regs 25 < st.regs 31) (hminL_le : st.regs 31 ≤ D.numVerts + 1)
    (hmin_all : ∀ i < q.splitAlt.length, st.regs 31 ≤ st.mem 12 i)
    (hmin_ex : st.regs 31 ≤ D.numVerts → ∃ i < q.splitAlt.length, st.mem 12 i = st.regs 31)
    (hxNd : (bankSlice st 15 0 (st.regs 26)).Nodup)
    (hxLt : ∀ v ∈ bankSlice st 15 0 (st.regs 26), v < D.numVerts)
    (hxFlag : ∀ v, st.mem 14 v = if v ∈ bankSlice st 15 0 (st.regs 26) then 1 else 0)
    (hyLe : ∀ v, st.mem 16 v ≤ st.regs 25)
    (hemSub : emitted ⊆ D.rpqEvalNat q)
    (hem_lt : ∀ u v, u + 1 < st.regs 25 → ((u, v) ∈ emitted ↔ (u, v) ∈ D.rpqEvalNat q))
    (hem_gt : ∀ u v, st.regs 25 ≤ u → (u, v) ∉ emitted)
    (hem_eq : ∀ v, (st.regs 25 - 1, v) ∈ emitted ↔ st.mem 16 v = st.regs 25)
    (hxMem : ∀ v ∈ bankSlice st 15 0 (st.regs 26),
      (st.regs 25 - 1, v) ∈ D.rpqEvalNat q ∧ st.mem 16 v < st.regs 25)
    (hphaseDone : ∀ v, (st.regs 25 - 1, v) ∈ D.rpqEvalNat q →
      v ∈ bankSlice st 15 0 (st.regs 26) ∨ (st.regs 25 - 1, v) ∈ emitted) :
    let inp := encodeDBQuery (D, q)
    let (st', s, mW) := altJoinPopDrainProg.exec inp st
    let item := (st'.regs 28, st'.regs 29)
    st'.regs 27 = 1 ∧ item.1 = st.regs 25 - 1 ∧
    item ∈ D.rpqEvalNat q ∧ item ∉ emitted ∧
    (∀ p ∈ D.rpqEvalNat q, p ∉ insert item emitted → item.1 ≤ p.1) ∧
    AltJoinInv E D q dSubMax st' (tHost + 1 + s) (insert item emitted) ∧
    s ≤ 18 ∧ mW ≤ max 16 (max (D.numVerts + 1) 1) := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set c := st.regs 25
  set k := st.regs 26 - 1
  have hxEq : st.regs 26 = k + 1 := by omega
  set v := st.mem 15 k
  set minL := st.regs 31
  have hpop := bankSlice_pop st 15 k
  rw [← hxEq] at hpop
  have hv_in_X : v ∈ bankSlice st 15 0 (st.regs 26) := by rw [hpop]; simp [v]
  have hnd_pop : (bankSlice st 15 0 k ++ [v]).Nodup := by rw [← hpop]; exact hxNd
  have ⟨hxNd', hv_notin⟩ := nodup_snoc_mem hnd_pop
  have ⟨hv_ans, hv_yLt⟩ := hxMem v hv_in_X
  have hv_lt : v < N := hxLt v hv_in_X
  have hv_not_em : (c - 1, v) ∉ emitted := by rw [hem_eq v]; omega
  set stMid := ((((((st.setReg 26 k).setReg 39 v).setMem 14 v 0).setMem 16 v c).setReg 27 1).setReg
    28 (c - 1)).setReg 29 v
  have hmid_x : bankSlice stMid 15 0 k = bankSlice st 15 0 k :=
    bankSlice_eq_of_agree fun a _ ↦ by simp [stMid, RAMState.setMem_eq]
  have hstep_base : ∀ (st' : RAMState) (mode' c' t' : ℕ), tHost ≤ t' →
      (st'.regs 0 = N ∧ st'.regs 1 = Fintype.card Sym + 1 ∧ st'.regs 2 = q.nodeCount ∧
       st'.regs 3 = q.splitAlt.length ∧ st'.regs 25 = c' ∧ st'.regs 26 = k ∧
       st'.regs 27 = 1 ∧ st'.regs 28 = c - 1 ∧ st'.regs 29 = v ∧ st'.regs 30 = mode' ∧
       st'.regs 31 = minL ∧ (∀ r ≥ E.regBound, st'.regs (60 + r) = 0) ∧
       st'.mem = stMid.mem) →
      c ≤ c' → c' ≤ N + 1 →
      (mode' = 1 ∧ c' = c ∧ 1 ≤ k ∨
       mode' = 2 ∧ c' = N + 1 ∧ k = 0 ∧ minL = N + 1 ∨
       mode' = 3 ∧ c' = minL ∧ k = 0 ∧ minL ≤ N) →
      AltJoinInv E D q dSubMax st' t' (insert (c - 1, v) emitted) := by
    intro st' mode' c' t' ht_le ⟨h0', h1', h2', h3', h25', h26', _, _, _, h30', h31', hhi', hmem'⟩
      hc_le' hcN' hcase
    have hXeq : bankSlice st' 15 0 (st'.regs 26) = bankSlice st 15 0 k := by
      rw [h26']; exact (bankSlice_eq_of_agree fun a _ ↦ by rw [hmem']).trans hmid_x
    have hsubs' : ∀ i (hi : i < q.splitAlt.length),
        Nonempty (AltSubState E D q dSubMax i hi st' t') := fun i hi ↦
      let ⟨s⟩ := hsubs i hi
      ⟨s.mono ht_le (by rw [h25']; exact hc_le')
        (fun r _ ↦ by rw [hmem']; simp [stMid, RAMState.setMem_eq])
        (by rw [hmem']; simp [stMid, RAMState.setMem_eq])
        (by rw [hmem']; simp [stMid, RAMState.setMem_eq])
        (fun b a ↦ by
          rw [hmem']
          have hgt := pair_slice_gt q.splitAlt.length i b
          simp [stMid, RAMState.setMem_eq,
            show Nat.pair (q.splitAlt.length + 100 + i) b ≠ 16 by omega,
            show Nat.pair (q.splitAlt.length + 100 + i) b ≠ 14 by omega])⟩
    have hem_c_all : k = 0 → ∀ w, (c - 1, w) ∈ insert (c - 1, v) emitted ↔
        (c - 1, w) ∈ D.rpqEvalNat q := by
      intro hk0 w
      constructor
      · intro hw
        rcases Finset.mem_insert.mp hw with h | hw'
        · rw [h]; exact hv_ans
        · exact hemSub hw'
      · intro hw
        rcases hphaseDone w hw with hwX | hwEm
        · rw [hpop, hk0, bankSlice_eq, Nat.sub_zero, List.range_zero, List.map_nil,
            List.nil_append, List.mem_singleton] at hwX
          subst hwX; dsimp only [v]; rw [hk0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hwEm
    refine ⟨h0', h1', h2', h3',
      fun i hi ↦ by
        rw [hmem']
        refine ⟨by simp [stMid, RAMState.setMem_eq, (hsubIn i hi).1], fun a ↦ ?_⟩
        simp [stMid, RAMState.setMem_eq, show 100 + i ≠ 16 by omega, show 100 + i ≠ 14 by omega,
          (hsubIn i hi).2 a],
      hhi', hsubs', by rw [h25']; exact hcN', by rw [h26']; omega,
      by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h30'],
      by rw [h31']; exact hminL_le,
      by rw [hXeq]; exact hxNd',
      fun w hw ↦ hxLt w (by rw [hpop]; exact List.mem_append_left _ (by rwa [← hXeq])),
      fun w ↦ by
        rw [hXeq, hmem']
        simp only [stMid, RAMState.setReg_mem, RAMState.setMem_eq, show (14 : ℕ) ≠ 16 by decide,
          false_and, ↓reduceIte, true_and]
        by_cases hvw : w = v
        · subst hvw; simp [hv_notin]
        · simp only [hvw, ↓reduceIte, hxFlag w, hpop, List.mem_append, List.mem_singleton]
          dsimp only [v] at hvw; simp only [hvw, or_false],
      fun w ↦ by
        rw [h25', hmem']
        simp only [stMid, RAMState.setReg_mem, RAMState.setMem_eq, show (16 : ℕ) ≠ 14 by decide,
          false_and, ↓reduceIte, true_and]
        split_ifs
        · exact hc_le'
        · exact (hyLe w).trans hc_le',
      Finset.insert_subset hv_ans hemSub,
      fun h0 ↦ by omega,
      fun u w hu ↦ ?_,
      fun u w hu ↦ ?_,
      fun h1 hle w ↦ ?_,
      fun h1 hle w hw ↦ ?_,
      fun h0 ↦ by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega,
      fun h1 ↦ ?_,
      fun h2 ↦ ?_,
      fun h3 ↦ ?_⟩
    · rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, hk0, hminEq⟩ | ⟨_, rfl, hk0, _⟩
      · have hu' : u + 1 < c := by omega
        have hne : (u, w) ≠ (c - 1, v) := by intro h; have := congrArg Prod.fst h; omega
        rw [Finset.mem_insert, eq_false hne, false_or]; exact hem_lt u w hu'
      · by_cases hlt : u + 1 < c
        · have hne : (u, w) ≠ (c - 1, v) := by intro h; have := congrArg Prod.fst h; omega
          rw [Finset.mem_insert, eq_false hne, false_or]; exact hem_lt u w hlt
        · by_cases heq : u + 1 = c
          · have hu_eq : u = c - 1 := by omega
            subst hu_eq; exact hem_c_all hk0 w
          · have hno := no_answers_in_gap hFull hsubs hmin_all (u := u) (v := w) (by omega)
              (by omega)
            have hne : (u, w) ≠ (c - 1, v) := by intro h; have := congrArg Prod.fst h; omega
            rw [Finset.mem_insert, eq_false hne, false_or]
            exact ⟨fun h ↦ (hem_gt u w (by omega) h).elim, fun h ↦ (hno h).elim⟩
      · by_cases hlt : u + 1 < c
        · have hne : (u, w) ≠ (c - 1, v) := by intro h; have := congrArg Prod.fst h; omega
          rw [Finset.mem_insert, eq_false hne, false_or]; exact hem_lt u w hlt
        · by_cases heq : u + 1 = c
          · have hu_eq : u = c - 1 := by omega
            subst hu_eq; exact hem_c_all hk0 w
          · have hno := no_answers_in_gap hFull hsubs hmin_all (u := u) (v := w) (by omega)
              (by omega)
            have hne : (u, w) ≠ (c - 1, v) := by intro h; have := congrArg Prod.fst h; omega
            rw [Finset.mem_insert, eq_false hne, false_or]
            exact ⟨fun h ↦ (hem_gt u w (by omega) h).elim, fun h ↦ (hno h).elim⟩
    · rw [Finset.mem_insert]; rintro (heq | hw)
      · have : u = c - 1 := congrArg Prod.fst heq; omega
      · exact hem_gt u w (by omega) hw
    · rw [h25', hmem'] at *
      simp only [stMid, RAMState.setReg_mem, RAMState.setMem_eq, show (16 : ℕ) ≠ 14 by decide,
        false_and, ↓reduceIte, true_and]
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
      · by_cases hvw : w = v
        · subst hvw; simp
        · simp [hvw, hem_eq w]
      · omega
      · have hno_em : (minL - 1, w) ∉ insert (c - 1, v) emitted := by
          rw [Finset.mem_insert]; rintro (heq | hw)
          · have := congrArg Prod.fst heq; omega
          · exact hem_gt (minL - 1) w (by omega) hw
        have hno_st : (if w = v then c else st.mem 16 w) ≠ minL := by
          split_ifs
          · omega
          · have := hyLe w; omega
        exact ⟨fun h ↦ (hno_em h).elim, fun h ↦ (hno_st h).elim⟩
    · rw [h25', hXeq] at *
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, hk0, _⟩ | ⟨_, rfl, hk0, _⟩
      · have ⟨ha, hy⟩ := hxMem w (by rw [hpop]; exact List.mem_append_left _ hw)
        refine ⟨ha, ?_⟩
        rw [hmem']; simp only [stMid, RAMState.setReg_mem, RAMState.setMem_eq,
          show (16 : ℕ) ≠ 14 by decide, false_and, ↓reduceIte, true_and]
        have hne : w ≠ v := fun heq ↦ hv_notin (heq ▸ hw)
        simp [hne, hy]
      · simp [hk0, bankSlice_eq] at hw
      · simp [hk0, bankSlice_eq] at hw
    · rcases hcase with ⟨_, rfl, hk1⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · refine ⟨by rw [h25']; exact hc1, by rw [h25']; exact hcN,
          by rw [h26']; exact hk1, by rw [h25', h31']; exact hminL_gt,
          fun i hi ↦ by rw [h31', hmem']; simp [stMid, RAMState.setMem_eq, hmin_all i hi],
          fun hle ↦ by
            obtain ⟨i, hi, heq⟩ := hmin_ex (by rwa [← h31'])
            exact ⟨i, hi, by rw [hmem']; simp [stMid, RAMState.setMem_eq, heq, h31']⟩,
          fun w hw ↦ ?_⟩
        rw [h25'] at hw ⊢
        rcases hphaseDone w hw with hwX | hwEm
        · rw [hpop, List.mem_append, List.mem_singleton] at hwX
          rcases hwX with hw' | rfl
          · exact Or.inl (by rw [hXeq]; exact hw')
          · exact Or.inr (Finset.mem_insert_self _ _)
        · exact Or.inr (Finset.mem_insert_of_mem hwEm)
      · omega
      · omega
    · rcases hcase with ⟨hbad, _⟩ | ⟨_, rfl, hk0, hminEq⟩ | ⟨hbad, _⟩
      · omega
      · refine ⟨h25', by rw [h26']; exact hk0,
          fun i hi ↦ by
            rw [hmem']; simp only [stMid, RAMState.setReg_mem, RAMState.setMem_eq,
              show (12 : ℕ) ≠ 16 by decide, show (12 : ℕ) ≠ 14 by decide, false_and,
              ↓reduceIte]
            have h1 := hmin_all i hi
            obtain ⟨s⟩ := hsubs i hi
            have h2 := s.hL_le
            omega, ?_⟩
        ext ⟨u, w⟩
        constructor
        · intro h; exact Finset.insert_subset hv_ans hemSub h
        · intro h
          have hu_lt : u < N := (AdjGraphDB.mem_rpqEvalNat_iff D q u w).mp h |>.1
          by_cases h1 : u + 1 < c
          · exact Finset.mem_insert_of_mem ((hem_lt u w h1).mpr h)
          · by_cases h2 : u + 1 = c
            · have hu_eq : u = c - 1 := by omega
              subst hu_eq; exact (hem_c_all hk0 w).mpr h
            · exact (no_answers_in_gap hFull hsubs hmin_all (u := u) (v := w) (by omega)
                (by omega) h).elim
      · omega
    · rcases hcase with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl, hk0, hminN⟩
      · omega
      · omega
      · refine ⟨by rw [h25']; omega, by rw [h25']; exact hminN, by rw [h26']; exact hk0,
          fun w ↦ by
            rw [h25', hmem']; simp only [stMid, RAMState.setReg_mem, RAMState.setMem_eq,
              show (16 : ℕ) ≠ 14 by decide, false_and, ↓reduceIte, true_and]
            split_ifs
            · exact hminL_gt
            · exact (hyLe w).trans_lt hminL_gt,
          fun i hi ↦ by
            rw [h25', hmem']; simp [stMid, RAMState.setMem_eq, hmin_all i hi],
          by
            obtain ⟨i, hi, heq⟩ := hmin_ex hminN
            exact ⟨i, hi, by rw [h25', hmem']; simp [stMid, RAMState.setMem_eq, heq]⟩,
          fun i hi ↦ by
            obtain ⟨s⟩ := hsubs i hi
            have hm12 : st'.mem 12 i = st.mem 12 i := by rw [hmem']; simp [stMid,
              RAMState.setMem_eq]
            have hm13 : st'.mem 13 i = st.mem 13 i := by rw [hmem']; simp [stMid,
              RAMState.setMem_eq]
            refine ⟨s.mono ht_le (by rw [h25']; exact hc_le')
              (fun r _ ↦ by rw [hmem']; simp [stMid, RAMState.setMem_eq]) hm12 hm13
              (fun b a ↦ by
                rw [hmem']
                have hgt := pair_slice_gt q.splitAlt.length i b
                simp [stMid, RAMState.setMem_eq,
                  show Nat.pair (q.splitAlt.length + 100 + i) b ≠ 16 by omega,
                  show Nat.pair (q.splitAlt.length + 100 + i) b ≠ 14 by omega]),
              fun hdone p hp ↦ ?_, fun h1 hle ↦ ?_⟩
            · have := s.hdone_prod (hm12 ▸ hdone) p hp; rw [h25']; omega
            · obtain ⟨init, hpeq, hlt⟩ := s.hpos_prod (hm12 ▸ h1) (hm12 ▸ hle)
              exact ⟨init, by rw [hm12, hm13]; exact hpeq,
                fun p hp ↦ by have := hlt p hp; rw [h25']; omega⟩⟩
  -- Symbolically execute `altJoinPopDrainProg` and apply `hstep_base`
  have hsemi : ∀ p ∈ D.rpqEvalNat q, p ∉ insert (c - 1, v) emitted → c - 1 ≤ p.1 := by
    intro ⟨u, w⟩ hp hnot
    by_contra hlt
    have hu : u + 1 < c := by omega
    exact hnot (Finset.mem_insert_of_mem ((hem_lt u w hu).mpr hp))
  dsimp [-ne_eq, altJoinPopDrainProg, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
    RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 26),
    RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 27),
    RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 39),
    RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 27),
    RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 28),
    RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 29),
    RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 39),
    RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 27),
    RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 28),
    RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 26),
    RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 27),
    RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 28),
    RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 29),
    RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 39),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 25),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 26),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 27),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 28),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 29),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 39), hr0]
  have hk_sub : st.regs 26 - 1 = k := rfl
  have hv_eq : st.mem 15 k = v := rfl
  rw [hk_sub, hv_eq]
  by_cases hk0 : k = 0
  · simp only [hk0, show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
    by_cases hminEnd : minL = N + 1
    · simp only [show st.regs 31 = N + 1 from hminEnd, ite_true,
        show ((1 : ℕ) ≠ 0) = True by decide]
      set stF := (stMid.setReg 25 (N + 1)).setReg 30 2
      have hEqF : (((((((((st.setReg 26 0).setReg 39 v).setMem 14 v 0).setMem 16 v c).setReg 27
          1).setReg 28 (c - 1)).setReg 29 v).setReg 25 (N + 1)).setReg 30 2) = stF := by
        simp [stF, stMid, hk0]
      rw [hEqF]
      refine ⟨by simp [stF, stMid], by simp [stF, stMid, c], by simpa [stF, stMid] using hv_ans,
        by simpa [stF, stMid] using hv_not_em, by simpa [stF, stMid] using hsemi,
        ?_, by omega, by repeat' first | apply max_le | omega⟩
      have hstF_item : (stF.regs 28, stF.regs 29) = (c - 1, v) := by simp [stF, stMid]
      rw [hstF_item]
      refine hstep_base stF 2 (N + 1) _ (by omega)
        ⟨by simp [stF, stMid, hr0], by simp [stF, stMid, hr1], by simp [stF, stMid, hr2],
         by simp [stF, stMid, hr3], by simp [stF], by simp [stF, stMid, hk0], by simp [stF, stMid],
         by simp [stF, stMid], by simp [stF, stMid], by simp [stF], by simp [stF, stMid, minL],
         fun r hr ↦ by simp [stF, stMid, show 60 + r ≠ 30 by omega, show 60 + r ≠ 25 by omega,
           show 60 + r ≠ 29 by omega, show 60 + r ≠ 28 by omega, show 60 + r ≠ 27 by omega,
           show 60 + r ≠ 39 by omega, show 60 + r ≠ 26 by omega, hhi_zero r hr], rfl⟩
        (by omega) le_rfl (Or.inr (Or.inl ⟨rfl, rfl, hk0, hminEnd⟩))
    · simp only [show st.regs 31 ≠ N + 1 from hminEnd, ite_false,
        show ((0 : ℕ) ≠ 0) = False by decide]
      set stF := (stMid.setReg 25 minL).setReg 30 3
      have hEqF : (((((((((st.setReg 26 0).setReg 39 v).setMem 14 v 0).setMem 16 v c).setReg 27
          1).setReg 28 (c - 1)).setReg 29 v).setReg 25 minL).setReg 30 3) = stF := by
        simp [stF, stMid, hk0]
      rw [hEqF]
      refine ⟨by simp [stF, stMid], by simp [stF, stMid, c], by simpa [stF, stMid] using hv_ans,
        by simpa [stF, stMid] using hv_not_em, by simpa [stF, stMid] using hsemi,
        ?_, by omega, by repeat' first | apply max_le | omega⟩
      have hstF_item : (stF.regs 28, stF.regs 29) = (c - 1, v) := by simp [stF, stMid]
      rw [hstF_item]
      refine hstep_base stF 3 minL _ (by omega)
        ⟨by simp [stF, stMid, hr0], by simp [stF, stMid, hr1], by simp [stF, stMid, hr2],
         by simp [stF, stMid, hr3], by simp [stF], by simp [stF, stMid, hk0], by simp [stF, stMid],
         by simp [stF, stMid], by simp [stF, stMid], by simp [stF], by simp [stF, stMid, minL],
         fun r hr ↦ by simp [stF, stMid, show 60 + r ≠ 30 by omega, show 60 + r ≠ 25 by omega,
           show 60 + r ≠ 29 by omega, show 60 + r ≠ 28 by omega, show 60 + r ≠ 27 by omega,
           show 60 + r ≠ 39 by omega, show 60 + r ≠ 26 by omega, hhi_zero r hr], rfl⟩
        (by omega) hminL_le (Or.inr (Or.inr ⟨rfl, rfl, hk0, by omega⟩))
  · simp only [eq_true hk0, ↓reduceIte]
    set stF := stMid.setReg 30 1
    refine ⟨by simp [stF, stMid], by simp [stF, stMid, c], by simpa [stF, stMid] using hv_ans,
      by simpa [stF, stMid] using hv_not_em, by simpa [stF, stMid] using hsemi,
      ?_, by omega, by repeat' first | apply max_le | omega⟩
    have hstF_item : (stF.regs 28, stF.regs 29) = (c - 1, v) := by simp [stF, stMid]
    rw [hstF_item]
    refine hstep_base stF 1 c _ (by omega)
      ⟨by simp [stF, stMid, hr0], by simp [stF, stMid, hr1], by simp [stF, stMid, hr2],
       by simp [stF, stMid, hr3], by simp [stF, stMid, c], by simp [stF, stMid],
       by simp [stF, stMid], by simp [stF, stMid], by simp [stF, stMid], by simp [stF],
       by simp [stF, stMid, minL],
       fun r hr ↦ by simp [stF, stMid, show 60 + r ≠ 30 by omega, show 60 + r ≠ 29 by omega,
         show 60 + r ≠ 28 by omega, show 60 + r ≠ 27 by omega, show 60 + r ≠ 39 by omega,
         show 60 + r ≠ 26 by omega, hhi_zero r hr], rfl⟩
      le_rfl (by omega) (Or.inl ⟨rfl, rfl, by omega⟩)

end

end Papers.arxiv_2101_01945

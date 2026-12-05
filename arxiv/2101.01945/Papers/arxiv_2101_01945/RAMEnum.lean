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

public import Papers.arxiv_2101_01945.RAM

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static, Dynamic, and Online Word-RAM Enumeration Interfaces

This module defines static delay-bounded enumerators (`RAMEnumerator`), dynamic graph-database
enumerators (`RAMDynamicEnumerator`, `DBUpdateOp`), and causally online matrix-vector
multiplication machines (`RAMOnlineOMv`), together with black-box extraction of nonemptiness
deciders (`RAMEnumerator.toNonemptyDecider`) and full evaluators (`RAMEnumerator.toFullEval`).

## Main definitions

- `RAMEnumerator`, `RAMEnumerator.Enumerates`, `RAMEnumerator.EnumeratesSorted`,
  `RAMEnumerator.EnumeratesSemiSorted`, `RAMEnumerator.HasPrepAndDelay`.
- `RAMEnumerator.toNonemptyDecider`, `RAMEnumerator.toFullEval`.
- `DBUpdateOp`, `RAMDynamicEnumerator`, `RAMOnlineOMv`.

## Main results

- `RAMProg.state_le_max_exec`: state values after execution are bounded by `max B runMax`.
- `RAMEnumerator.toNonemptyDecider_spec`: black-box nonemptiness decider in time
  `prepTime + delay + 4`.
- `RAMEnumerator.toFullEval_spec`: black-box full evaluator in time
  `O(prepTime + (|target| + 1) * delay)`.
-/

public section

namespace Papers.arxiv_2101_01945

/-- If all initial registers and memory cells are bounded by `B`, then after executing `p`, all
registers and memory cells are bounded by `max B (p.exec inp st).2.2`. -/
theorem RAMProg.state_le_max_exec (p : RAMProg) (inp : RAMInput) (st : RAMState) (B : ℕ)
    (hregs : ∀ r, st.regs r ≤ B) (hmem : ∀ b a, st.mem b a ≤ B) :
    let (st', _, m) := p.exec inp st
    (∀ r, st'.regs r ≤ max B m) ∧ (∀ b a, st'.mem b a ≤ max B m) := by
  induction p generalizing st B with
  | skip =>
    exact ⟨fun r ↦ (hregs r).trans (le_max_left _ _), fun b a ↦ (hmem b a).trans (le_max_left _ _)⟩
  | assign r e =>
    refine ⟨fun r' ↦ ?_, fun b a ↦ (hmem b a).trans (le_max_left _ _)⟩
    by_cases h : r' = r
    · subst h
      simp only [RAMState.setReg_regs_self]
      exact (e.eval_le_maxVal inp st.regs).trans (le_max_right _ _)
    · simp only [RAMState.setReg_regs_ne _ h]
      exact (hregs r').trans (le_max_left _ _)
  | readIn r b idx =>
    refine ⟨fun r' ↦ ?_, fun b' a ↦ (hmem b' a).trans (le_max_left _ _)⟩
    by_cases h : r' = r
    · subst h
      simp only [RAMState.setReg_regs_self]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · simp only [RAMState.setReg_regs_ne _ h]
      exact (hregs r').trans (le_max_left _ _)
  | load r bank addr =>
    refine ⟨fun r' ↦ ?_, fun b' a ↦ (hmem b' a).trans (le_max_left _ _)⟩
    by_cases h : r' = r
    · subst h
      simp only [RAMState.setReg_regs_self]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · simp only [RAMState.setReg_regs_ne _ h]
      exact (hregs r').trans (le_max_left _ _)
  | store bank addr val =>
    refine ⟨fun r' ↦ (hregs r').trans (le_max_left _ _), fun b' a' ↦ ?_⟩
    simp only [RAMState.setMem_eq]
    split_ifs
    · exact (val.eval_le_maxVal inp st.regs).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hmem b' a').trans (le_max_left _ _)
  | seq p₁ p₂ ih₁ ih₂ =>
    obtain ⟨hr₁, hm₁⟩ := ih₁ st B hregs hmem
    obtain ⟨hr₂, hm₂⟩ := ih₂ (p₁.exec inp st).1 (max B (p₁.exec inp st).2.2) hr₁ hm₁
    refine ⟨fun r ↦ (hr₂ r).trans ?_, fun b a ↦ (hm₂ b a).trans ?_⟩ <;>
      simp only [max_assoc, le_refl]
  | ite cond p₁ p₂ ih₁ ih₂ =>
    simp only [
      RAMProg.exec_ite]
    split_ifs with hc
    · obtain ⟨hr₁, hm₁⟩ := ih₁ st B hregs hmem
      refine ⟨fun r ↦ (hr₁ r).trans ?_, fun b a ↦ (hm₁ b a).trans ?_⟩ <;>
        exact max_le_max_left B (le_max_right _ _)
    · obtain ⟨hr₂, hm₂⟩ := ih₂ st B hregs hmem
      refine ⟨fun r ↦ (hr₂ r).trans ?_, fun b a ↦ (hm₂ b a).trans ?_⟩ <;>
        exact max_le_max_left B (le_max_right _ _)
  | forRange rIdx bound body ih =>
    suffices hfor : ∀ rem i st₀ B₀, (∀ r, st₀.regs r ≤ B₀) → (∀ b a, st₀.mem b a ≤ B₀) →
        let (st', _, m) := RAMProg.execFor rIdx (body.exec inp) rem i st₀
        (∀ r, st'.regs r ≤ max B₀ m) ∧ (∀ b a, st'.mem b a ≤ max B₀ m) by
      obtain ⟨hr, hm⟩ := hfor (bound.eval inp st.regs) 0 st B hregs hmem
      refine ⟨fun r ↦ (hr r).trans ?_, fun b a ↦ (hm b a).trans ?_⟩ <;>
        exact max_le_max_left B (le_max_right _ _)
    intro rem
    induction rem with
    | zero =>
      intro _ _ B₀ hr₀ hm₀
      exact ⟨fun r ↦ (hr₀ r).trans (le_max_left _ _), fun b a ↦ (hm₀ b a).trans (le_max_left _ _)⟩
    | succ rem ihrem =>
      intro i st₀ B₀ hr₀ hm₀
      have hr0' : ∀ r, (st₀.setReg rIdx i).regs r ≤ max B₀ i := by
        intro r
        by_cases h : r = rIdx
        · subst h; simp
        · simp [h, (hr₀ r).trans (le_max_left _ _)]
      have hm0' : ∀ b a, (st₀.setReg rIdx i).mem b a ≤ max B₀ i :=
        fun b a ↦ (hm₀ b a).trans (le_max_left _ _)
      obtain ⟨hr₁, hm₁⟩ := ih (st₀.setReg rIdx i) (max B₀ i) hr0' hm0'
      obtain ⟨hr₂, hm₂⟩ := ihrem (i + 1) (body.exec inp (st₀.setReg rIdx i)).1
        (max (max B₀ i) (body.exec inp (st₀.setReg rIdx i)).2.2) hr₁ hm₁
      refine ⟨fun r ↦ (hr₂ r).trans ?_, fun b a ↦ (hm₂ b a).trans ?_⟩ <;>
        simp only [max_assoc, le_refl]
  | whileFuel fuel cond body ih =>
    suffices hwh : ∀ f st₀ B₀, (∀ r, st₀.regs r ≤ B₀) → (∀ b a, st₀.mem b a ≤ B₀) →
        let (st', _, m) := RAMProg.execWhile cond inp (body.exec inp) f st₀
        (∀ r, st'.regs r ≤ max B₀ m) ∧ (∀ b a, st'.mem b a ≤ max B₀ m) by
      obtain ⟨hr, hm⟩ := hwh (fuel.eval inp st.regs) st B hregs hmem
      refine ⟨fun r ↦ (hr r).trans ?_, fun b a ↦ (hm b a).trans ?_⟩ <;>
        exact max_le_max_left B (le_max_right _ _)
    intro f
    induction f with
    | zero =>
      intro _ B₀ hr₀ hm₀
      exact ⟨fun r ↦ (hr₀ r).trans (le_max_left _ _), fun b a ↦ (hm₀ b a).trans (le_max_left _ _)⟩
    | succ f ihf =>
      intro st₀ B₀ hr₀ hm₀
      dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      split_ifs with hc
      · exact ⟨fun r ↦ (hr₀ r).trans (le_max_left _ _),
          fun b a ↦ (hm₀ b a).trans (le_max_left _ _)⟩
      · obtain ⟨hr₁, hm₁⟩ := ih st₀ B₀ hr₀ hm₀
        obtain ⟨hr₂, hm₂⟩ := ihf (body.exec inp st₀).1 (max B₀ (body.exec inp st₀).2.2) hr₁ hm₁
        refine ⟨fun r ↦ (hr₂ r).trans ?_, fun b a ↦ (hm₂ b a).trans ?_⟩ <;>
          · simp only [max_le_iff]
            refine ⟨⟨le_max_left _ _, ?_⟩, ?_⟩
            · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem le_sq_add_two_aux {a M : ℕ} (h : a ≤ M + 2) : a ≤ (M + 2) ^ 2 := by
  nlinarith

private theorem execFor_sliceShift_aux {rOff sliceVal rIdx : ℕ}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (inv : RAMState → RAMState → Prop)
    (hstep : ∀ i st₁ st₂, inv st₁ st₂ →
      let st₁' := st₁.setReg rIdx i
      let st₂' := st₂.setReg (rOff + rIdx) i
      let (t₁, s₁, m₁) := run₁ st₁'
      let (t₂, s₂, m₂) := run₂ st₂'
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max sliceVal m₁ + 2) ^ 2) :
    ∀ rem i st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := RAMProg.execFor rIdx run₁ rem i st₁
      let (t₂, s₂, m₂) := RAMProg.execFor (rOff + rIdx) run₂ rem i st₂
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max sliceVal m₁ + 2) ^ 2
  | 0, _, st₁, st₂, hinv => ⟨hinv, le_rfl, le_rfl, Nat.zero_le _⟩
  | rem + 1, i, st₁, st₂, hinv => by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hinv1, hlo1, hs1, hm1⟩ := hstep i st₁ st₂ hinv
    obtain ⟨hinv2, hlo2, hs2, hm2⟩ := execFor_sliceShift_aux inv hstep rem (i + 1)
      (run₁ (st₁.setReg rIdx i)).1 (run₂ (st₂.setReg (rOff + rIdx) i)).1 hinv1
    refine ⟨hinv2, by omega, by omega, max_le (le_sq_add_two_aux (by omega)) (max_le ?_ ?_)⟩
    · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
    · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)

private theorem execWhile_sliceShift_aux {sliceVal : ℕ}
    {cond₁ cond₂ : RAMExpr} {inp : RAMInput}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (inv : RAMState → RAMState → Prop)
    (hcond : ∀ st₁ st₂, inv st₁ st₂ →
      cond₂.eval inp st₂.regs = cond₁.eval inp st₁.regs ∧
      cond₂.maxVal inp st₂.regs = cond₁.maxVal inp st₁.regs ∧
      cond₂.ops = cond₁.ops)
    (hstep : ∀ st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := run₁ st₁
      let (t₂, s₂, m₂) := run₂ st₂
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max sliceVal m₁ + 2) ^ 2) :
    ∀ f st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := RAMProg.execWhile cond₁ inp run₁ f st₁
      let (t₂, s₂, m₂) := RAMProg.execWhile cond₂ inp run₂ f st₂
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max sliceVal m₁ + 2) ^ 2
  | 0, st₁, st₂, hinv => ⟨hinv, le_rfl, le_rfl, Nat.zero_le _⟩
  | f + 1, st₁, st₂, hinv => by
    obtain ⟨hce, hcm, hco⟩ := hcond st₁ st₂ hinv
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    rw [hce, hcm, hco]
    split_ifs with hc
    · exact ⟨hinv, by omega, by omega, le_sq_add_two_aux (by omega)⟩
    · obtain ⟨hinv1, hlo1, hs1, hm1⟩ := hstep st₁ st₂ hinv
      obtain ⟨hinv2, hlo2, hs2, hm2⟩ := execWhile_sliceShift_aux inv hcond hstep f
        (run₁ st₁).1 (run₂ st₂).1 hinv1
      refine ⟨hinv2, by omega, by omega, max_le (le_sq_add_two_aux (by omega)) (max_le ?_ ?_)⟩
      · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
      · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)

/-- Frame-preserving simulation theorem for register-shifted, memory-sliced programs without input
redirection (`(p.shiftRegs rOff).sliceMem (.reg rSlice)`). -/
theorem RAMProg.exec_sliceShift (p : RAMProg) (rOff rSlice : ℕ) (hrSlice : rSlice < rOff)
    (inp : RAMInput) (st₁ st₂ : RAMState)
    (hregs : ∀ r, st₂.regs (rOff + r) = st₁.regs r)
    (hmem : ∀ b a, st₂.mem (Nat.pair (st₂.regs rSlice) b) a = st₁.mem b a) :
    let sliceVal := st₂.regs rSlice
    let emb := (p.shiftRegs rOff).sliceMem (.reg rSlice)
    let (t₁, s₁, m₁) := p.exec inp st₁
    let (t₂, s₂, m₂) := emb.exec inp st₂
    (∀ r, t₂.regs (rOff + r) = t₁.regs r) ∧
    (∀ r < rOff, t₂.regs r = st₂.regs r) ∧
    (∀ b a, t₂.mem (Nat.pair sliceVal b) a = t₁.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair sliceVal b') → t₂.mem b a = st₂.mem b a) ∧
    s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
    m₂ ≤ (max sliceVal m₁ + 2) ^ 2 := by
  set sliceVal := st₂.regs rSlice
  let Inv : RAMState → RAMState → Prop := fun a₁ a₂ ↦
    (∀ r, a₂.regs (rOff + r) = a₁.regs r) ∧
    (∀ r < rOff, a₂.regs r = st₂.regs r) ∧
    (∀ b a, a₂.mem (Nat.pair sliceVal b) a = a₁.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair sliceVal b') → a₂.mem b a = st₂.mem b a)
  suffices h : ∀ (q : RAMProg) (a₁ a₂ : RAMState), Inv a₁ a₂ →
      let emb := (q.shiftRegs rOff).sliceMem (.reg rSlice)
      let (t₁, s₁, m₁) := q.exec inp a₁
      let (t₂, s₂, m₂) := emb.exec inp a₂
      Inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max sliceVal m₁ + 2) ^ 2 by
    obtain ⟨⟨h1, h2, h3, h4⟩, hlo, h5, h6⟩ :=
      h p st₁ st₂ ⟨hregs, fun _ _ ↦ rfl, hmem, fun _ _ _ ↦ rfl⟩
    exact ⟨h1, h2, h3, h4, hlo, h5, h6⟩
  intro q
  induction q with
  | skip =>
    intro a₁ a₂ hinv
    exact ⟨hinv, le_rfl, le_rfl, Nat.zero_le _⟩
  | assign r e =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have he_eval : (e.shiftRegs rOff).eval inp a₂.regs = e.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have he_max : (e.shiftRegs rOff).maxVal inp a₂.regs = e.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp only [shiftRegs, sliceMem, exec]
    rw [he_eval, he_max, RAMExpr.ops_shiftRegs]
    refine ⟨⟨?_, ?_, hm, hfm⟩, by omega, by omega, le_sq_add_two_aux (by omega)⟩
    · intro x
      by_cases hx : x = r
      · subst hx; simp
      · simp [hx, hr x]
    · intro x hx
      have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
  | readIn r b idx =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have hi_eval : (idx.shiftRegs rOff).eval inp a₂.regs = idx.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hi_max : (idx.shiftRegs rOff).maxVal inp a₂.regs = idx.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp only [shiftRegs, sliceMem, exec]
    rw [hi_eval, hi_max, RAMExpr.ops_shiftRegs]
    refine ⟨⟨?_, ?_, hm, hfm⟩, by omega, by omega, le_sq_add_two_aux (by omega)⟩
    · intro x
      by_cases hx : x = r
      · subst hx; simp
      · simp [hx, hr x]
    · intro x hx
      have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
  | load r bank addr =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have hb_eval : (bank.shiftRegs rOff).eval inp a₂.regs = bank.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hb_max : (bank.shiftRegs rOff).maxVal inp a₂.regs = bank.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have ha_eval : (addr.shiftRegs rOff).eval inp a₂.regs = addr.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have ha_max : (addr.shiftRegs rOff).maxVal inp a₂.regs = addr.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have hsl : a₂.regs rSlice = sliceVal := hfr rSlice hrSlice
    dsimp only [shiftRegs, sliceMem, exec]
    rw [RAMExpr.eval_binOp, RAMExpr.eval_reg, hsl, hb_eval, ha_eval, RAMBinOp.eval_pair,
      hm, RAMExpr.ops_binOp, RAMExpr.ops_reg, RAMExpr.ops_shiftRegs, RAMExpr.ops_shiftRegs]
    refine ⟨⟨?_, ?_, hm, hfm⟩, by omega, by omega, ?_⟩
    · intro x
      by_cases hx : x = r
      · subst hx; simp
      · simp [hx, hr x]
    · intro x hx
      have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
    · simp only [RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMExpr.eval_reg, hsl, hb_eval, hb_max, ha_max,
      RAMBinOp.eval_pair]
      set M := max sliceVal (max (max (bank.maxVal inp a₁.regs) (addr.maxVal inp a₁.regs))
        (a₁.mem (bank.eval inp a₁.regs) (addr.eval inp a₁.regs)))
      have hbm : bank.eval inp a₁.regs ≤ bank.maxVal inp a₁.regs := bank.eval_le_maxVal _ _
      have hpair : Nat.pair sliceVal (bank.eval inp a₁.regs) ≤ (M + 2) ^ 2 :=
        (Nat.le_of_lt (Nat.pair_lt_max_add_one_sq _ _)).trans (Nat.pow_le_pow_left (by omega) 2)
      exact max_le (max_le (max_le hpair (max_le (le_sq_add_two_aux (by omega))
        (le_sq_add_two_aux (by omega)))) (le_sq_add_two_aux (by omega)))
        (le_sq_add_two_aux (by omega))
  | store bank addr val =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have hb_eval : (bank.shiftRegs rOff).eval inp a₂.regs = bank.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hb_max : (bank.shiftRegs rOff).maxVal inp a₂.regs = bank.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have ha_eval : (addr.shiftRegs rOff).eval inp a₂.regs = addr.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have ha_max : (addr.shiftRegs rOff).maxVal inp a₂.regs = addr.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have hv_eval : (val.shiftRegs rOff).eval inp a₂.regs = val.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hv_max : (val.shiftRegs rOff).maxVal inp a₂.regs = val.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    have hsl : a₂.regs rSlice = sliceVal := hfr rSlice hrSlice
    dsimp only [shiftRegs, sliceMem, exec]
    rw [RAMExpr.eval_binOp, RAMExpr.eval_reg, hsl, hb_eval, ha_eval, hv_eval, RAMBinOp.eval_pair,
      RAMExpr.ops_binOp, RAMExpr.ops_reg, RAMExpr.ops_shiftRegs, RAMExpr.ops_shiftRegs,
      RAMExpr.ops_shiftRegs]
    refine ⟨⟨hr, hfr, ?_, ?_⟩, by omega, by omega, ?_⟩
    · intro b a
      simp only [RAMState.setMem_eq, Nat.pair_eq_pair, true_and]
      split_ifs
      · rfl
      · exact hm b a
    · intro b a hne
      simp only [RAMState.setMem_eq]
      have hnb : b ≠ Nat.pair sliceVal (bank.eval inp a₁.regs) := hne _
      simp [hnb, hfm b a hne]
    · simp only [RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMExpr.eval_reg, hsl, hb_eval, hb_max, ha_max, hv_max,
      RAMBinOp.eval_pair]
      set M := max sliceVal (max (bank.maxVal inp a₁.regs)
        (max (addr.maxVal inp a₁.regs) (val.maxVal inp a₁.regs)))
      have hbm : bank.eval inp a₁.regs ≤ bank.maxVal inp a₁.regs := bank.eval_le_maxVal _ _
      have hpair : Nat.pair sliceVal (bank.eval inp a₁.regs) ≤ (M + 2) ^ 2 :=
        (Nat.le_of_lt (Nat.pair_lt_max_add_one_sq _ _)).trans (Nat.pow_le_pow_left (by omega) 2)
      exact max_le (max_le hpair (max_le (le_sq_add_two_aux (by omega))
        (le_sq_add_two_aux (by omega))))
        (max_le (le_sq_add_two_aux (by omega)) (le_sq_add_two_aux (by omega)))
  | seq p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    dsimp only [shiftRegs, sliceMem, exec] at ih₁ ih₂ ⊢
    obtain ⟨hinv1, hlo1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
    obtain ⟨hinv2, hlo2, hs2, hm2⟩ := ih₂ (p₁.exec inp a₁).1
      (((p₁.shiftRegs rOff).sliceMem (.reg rSlice)).exec inp a₂).1 hinv1
    refine ⟨hinv2, by omega, by omega, max_le ?_ ?_⟩
    · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
    · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)
  | ite cond p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    have ⟨hr, _, _, _⟩ := hinv
    have hc_eval : (cond.shiftRegs rOff).eval inp a₂.regs = cond.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hc_max : (cond.shiftRegs rOff).maxVal inp a₂.regs = cond.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp only [shiftRegs, sliceMem, exec] at ih₁ ih₂ ⊢
    rw [hc_eval, hc_max, RAMExpr.ops_shiftRegs]
    split_ifs with hc
    · obtain ⟨hinv1, hlo1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
      exact ⟨hinv1, by omega, by omega, max_le (le_sq_add_two_aux (by omega))
        (hm1.trans (Nat.pow_le_pow_left (by omega) 2))⟩
    · obtain ⟨hinv2, hlo2, hs2, hm2⟩ := ih₂ a₁ a₂ hinv
      exact ⟨hinv2, by omega, by omega, max_le (le_sq_add_two_aux (by omega))
        (hm2.trans (Nat.pow_le_pow_left (by omega) 2))⟩
  | forRange rIdx bound body ih =>
    intro a₁ a₂ hinv
    have ⟨hr, _, _, _⟩ := hinv
    have hb_eval : (bound.shiftRegs rOff).eval inp a₂.regs = bound.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hb_max : (bound.shiftRegs rOff).maxVal inp a₂.regs = bound.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp only [shiftRegs, sliceMem, exec] at ih ⊢
    rw [hb_eval, hb_max, RAMExpr.ops_shiftRegs]
    have hstep : ∀ i b₁ b₂, Inv b₁ b₂ →
        let (t₁, s₁, m₁) := body.exec inp (b₁.setReg rIdx i)
        let (t₂, s₂, m₂) := ((body.shiftRegs rOff).sliceMem (.reg rSlice)).exec inp
          (b₂.setReg (rOff + rIdx) i)
        Inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max sliceVal m₁ + 2) ^ 2 := by
      intro i b₁ b₂ ⟨hbr, hbfr, hbm, hbfm⟩
      apply ih (b₁.setReg rIdx i) (b₂.setReg (rOff + rIdx) i)
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, hbm, hbfm⟩
      · by_cases hxr : x = rIdx
        · subst hxr; simp
        · simp [hxr, hbr x]
      · have hne : x ≠ rOff + rIdx := by omega
        simp [hne, hbfr x hx]
    obtain ⟨hinv', hlo', hs', hm'⟩ := execFor_sliceShift_aux Inv hstep (bound.eval inp a₁.regs)
      0 a₁ a₂ hinv
    exact ⟨hinv', by omega, by omega, max_le (le_sq_add_two_aux (by omega))
      (hm'.trans (Nat.pow_le_pow_left (by omega) 2))⟩
  | whileFuel fuel cond body ih =>
    intro a₁ a₂ hinv
    have ⟨hr, _, _, _⟩ := hinv
    have hf_eval : (fuel.shiftRegs rOff).eval inp a₂.regs = fuel.eval inp a₁.regs := by
      rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hr x
    have hf_max : (fuel.shiftRegs rOff).maxVal inp a₂.regs = fuel.maxVal inp a₁.regs := by
      rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hr x
    dsimp only [shiftRegs, sliceMem, exec] at ih ⊢
    rw [hf_eval, hf_max, RAMExpr.ops_shiftRegs]
    have hcond : ∀ b₁ b₂, Inv b₁ b₂ →
        (cond.shiftRegs rOff).eval inp b₂.regs = cond.eval inp b₁.regs ∧
        (cond.shiftRegs rOff).maxVal inp b₂.regs = cond.maxVal inp b₁.regs ∧
        (cond.shiftRegs rOff).ops = cond.ops := by
      intro b₁ b₂ ⟨hbr, _, _, _⟩
      refine ⟨?_, ?_, RAMExpr.ops_shiftRegs _ _⟩
      · rw [RAMExpr.eval_shiftRegs]; congr 1; funext x; exact hbr x
      · rw [RAMExpr.maxVal_shiftRegs]; congr 1; funext x; exact hbr x
    obtain ⟨hinv', hlo', hs', hm'⟩ := execWhile_sliceShift_aux Inv hcond ih (fuel.eval inp a₁.regs)
      a₁ a₂ hinv
    exact ⟨hinv', by omega, by omega, max_le (le_sq_add_two_aux (by omega))
      (hm'.trans (Nat.pow_le_pow_left (by omega) 2))⟩

/-! ### Static Delay-Bounded Word-RAM Enumerators -/

/-- A static Word-RAM enumeration algorithm (`preprocess` + stateful `next` iterator) producing
pairs of natural numbers `(u, v)`. -/
structure RAMEnumerator where
  /-- Logarithmic word-size exponent. -/
  wExp : ℕ
  /-- Word exponent is at least `1`. -/
  hwExp : 1 ≤ wExp
  /-- Register indicating whether `next` produced an item (`≠ 0`) or terminated (`= 0`). -/
  hasItemReg : ℕ
  /-- Register holding the first coordinate of an emitted pair. -/
  outFstReg : ℕ
  /-- Register holding the second coordinate of an emitted pair. -/
  outSndReg : ℕ
  /-- Preprocessing program executed once from `RAMState.init`. -/
  prep : RAMProg
  /-- Iterator step program producing the next pair or signaling termination. -/
  next : RAMProg

namespace RAMEnumerator

/-- Run the iterator loop for up to `fuel` calls to `next`, returning
`(emittedPairs, maxDelay, maxWordSeen, terminated)`. -/
@[expose] def runTrace (E : RAMEnumerator) (inp : RAMInput) :
    ℕ → RAMState → List (ℕ × ℕ) × ℕ × ℕ × Bool
  | 0, _ => ([], 0, 0, false)
  | fuel + 1, st =>
    let (st1, s1, m1) := E.next.exec inp st
    let d1 := 1 + s1
    if st1.regs E.hasItemReg = 0 then
      ([], d1, m1, true)
    else
      let pair := (st1.regs E.outFstReg, st1.regs E.outSndReg)
      let (rest, dRest, mRest, done) := E.runTrace inp fuel st1
      (pair :: rest, max d1 dRest, max m1 mRest, done)

@[simp] theorem runTrace_zero (E : RAMEnumerator) (inp : RAMInput) (st : RAMState) :
    E.runTrace inp 0 st = ([], 0, 0, false) := rfl

theorem runTrace_succ (E : RAMEnumerator) (inp : RAMInput) (fuel : ℕ) (st : RAMState) :
    E.runTrace inp (fuel + 1) st =
      let (st1, s1, m1) := E.next.exec inp st
      let d1 := 1 + s1
      if st1.regs E.hasItemReg = 0 then ([], d1, m1, true)
      else
        let pair := (st1.regs E.outFstReg, st1.regs E.outSndReg)
        let (rest, dRest, mRest, done) := E.runTrace inp fuel st1
        (pair :: rest, max d1 dRest, max m1 mRest, done) := rfl

/-- Full enumeration execution from `RAMState.init` with step budget `fuel`:
returns `(emittedPairs, prepTime, maxDelay, maxWordSeen, terminated)`. -/
@[expose] def runAll (E : RAMEnumerator) (inp : RAMInput) (fuel : ℕ) :
    List (ℕ × ℕ) × ℕ × ℕ × ℕ × Bool :=
  let (st0, sp, mp) := E.prep.exec inp .init
  let (items, dMax, mTrace, done) := E.runTrace inp fuel st0
  (items, 1 + sp, dMax, max mp mTrace, done)

theorem runAll_eq (E : RAMEnumerator) (inp : RAMInput) (fuel : ℕ) :
    E.runAll inp fuel =
      let (st0, sp, mp) := E.prep.exec inp .init
      let (items, dMax, mTrace, done) := E.runTrace inp fuel st0
      (items, 1 + sp, dMax, max mp mTrace, done) := rfl

/-- Prefix word-boundedness for a trace of `next` calls starting from state `st` at elapsed
time `t0`: every step keeps words below `(inp.baseBound + elapsedTime + 2) ^ E.wExp`. -/
@[expose] def TraceWordBounded (E : RAMEnumerator) (inp : RAMInput) :
    ℕ → ℕ → RAMState → Prop
  | 0, _, _ => True
  | fuel + 1, t0, st =>
    let (st1, s1, m1) := E.next.exec inp st
    let t1 := t0 + 1 + s1
    m1 ≤ (inp.baseBound + t1 + 2) ^ E.wExp ∧
    (st1.regs E.hasItemReg = 0 ∨ E.TraceWordBounded inp fuel t1 st1)

@[simp] theorem TraceWordBounded_zero (E : RAMEnumerator) (inp : RAMInput)
    (t0 : ℕ) (st : RAMState) : E.TraceWordBounded inp 0 t0 st ↔ True := Iff.rfl

theorem TraceWordBounded_succ (E : RAMEnumerator) (inp : RAMInput)
    (fuel t0 : ℕ) (st : RAMState) :
    E.TraceWordBounded inp (fuel + 1) t0 st ↔
      let (st1, s1, m1) := E.next.exec inp st
      let t1 := t0 + 1 + s1
      m1 ≤ (inp.baseBound + t1 + 2) ^ E.wExp ∧
      (st1.regs E.hasItemReg = 0 ∨ E.TraceWordBounded inp fuel t1 st1) := Iff.rfl

/-- `E` enumerates exactly the set `target x` (without duplicates), terminating within `fuel x`
steps and respecting the logarithmic word-size bound at every step. -/
@[expose] def Enumerates {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) : Prop :=
  ∀ x : I,
    let inp := enc x
    let fuel := (target x).card + 1
    let (st0, sp, mp) := E.prep.exec inp .init
    let (items, _, _, done) := E.runTrace inp fuel st0
    done = true ∧
    items.Nodup ∧
    (∀ p, p ∈ items ↔ p ∈ target x) ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
    E.TraceWordBounded inp fuel (1 + sp) st0

theorem Enumerates_iff {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) :
    E.Enumerates enc target ↔
      ∀ x : I,
        let inp := enc x
        let fuel := (target x).card + 1
        let (st0, sp, mp) := E.prep.exec inp .init
        let (items, _, _, done) := E.runTrace inp fuel st0
        done = true ∧ items.Nodup ∧ (∀ p, p ∈ items ↔ p ∈ target x) ∧
        mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
        E.TraceWordBounded inp fuel (1 + sp) st0 := Iff.rfl

/-- `E` enumerates `target x` in strict lexicographical order on `ℕ × ℕ`. -/
@[expose] def EnumeratesSorted {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) : Prop :=
  E.Enumerates enc target ∧
  ∀ x : I,
    ((E.runAll (enc x) ((target x).card + 1)).1).Pairwise
      (fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- `E` enumerates `target x` in semi-sorted order (nondecreasing in first coordinate). -/
@[expose] def EnumeratesSemiSorted {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) : Prop :=
  E.Enumerates enc target ∧
  ∀ x : I, ((E.runAll (enc x) ((target x).card + 1)).1).Pairwise (fun a b ↦ a.1 ≤ b.1)

/-- `E` achieves preprocessing time `O(max 1 (p x))` and worst-case delay `O(max 1 (d x))`. -/
@[expose] def HasPrepAndDelay {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) (p d : I → ℝ) : Prop :=
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : I,
    ((E.runAll (enc x) ((target x).card + 1)).2.1 : ℝ) ≤ C₁ * max 1 (p x)) ∧
  (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : I,
    ((E.runAll (enc x) ((target x).card + 1)).2.2.1 : ℝ) ≤ C₂ * max 1 (d x))

/-- Black-box nonemptiness decider extracted from a static enumerator `E`: runs `prep` followed by
a single `next` call and outputs `1` iff `hasItemReg ≠ 0`. -/
@[expose] def toNonemptyDecider (E : RAMEnumerator) : WordRAM :=
  let rOut := max E.prep.regBound (max E.next.regBound (E.hasItemReg + 1))
  let rLen := rOut + 1
  { wExp := E.wExp
    hwExp := E.hwExp
    outBanks := 1
    outLenReg := fun _ ↦ rLen
    outBank := fun _ ↦ 0
    prog := .seq (.seq E.prep E.next)
      (.seq (.ite (.reg E.hasItemReg)
          (.store (.lit 0) (.lit 0) (.lit 1))
          (.store (.lit 0) (.lit 0) (.lit 0)))
        (.assign rLen (.lit 1))) }

theorem toNonemptyDecider_eq (E : RAMEnumerator) :
    E.toNonemptyDecider =
      let rOut := max E.prep.regBound (max E.next.regBound (E.hasItemReg + 1))
      let rLen := rOut + 1
      { wExp := E.wExp
        hwExp := E.hwExp
        outBanks := 1
        outLenReg := fun _ ↦ rLen
        outBank := fun _ ↦ 0
        prog := .seq (.seq E.prep E.next)
          (.seq (.ite (.reg E.hasItemReg)
              (.store (.lit 0) (.lit 0) (.lit 1))
              (.store (.lit 0) (.lit 0) (.lit 0)))
            (.assign rLen (.lit 1))) } := rfl

theorem toNonemptyDecider_spec {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) (henum : E.Enumerates enc target) :
    E.toNonemptyDecider.Decides enc (fun x ↦ (target x).Nonempty) ∧
    ∀ x : I,
      let r := E.runAll (enc x) ((target x).card + 1)
      E.toNonemptyDecider.time (enc x) ≤ r.2.1 + r.2.2.1 + 4 := by
  have hrun_eq : ∀ (inp : RAMInput),
      let st0 := (E.prep.exec inp .init).1
      let sp := (E.prep.exec inp .init).2.1
      let mp := (E.prep.exec inp .init).2.2
      let st1 := (E.next.exec inp st0).1
      let s1 := (E.next.exec inp st0).2.1
      let m1 := (E.next.exec inp st0).2.2
      E.toNonemptyDecider.runInit inp =
        ((if st1.regs E.hasItemReg ≠ 0 then st1.setMem 0 0 1 else st1.setMem 0 0 0).setReg
          (max E.prep.regBound (max E.next.regBound (E.hasItemReg + 1)) + 1) 1,
          sp + s1 + 3, max (max mp m1) (max (st1.regs E.hasItemReg) 1)) := by
    intro inp
    dsimp [WordRAM.runInit_eq, toNonemptyDecider, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    by_cases hc : (E.next.exec inp (E.prep.exec inp .init).1).1.regs E.hasItemReg = 0 <;>
      simp [hc, Nat.add_assoc, max_assoc]
  constructor
  · intro x
    have hx := henum x
    dsimp only at hx
    rcases hx with ⟨_, _, hmem, hmp, htwb⟩
    set inp := enc x
    set st0 := (E.prep.exec inp .init).1
    set sp := (E.prep.exec inp .init).2.1
    set mp := (E.prep.exec inp .init).2.2
    set st1 := (E.next.exec inp st0).1
    set s1 := (E.next.exec inp st0).2.1
    set m1 := (E.next.exec inp st0).2.2
    have hrun := hrun_eq inp
    have hfirst_trace :
        if st1.regs E.hasItemReg = 0 then
          (E.runTrace inp ((target x).card + 1) st0).1 = []
        else
          ∃ rest, (E.runTrace inp ((target x).card + 1) st0).1 =
            (st1.regs E.outFstReg, st1.regs E.outSndReg) :: rest := by
      simp only [runTrace]
      split_ifs
      · rfl
      · exact ⟨_, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hrun]
      have hm1 : m1 ≤ (inp.baseBound + (1 + sp + 1 + s1) + 2) ^ E.wExp := htwb.1
      have hst0_b := RAMProg.state_le_max_exec E.prep inp .init 0
        (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      have hst1_b := RAMProg.state_le_max_exec E.next inp st0 mp
        (fun r ↦ by simpa [st0, mp] using hst0_b.1 r)
        (fun b a ↦ by simpa [st0, mp] using hst0_b.2 b a)
      have hreg_le : st1.regs E.hasItemReg ≤ max mp m1 := hst1_b.1 E.hasItemReg
      have hmp' : mp ≤ (inp.baseBound + (1 + (sp + s1 + 3)) + 2) ^ E.wExp :=
        hmp.trans (Nat.pow_le_pow_left (by omega) E.wExp)
      have hm1' : m1 ≤ (inp.baseBound + (1 + (sp + s1 + 3)) + 2) ^ E.wExp :=
        hm1.trans (Nat.pow_le_pow_left (by omega) E.wExp)
      have h1_le : 1 ≤ (inp.baseBound + (1 + (sp + s1 + 3)) + 2) ^ E.wExp :=
        Nat.one_le_pow _ _ (by omega)
      exact max_le (max_le hmp' hm1') (max_le (hreg_le.trans (max_le hmp' hm1')) h1_le)
    · rw [WordRAM.evalRaw_eq, hrun]
      simp [toNonemptyDecider]
    · rw [WordRAM.evalRaw_eq, hrun]
      simp only [RAMInput.read_eq, toNonemptyDecider, Nat.zero_lt_one,
        RAMState.setReg_regs_self, and_self, ↓reduceIte, RAMState.setReg_mem]
      by_cases h0 : st1.regs E.hasItemReg = 0
      · have h0' : (E.next.exec inp (E.prep.exec inp .init).1).1.regs E.hasItemReg = 0 := h0
        simp only [h0', ne_eq, not_true_eq_false, ↓reduceIte, RAMState.setMem_mem_self,
          zero_ne_one, false_iff]
        have hnil : (E.runTrace inp ((target x).card + 1) st0).1 = [] := by
          simpa [h0] using hfirst_trace
        rintro ⟨p, hp⟩
        have := (hmem p).mpr hp
        rw [hnil] at this
        simp at this
      · have h0' : ¬ (E.next.exec inp (E.prep.exec inp .init).1).1.regs E.hasItemReg = 0 := h0
        simp only [ne_eq, h0', not_false_eq_true, ↓reduceIte, RAMState.setMem_mem_self, true_iff]
        have hcons : ∃ rest, (E.runTrace inp ((target x).card + 1) st0).1 =
            (st1.regs E.outFstReg, st1.regs E.outSndReg) :: rest := by
          simpa [h0] using hfirst_trace
        obtain ⟨rest, hitems⟩ := hcons
        exact ⟨_, (hmem _).mp (by rw [hitems]; exact List.mem_cons_self)⟩
  · intro x
    set inp := enc x
    have htime : E.toNonemptyDecider.time inp =
        1 + ((E.prep.exec inp .init).2.1 +
          (E.next.exec inp (E.prep.exec inp .init).1).2.1 + 3) := by
      rw [WordRAM.time_eq, hrun_eq inp]
    have hdelay : 1 + (E.next.exec inp (E.prep.exec inp .init).1).2.1 ≤
        (E.runAll inp ((target x).card + 1)).2.2.1 := by
      simp only [runAll, runTrace]
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    have hprep : (E.runAll inp ((target x).card + 1)).2.1 =
        1 + (E.prep.exec inp .init).2.1 := rfl
    omega

/-- Black-box full evaluator extracted from a static enumerator `E`, running `prep` followed by
a `whileFuel` loop invoking `next` up to `fuelExpr` times and collecting all emitted pairs in
output banks `0` (first coordinates) and `1` (second coordinates). -/
@[expose] def toFullEval (E : RAMEnumerator) (fuelExpr : RAMExpr) : WordRAM :=
  let rOff := max fuelExpr.regBound 4
  let rSlice := 0
  let rCnt := 1
  let rCont := 2
  let prepEmb := (E.prep.shiftRegs rOff).sliceMem (.reg rSlice)
  let nextEmb := (E.next.shiftRegs rOff).sliceMem (.reg rSlice)
  { wExp := 2 * E.wExp + 2
    hwExp := by omega
    outBanks := 2
    outLenReg := fun _ ↦ rCnt
    outBank := fun b ↦ Nat.pair 0 b
    prog := RAMProg.seqList
      [ .assign rSlice (.lit 1)
      , .assign rCnt (.lit 0)
      , .assign rCont (.lit 1)
      , prepEmb
      , .whileFuel fuelExpr (.reg rCont)
          (RAMProg.seqList
            [ nextEmb
            , .ite (.reg (rOff + E.hasItemReg))
                (RAMProg.seqList
                  [ .store (.lit (Nat.pair 0 0)) (.reg rCnt) (.reg (rOff + E.outFstReg))
                  , .store (.lit (Nat.pair 0 1)) (.reg rCnt) (.reg (rOff + E.outSndReg))
                  , .assign rCnt (.binOp .add (.reg rCnt) (.lit 1))
                  ])
                (.assign rCont (.lit 0))
            ])
      ] }

/-- Output predicate for full evaluation of a finite set of pairs `S : Finset (ℕ × ℕ)`:
banks `0` and `1` have length `S.card` and list every pair `(u, v) ∈ S` without duplicates. -/
@[expose] def IsPairListOutput (S : Finset (ℕ × ℕ)) (out : RAMInput) : Prop :=
  out.bankLen 0 = S.card ∧ out.bankLen 1 = S.card ∧
  (∀ i < S.card, ∀ j < S.card, i ≠ j →
    (out.read 0 i, out.read 1 i) ≠ (out.read 0 j, out.read 1 j)) ∧
  (∀ p : ℕ × ℕ, p ∈ S ↔ ∃ i < S.card, (out.read 0 i, out.read 1 i) = p)

theorem IsPairListOutput_iff (S : Finset (ℕ × ℕ)) (out : RAMInput) :
    IsPairListOutput S out ↔
      out.bankLen 0 = S.card ∧ out.bankLen 1 = S.card ∧
      (∀ i < S.card, ∀ j < S.card, i ≠ j →
        (out.read 0 i, out.read 1 i) ≠ (out.read 0 j, out.read 1 j)) ∧
      (∀ p : ℕ × ℕ, p ∈ S ↔ ∃ i < S.card, (out.read 0 i, out.read 1 i) = p) := Iff.rfl

theorem runTrace_eq_of_le (E : RAMEnumerator) (inp : RAMInput) :
    ∀ {f₁ f₂ : ℕ} {st : RAMState}, f₁ ≤ f₂ → (E.runTrace inp f₁ st).2.2.2 = true →
      E.runTrace inp f₂ st = E.runTrace inp f₁ st
  | 0, _, _, _, hdone => by simp [runTrace] at hdone
  | _ + 1, 0, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, st, hle, hdone => by
    simp only [runTrace] at hdone ⊢
    split_ifs with h0
    · rfl
    · simp only [h0, ↓reduceIte] at hdone
      have hih := runTrace_eq_of_le E inp (Nat.le_of_succ_le_succ hle) hdone
      rw [hih]

theorem traceWordBounded_of_le (E : RAMEnumerator) (inp : RAMInput) :
    ∀ {f₁ f₂ t0 : ℕ} {st : RAMState}, f₁ ≤ f₂ → (E.runTrace inp f₁ st).2.2.2 = true →
      E.TraceWordBounded inp f₁ t0 st → E.TraceWordBounded inp f₂ t0 st
  | 0, _, _, _, _, hdone, _ => by simp [runTrace] at hdone
  | _ + 1, 0, _, _, hle, _, _ => by omega
  | f₁ + 1, f₂ + 1, t0, st, hle, hdone, hwb => by
    simp only [runTrace] at hdone
    simp only [TraceWordBounded] at hwb ⊢
    refine ⟨hwb.1, ?_⟩
    by_cases h0 : (E.next.exec inp st).1.regs E.hasItemReg = 0
    · exact Or.inl h0
    · simp only [h0, ↓reduceIte] at hdone
      rcases hwb.2 with h0' | hrest
      · exact absurd h0' h0
      · exact Or.inr (traceWordBounded_of_le E inp (Nat.le_of_succ_le_succ hle) hdone hrest)

private theorem toFullEval_while_aux (E : RAMEnumerator) (rOff : ℕ) (hrOff : 4 ≤ rOff)
    (inp : RAMInput) :
    ∀ (f : ℕ) (stIn stOut : RAMState) (t0 B0 : ℕ),
      stOut.regs 0 = 1 →
      stOut.regs 2 = 1 →
      (∀ r, stOut.regs (rOff + r) = stIn.regs r) →
      (∀ b a, stOut.mem (Nat.pair 1 b) a = stIn.mem b a) →
      (E.runTrace inp f stIn).2.2.2 = true →
      E.TraceWordBounded inp f t0 stIn →
      (∀ r, stIn.regs r ≤ B0) →
      (∀ b a, stIn.mem b a ≤ B0) →
      let nextEmb := (E.next.shiftRegs rOff).sliceMem (.reg 0)
      let body := RAMProg.seqList
        [ nextEmb
        , .ite (.reg (rOff + E.hasItemReg))
            (RAMProg.seqList
              [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
              , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
              , .assign 1 (.binOp .add (.reg 1) (.lit 1))
              ])
            (.assign 2 (.lit 0))
        ]
      let (items, dMax, _, _) := E.runTrace inp f stIn
      let (stEnd, sW, mW) := RAMProg.execWhile (.reg 2) inp (body.exec inp) f stOut
      let k := stOut.regs 1
      stEnd.regs 1 = k + items.length ∧
      (∀ i < k, stEnd.mem (Nat.pair 0 0) i = stOut.mem (Nat.pair 0 0) i ∧
                stEnd.mem (Nat.pair 0 1) i = stOut.mem (Nat.pair 0 1) i) ∧
      (∀ (i : ℕ) (hi : i < items.length),
        (stEnd.mem (Nat.pair 0 0) (k + i), stEnd.mem (Nat.pair 0 1) (k + i)) = items[i]) ∧
      sW ≤ (items.length + 1) * (3 * dMax + 6) ∧
      mW ≤ (max B0 (max (k + items.length) ((inp.baseBound + (t0 + sW) + 2) ^ E.wExp)) + 2) ^ 2
  | 0, _, _, _, _, _, _, _, _, hdone, _, _, _ => by simp [runTrace] at hdone
  | f + 1, stIn, stOut, t0, B0, hr0, hr2, hregs, hmem, hdone, hwb, hBr, hBm => by
    have hpair01 : ∀ b', Nat.pair 0 0 ≠ Nat.pair 1 b' := by
      intro b' h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    have hpair11 : ∀ b', Nat.pair 0 1 ≠ Nat.pair 1 b' := by
      intro b' h; exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    have hp00 : Nat.pair 0 0 = 0 := by decide
    have hp01 : Nat.pair 0 1 = 1 := by decide
    rcases hn : E.next.exec inp stIn with ⟨st1, s1, m1⟩
    have hsim := RAMProg.exec_sliceShift E.next rOff 0 (by omega) inp stIn stOut hregs
      (by simpa [hr0] using hmem)
    rw [hn, hr0] at hsim
    dsimp only at hsim
    set nextEmb := (E.next.shiftRegs rOff).sliceMem (.reg 0)
    rcases he : nextEmb.exec inp stOut with ⟨st2, s2, m2⟩
    rw [he] at hsim
    dsimp only at hsim
    rcases hsim with ⟨h2regs, h2fr, h2mem, h2fm, hs1_le, hs2_le, hm2_le⟩
    have hst1_b := RAMProg.state_le_max_exec E.next inp stIn B0 hBr hBm
    rw [hn] at hst1_b
    dsimp only at hst1_b
    have hwb1 : m1 ≤ (inp.baseBound + (t0 + 1 + s1) + 2) ^ E.wExp := by
      simpa [TraceWordBounded, hn] using hwb.1
    set k := stOut.regs 1
    have h2r0 : st2.regs 0 = 1 := (h2fr 0 (by omega)).trans hr0
    have h2r1 : st2.regs 1 = k := h2fr 1 (by omega)
    have h2r2 : st2.regs 2 = 1 := (h2fr 2 (by omega)).trans hr2
    have h2has : st2.regs (rOff + E.hasItemReg) = st1.regs E.hasItemReg := h2regs _
    have h2fst : st2.regs (rOff + E.outFstReg) = st1.regs E.outFstReg := h2regs _
    have h2snd : st2.regs (rOff + E.outSndReg) = st1.regs E.outSndReg := h2regs _
    by_cases h0 : st1.regs E.hasItemReg = 0
    · -- Termination branch
      have htr : E.runTrace inp (f + 1) stIn = ([], 1 + s1, m1, true) := by
        simp [runTrace, hn, h0]
      have hbody_step :
          (RAMProg.seqList
            [ nextEmb
            , .ite (.reg (rOff + E.hasItemReg))
                (RAMProg.seqList
                  [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
                  , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
                  , .assign 1 (.binOp .add (.reg 1) (.lit 1))
                  ])
                (.assign 2 (.lit 0))
            ]).exec inp stOut = (st2.setReg 2 0, s2 + 2, max m2 0) := by
        dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [he]
        simp only [h2has, h0, not_true_eq_false, ↓reduceIte,
          Nat.max_zero]
      have hexit : ∀ g : ℕ,
          RAMProg.execWhile (.reg 2) inp
            ((RAMProg.seqList
              [ nextEmb
              , .ite (.reg (rOff + E.hasItemReg))
                  (RAMProg.seqList
                    [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
                    , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
                    , .assign 1 (.binOp .add (.reg 1) (.lit 1))
                    ])
                  (.assign 2 (.lit 0))
              ]).exec inp) g (st2.setReg 2 0) =
            (st2.setReg 2 0, if g = 0 then 0 else 1, 0) := by
        intro g
        cases g with
        | zero => rfl
        | succ g' =>
          simp [RAMProg.execWhile_succ]
      have hwh : RAMProg.execWhile (.reg 2) inp
          ((RAMProg.seqList
            [ nextEmb
            , .ite (.reg (rOff + E.hasItemReg))
                (RAMProg.seqList
                  [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
                  , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
                  , .assign 1 (.binOp .add (.reg 1) (.lit 1))
                  ])
                (.assign 2 (.lit 0))
            ]).exec inp) (f + 1) stOut =
          (st2.setReg 2 0, 1 + ((s2 + 2) + if f = 0 then 0 else 1), max 1 (max m2 0)) := by
        simp only [RAMProg.execWhile_succ,
          RAMExpr.eval_reg,
          RAMExpr.ops_reg,
          RAMExpr.maxVal_reg, hr2, one_ne_zero,
          ↓reduceIte, hbody_step, hexit f, Nat.add_assoc, Nat.add_zero, Nat.max_zero]
      dsimp only
      rw [htr, hwh]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [h2r1, k]
      · intro i _
        exact ⟨h2fm _ _ hpair01, h2fm _ _ hpair11⟩
      · intro i hi; simp at hi
      · simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
        split_ifs <;> omega
      · have h1_pow : 1 ≤ (inp.baseBound + (t0 + (1 + (s2 + 2 + if f = 0 then 0 else 1))) + 2) ^
            E.wExp := Nat.one_le_pow _ _ (by omega)
        have hm1_le : m1 ≤ (inp.baseBound + (t0 + (1 + (s2 + 2 + if f = 0 then 0 else 1))) + 2) ^
            E.wExp := hwb1.trans (Nat.pow_le_pow_left (by omega) E.wExp)
        have h1_le : 1 ≤ (max B0 (max (k + 0)
            ((inp.baseBound + (t0 + (1 + (s2 + 2 + if f = 0 then 0 else 1))) + 2) ^ E.wExp)) +
            2) ^ 2 := le_sq_add_two_aux (by omega)
        exact max_le h1_le (max_le (hm2_le.trans (Nat.pow_le_pow_left (by omega) 2))
          (Nat.zero_le _))
    · -- Emission branch
      rcases htr_rest : E.runTrace inp f st1 with ⟨rest, dRest, mRest, doneRest⟩
      have htr : E.runTrace inp (f + 1) stIn =
          ((st1.regs E.outFstReg, st1.regs E.outSndReg) :: rest,
           max (1 + s1) dRest, max m1 mRest, doneRest) := by
        simp [runTrace, hn, h0, htr_rest]
      have hdoneRest : doneRest = true := by
        simpa [htr] using hdone
      have hwbRest : E.TraceWordBounded inp f (t0 + 1 + s1) st1 := by
        have h2 := hwb.2
        simp only [hn, h0, false_or] at h2
        exact h2
      set st3 := ((st2.setMem (Nat.pair 0 0) k (st1.regs E.outFstReg)).setMem
        (Nat.pair 0 1) k (st1.regs E.outSndReg)).setReg 1 (k + 1)
      have hbody_step :
          (RAMProg.seqList
            [ nextEmb
            , .ite (.reg (rOff + E.hasItemReg))
                (RAMProg.seqList
                  [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
                  , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
                  , .assign 1 (.binOp .add (.reg 1) (.lit 1))
                  ])
                (.assign 2 (.lit 0))
            ]).exec inp stOut =
          (st3, s2 + 5,
            max m2 (max (st1.regs E.hasItemReg)
              (max (max 0 (max k (st1.regs E.outFstReg)))
                (max (max 1 (max k (st1.regs E.outSndReg))) (max (k + 1) (max k 1)))))) := by
        dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [he]
        simp only [h2has, h0, not_false_eq_true, ↓reduceIte, h2r1,
          h2fst, h2snd, hp00, hp01, Nat.zero_max, st3]
      have h3r0 : st3.regs 0 = 1 := by simp [st3, h2r0]
      have h3r1 : st3.regs 1 = k + 1 := by simp [st3]
      have h3r2 : st3.regs 2 = 1 := by simp [st3, h2r2]
      have h3regs : ∀ r, st3.regs (rOff + r) = st1.regs r := fun r ↦ by
        have hne : rOff + r ≠ 1 := by omega
        simp [st3, hne, h2regs r]
      have h3mem : ∀ b a, st3.mem (Nat.pair 1 b) a = st1.mem b a := fun b a ↦ by
        have h1 : Nat.pair 1 b ≠ Nat.pair 0 1 := (hpair11 b).symm
        have h2 : Nat.pair 1 b ≠ Nat.pair 0 0 := (hpair01 b).symm
        simp [st3, RAMState.setMem_eq, h1, h2, h2mem b a]
      have hih := toFullEval_while_aux E rOff hrOff inp f st1 st3 (t0 + 1 + s1) (max B0 m1)
        h3r0 h3r2 h3regs h3mem (by rw [htr_rest]; exact hdoneRest) hwbRest hst1_b.1 hst1_b.2
      rw [htr_rest] at hih
      dsimp only at hih
      rcases hwrest : RAMProg.execWhile (.reg 2) inp
          ((RAMProg.seqList
            [ nextEmb
            , .ite (.reg (rOff + E.hasItemReg))
                (RAMProg.seqList
                  [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
                  , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
                  , .assign 1 (.binOp .add (.reg 1) (.lit 1))
                  ])
                (.assign 2 (.lit 0))
            ]).exec inp) f st3 with ⟨stEnd, sRest, mRestW⟩
      rw [hwrest, h3r1] at hih
      dsimp only at hih
      rcases hih with ⟨hend_r1, hend_prev, hend_items, hsRest, hmRestW⟩
      have hwh : RAMProg.execWhile (.reg 2) inp
          ((RAMProg.seqList
            [ nextEmb
            , .ite (.reg (rOff + E.hasItemReg))
                (RAMProg.seqList
                  [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
                  , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
                  , .assign 1 (.binOp .add (.reg 1) (.lit 1))
                  ])
                (.assign 2 (.lit 0))
            ]).exec inp) (f + 1) stOut =
          (stEnd, 1 + ((s2 + 5) + sRest),
            max 1 (max (max m2 (max (st1.regs E.hasItemReg)
              (max (max 0 (max k (st1.regs E.outFstReg)))
                (max (max 1 (max k (st1.regs E.outSndReg))) (max (k + 1) (max k 1))))))
              mRestW)) := by
        simp only [RAMProg.execWhile_succ,
          RAMExpr.eval_reg,
          RAMExpr.ops_reg,
          RAMExpr.maxVal_reg, hr2, one_ne_zero,
          ↓reduceIte, hbody_step, hwrest, Nat.add_assoc, Nat.add_zero]
      dsimp only
      rw [htr, hwh]
      dsimp only
      have hlen : ((st1.regs E.outFstReg, st1.regs E.outSndReg) :: rest).length =
          rest.length + 1 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · omega
      · intro i hi
        have hprev := hend_prev i (by omega)
        have hne : i ≠ k := by omega
        have hp_ne : Nat.pair 0 0 ≠ Nat.pair 0 1 := by decide
        refine ⟨?_, ?_⟩
        · rw [hprev.1]
          simp [st3, RAMState.setMem_eq, hp_ne, hne, h2fm _ _ hpair01]
        · rw [hprev.2]
          simp [st3, RAMState.setMem_eq, hne, h2fm _ _ hpair11]
      · intro i hi
        cases i with
        | zero =>
          have hprev := hend_prev k (by omega)
          have hp_ne : Nat.pair 0 0 ≠ Nat.pair 0 1 := by decide
          simp only [Nat.add_zero, List.getElem_cons_zero, Prod.mk.injEq]
          exact ⟨by rw [hprev.1]; simp [st3, RAMState.setMem_eq, hp_ne],
                 by rw [hprev.2]; simp [st3, RAMState.setMem_eq]⟩
        | succ i' =>
          have hidx : k + (i' + 1) = k + 1 + i' := by omega
          rw [hidx]
          exact hend_items i' (by simpa using hi)
      · have hd1 : 1 + s1 ≤ max (1 + s1) dRest := le_max_left _ _
        have hd2 : dRest ≤ max (1 + s1) dRest := le_max_right _ _
        have hmul : (rest.length + 1) * (3 * dRest + 6) ≤
            (rest.length + 1) * (3 * max (1 + s1) dRest + 6) :=
          Nat.mul_le_mul_left _ (by omega)
        have hcalc : (rest.length + 1 + 1) * (3 * max (1 + s1) dRest + 6) =
            (3 * max (1 + s1) dRest + 6) + (rest.length + 1) * (3 * max (1 + s1) dRest + 6) := by
          ring
        rw [hlen, hcalc]
        omega
      · set sTot := 1 + (s2 + 5 + sRest)
        set Z := (inp.baseBound + (t0 + sTot) + 2) ^ E.wExp
        set M := max B0 (max (k + (rest.length + 1)) Z)
        have hZ1 : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
        have hm1_Z : m1 ≤ Z := hwb1.trans (Nat.pow_le_pow_left (by omega) E.wExp)
        have hZ_rest : (inp.baseBound + (t0 + 1 + s1 + sRest) + 2) ^ E.wExp ≤ Z :=
          Nat.pow_le_pow_left (by omega) E.wExp
        have hM_ge : max (max B0 m1)
            (max (k + 1 + rest.length) ((inp.baseBound + (t0 + 1 + s1 + sRest) + 2) ^ E.wExp)) ≤
            M := by
          refine max_le (max_le (le_max_left _ _) (hm1_Z.trans ((le_max_right _ _).trans
            (le_max_right _ _)))) (max_le ?_ ?_)
          · exact (by omega : k + 1 + rest.length ≤ k + (rest.length + 1)).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · exact hZ_rest.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hB1_le : max B0 m1 ≤ M := max_le (le_max_left _ _)
          (hm1_Z.trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hk1_le : k + 1 ≤ M := (by omega : k + 1 ≤ k + (rest.length + 1)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
        have hhas_le : st1.regs E.hasItemReg ≤ M := (hst1_b.1 _).trans hB1_le
        have hfst_le : st1.regs E.outFstReg ≤ M := (hst1_b.1 _).trans hB1_le
        have hsnd_le : st1.regs E.outSndReg ≤ M := (hst1_b.1 _).trans hB1_le
        have hZ_M : Z ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        have hm2_M : m2 ≤ (M + 2) ^ 2 :=
          hm2_le.trans (Nat.pow_le_pow_left (by omega) 2)
        have hmRest_M : mRestW ≤ (M + 2) ^ 2 :=
          hmRestW.trans (Nat.pow_le_pow_left (by omega) 2)
        have hleaf : ∀ x, x ≤ M + 2 → x ≤ (M + 2) ^ 2 := fun _ hx ↦ le_sq_add_two_aux hx
        refine max_le (hleaf _ (by omega)) (max_le (max_le hm2_M ?_) hmRest_M)
        exact max_le (hleaf _ (by omega))
          (max_le (max_le (hleaf _ (by omega)) (max_le (hleaf _ (by omega)) (hleaf _ (by omega))))
            (max_le (max_le (hleaf _ (by omega)) (max_le (hleaf _ (by omega)) (hleaf _ (by omega))))
              (max_le (hleaf _ (by omega)) (max_le (hleaf _ (by omega)) (hleaf _ (by omega))))))

/-- Black-box full evaluator correctness, word-boundedness, and time bound:
running `E.toFullEval fuelExpr` outputs `target x` without duplicates in time
`O(prepTime + (|target x| + 1) * delay + fuelExpr.ops)`. -/
theorem toFullEval_spec {I : Type*} (E : RAMEnumerator) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) (fuelExpr : RAMExpr)
    (henum : E.Enumerates enc target)
    (hfuel : ∀ x r, (target x).card + 1 ≤ fuelExpr.eval (enc x) r)
    (hfuelMax : ∀ x r, fuelExpr.maxVal (enc x) r ≤ ((enc x).baseBound + 2) ^ (E.wExp + 1)) :
    (E.toFullEval fuelExpr).Computes enc (fun x out ↦ IsPairListOutput (target x) out) ∧
    ∀ x : I,
      let r := E.runAll (enc x) ((target x).card + 1)
      (E.toFullEval fuelExpr).time (enc x) ≤
        3 * r.2.1 + (3 * r.2.2.1 + 6) * ((target x).card + 1) + fuelExpr.ops + 10 := by
  set rOff := max fuelExpr.regBound 4
  have hrOff : 4 ≤ rOff := le_max_right _ _
  let prepEmb := (E.prep.shiftRegs rOff).sliceMem (.reg 0)
  let nextEmb := (E.next.shiftRegs rOff).sliceMem (.reg 0)
  let body := RAMProg.seqList
    [ nextEmb
    , .ite (.reg (rOff + E.hasItemReg))
        (RAMProg.seqList
          [ .store (.lit (Nat.pair 0 0)) (.reg 1) (.reg (rOff + E.outFstReg))
          , .store (.lit (Nat.pair 0 1)) (.reg 1) (.reg (rOff + E.outSndReg))
          , .assign 1 (.binOp .add (.reg 1) (.lit 1))
          ])
        (.assign 2 (.lit 0))
    ]
  have hmain : ∀ x : I,
      let inp := enc x
      let r := E.runAll inp ((target x).card + 1)
      (E.toFullEval fuelExpr).WordBounded inp ∧
      IsPairListOutput (target x) ((E.toFullEval fuelExpr).evalRaw inp) ∧
      (E.toFullEval fuelExpr).time inp ≤
        3 * r.2.1 + (3 * r.2.2.1 + 6) * ((target x).card + 1) + fuelExpr.ops + 10 := by
    intro x
    have hx := henum x
    dsimp only at hx
    set inp := enc x
    set fuel0 := (target x).card + 1
    rcases hp : E.prep.exec inp .init with ⟨st0, sp, mp⟩
    rcases htr0 : E.runTrace inp fuel0 st0 with ⟨items, dMax, mTrace, done⟩
    rw [hp, htr0] at hx
    dsimp only at hx
    rcases hx with ⟨hdone, hnodup, hmem_items, hmp, htwb⟩
    have hlen_items : items.length = (target x).card := by
      have h1 : items.toFinset = target x := by
        ext p; simp [hmem_items]
      rw [← h1, List.toFinset_card_of_nodup hnodup]
    set stA : RAMState := ((RAMState.init.setReg 0 1).setReg 1 0).setReg 2 1
    have hsimP := RAMProg.exec_sliceShift E.prep rOff 0 (by omega) inp .init stA
      (fun r ↦ by
        have h0 : rOff + r ≠ 0 := by omega
        have h1 : rOff + r ≠ 1 := by omega
        have h2 : rOff + r ≠ 2 := by omega
        simp [stA, RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1,
          RAMState.setReg_regs_ne _ h0, RAMState.init_eq])
      (fun b a ↦ rfl)
    have hstA0 : stA.regs 0 = 1 := by simp [stA]
    rw [hp, hstA0] at hsimP
    dsimp only at hsimP
    rcases hpe : prepEmb.exec inp stA with ⟨stP, sP, mP⟩
    rw [show ((E.prep.shiftRegs rOff).sliceMem (.reg 0)).exec inp stA = (stP, sP, mP) from hpe]
      at hsimP
    dsimp only at hsimP
    rcases hsimP with ⟨hPregs, hPfr, hPmem, _, hsp_le, hsP_le, hmP_le⟩
    have hPr0 : stP.regs 0 = 1 := (hPfr 0 (by omega)).trans hstA0
    have hPr1 : stP.regs 1 = 0 := (hPfr 1 (by omega)).trans (by simp [stA])
    have hPr2 : stP.regs 2 = 1 := (hPfr 2 (by omega)).trans (by simp [stA])
    set fAct := fuelExpr.eval inp stP.regs
    have hf_ge : fuel0 ≤ fAct := hfuel x stP.regs
    have htr_act : E.runTrace inp fAct st0 = (items, dMax, mTrace, true) := by
      rw [runTrace_eq_of_le E inp hf_ge (by rw [htr0]; exact hdone), htr0, hdone]
    have htwb_act : E.TraceWordBounded inp fAct (1 + sp) st0 :=
      traceWordBounded_of_le E inp hf_ge (by rw [htr0]; exact hdone) htwb
    have hst0_b := RAMProg.state_le_max_exec E.prep inp .init 0 (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    rw [hp] at hst0_b
    dsimp only at hst0_b
    rw [Nat.zero_max] at hst0_b
    have hw := toFullEval_while_aux E rOff hrOff inp fAct st0 stP (1 + sp) mp
      hPr0 hPr2 hPregs hPmem (by rw [htr_act]) htwb_act hst0_b.1 hst0_b.2
    rw [htr_act, hPr1] at hw
    dsimp only at hw
    rcases hwe : RAMProg.execWhile (.reg 2) inp (body.exec inp) fAct stP with ⟨stEnd, sW, mW⟩
    rw [hwe] at hw
    dsimp only at hw
    rcases hw with ⟨hEnd_r1, _, hEnd_items, hsW_le, hmW_le⟩
    have hrun : (E.toFullEval fuelExpr).runInit inp =
        (stEnd, 3 + (sP + (1 + fuelExpr.ops + sW)),
          max 1 (max 0 (max 1 (max mP (max (fuelExpr.maxVal inp stP.regs) mW))))) := by
      change (RAMProg.seq (.assign 0 (.lit 1))
        (RAMProg.seq (.assign 1 (.lit 0))
          (RAMProg.seq (.assign 2 (.lit 1))
            (RAMProg.seq prepEmb (.whileFuel fuelExpr (.reg 2) body))))).exec inp .init = _
      dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [show ((RAMState.init.setReg 0 1).setReg 1 0).setReg 2 1 = stA from rfl]
      rw [hpe]; dsimp only
      rw [show fuelExpr.eval inp stP.regs = fAct from rfl, hwe]
      dsimp only
      exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    have htime_le : (E.toFullEval fuelExpr).time inp ≤
        3 * (1 + sp) + (3 * dMax + 6) * ((target x).card + 1) + fuelExpr.ops + 10 := by
      rw [WordRAM.time_eq, hrun]; dsimp only
      rw [hlen_items] at hsW_le
      have hcomm : ((target x).card + 1) * (3 * dMax + 6) =
          (3 * dMax + 6) * ((target x).card + 1) := mul_comm _ _
      omega
    have hrAll : E.runAll inp fuel0 = (items, 1 + sp, dMax, max mp mTrace, done) := by
      simp [runAll, hp, htr0]
    refine ⟨?_, ?_, by rw [hrAll]; exact htime_le⟩
    · -- WordBounded
      set T := (E.toFullEval fuelExpr).time inp
      set Z := inp.baseBound + T + 2
      have hwExp_pos : E.wExp ≠ 0 := by have := E.hwExp; omega
      have hT_eq : T = 1 + (3 + (sP + (1 + fuelExpr.ops + sW))) := by
        rw [show T = (E.toFullEval fuelExpr).time inp from rfl, WordRAM.time_eq, hrun]
      have hZ_ge3 : 3 ≤ Z := by omega
      have h1_Z : 1 ≤ Z ^ E.wExp := Nat.one_le_pow _ _ (by omega)
      have hmp_Z : mp ≤ Z ^ E.wExp := hmp.trans (Nat.pow_le_pow_left (by omega) E.wExp)
      have hcards_Z : items.length ≤ Z ^ E.wExp := by
        have hle_T : items.length ≤ T := by
          have : items.length ≤ sW := by
            clear hrun htime_le hmW_le hsW_le hEnd_items hEnd_r1
            have : ∀ g sI sO, (E.runTrace inp g sI).2.2.2 = true →
                sO.regs 2 = 1 → (∀ r, sO.regs (rOff + r) = sI.regs r) →
                (∀ b a, sO.mem (Nat.pair 1 b) a = sI.mem b a) → sO.regs 0 = 1 →
                (E.runTrace inp g sI).1.length ≤
                  (RAMProg.execWhile (.reg 2) inp (body.exec inp) g sO).2.1 := by
              intro g
              induction g with
              | zero => intro _ _ hd; simp [runTrace] at hd
              | succ g' ih =>
                intro sI sO hd h2 hr hm h0
                rcases hnx : E.next.exec inp sI with ⟨s1, sn1, mn1⟩
                have hs := RAMProg.exec_sliceShift E.next rOff 0 (by omega) inp sI sO hr
                  (by simpa [h0] using hm)
                rw [hnx, h0] at hs
                dsimp only at hs
                rcases hne : nextEmb.exec inp sO with ⟨s2, sn2, mn2⟩
                rw [show ((E.next.shiftRegs rOff).sliceMem (.reg 0)).exec inp sO =
                  (s2, sn2, mn2) from hne] at hs
                dsimp only at hs
                rcases hs with ⟨h2r, h2f, h2m, _, _, _, _⟩
                by_cases hflag : s1.regs E.hasItemReg = 0
                · simp [runTrace, hnx, hflag]
                · simp only [runTrace, hnx, hflag, ↓reduceIte, List.length_cons] at hd ⊢
                  set s3 := ((s2.setMem (Nat.pair 0 0) (sO.regs 1) (s1.regs E.outFstReg)).setMem
                    (Nat.pair 0 1) (sO.regs 1) (s1.regs E.outSndReg)).setReg 1 (sO.regs 1 + 1)
                  have hstep : (body.exec inp sO).1 = s3 ∧ (body.exec inp sO).2.1 = sn2 + 5 := by
                    dsimp [body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
                    rw [hne]
                    simp only [h2r, hflag, not_false_eq_true, ↓reduceIte,
                      h2f 1 (by omega), s3, true_and]
                  have hp1 : ∀ b', Nat.pair 1 b' ≠ Nat.pair 0 1 := fun b' h ↦
                    absurd (Nat.pair_eq_pair.mp h).1 (by decide)
                  have hp0 : ∀ b', Nat.pair 1 b' ≠ Nat.pair 0 0 := fun b' h ↦
                    absurd (Nat.pair_eq_pair.mp h).1 (by decide)
                  have hrec := ih s1 s3 hd (by simp [s3, h2f 2 (by omega), h2])
                    (fun r ↦ by
                      have hne1 : rOff + r ≠ 1 := by omega
                      simp [s3, RAMState.setReg_regs_ne _ hne1, h2r])
                    (fun b a ↦ by simp [s3, RAMState.setMem_eq, hp1 b, hp0 b, h2m])
                    (by simp [s3, h2f 0 (by omega), h0])
                  rcases hw : RAMProg.execWhile (.reg 2) inp (body.exec inp) g' s3 with
                    ⟨sEnd', sR', mR'⟩
                  rw [hw] at hrec
                  dsimp only at hrec
                  simp only [RAMProg.execWhile_succ,
                    RAMExpr.eval_reg,
                    RAMExpr.ops_reg, h2, one_ne_zero,
                    ↓reduceIte, hstep.1, hstep.2, hw]
                  omega
            have := this fAct st0 stP (by rw [htr_act]) hPr2 hPregs hPmem hPr0
            rw [htr_act, hwe] at this
            exact this
          omega
        exact hle_T.trans ((by omega : T ≤ Z).trans (Nat.le_self_pow hwExp_pos _))
      have hsq_bound : ∀ u, u ≤ Z ^ E.wExp → (u + 2) ^ 2 ≤ Z ^ (2 * E.wExp + 2) := by
        intro u hu
        have h2_le : 2 ≤ Z ^ E.wExp := by
          have : 2 ≤ Z := by omega
          exact this.trans (Nat.le_self_pow hwExp_pos _)
        have h4_le : 4 ≤ Z ^ 2 := by nlinarith
        calc (u + 2) ^ 2 ≤ (2 * Z ^ E.wExp) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (Z ^ E.wExp) ^ 2 := by ring
          _ ≤ Z ^ 2 * (Z ^ E.wExp) ^ 2 := Nat.mul_le_mul_right _ h4_le
          _ = Z ^ (2 * E.wExp + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      have hfuel_Z : fuelExpr.maxVal inp stP.regs ≤ Z ^ (2 * E.wExp + 2) := by
        have h1 := hfuelMax x stP.regs
        have h2 : ((inp.baseBound + 2) ^ (E.wExp + 1)) ≤ Z ^ (E.wExp + 1) :=
          Nat.pow_le_pow_left (by omega) _
        have h3 : Z ^ (E.wExp + 1) ≤ Z ^ (2 * E.wExp + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact h1.trans (h2.trans h3)
      have hmP_Z : mP ≤ Z ^ (2 * E.wExp + 2) :=
        hmP_le.trans (hsq_bound _ (max_le h1_Z hmp_Z))
      have hmW_Z : mW ≤ Z ^ (2 * E.wExp + 2) := by
        have hinner : (inp.baseBound + (1 + sp + sW) + 2) ^ E.wExp ≤ Z ^ E.wExp :=
          Nat.pow_le_pow_left (by omega) E.wExp
        exact hmW_le.trans (hsq_bound _ (max_le hmp_Z (max_le (by simpa using hcards_Z) hinner)))
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]
      dsimp only [toFullEval]
      have h1_fin : 1 ≤ Z ^ (2 * E.wExp + 2) := Nat.one_le_pow _ _ (by omega)
      exact max_le h1_fin (max_le (Nat.zero_le _)
        (max_le h1_fin (max_le hmP_Z (max_le hfuel_Z hmW_Z))))
    · -- IsPairListOutput
      have hrun_st : ((E.toFullEval fuelExpr).runInit inp).1 = stEnd := by rw [hrun]
      have hcard : stEnd.regs 1 = (target x).card := by omega
      have heval_eq : (E.toFullEval fuelExpr).evalRaw inp =
          { numBanks := 2
            len := fun _ ↦ (target x).card
            data := fun b i ↦ stEnd.mem (Nat.pair 0 b) i } := by
        rw [WordRAM.evalRaw_eq, hrun_st]
        refine congrArg₂ (RAMInput.mk 2) ?_ rfl
        funext _; exact hcard
      dsimp only [IsPairListOutput]
      rw [heval_eq]
      have hread_eq : ∀ (i : ℕ) (hi : i < (target x).card),
          (({ numBanks := 2, len := fun _ ↦ (target x).card,
              data := fun b i ↦ stEnd.mem (Nat.pair 0 b) i } : RAMInput).read 0 i,
           ({ numBanks := 2, len := fun _ ↦ (target x).card,
              data := fun b i ↦ stEnd.mem (Nat.pair 0 b) i } : RAMInput).read 1 i) =
            items[i]'(by omega) := by
        intro i hi
        simp only [RAMInput.read_eq, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, hi,
          true_and, ↓reduceIte]
        simpa using hEnd_items i (by omega)
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro i hi j hj hne heq
        rw [hread_eq i hi, hread_eq j hj] at heq
        have hfin : (⟨i, by omega⟩ : Fin items.length) = ⟨j, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) heq
        exact hne (congrArg Fin.val hfin)
      · intro p
        rw [← hmem_items, List.mem_iff_getElem]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, by omega, hread_eq i (by omega)⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, by omega, (hread_eq i hi).symm⟩
  exact ⟨fun x ↦ ⟨(hmain x).1, (hmain x).2.1⟩, fun x ↦ (hmain x).2.2⟩

end RAMEnumerator

/-! ### Dynamic Enumeration and Causally Online Algorithms -/

/-- Elementary graph database update operations (Section 2.3). -/
inductive DBUpdateOp
  | addEdge (u lbl v : ℕ)
  | delEdge (u lbl v : ℕ)
  | addVert (u : ℕ)
  | delVert (u : ℕ)
  deriving DecidableEq, Repr

/-- Encode a `DBUpdateOp` as `(tag, arg1, arg2, arg3)`. -/
@[expose] def DBUpdateOp.encode : DBUpdateOp → ℕ × ℕ × ℕ × ℕ
  | .addEdge u l v => (0, u, l, v)
  | .delEdge u l v => (1, u, l, v)
  | .addVert u => (2, u, 0, 0)
  | .delVert u => (3, u, 0, 0)

@[simp] theorem DBUpdateOp.encode_addEdge (u l v : ℕ) :
    (DBUpdateOp.addEdge u l v).encode = (0, u, l, v) := rfl
@[simp] theorem DBUpdateOp.encode_delEdge (u l v : ℕ) :
    (DBUpdateOp.delEdge u l v).encode = (1, u, l, v) := rfl
@[simp] theorem DBUpdateOp.encode_addVert (u : ℕ) :
    (DBUpdateOp.addVert u).encode = (2, u, 0, 0) := rfl
@[simp] theorem DBUpdateOp.encode_delVert (u : ℕ) :
    (DBUpdateOp.delVert u).encode = (3, u, 0, 0) := rfl

/-- A dynamic Word-RAM enumeration algorithm (`prep`, `update`, `enumInit`, `enumNext`). -/
structure RAMDynamicEnumerator where
  /-- Logarithmic word-size exponent. -/
  wExp : ℕ
  /-- Word exponent is at least `1`. -/
  hwExp : 1 ≤ wExp
  /-- Register indicating whether `enumNext` produced an item (`≠ 0`) or terminated (`= 0`). -/
  hasItemReg : ℕ
  /-- Register holding the first coordinate of an emitted pair. -/
  outFstReg : ℕ
  /-- Register holding the second coordinate of an emitted pair. -/
  outSndReg : ℕ
  /-- Register holding the operation tag for `update`. -/
  updTagReg : ℕ
  /-- Register holding the first argument for `update`. -/
  updArg1Reg : ℕ
  /-- Register holding the second argument for `update`. -/
  updArg2Reg : ℕ
  /-- Register holding the third argument for `update`. -/
  updArg3Reg : ℕ
  /-- Initial preprocessing program executed from `RAMState.init`. -/
  prep : RAMProg
  /-- Update program mutating the persistent state in response to one `DBUpdateOp`. -/
  update : RAMProg
  /-- Initialize an enumeration cursor from the current persistent state without corrupting it. -/
  enumInit : RAMProg
  /-- Advance the enumeration cursor to emit the next pair or terminate. -/
  enumNext : RAMProg

namespace RAMDynamicEnumerator

/-- Execute a single `DBUpdateOp` on persistent state `st`, returning `(st', updateTime, maxW)`. -/
@[expose] def applyUpdateStep (E : RAMDynamicEnumerator) (inp : RAMInput) (st : RAMState)
    (op : DBUpdateOp) : RAMState × ℕ × ℕ :=
  let (t, a1, a2, a3) := op.encode
  let stIn := (((st.setReg E.updTagReg t).setReg E.updArg1Reg a1).setReg
    E.updArg2Reg a2).setReg E.updArg3Reg a3
  let (st', s, m) := E.update.exec inp stIn
  (st', 1 + s, max m (max t (max a1 (max a2 a3))))

theorem applyUpdateStep_eq (E : RAMDynamicEnumerator) (inp : RAMInput) (st : RAMState)
    (op : DBUpdateOp) :
    E.applyUpdateStep inp st op =
      let (t, a1, a2, a3) := op.encode
      let stIn := (((st.setReg E.updTagReg t).setReg E.updArg1Reg a1).setReg
        E.updArg2Reg a2).setReg E.updArg3Reg a3
      let (st', s, m) := E.update.exec inp stIn
      (st', 1 + s, max m (max t (max a1 (max a2 a3)))) := rfl

/-- Fuel-bounded cursor loop stepping `E.enumNext` for `runEnumFrom`. -/
@[expose] def runEnumFrom.go (E : RAMDynamicEnumerator) (inp : RAMInput) :
    ℕ → RAMState → List (ℕ × ℕ) × ℕ × ℕ × Bool
  | 0, _ => ([], 0, 0, false)
  | k + 1, cur =>
    let (cur1, s1, m1) := E.enumNext.exec inp cur
    let d1 := 1 + s1
    if cur1.regs E.hasItemReg = 0 then
      ([], d1, m1, true)
    else
      let pair := (cur1.regs E.outFstReg, cur1.regs E.outSndReg)
      let (rest, dRest, mRest, done) := runEnumFrom.go E inp k cur1
      (pair :: rest, max d1 dRest, max m1 mRest, done)

/-- Enumerate pairs starting from persistent state `st`, returning
`(items, maxDelay, maxWord, done)`. Note `enumInit`'s step count is charged to the first delay. -/
@[expose] def runEnumFrom (E : RAMDynamicEnumerator) (inp : RAMInput) (fuel : ℕ)
    (st : RAMState) : List (ℕ × ℕ) × ℕ × ℕ × Bool :=
  let (st0, si, mi) := E.enumInit.exec inp st
  let (items, dTrace, mTrace, done) := runEnumFrom.go E inp fuel st0
  (items, si + dTrace, max mi mTrace, done)

theorem runEnumFrom_eq (E : RAMDynamicEnumerator) (inp : RAMInput) (fuel : ℕ) (st : RAMState) :
    E.runEnumFrom inp fuel st =
      let (st0, si, mi) := E.enumInit.exec inp st
      let (items, dTrace, mTrace, done) := runEnumFrom.go E inp fuel st0
      (items, si + dTrace, max mi mTrace, done) := rfl

@[simp] theorem runEnumFrom_go_zero (E : RAMDynamicEnumerator) (inp : RAMInput) (cur : RAMState) :
    runEnumFrom.go E inp 0 cur = ([], 0, 0, false) := rfl

theorem runEnumFrom_go_succ (E : RAMDynamicEnumerator) (inp : RAMInput) (k : ℕ) (cur : RAMState) :
    runEnumFrom.go E inp (k + 1) cur =
      let (cur1, s1, m1) := E.enumNext.exec inp cur
      let d1 := 1 + s1
      if cur1.regs E.hasItemReg = 0 then ([], d1, m1, true)
      else
        let pair := (cur1.regs E.outFstReg, cur1.regs E.outSndReg)
        let (rest, dRest, mRest, done) := runEnumFrom.go E inp k cur1
        (pair :: rest, max d1 dRest, max m1 mRest, done) := rfl

/-- Apply a sequence of updates from initial preprocessed state. -/
@[expose] def applyUpdates (E : RAMDynamicEnumerator) (inp : RAMInput) :
    List DBUpdateOp → RAMState → RAMState × ℕ × ℕ
  | [], st => (st, 0, 0)
  | op :: ops, st =>
    let (st1, tu1, m1) := E.applyUpdateStep inp st op
    let (st2, tu2, m2) := E.applyUpdates inp ops st1
    (st2, max tu1 tu2, max m1 m2)

@[simp] theorem applyUpdates_nil (E : RAMDynamicEnumerator) (inp : RAMInput) (st : RAMState) :
    E.applyUpdates inp [] st = (st, 0, 0) := rfl

theorem applyUpdates_cons (E : RAMDynamicEnumerator) (inp : RAMInput)
    (op : DBUpdateOp) (ops : List DBUpdateOp) (st : RAMState) :
    E.applyUpdates inp (op :: ops) st =
      let (st1, tu1, m1) := E.applyUpdateStep inp st op
      let (st2, tu2, m2) := E.applyUpdates inp ops st1
      (st2, max tu1 tu2, max m1 m2) := rfl

end RAMDynamicEnumerator

/-- A causally online Word-RAM algorithm for `OMv`: preprocesses `M` once, then in each online
round receives ONLY `v^(r)` before outputting `M v^(r)`. -/
structure RAMOnlineOMv where
  /-- Logarithmic word-size exponent. -/
  wExp : ℕ
  /-- Word exponent is at least `1`. -/
  hwExp : 1 ≤ wExp
  /-- Output bank storing the `n`-bit result vector `M v^(r)` at addresses `0, ..., n - 1`. -/
  outBank : ℕ
  /-- Preprocessing program reading `(n, M)` from input and building persistent state `s₀`. -/
  prep : RAMProg
  /-- Query program reading ONLY `(n, v^(r))` from input against persistent state `s_r`. -/
  query : RAMProg

end Papers.arxiv_2101_01945

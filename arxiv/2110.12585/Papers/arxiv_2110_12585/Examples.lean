module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angelo Ferrando and Rafael C. Cardoso, "Towards Partial Monitoring: It is Always too Soon to
Give Up", arXiv:2110.12585 (v1), https://arxiv.org/abs/2110.12585 (EPTCS 348, 2021, pp. 38-53,
DOI: 10.4204/EPTCS.348.3). Original paper copyright (c) 2021 Angelo Ferrando and Rafael C.
Cardoso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2110_12585.Monitorability

/-!
# Paper Examples 1–4: Standard and Partial Monitors

This module formalizes Examples 1–4 (and Figures 2, 3, 4, and 6) of Ferrando and Cardoso
(`arXiv:2110.12585v1`) over their exact finite event alphabets and concrete Moore machines:

- **Example 1 (`ex:fsm-example`, Figure 2)**: alphabet `Event3 = {ev₁, ev₂, ev₃}`, property
  `φ₁ = ◇ ev₁`, 2-state Moore machine `ex1Moore`, exact agreement with `φ₁.standardEventMonitor`,
  and proof that `φ₁` is co-safety (hence `∀_PZ`).
- **Example 2 (`ex:existentiallyPZ`, Figure 3) & Example 4 (`ex:partialmonitor`, Figure 6)**:
  alphabet `Event4 = {ev₁, ev₂, ev₃, ev₄}`, property
  `φ₂ = (ev₁ ∧ ◇ ev₂) ∨ (ev₃ ∧ □ ◇ ev₄)`, 5-state Moore machine `ex2Moore`, proof that `ex2Moore`
  exactly implements `φ₂.standardEventMonitor`, proof that `φ₂` is `∃_PZ` (good prefix
  `[ev₁, ev₂]`) and not `∀_PZ` (every trace starting with `ev₃` is an ugly prefix), and proof that
  both `toPartialMooreMonitor ex2Moore` and `toPartialMooreMonitorComputable ex2Moore` turn the
  right-branch state into `giveUp` while preserving all other verdicts (Figure 6) and matching
  `φ₂.partialEventMonitor`.
- **Example 3 (`ex:universallyPZ`, Figure 4)**:
  alphabet `Event4 = {ev₁, ev₂, ev₃, ev₄}`, property
  `φ₃ = (ev₁ → ◇ ev₂) ∨ (ev₃ → □ ev₄)` as written in the paper vs. its repaired variant
  `φ₃_rep = (ev₁ ∧ ◇ ev₂) ∨ (ev₃ ∧ ○ □ ev₄)` whose Moore machine is depicted in Figure 4.
  We prove both:
  1. For the literal formula `φ₃` with `→` and `∨`, `φ₃` is a tautology over single-event
     traces (since no event is simultaneously `ev₁` and `ev₃`), so `φ₃.standardEventMonitor`
     returns `⊤` on every finite trace (including `[]`) — contradicting Figure 4, which has initial
     output `?` and transitions to `⊥` on `[ev₂]`.
  2. For the repaired formula `φ₃_rep = (ev₁ ∧ ◇ ev₂) ∨ (ev₃ ∧ ○ □ ev₄)`, the exact 5-state Moore
     machine `ex3FigureMoore` of Figure 4 implements `φ₃_rep.standardEventMonitor` on every finite
     trace, `φ₃_rep` is `∀_PZ`, and its component properties `□ ev₄` and `◇ ev₂` are safety and
     co-safety respectively.

## Main declarations

- `Event3`, `ex1Formula`, `ex1Moore`, `ex1Moore_output_eval`, `ex1Formula_isCoSafety`.
- `Event4`, `ex2Formula`, `ex2Moore`, `ex2Moore_output_eval`, `ex2Formula_existentiallyPZ`,
  `ex2Formula_ugly_of_head_ev3`, `ex2Formula_not_universallyPZ`,
  `ex4PartialMoore_output_eval`, `ex4PartialMoore_outputs`, `ex4PartialMoore_computable_eq`.
- `ex3FormulaLiteral`, `ex3FormulaLiteral_tautology`, `ex3FormulaLiteral_standardEventMonitor`,
  `ex3FormulaLiteral_counterexample_to_figure4`.
- `ex3FormulaRepaired`, `ex3FigureMoore`, `ex3FigureMoore_output_eval`,
  `ex3FormulaRepaired_universallyPZ`, `always_ev4_isSafety`, `eventually_ev2_isCoSafety`.

## Source correspondence

- `fmas-monitorability.tex`, Example 1 (`\label{ex:fsm-example}`, `\label{fig:example-fsm}`,
  Figure 2): `Event3`, `ex1Formula`, `ex1Moore`, `ex1Moore_output_eval`, `ex1Formula_isCoSafety`.
- `fmas-monitorability.tex`, Example 2 (`\label{ex:existentiallyPZ}`,
  `\label{fig:existentiallyPZ}`, Figure 3): `Event4`, `ex2Formula`, `ex2Moore`,
  `ex2Moore_output_eval`, `ex2Formula_existentiallyPZ`, `ex2Formula_ugly_of_head_ev3`,
  `ex2Formula_not_universallyPZ`.
- `fmas-monitorability.tex`, Example 3 (`\label{ex:universallyPZ}`, `\label{fig:universallyPZ}`,
  Figure 4): `ex3FormulaLiteral`, `ex3FormulaLiteral_tautology`,
  `ex3FormulaLiteral_counterexample_to_figure4`, `ex3FormulaRepaired`, `ex3FigureMoore`,
  `ex3FigureMoore_output_eval`, `ex3FormulaRepaired_universallyPZ`, `always_ev4_isSafety`,
  `eventually_ev2_isCoSafety`.
- `fmas-monitorability.tex`, Example 4 (`\label{ex:partialmonitor}`, `\label{fig:partialmonitor}`,
  Figure 6): `ex4PartialMoore_output_eval`, `ex4PartialMoore_outputs`,
  `ex4PartialMoore_computable_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2110_12585

open LTL

/-! ### Example 1: `◇ ev₁` over `{ev₁, ev₂, ev₃}` -/

section Example1

/-- Three-event alphabet `{ev₁, ev₂, ev₃}`. -/
inductive Event3 : Type where
  /-- Event `ev₁`. -/
  | ev1 : Event3
  /-- Event `ev₂`. -/
  | ev2 : Event3
  /-- Event `ev₃`. -/
  | ev3 : Event3
  deriving DecidableEq, Repr

/-- `Event3` is nonempty, witnessed by `Event3.ev1`. -/
instance instNonemptyEvent3 : Nonempty Event3 := ⟨.ev1⟩

/-- Finite enumeration of the three events in `Event3`. -/
instance instFintypeEvent3 : Fintype Event3 where
  elems := {.ev1, .ev2, .ev3}
  complete x := by cases x <;> simp

/-- Single-event LTL formula `◇ ev₁` over `Event3`. -/
def ex1Formula : Formula Event3 :=
  (Formula.atom .ev1).eventually

/-- States of the two-state Moore-machine monitor for `◇ ev₁`. -/
inductive Ex1State : Type where
  /-- Initial inconclusive state (`?`) before `ev₁` is observed. -/
  | waiting : Ex1State
  /-- Positive absorbing state (`⊤`) once `ev₁` has been observed. -/
  | satisfied : Ex1State
  deriving DecidableEq, Repr

/-- Finite enumeration of `Ex1State`. -/
instance instFintypeEx1State : Fintype Ex1State where
  elems := {.waiting, .satisfied}
  complete x := by cases x <;> simp

/-- Concrete two-state Moore machine monitoring `◇ ev₁` over `Event3`. -/
def ex1Moore : TauCeti.DFAO Event3 Ex1State MonitorVerdict3 where
  step
    | .waiting, .ev1 => .satisfied
    | .waiting, .ev2 => .waiting
    | .waiting, .ev3 => .waiting
    | .satisfied, _ => .satisfied
  start := .waiting
  output
    | .waiting => .unknown
    | .satisfied => .tt

private lemma ex1Moore_eval_eq_satisfied_iff (σ : List Event3) :
    ex1Moore.eval σ = .satisfied ↔ Event3.ev1 ∈ σ := by
  suffices ∀ s : Ex1State,
      ex1Moore.evalFrom s σ = .satisfied ↔ s = .satisfied ∨ Event3.ev1 ∈ σ by
    simpa [TauCeti.DFAO.eval_eq_evalFrom, ex1Moore] using this .waiting
  induction σ with
  | nil =>
    intro s
    simp
  | cons a xs ih =>
    intro s
    rw [ex1Moore.evalFrom_cons, ih]
    cases s <;> cases a <;> simp [ex1Moore]

/-- The two-state Moore machine `ex1Moore` implements `Formula.standardEventMonitor ex1Formula` on
every finite trace `σ`. -/
theorem ex1Moore_output_eval (σ : List Event3) :
    ex1Moore.output (ex1Moore.eval σ) = Formula.standardEventMonitor ex1Formula σ := by
  symm
  rw [Formula.standardEventMonitor_def]
  by_cases hmem : Event3.ev1 ∈ σ
  · have hgood : IsGoodPrefix (Formula.eventLanguage ex1Formula) σ := by
      intro u
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      simp only [ex1Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
        Formula.satisfiesEvent_atom, suffix_apply, zero_add]
      exact ⟨i, by rw [concat_get_of_lt hi, heq]⟩
    have hsat : ex1Moore.eval σ = .satisfied := (ex1Moore_eval_eq_satisfied_iff σ).mpr hmem
    rw [hsat, (standardMonitor_eq_tt_iff _ _).mpr hgood]
    rfl
  · have hnotgood : ¬ IsGoodPrefix (Formula.eventLanguage ex1Formula) σ := by
      intro hg
      have hv := hg (fun _ => .ev2)
      simp only [ex1Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
        Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hv
      obtain ⟨i, hi⟩ := hv
      by_cases hlt : i < σ.length
      · rw [concat_get_of_lt hlt] at hi
        exact hmem (hi ▸ List.getElem_mem hlt)
      · rw [concat_get_of_le (Nat.le_of_not_lt hlt)] at hi
        exact Event3.noConfusion hi
    have hnotbad : ¬ IsBadPrefix (Formula.eventLanguage ex1Formula) σ := by
      intro hb
      apply hb (fun _ => .ev1)
      simp only [ex1Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
        Formula.satisfiesEvent_atom, suffix_apply, zero_add]
      exact ⟨σ.length, by rw [concat_get_of_le (le_refl _)]⟩
    have hwait : ex1Moore.eval σ = .waiting := by
      cases hst : ex1Moore.eval σ with
      | waiting => rfl
      | satisfied => exact False.elim (hmem ((ex1Moore_eval_eq_satisfied_iff σ).mp hst))
    rw [hwait, (standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction)]
    rfl

/-- The single-event property `◇ ev₁` over `Event3` is a co-safety property. -/
theorem ex1Formula_isCoSafety : IsCoSafetyProperty (Formula.eventLanguage ex1Formula) := by
  intro u hu
  simp only [ex1Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
    Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hu
  obtain ⟨k, hk⟩ := hu
  refine ⟨k + 1, fun v => ?_⟩
  simp only [ex1Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
    Formula.satisfiesEvent_atom, suffix_apply, zero_add]
  refine ⟨k, ?_⟩
  have hlt : k < (take u (k + 1)).length := by simp
  rw [concat_get_of_lt hlt, getElem_take]
  exact hk

end Example1

/-! ### Examples 2 & 4: `(ev₁ ∧ ◇ ev₂) ∨ (ev₃ ∧ □ ◇ ev₄)` and its partial monitor -/

section Examples2And4

/-- Four-event alphabet `{ev₁, ev₂, ev₃, ev₄}`. -/
inductive Event4 : Type where
  /-- Event `ev₁`. -/
  | ev1 : Event4
  /-- Event `ev₂`. -/
  | ev2 : Event4
  /-- Event `ev₃`. -/
  | ev3 : Event4
  /-- Event `ev₄`. -/
  | ev4 : Event4
  deriving DecidableEq, Repr

/-- `Event4` is nonempty, witnessed by `Event4.ev1`. -/
instance instNonemptyEvent4 : Nonempty Event4 := ⟨.ev1⟩

/-- Finite enumeration of the four events in `Event4`. -/
instance instFintypeEvent4 : Fintype Event4 where
  elems := {.ev1, .ev2, .ev3, .ev4}
  complete x := by cases x <;> simp

/-- Existentially monitorable LTL property `(ev₁ ∧ ◇ ev₂) ∨ (ev₃ ∧ □ ◇ ev₄)` over `Event4`. -/
def ex2Formula : Formula Event4 :=
  ((Formula.atom .ev1).and (Formula.atom .ev2).eventually).or
  ((Formula.atom .ev3).and (Formula.atom .ev4).eventually.always)

/-- States of the five-state Moore machine for `(ev₁ ∧ ◇ ev₂) ∨ (ev₃ ∧ □ ◇ ev₄)`. -/
inductive Ex2State : Type where
  /-- Initial inconclusive state (`?`). -/
  | init : Ex2State
  /-- Left branch after `ev₁`: waiting for `ev₂` (`?`). -/
  | wait2 : Ex2State
  /-- Positive absorbing state after `ev₁` followed by `ev₂` (`⊤`). -/
  | pos : Ex2State
  /-- Negative absorbing state after initial `ev₂` or `ev₄` (`⊥`). -/
  | neg : Ex2State
  /-- Right branch after `ev₃`: permanently inconclusive dead-end state. -/
  | trap3 : Ex2State
  deriving DecidableEq, Repr

/-- Finite enumeration of `Ex2State`. -/
instance instFintypeEx2State : Fintype Ex2State where
  elems := {.init, .wait2, .pos, .neg, .trap3}
  complete x := by cases x <;> simp

/-- Concrete five-state three-valued Moore machine for `ex2Formula`. -/
def ex2Moore : TauCeti.DFAO Event4 Ex2State MonitorVerdict3 where
  step
    | .init, .ev1 => .wait2
    | .init, .ev3 => .trap3
    | .init, .ev2 => .neg
    | .init, .ev4 => .neg
    | .wait2, .ev2 => .pos
    | .wait2, _ => .wait2
    | .pos, _ => .pos
    | .neg, _ => .neg
    | .trap3, _ => .trap3
  start := .init
  output
    | .init => .unknown
    | .wait2 => .unknown
    | .pos => .tt
    | .neg => .ff
    | .trap3 => .unknown

private lemma ex2Moore_evalFrom_pos (σ : List Event4) :
    ex2Moore.evalFrom .pos σ = .pos := by
  induction σ with
  | nil => exact ex2Moore.evalFrom_nil .pos
  | cons a xs ih => rw [ex2Moore.evalFrom_cons]; exact ih

private lemma ex2Moore_evalFrom_neg (σ : List Event4) :
    ex2Moore.evalFrom .neg σ = .neg := by
  induction σ with
  | nil => exact ex2Moore.evalFrom_nil .neg
  | cons a xs ih => rw [ex2Moore.evalFrom_cons]; exact ih

private lemma ex2Moore_evalFrom_trap3 (σ : List Event4) :
    ex2Moore.evalFrom .trap3 σ = .trap3 := by
  induction σ with
  | nil => exact ex2Moore.evalFrom_nil .trap3
  | cons a xs ih => rw [ex2Moore.evalFrom_cons]; exact ih

private lemma ex2Moore_evalFrom_wait2 (σ : List Event4) :
    ex2Moore.evalFrom .wait2 σ = if Event4.ev2 ∈ σ then .pos else .wait2 := by
  induction σ with
  | nil => simp
  | cons a xs ih =>
    rw [ex2Moore.evalFrom_cons]
    cases a with
    | ev2 =>
      change ex2Moore.evalFrom .pos xs = _
      rw [ex2Moore_evalFrom_pos]
      simp
    | ev1 =>
      change ex2Moore.evalFrom .wait2 xs = _
      rw [ih]; simp
    | ev3 =>
      change ex2Moore.evalFrom .wait2 xs = _
      rw [ih]; simp
    | ev4 =>
      change ex2Moore.evalFrom .wait2 xs = _
      rw [ih]; simp

/-- Every finite trace starting with `ev₃` is an ugly prefix for `ex2Formula`. -/
theorem ex2Formula_ugly_of_head_ev3 (xs : List Event4) :
    IsUglyPrefix (Formula.eventLanguage ex2Formula) (.ev3 :: xs) := by
  rintro ⟨τ, hdec⟩
  rcases hdec with hgood | hbad
  · have hv := hgood (fun _ => .ev1)
    simp only [ex2Formula, List.cons_append, Formula.mem_eventLanguage_iff,
      Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
      concat_cons_zero] at hv
    rcases hv with ⟨h31, _⟩ | ⟨_, hgf⟩
    · exact Event4.noConfusion h31
    · rw [Formula.satisfiesEvent_def, Formula.satisfies_always_eventually] at hgf
      obtain ⟨j, hj, hj4⟩ := hgf (Event4.ev3 :: (xs ++ τ)).length
      simp only [Formula.satisfies_atom, suffix_apply, zero_add] at hj4
      rw [concat_get_of_le hj] at hj4
      exact Event4.noConfusion hj4
  · apply hbad (fun _ => .ev4)
    simp only [ex2Formula, List.cons_append, Formula.mem_eventLanguage_iff,
      Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
      concat_cons_zero]
    right
    refine ⟨trivial, ?_⟩
    rw [Formula.satisfiesEvent_def, Formula.satisfies_always_eventually]
    intro i
    refine ⟨max i (Event4.ev3 :: (xs ++ τ)).length, le_max_left _ _, ?_⟩
    simp only [Formula.satisfies_atom, suffix_apply, zero_add]
    rw [concat_get_of_le (le_max_right _ _)]

/-- The five-state Moore machine `ex2Moore` implements `Formula.standardEventMonitor ex2Formula` on
every finite trace `σ`. -/
theorem ex2Moore_output_eval (σ : List Event4) :
    ex2Moore.output (ex2Moore.eval σ) = Formula.standardEventMonitor ex2Formula σ := by
  symm
  rw [Formula.standardEventMonitor_def]
  cases σ with
  | nil =>
    have hng : ¬ IsGoodPrefix (Formula.eventLanguage ex2Formula) [] := by
      intro hg
      have hv := hg (fun _ => .ev2)
      simp [ex2Formula] at hv
    have hnb : ¬ IsBadPrefix (Formula.eventLanguage ex2Formula) [] := by
      intro hb
      apply hb (concat [.ev1, .ev2] (fun _ => .ev1))
      simp only [concat_nil, ex2Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
        Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, Formula.satisfiesEvent_eventually,
        concat_cons_zero, suffix_apply, zero_add]
      exact Or.inl ⟨trivial, 1, by simp⟩
    rw [(standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction),
      TauCeti.DFAO.eval_nil]
    rfl
  | cons a xs =>
    rw [TauCeti.DFAO.eval_cons]
    cases a with
    | ev1 =>
      change standardMonitor _ _ = ex2Moore.output (ex2Moore.evalFrom .wait2 xs)
      rw [ex2Moore_evalFrom_wait2]
      by_cases h2 : Event4.ev2 ∈ xs
      · simp only [h2, ↓reduceIte]
        have hgood : IsGoodPrefix (Formula.eventLanguage ex2Formula) (.ev1 :: xs) := by
          intro u
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h2
          simp only [ex2Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add]
          exact Or.inl ⟨trivial, i + 1, by rw [concat_cons_succ, concat_get_of_lt hi, heq]⟩
        rw [(standardMonitor_eq_tt_iff _ _).mpr hgood]
        rfl
      · simp only [h2, ↓reduceIte]
        have hng : ¬ IsGoodPrefix (Formula.eventLanguage ex2Formula) (.ev1 :: xs) := by
          intro hg
          have hv := hg (fun _ => .ev1)
          simp only [ex2Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add] at hv
          rcases hv with ⟨_, i, hi⟩ | ⟨h13, _⟩
          · cases i with
            | zero => rw [concat_cons_zero] at hi; exact Event4.noConfusion hi
            | succ k =>
              rw [concat_cons_succ] at hi
              by_cases hlt : k < xs.length
              · rw [concat_get_of_lt hlt] at hi
                exact h2 (hi ▸ List.getElem_mem hlt)
              · rw [concat_get_of_le (Nat.le_of_not_lt hlt)] at hi
                exact Event4.noConfusion hi
          · exact Event4.noConfusion h13
        have hnb : ¬ IsBadPrefix (Formula.eventLanguage ex2Formula) (.ev1 :: xs) := by
          intro hb
          apply hb (fun _ => .ev2)
          simp only [ex2Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add]
          exact Or.inl ⟨trivial, xs.length + 1,
            by rw [concat_cons_succ, concat_get_of_le (le_refl _)]⟩
        rw [(standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction)]
        rfl
    | ev2 =>
      change standardMonitor _ _ = ex2Moore.output (ex2Moore.evalFrom .neg xs)
      rw [ex2Moore_evalFrom_neg]
      have hbad : IsBadPrefix (Formula.eventLanguage ex2Formula) (.ev2 :: xs) := by
        intro u hsat
        simp only [ex2Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
          Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, concat_cons_zero] at hsat
        rcases hsat with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Event4.noConfusion h
      rw [(standardMonitor_eq_ff_iff _ _).mpr hbad]
      rfl
    | ev4 =>
      change standardMonitor _ _ = ex2Moore.output (ex2Moore.evalFrom .neg xs)
      rw [ex2Moore_evalFrom_neg]
      have hbad : IsBadPrefix (Formula.eventLanguage ex2Formula) (.ev4 :: xs) := by
        intro u hsat
        simp only [ex2Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
          Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, concat_cons_zero] at hsat
        rcases hsat with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Event4.noConfusion h
      rw [(standardMonitor_eq_ff_iff _ _).mpr hbad]
      rfl
    | ev3 =>
      change standardMonitor _ _ = ex2Moore.output (ex2Moore.evalFrom .trap3 xs)
      rw [ex2Moore_evalFrom_trap3]
      have hugly := ex2Formula_ugly_of_head_ev3 xs
      have hndec : ¬ IsDecisivePrefix (Formula.eventLanguage ex2Formula) (.ev3 :: xs) :=
        fun hdec => hugly hdec.isMonitorableAt
      rw [(standardMonitor_eq_unknown_iff _ _).mpr hndec]
      rfl

/-- `ex2Formula` is existentially Pnueli–Zaks monitorable (`∈ ∃_PZ`). -/
theorem ex2Formula_existentiallyPZ :
    IsExistentiallyPZMonitorable (Formula.eventLanguage ex2Formula) := by
  refine ⟨[.ev1], [.ev2], Or.inl ?_⟩
  intro u
  simp only [ex2Formula, List.singleton_append, Formula.mem_eventLanguage_iff,
    Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
    Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add]
  exact Or.inl ⟨trivial, 1, by simp⟩

/-- `ex2Formula` is not universally Pnueli–Zaks monitorable (`∉ ∀_PZ`). -/
theorem ex2Formula_not_universallyPZ :
    ¬ IsUniversallyPZMonitorable (Formula.eventLanguage ex2Formula) :=
  fun huniv => ex2Formula_ugly_of_head_ev3 [] (huniv [.ev3])

/-- Applying `toPartialMooreMonitor` to `ex2Moore` produces the exact four-valued partial monitor
for `ex2Formula`. -/
theorem ex4PartialMoore_output_eval (σ : List Event4) :
    (toPartialMooreMonitor ex2Moore).output ((toPartialMooreMonitor ex2Moore).eval σ) =
      Formula.partialEventMonitor ex2Formula σ :=
  toPartialMooreMonitor_output_eval_eq_partialMonitor ex2Moore
    (Formula.eventLanguage ex2Formula) ex2Moore_output_eval σ

/-- Computable backward-reachability synthesis on `ex2Moore` coincides with
`toPartialMooreMonitor ex2Moore`. -/
theorem ex4PartialMoore_computable_eq :
    toPartialMooreMonitorComputable ex2Moore = toPartialMooreMonitor ex2Moore :=
  toPartialMooreMonitorComputable_eq ex2Moore

/-- State-by-state output table of `toPartialMooreMonitor ex2Moore`: `init ↦ ?`, `wait2 ↦ ?`,
`pos ↦ ⊤`, `neg ↦ ⊥`, and `trap3 ↦ χ`. -/
theorem ex4PartialMoore_outputs :
    (toPartialMooreMonitor ex2Moore).output .init = .unknown ∧
    (toPartialMooreMonitor ex2Moore).output .wait2 = .unknown ∧
    (toPartialMooreMonitor ex2Moore).output .pos = .tt ∧
    (toPartialMooreMonitor ex2Moore).output .neg = .ff ∧
    (toPartialMooreMonitor ex2Moore).output .trap3 = .giveUp := by
  rw [← ex4PartialMoore_computable_eq]
  decide

end Examples2And4

/-! ### Example 3: Literal formula discrepancy and repaired Figure 4 monitor -/

section Example3

/-- Disjunction-of-implications formula `(ev₁ → ◇ ev₂) ∨ (ev₃ → □ ev₄)` over `Event4`. -/
def ex3FormulaLiteral : Formula Event4 :=
  ((Formula.atom .ev1).imp (Formula.atom .ev2).eventually).or
  ((Formula.atom .ev3).imp (Formula.atom .ev4).always)

/-- Over single-event traces on `Event4`, `(ev₁ → ◇ ev₂) ∨ (ev₃ → □ ev₄)` holds on every infinite
trace because `u 0` cannot equal both `ev₁` and `ev₃`. -/
theorem ex3FormulaLiteral_tautology (u : ℕ → Event4) :
    Formula.SatisfiesEvent u ex3FormulaLiteral := by
  simp only [ex3FormulaLiteral, Formula.satisfiesEvent_or, Formula.satisfiesEvent_imp,
    Formula.satisfiesEvent_atom]
  cases h : u 0 with
  | ev1 => exact Or.inr (fun h3 => Event4.noConfusion h3)
  | ev2 => exact Or.inl (fun h1 => Event4.noConfusion h1)
  | ev3 => exact Or.inl (fun h1 => Event4.noConfusion h1)
  | ev4 => exact Or.inl (fun h1 => Event4.noConfusion h1)

/-- Consequently, `Formula.standardEventMonitor ex3FormulaLiteral` outputs `.tt` (`⊤`) on every
finite trace `σ`. -/
theorem ex3FormulaLiteral_standardEventMonitor (σ : List Event4) :
    Formula.standardEventMonitor ex3FormulaLiteral σ = .tt := by
  rw [Formula.standardEventMonitor_def, standardMonitor_eq_tt_iff]
  intro u
  exact ex3FormulaLiteral_tautology (concat σ u)

/-- Repaired conjunctive LTL formula `(ev₁ ∧ ◇ ev₂) ∨ (ev₃ ∧ ○ □ ev₄)` over `Event4`:
after `ev₁`, wait for `ev₂`; after `ev₃`, require every subsequent event to be `ev₄`; after
initial `ev₂` or `ev₄`, falsify immediately. -/
def ex3FormulaRepaired : Formula Event4 :=
  ((Formula.atom .ev1).and (Formula.atom .ev2).eventually).or
  ((Formula.atom .ev3).and (Formula.atom .ev4).always.next)

/-- States of the five-state universally monitorable Moore machine `ex3FigureMoore`. -/
inductive Ex3State : Type where
  /-- Initial inconclusive state (`?`). -/
  | init : Ex3State
  /-- Left branch after `ev₁`: waiting for `ev₂` (`?`). -/
  | wait2 : Ex3State
  /-- Positive absorbing state (`⊤`). -/
  | pos : Ex3State
  /-- Negative absorbing state (`⊥`). -/
  | neg : Ex3State
  /-- Right branch after `ev₃`: expecting `ev₄` at every subsequent step (`?`). -/
  | expect4 : Ex3State
  deriving DecidableEq, Repr

/-- Finite enumeration of `Ex3State`. -/
instance instFintypeEx3State : Fintype Ex3State where
  elems := {.init, .wait2, .pos, .neg, .expect4}
  complete x := by cases x <;> simp

/-- Five-state Moore machine branching to `wait2` on `ev₁`, to `expect4` on `ev₃`, and to `neg`
on `ev₂` or `ev₄`. -/
def ex3FigureMoore : TauCeti.DFAO Event4 Ex3State MonitorVerdict3 where
  step
    | .init, .ev1 => .wait2
    | .init, .ev3 => .expect4
    | .init, .ev2 => .neg
    | .init, .ev4 => .neg
    | .wait2, .ev2 => .pos
    | .wait2, _ => .wait2
    | .pos, _ => .pos
    | .neg, _ => .neg
    | .expect4, .ev4 => .expect4
    | .expect4, _ => .neg
  start := .init
  output
    | .init => .unknown
    | .wait2 => .unknown
    | .pos => .tt
    | .neg => .ff
    | .expect4 => .unknown

/-- Counterexample showing that `ex3FigureMoore` disagrees with
`Formula.standardEventMonitor ex3FormulaLiteral` on both the empty trace `[]` and `[ev₂]`. -/
theorem ex3FormulaLiteral_counterexample_to_figure4 :
    ex3FigureMoore.output (ex3FigureMoore.eval []) ≠
      Formula.standardEventMonitor ex3FormulaLiteral [] ∧
    ex3FigureMoore.output (ex3FigureMoore.eval [.ev2]) ≠
      Formula.standardEventMonitor ex3FormulaLiteral [.ev2] := by
  rw [ex3FormulaLiteral_standardEventMonitor [], ex3FormulaLiteral_standardEventMonitor [.ev2],
    TauCeti.DFAO.eval_nil, TauCeti.DFAO.eval_singleton]
  exact ⟨by decide, by decide⟩

private lemma ex3FigureMoore_evalFrom_pos (σ : List Event4) :
    ex3FigureMoore.evalFrom .pos σ = .pos := by
  induction σ with
  | nil => exact ex3FigureMoore.evalFrom_nil .pos
  | cons a xs ih => rw [ex3FigureMoore.evalFrom_cons]; exact ih

private lemma ex3FigureMoore_evalFrom_neg (σ : List Event4) :
    ex3FigureMoore.evalFrom .neg σ = .neg := by
  induction σ with
  | nil => exact ex3FigureMoore.evalFrom_nil .neg
  | cons a xs ih => rw [ex3FigureMoore.evalFrom_cons]; exact ih

private lemma ex3FigureMoore_evalFrom_wait2 (σ : List Event4) :
    ex3FigureMoore.evalFrom .wait2 σ = if Event4.ev2 ∈ σ then .pos else .wait2 := by
  induction σ with
  | nil => simp
  | cons a xs ih =>
    rw [ex3FigureMoore.evalFrom_cons]
    cases a with
    | ev2 =>
      change ex3FigureMoore.evalFrom .pos xs = _
      rw [ex3FigureMoore_evalFrom_pos]; simp
    | ev1 =>
      change ex3FigureMoore.evalFrom .wait2 xs = _
      rw [ih]; simp
    | ev3 =>
      change ex3FigureMoore.evalFrom .wait2 xs = _
      rw [ih]; simp
    | ev4 =>
      change ex3FigureMoore.evalFrom .wait2 xs = _
      rw [ih]; simp

private lemma ex3FigureMoore_evalFrom_expect4 (σ : List Event4) :
    ex3FigureMoore.evalFrom .expect4 σ = if ∀ e ∈ σ, e = .ev4 then .expect4 else .neg := by
  induction σ with
  | nil => simp
  | cons a xs ih =>
    rw [ex3FigureMoore.evalFrom_cons]
    cases a with
    | ev4 =>
      change ex3FigureMoore.evalFrom .expect4 xs = _
      rw [ih]; simp
    | ev1 =>
      change ex3FigureMoore.evalFrom .neg xs = _
      rw [ex3FigureMoore_evalFrom_neg]; simp
    | ev2 =>
      change ex3FigureMoore.evalFrom .neg xs = _
      rw [ex3FigureMoore_evalFrom_neg]; simp
    | ev3 =>
      change ex3FigureMoore.evalFrom .neg xs = _
      rw [ex3FigureMoore_evalFrom_neg]; simp

/-- The five-state Moore machine `ex3FigureMoore` implements
`Formula.standardEventMonitor ex3FormulaRepaired` on every finite trace `σ`. -/
theorem ex3FigureMoore_output_eval (σ : List Event4) :
    ex3FigureMoore.output (ex3FigureMoore.eval σ) =
      Formula.standardEventMonitor ex3FormulaRepaired σ := by
  symm
  rw [Formula.standardEventMonitor_def]
  cases σ with
  | nil =>
    have hng : ¬ IsGoodPrefix (Formula.eventLanguage ex3FormulaRepaired) [] := by
      intro hg
      have hv := hg (fun _ => .ev2)
      simp [ex3FormulaRepaired] at hv
    have hnb : ¬ IsBadPrefix (Formula.eventLanguage ex3FormulaRepaired) [] := by
      intro hb
      apply hb (concat [.ev1, .ev2] (fun _ => .ev1))
      simp only [concat_nil, ex3FormulaRepaired, Formula.mem_eventLanguage_iff,
        Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
        Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add]
      exact Or.inl ⟨trivial, 1, by simp⟩
    rw [(standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction),
      TauCeti.DFAO.eval_nil]
    rfl
  | cons a xs =>
    rw [TauCeti.DFAO.eval_cons]
    cases a with
    | ev1 =>
      change standardMonitor _ _ = ex3FigureMoore.output (ex3FigureMoore.evalFrom .wait2 xs)
      rw [ex3FigureMoore_evalFrom_wait2]
      by_cases h2 : Event4.ev2 ∈ xs
      · simp only [h2, ↓reduceIte]
        have hgood : IsGoodPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev1 :: xs) := by
          intro u
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h2
          simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add]
          exact Or.inl ⟨trivial, i + 1, by rw [concat_cons_succ, concat_get_of_lt hi, heq]⟩
        rw [(standardMonitor_eq_tt_iff _ _).mpr hgood]
        rfl
      · simp only [h2, ↓reduceIte]
        have hng : ¬ IsGoodPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev1 :: xs) := by
          intro hg
          have hv := hg (fun _ => .ev1)
          simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add] at hv
          rcases hv with ⟨_, i, hi⟩ | ⟨h13, _⟩
          · cases i with
            | zero => rw [concat_cons_zero] at hi; exact Event4.noConfusion hi
            | succ k =>
              rw [concat_cons_succ] at hi
              by_cases hlt : k < xs.length
              · rw [concat_get_of_lt hlt] at hi
                exact h2 (hi ▸ List.getElem_mem hlt)
              · rw [concat_get_of_le (Nat.le_of_not_lt hlt)] at hi
                exact Event4.noConfusion hi
          · exact Event4.noConfusion h13
        have hnb : ¬ IsBadPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev1 :: xs) := by
          intro hb
          apply hb (fun _ => .ev2)
          simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually, concat_cons_zero, suffix_apply, zero_add]
          exact Or.inl ⟨trivial, xs.length + 1,
            by rw [concat_cons_succ, concat_get_of_le (le_refl _)]⟩
        rw [(standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction)]
        rfl
    | ev2 =>
      change standardMonitor _ _ = ex3FigureMoore.output (ex3FigureMoore.evalFrom .neg xs)
      rw [ex3FigureMoore_evalFrom_neg]
      have hbad : IsBadPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev2 :: xs) := by
        intro u hsat
        simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
          Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, concat_cons_zero] at hsat
        rcases hsat with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Event4.noConfusion h
      rw [(standardMonitor_eq_ff_iff _ _).mpr hbad]
      rfl
    | ev4 =>
      change standardMonitor _ _ = ex3FigureMoore.output (ex3FigureMoore.evalFrom .neg xs)
      rw [ex3FigureMoore_evalFrom_neg]
      have hbad : IsBadPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev4 :: xs) := by
        intro u hsat
        simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
          Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, concat_cons_zero] at hsat
        rcases hsat with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Event4.noConfusion h
      rw [(standardMonitor_eq_ff_iff _ _).mpr hbad]
      rfl
    | ev3 =>
      change standardMonitor _ _ = ex3FigureMoore.output (ex3FigureMoore.evalFrom .expect4 xs)
      rw [ex3FigureMoore_evalFrom_expect4]
      by_cases hall4 : ∀ e ∈ xs, e = .ev4
      · have hite : (if ∀ e ∈ xs, e = .ev4 then Ex3State.expect4 else Ex3State.neg) = .expect4 :=
          ite_eq_left_iff.mpr fun h => False.elim (h hall4)
        rw [hite]
        have hng : ¬ IsGoodPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev3 :: xs) := by
          intro hg
          have hv := hg (fun _ => .ev1)
          simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, Formula.satisfiesEvent_next,
            Formula.satisfiesEvent_always, concat_cons_zero, suffix_concat_cons, suffix_apply,
            zero_add] at hv
          rcases hv with ⟨h31, _⟩ | ⟨_, h4⟩
          · exact Event4.noConfusion h31
          · have hxs := h4 xs.length
            rw [concat_get_of_le (le_refl _)] at hxs
            exact Event4.noConfusion hxs
        have hnb : ¬ IsBadPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev3 :: xs) := by
          intro hb
          apply hb (fun _ => .ev4)
          simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, Formula.satisfiesEvent_next,
            Formula.satisfiesEvent_always, concat_cons_zero, suffix_concat_cons, suffix_apply,
            zero_add]
          right
          refine ⟨trivial, fun i => ?_⟩
          by_cases hlt : i < xs.length
          · rw [concat_get_of_lt hlt]
            exact hall4 xs[i] (List.getElem_mem hlt)
          · rw [concat_get_of_le (Nat.le_of_not_lt hlt)]
        rw [(standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction)]
        rfl
      · have hite : (if ∀ e ∈ xs, e = .ev4 then Ex3State.expect4 else Ex3State.neg) = .neg :=
          ite_eq_right_iff.mpr fun h => False.elim (hall4 h)
        rw [hite]
        have hbad : IsBadPrefix (Formula.eventLanguage ex3FormulaRepaired) (.ev3 :: xs) := by
          intro u hsat
          simp only [ex3FormulaRepaired, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, Formula.satisfiesEvent_next,
            Formula.satisfiesEvent_always, concat_cons_zero, suffix_concat_cons, suffix_apply,
            zero_add] at hsat
          rcases hsat with ⟨h31, _⟩ | ⟨_, h4⟩
          · exact Event4.noConfusion h31
          · apply hall4
            intro e he
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
            have := h4 i
            rwa [concat_get_of_lt hi] at this
        rw [(standardMonitor_eq_ff_iff _ _).mpr hbad]
        rfl

/-- `ex3FormulaRepaired` is universally Pnueli–Zaks monitorable (`∈ ∀_PZ`). -/
theorem ex3FormulaRepaired_universallyPZ :
    IsUniversallyPZMonitorable (Formula.eventLanguage ex3FormulaRepaired) := by
  intro σ
  have hstd := ex3FigureMoore_output_eval
  cases hq : ex3FigureMoore.eval σ with
  | init =>
    refine ⟨[.ev2], ?_⟩
    rw [← standardMonitor_mem_decisiveSet_iff, ← Formula.standardEventMonitor_def, ← hstd,
      TauCeti.DFAO.eval_append, hq, TauCeti.DFAO.evalFrom_singleton]
    simp [ex3FigureMoore]
  | wait2 =>
    refine ⟨[.ev2], ?_⟩
    rw [← standardMonitor_mem_decisiveSet_iff, ← Formula.standardEventMonitor_def, ← hstd,
      TauCeti.DFAO.eval_append, hq, TauCeti.DFAO.evalFrom_singleton]
    simp [ex3FigureMoore]
  | pos =>
    refine ⟨[], ?_⟩
    rw [List.append_nil, ← standardMonitor_mem_decisiveSet_iff, ← Formula.standardEventMonitor_def,
      ← hstd, hq]
    simp [ex3FigureMoore]
  | neg =>
    refine ⟨[], ?_⟩
    rw [List.append_nil, ← standardMonitor_mem_decisiveSet_iff, ← Formula.standardEventMonitor_def,
      ← hstd, hq]
    simp [ex3FigureMoore]
  | expect4 =>
    refine ⟨[.ev1], ?_⟩
    rw [← standardMonitor_mem_decisiveSet_iff, ← Formula.standardEventMonitor_def, ← hstd,
      TauCeti.DFAO.eval_append, hq, TauCeti.DFAO.evalFrom_singleton]
    simp [ex3FigureMoore]

/-- The single-event property `□ ev₄` over `Event4` is a safety property. -/
theorem always_ev4_isSafety :
    IsSafetyProperty (Formula.eventLanguage (Formula.atom Event4.ev4).always) := by
  intro u hu
  simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_always,
    Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hu
  push Not at hu
  obtain ⟨k, hk⟩ := hu
  refine ⟨k + 1, fun v hv => ?_⟩
  simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_always,
    Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hv
  have hlt : k < (take u (k + 1)).length := by simp
  have hk_eq := hv k
  rw [concat_get_of_lt hlt, getElem_take] at hk_eq
  exact hk hk_eq

/-- The single-event property `◇ ev₂` over `Event4` is a co-safety property. -/
theorem eventually_ev2_isCoSafety :
    IsCoSafetyProperty (Formula.eventLanguage (Formula.atom Event4.ev2).eventually) := by
  intro u hu
  simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
    Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hu
  obtain ⟨k, hk⟩ := hu
  refine ⟨k + 1, fun v => ?_⟩
  simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
    Formula.satisfiesEvent_atom, suffix_apply, zero_add]
  refine ⟨k, ?_⟩
  have hlt : k < (take u (k + 1)).length := by simp
  rw [concat_get_of_lt hlt, getElem_take]
  exact hk

end Example3

end Papers.arxiv_2110_12585

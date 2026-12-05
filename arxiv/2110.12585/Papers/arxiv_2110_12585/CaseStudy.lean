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
# Nuclear-Facility Rover Case Study: Examples 5 and 6

This module formalizes the autonomous nuclear-inspection rover case study (Section 4.1,
Examples 5 and 6, Figures 7 and 8) of Ferrando and Cardoso (`arXiv:2110.12585v1`), parameterized by
an arbitrary positive number of inspection tanks `n : ℕ` (`0 < n`):

- **Example 5 (`ex:casestudy1`, Figure 7)**: property `φ₅ = □ ◇ inspect_tank_1` over the rover
  event alphabet `RoverEvent n`. We prove that `φ₅` is non-monitorable (`IsNonMonitorable`), so
  `φ₅.partialEventMonitor σ = .giveUp` on every finite trace `σ`, and the 1-state Moore machine
  `ex5Moore` transforms under both `toPartialMooreMonitor` and `toPartialMooreMonitorComputable` to
  the 1-state always-`giveUp` partial monitor (Figure 7b).
- **Example 6 (`ex:casestudy2`, Figure 8)**: property
  `φ₆ = radiation_low U ((radiation_high ∧ ◇ move_to_decontamination) ∨`
  `  (radiation_medium ∧ □ ◇ (inspect_tank_1 ∨ ... ∨ inspect_tank_n)))`
  and the 5-state Moore machine `ex6Moore` implementing Figure 8 (`fig:case-study-fsm1`,
  `fig:case-study-fsm2`). We prove:
  1. `ex6Moore n` (with total self-loop `* \ move_to_decontamination` on `highWait`) matches
     `(ex6Formula n).standardEventMonitor` on every finite trace `σ` whenever `0 < n`;
  2. `toPartialMooreMonitor (ex6Moore n)` and `toPartialMooreMonitorComputable (ex6Moore n)`
     coincide and match `(ex6Formula n).partialEventMonitor` on every finite trace `σ` with state
     outputs `init ↦ ?`, `highWait ↦ ?`, `pos ↦ ⊤`, `neg ↦ ⊥`, `medTrap ↦ χ`;
  3. **Discrepancy counterexample for Figure 8 (`README.md#formalization-notes` Item 2)**: in Figure
     8a/8b, the
     self-loop label on `highWait` lists `rad_low, rad_high, insp_t1, ..., insp_tn`, omitting
     `rad_medium`. Routing `(highWait, radMedium)` to *any* state `qMed ≠ .highWait` in `Ex6State`
     (`ex6MooreVariant n qMed`) falsifies both `(ex6Formula n).standardEventMonitor` and
     `(ex6Formula n).partialEventMonitor` (`ex6MooreVariant_counterexample_of_ne_highWait`),
     uniquely forcing `step .highWait .radMedium = .highWait`.
  4. Sharpness of `0 < n` (`ex6Formula_radMedium_bad_of_zero`).

## Main declarations

- `RoverEvent`: parameterized rover event alphabet (`radLow`, `radMedium`, `radHigh`,
  `moveToDecontamination`, `inspectTank (k : Fin n)`), equipped with `Fintype` and `Nonempty`.
- `ex5Formula`, `ex5Formula_isNonMonitorable`, `ex5Formula_partialEventMonitor`, `ex5Moore`,
  `ex5Moore_output_eval`, `ex5Moore_partial_eq_giveUp`: Example 5 (`□ ◇ inspect_tank_1`).
- `inspectAnyTank`, `ex6Formula`, `Ex6State`, `ex6Moore`, `ex6MooreVariant`,
  `ex6Moore_output_eval`, `ex6PartialMoore_output_eval`, `ex6PartialMoore_computable_eq`,
  `ex6PartialMoore_outputs`, `ex6Formula_ugly_of_medTrap`, `ex6Formula_radMedium_bad_of_zero`,
  `ex6MooreVariant_counterexample_of_ne_highWait`: Example 6 and Figure 8.

## Source correspondence

- `fmas-monitorability.tex`, Section 4.1 (`\label{sec:example}`):
  - Example 5 (`\label{ex:casestudy1}`, `\label{fig:simple}`, `\label{fig:simple1}`,
    `\label{fig:simple2}`, Figure 7): `RoverEvent`, `ex5Formula`, `ex5Formula_isNonMonitorable`,
    `ex5Formula_partialEventMonitor`, `ex5Moore`, `ex5Moore_output_eval`,
    `ex5Moore_partial_eq_giveUp`.
  - Example 6 (`\label{ex:casestudy2}`, `\label{fig:notsimple}`,
    `\label{fig:case-study-fsm1}`, `\label{fig:case-study-fsm2}`, Figure 8): `inspectAnyTank`,
    `ex6Formula`, `Ex6State`, `ex6Moore`, `ex6MooreVariant`, `ex6Moore_output_eval`,
    `ex6PartialMoore_output_eval`, `ex6PartialMoore_computable_eq`, `ex6PartialMoore_outputs`,
    `ex6Formula_ugly_of_medTrap`, `ex6Formula_radMedium_bad_of_zero`,
    `ex6MooreVariant_counterexample_of_ne_highWait`.

-/

@[expose] public section

namespace Papers.arxiv_2110_12585

open LTL

/-! ### Rover alphabet for `n` inspection tanks -/

/-- Observable events of the nuclear-facility inspection rover with `n` tanks. -/
inductive RoverEvent (n : ℕ) : Type where
  /-- Low radiation level detected (`radiation_low`). -/
  | radLow : RoverEvent n
  /-- Medium radiation level detected (`radiation_medium`). -/
  | radMedium : RoverEvent n
  /-- High radiation level detected (`radiation_high`). -/
  | radHigh : RoverEvent n
  /-- Command to move to decontamination zone (`move_to_decontamination`). -/
  | moveToDecontamination : RoverEvent n
  /-- Inspection of tank `k` (`0 ≤ k < n`). -/
  | inspectTank : Fin n → RoverEvent n
  deriving DecidableEq, Repr

/-- `RoverEvent n` is nonempty for every `n`, witnessed by `RoverEvent.radLow`. -/
instance instNonemptyRoverEvent (n : ℕ) : Nonempty (RoverEvent n) := ⟨.radLow⟩

/-- Finite enumeration of `RoverEvent n` (`4 + n` events). -/
instance instFintypeRoverEvent (n : ℕ) : Fintype (RoverEvent n) where
  elems := insert .radLow <| insert .radMedium <| insert .radHigh <|
    insert .moveToDecontamination (Finset.univ.image RoverEvent.inspectTank)
  complete x := by
    cases x with
    | inspectTank k => simp
    | _ => simp

/-! ### Example 5: `□ ◇ inspect_tank_1` is non-monitorable -/

section Example5

/-- Liveness property `□ ◇ inspect_tank_1` over `RoverEvent n` for `0 < n`. -/
def ex5Formula (n : ℕ) (hn : 0 < n) : Formula (RoverEvent n) :=
  (Formula.atom (.inspectTank ⟨0, hn⟩)).eventually.always

/-- For every `n > 0`, `ex5Formula n hn` is non-monitorable (`IsNonMonitorable`). -/
theorem ex5Formula_isNonMonitorable (n : ℕ) (hn : 0 < n) :
    IsNonMonitorable (Formula.eventLanguage (ex5Formula n hn)) := by
  intro σ ⟨τ, hdec⟩
  rcases hdec with hgood | hbad
  · have hv := hgood (fun _ => .radLow)
    rw [ex5Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_def,
      Formula.satisfies_always_eventually] at hv
    obtain ⟨j, hj, hj_insp⟩ := hv (σ ++ τ).length
    simp only [Formula.satisfies_atom, suffix_apply, zero_add] at hj_insp
    rw [concat_get_of_le hj] at hj_insp
    exact absurd hj_insp (by intro h; cases h)
  · apply hbad (fun _ => .inspectTank ⟨0, hn⟩)
    rw [ex5Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_def,
      Formula.satisfies_always_eventually]
    intro i
    refine ⟨max i (σ ++ τ).length, le_max_left _ _, ?_⟩
    simp only [Formula.satisfies_atom, suffix_apply, zero_add]
    rw [concat_get_of_le (le_max_right _ _)]

/-- Consequently, `ex5Formula n hn` evaluates to `.giveUp` (`χ`) on every finite trace `σ`. -/
theorem ex5Formula_partialEventMonitor (n : ℕ) (hn : 0 < n) (σ : List (RoverEvent n)) :
    Formula.partialEventMonitor (ex5Formula n hn) σ = .giveUp := by
  rw [Formula.partialEventMonitor_def, partialMonitor_eq_giveUp_iff]
  exact ex5Formula_isNonMonitorable n hn σ

/-- One-state three-valued Moore machine outputting `.unknown` on every trace over `RoverEvent n`.
-/
def ex5Moore (n : ℕ) : TauCeti.DFAO (RoverEvent n) Unit MonitorVerdict3 where
  step _ _ := ()
  start := ()
  output _ := .unknown

/-- `ex5Moore n` matches `Formula.standardEventMonitor (ex5Formula n hn)` on every finite trace
`σ`. -/
theorem ex5Moore_output_eval (n : ℕ) (hn : 0 < n) (σ : List (RoverEvent n)) :
    (ex5Moore n).output ((ex5Moore n).eval σ) =
      Formula.standardEventMonitor (ex5Formula n hn) σ := by
  have h1 : (ex5Moore n).output ((ex5Moore n).eval σ) = .unknown := by
    rw [TauCeti.DFAO.eval_eq_evalFrom]
    induction σ with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [h1, Formula.standardEventMonitor_def]
  symm
  rw [standardMonitor_eq_unknown_iff]
  intro hdec
  exact ex5Formula_isNonMonitorable n hn σ hdec.isMonitorableAt

/-- Applying `toPartialMooreMonitor` to `ex5Moore n` turns its single state into `.giveUp` (`χ`),
matching `(ex5Formula n hn).partialEventMonitor` on every finite trace `σ`. -/
theorem ex5Moore_partial_eq_giveUp (n : ℕ) (hn : 0 < n) (σ : List (RoverEvent n)) :
    (toPartialMooreMonitor (ex5Moore n)).output ((toPartialMooreMonitor (ex5Moore n)).eval σ) =
      .giveUp := by
  rw [toPartialMooreMonitor_output_eval_eq_partialMonitor (ex5Moore n)
    (Formula.eventLanguage (ex5Formula n hn)) (ex5Moore_output_eval n hn) σ]
  exact ex5Formula_partialEventMonitor n hn σ

end Example5

/-! ### Example 6: Multi-level radiation rover specification -/

section Example6

/-- Disjunction `inspect_tank_1 ∨ ... ∨ inspect_tank_n` over all `k : Fin n`. -/
def inspectAnyTank (n : ℕ) : Formula (RoverEvent n) :=
  Formula.disjList ((List.finRange n).map fun k => Formula.atom (.inspectTank k))

private lemma satisfiesEvent_inspectAnyTank_iff (n : ℕ) (u : ℕ → RoverEvent n) :
    Formula.SatisfiesEvent u (inspectAnyTank n) ↔ ∃ k : Fin n, u 0 = .inspectTank k := by
  rw [inspectAnyTank, Formula.satisfiesEvent_def, Formula.satisfies_disjList]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hsat⟩
    exact ⟨k, hsat⟩
  · rintro ⟨k, hk⟩
    exact ⟨Formula.atom (.inspectTank k), ⟨k, rfl⟩, hk⟩

/-- Multi-level radiation rover LTL specification over `RoverEvent n`:
`radLow U ((radHigh ∧ ◇ moveToDecontamination) ∨ (radMedium ∧ □ ◇ inspectAnyTank n))`. -/
def ex6Formula (n : ℕ) : Formula (RoverEvent n) :=
  (Formula.atom .radLow).untilOp
    (((Formula.atom .radHigh).and (Formula.atom .moveToDecontamination).eventually).or
     ((Formula.atom .radMedium).and (inspectAnyTank n).eventually.always))

/-- States of the five-state Moore machine for `ex6Formula`. -/
inductive Ex6State : Type where
  /-- Initial inconclusive state (`?`), staying in `init` on `radLow`. -/
  | init : Ex6State
  /-- Left branch after `radHigh`: waiting for `moveToDecontamination` (`?`). -/
  | highWait : Ex6State
  /-- Positive absorbing state (`⊤`) after observing `moveToDecontamination` in `highWait`. -/
  | pos : Ex6State
  /-- Negative absorbing state (`⊥`) upon observing a disallowed event in `init`. -/
  | neg : Ex6State
  /-- Right branch after `radMedium`: permanently inconclusive dead-end state. -/
  | medTrap : Ex6State
  deriving DecidableEq, Repr

/-- Finite enumeration of `Ex6State`. -/
instance instFintypeEx6State : Fintype Ex6State where
  elems := {.init, .highWait, .pos, .neg, .medTrap}
  complete x := by cases x <;> simp

/-- Five-state three-valued Moore machine for `ex6Formula n` parameterized by the target state
`qMed : Ex6State` of the `(highWait, radMedium)` transition. -/
def ex6MooreVariant (n : ℕ) (qMed : Ex6State) :
    TauCeti.DFAO (RoverEvent n) Ex6State MonitorVerdict3 where
  step
    | .init, .radLow => .init
    | .init, .radHigh => .highWait
    | .init, .radMedium => .medTrap
    | .init, .moveToDecontamination => .neg
    | .init, .inspectTank _ => .neg
    | .highWait, .moveToDecontamination => .pos
    | .highWait, .radMedium => qMed
    | .highWait, _ => .highWait
    | .pos, _ => .pos
    | .neg, _ => .neg
    | .medTrap, _ => .medTrap
  start := .init
  output
    | .init => .unknown
    | .highWait => .unknown
    | .pos => .tt
    | .neg => .ff
    | .medTrap => .unknown

/-- Repaired five-state three-valued Moore machine for `ex6Formula n` with total self-loop
`step .highWait .radMedium = .highWait`. -/
def ex6Moore (n : ℕ) : TauCeti.DFAO (RoverEvent n) Ex6State MonitorVerdict3 :=
  ex6MooreVariant n .highWait

/-- Definitional unfolding of `Papers.arxiv_2110_12585.ex6Moore`. -/
lemma ex6Moore_def (n : ℕ) : ex6Moore n = ex6MooreVariant n .highWait := rfl

private lemma ex6Moore_evalFrom_pos (n : ℕ) (σ : List (RoverEvent n)) :
    (ex6Moore n).evalFrom .pos σ = .pos := by
  induction σ with
  | nil => exact (ex6Moore n).evalFrom_nil .pos
  | cons a xs ih => rw [(ex6Moore n).evalFrom_cons]; exact ih

private lemma ex6Moore_evalFrom_neg (n : ℕ) (σ : List (RoverEvent n)) :
    (ex6Moore n).evalFrom .neg σ = .neg := by
  induction σ with
  | nil => exact (ex6Moore n).evalFrom_nil .neg
  | cons a xs ih => rw [(ex6Moore n).evalFrom_cons]; exact ih

private lemma ex6Moore_evalFrom_medTrap (n : ℕ) (σ : List (RoverEvent n)) :
    (ex6Moore n).evalFrom .medTrap σ = .medTrap := by
  induction σ with
  | nil => exact (ex6Moore n).evalFrom_nil .medTrap
  | cons a xs ih => rw [(ex6Moore n).evalFrom_cons]; exact ih

private lemma ex6Moore_evalFrom_highWait (n : ℕ) (σ : List (RoverEvent n)) :
    (ex6Moore n).evalFrom .highWait σ =
      if RoverEvent.moveToDecontamination ∈ σ then .pos else .highWait := by
  induction σ with
  | nil => simp
  | cons a xs ih =>
    rw [(ex6Moore n).evalFrom_cons]
    cases a with
    | moveToDecontamination =>
      change (ex6Moore n).evalFrom .pos xs = _
      rw [ex6Moore_evalFrom_pos]; simp
    | radLow =>
      change (ex6Moore n).evalFrom .highWait xs = _
      rw [ih]; simp
    | radMedium =>
      change (ex6Moore n).evalFrom .highWait xs = _
      rw [ih]; simp
    | radHigh =>
      change (ex6Moore n).evalFrom .highWait xs = _
      rw [ih]; simp
    | inspectTank k =>
      change (ex6Moore n).evalFrom .highWait xs = _
      rw [ih]; simp

/-- Prepending `radLow` preserves membership in `Formula.eventLanguage (ex6Formula n)`. -/
private lemma ex6Formula_satisfies_cons_radLow {n : ℕ} (σ : List (RoverEvent n))
    (u : ℕ → RoverEvent n) :
    concat (.radLow :: σ) u ∈ Formula.eventLanguage (ex6Formula n) ↔
      concat σ u ∈ Formula.eventLanguage (ex6Formula n) := by
  rw [Formula.mem_eventLanguage_iff, Formula.mem_eventLanguage_iff, ex6Formula,
    Formula.satisfiesEvent_def, Formula.satisfies_untilOp_iff_or_next]
  simp only [Formula.satisfies_or, Formula.satisfies_and, Formula.satisfies_atom,
    Formula.satisfies_next, concat_cons_zero, suffix_concat_cons]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨_, hnext⟩)
    · exact absurd h (by intro h; cases h)
    · exact absurd h (by intro h; cases h)
    · exact hnext
  · intro hu
    exact Or.inr ⟨trivial, hu⟩

/-- Every finite trace starting with `radMedium` is an ugly prefix for `ex6Formula n` when `0 < n`.
-/
theorem ex6Formula_ugly_of_medTrap {n : ℕ} (hn : 0 < n) (xs : List (RoverEvent n)) :
    IsUglyPrefix (Formula.eventLanguage (ex6Formula n)) (.radMedium :: xs) := by
  rintro ⟨τ, hdec⟩
  rcases hdec with hgood | hbad
  · have hv := hgood (fun _ => .radLow)
    simp only [ex6Formula, List.cons_append, Formula.mem_eventLanguage_iff,
      Formula.satisfiesEvent_untilOp, Formula.satisfiesEvent_or, Formula.satisfiesEvent_and,
      Formula.satisfiesEvent_atom] at hv
    obtain ⟨i, hi_rhs, hi_low⟩ := hv
    cases i with
    | zero =>
      rw [suffix_zero, concat_cons_zero] at hi_rhs
      rcases hi_rhs with ⟨hmed_high, _⟩ | ⟨_, hgf⟩
      · exact absurd hmed_high (by intro h; cases h)
      · rw [Formula.satisfiesEvent_def, Formula.satisfies_always_eventually] at hgf
        obtain ⟨j, hj, hinsp⟩ := hgf (RoverEvent.radMedium :: (xs ++ τ)).length
        rw [← Formula.satisfiesEvent_def, satisfiesEvent_inspectAnyTank_iff] at hinsp
        obtain ⟨k, hk⟩ := hinsp
        rw [suffix_apply, zero_add, concat_get_of_le hj] at hk
        exact absurd hk (by intro h; cases h)
    | succ m =>
      have h0 := hi_low 0 (Nat.zero_lt_succ m)
      rw [suffix_zero, concat_cons_zero] at h0
      exact absurd h0 (by intro h; cases h)
  · apply hbad (fun _ => .inspectTank ⟨0, hn⟩)
    simp only [ex6Formula, List.cons_append, Formula.mem_eventLanguage_iff,
      Formula.satisfiesEvent_untilOp, Formula.satisfiesEvent_or, Formula.satisfiesEvent_and,
      Formula.satisfiesEvent_atom]
    refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    rw [suffix_zero, concat_cons_zero]
    right
    refine ⟨rfl, ?_⟩
    rw [Formula.satisfiesEvent_def, Formula.satisfies_always_eventually]
    intro i
    refine ⟨max i (RoverEvent.radMedium :: (xs ++ τ)).length, le_max_left _ _, ?_⟩
    rw [← Formula.satisfiesEvent_def, satisfiesEvent_inspectAnyTank_iff]
    refine ⟨⟨0, hn⟩, ?_⟩
    rw [suffix_apply, zero_add, concat_get_of_le (le_max_right _ _)]

/-- When `n = 0`, no inspection tanks exist, so `inspectAnyTank 0` is unsatisfiable and
`[.radMedium]` becomes a bad prefix rather than an ugly prefix; hence `0 < n` is sharp. -/
theorem ex6Formula_radMedium_bad_of_zero :
    IsBadPrefix (Formula.eventLanguage (ex6Formula 0)) [.radMedium] := by
  intro u hsat
  simp only [ex6Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_untilOp,
    Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom] at hsat
  obtain ⟨i, hi_rhs, hi_low⟩ := hsat
  cases i with
  | zero =>
    rw [suffix_zero, concat_cons_zero] at hi_rhs
    rcases hi_rhs with ⟨h, _⟩ | ⟨_, hgf⟩
    · exact absurd h (by intro h; cases h)
    · rw [Formula.satisfiesEvent_def, Formula.satisfies_always_eventually] at hgf
      obtain ⟨j, _, hinsp⟩ := hgf 0
      rw [← Formula.satisfiesEvent_def, satisfiesEvent_inspectAnyTank_iff] at hinsp
      obtain ⟨k, _⟩ := hinsp
      exact Fin.elim0 k
  | succ m =>
    have h0 := hi_low 0 (Nat.zero_lt_succ m)
    rw [suffix_zero, concat_cons_zero] at h0
    exact absurd h0 (by intro h; cases h)

/-- Helper: any trace starting with an event other than `radLow`, `radHigh`, or `radMedium` is a
bad prefix for `ex6Formula n`. -/
private lemma ex6Formula_bad_of_head_other {n : ℕ} {a : RoverEvent n}
    (ha_low : a ≠ .radLow) (ha_high : a ≠ .radHigh) (ha_med : a ≠ .radMedium)
    (xs : List (RoverEvent n)) :
    IsBadPrefix (Formula.eventLanguage (ex6Formula n)) (a :: xs) := by
  intro u hsat
  simp only [ex6Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_untilOp,
    Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom] at hsat
  obtain ⟨i, hi_rhs, hi_low⟩ := hsat
  cases i with
  | zero =>
    rw [suffix_zero, concat_cons_zero] at hi_rhs
    rcases hi_rhs with ⟨h, _⟩ | ⟨h, _⟩
    · exact ha_high h
    · exact ha_med h
  | succ m =>
    have h0 := hi_low 0 (Nat.zero_lt_succ m)
    rw [suffix_zero, concat_cons_zero] at h0
    exact ha_low h0

/-- The five-state Moore machine `ex6Moore n` implements
`Formula.standardEventMonitor (ex6Formula n)` on every finite trace `σ` whenever `0 < n`. -/
theorem ex6Moore_output_eval {n : ℕ} (hn : 0 < n) (σ : List (RoverEvent n)) :
    (ex6Moore n).output ((ex6Moore n).eval σ) = Formula.standardEventMonitor (ex6Formula n) σ := by
  symm
  rw [Formula.standardEventMonitor_def]
  induction σ with
  | nil =>
    have hng : ¬ IsGoodPrefix (Formula.eventLanguage (ex6Formula n)) [] := by
      intro hg
      have hv := hg (fun _ => .moveToDecontamination)
      simp only [concat_nil, ex6Formula, Formula.mem_eventLanguage_iff,
        Formula.satisfiesEvent_untilOp, Formula.satisfiesEvent_or, Formula.satisfiesEvent_and,
        Formula.satisfiesEvent_atom] at hv
      obtain ⟨i, hi_rhs, hi_low⟩ := hv
      cases i with
      | zero =>
        rw [suffix_zero] at hi_rhs
        rcases hi_rhs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by intro h; cases h)
      | succ m =>
        have h0 := hi_low 0 (Nat.zero_lt_succ m)
        rw [suffix_zero] at h0
        exact absurd h0 (by intro h; cases h)
    have hnb : ¬ IsBadPrefix (Formula.eventLanguage (ex6Formula n)) [] := by
      intro hb
      apply hb (concat [.radHigh, .moveToDecontamination] (fun _ => .radLow))
      simp only [concat_nil, ex6Formula, Formula.mem_eventLanguage_iff,
        Formula.satisfiesEvent_untilOp, Formula.satisfiesEvent_or, Formula.satisfiesEvent_and,
        Formula.satisfiesEvent_atom, Formula.satisfiesEvent_eventually]
      refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      rw [suffix_zero, concat_cons_zero]
      exact Or.inl ⟨rfl, 1, by simp⟩
    rw [(standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction),
      TauCeti.DFAO.eval_nil]
    rfl
  | cons a xs ih =>
    cases a with
    | radLow =>
      have hgood_iff : IsGoodPrefix (Formula.eventLanguage (ex6Formula n)) (.radLow :: xs) ↔
          IsGoodPrefix (Formula.eventLanguage (ex6Formula n)) xs := by
        simp only [isGoodPrefix_def, ex6Formula_satisfies_cons_radLow]
      have hbad_iff : IsBadPrefix (Formula.eventLanguage (ex6Formula n)) (.radLow :: xs) ↔
          IsBadPrefix (Formula.eventLanguage (ex6Formula n)) xs := by
        simp only [isBadPrefix_def, ex6Formula_satisfies_cons_radLow]
      have hstd_eq : standardMonitor (Formula.eventLanguage (ex6Formula n)) (.radLow :: xs) =
          standardMonitor (Formula.eventLanguage (ex6Formula n)) xs := by
        by_cases hg : IsGoodPrefix (Formula.eventLanguage (ex6Formula n)) xs
        · have hg' : IsGoodPrefix (Formula.eventLanguage (ex6Formula n)) (.radLow :: xs) :=
            hgood_iff.mpr hg
          rw [(standardMonitor_eq_tt_iff _ _).mpr hg', (standardMonitor_eq_tt_iff _ _).mpr hg]
        · by_cases hb : IsBadPrefix (Formula.eventLanguage (ex6Formula n)) xs
          · have hb' : IsBadPrefix (Formula.eventLanguage (ex6Formula n)) (.radLow :: xs) :=
              hbad_iff.mpr hb
            rw [(standardMonitor_eq_ff_iff _ _).mpr hb', (standardMonitor_eq_ff_iff _ _).mpr hb]
          · have hnd : ¬ IsDecisivePrefix (Formula.eventLanguage (ex6Formula n)) xs := by
              rintro (h | h) <;> contradiction
            have hnd' :
                ¬ IsDecisivePrefix (Formula.eventLanguage (ex6Formula n)) (.radLow :: xs) := by
              rintro (h | h)
              · exact hg (hgood_iff.mp h)
              · exact hb (hbad_iff.mp h)
            rw [(standardMonitor_eq_unknown_iff _ _).mpr hnd',
              (standardMonitor_eq_unknown_iff _ _).mpr hnd]
      rw [hstd_eq, ih, TauCeti.DFAO.eval_cons]
      have hst : (ex6Moore n).step (ex6Moore n).start .radLow = (ex6Moore n).start := rfl
      rw [hst, ← TauCeti.DFAO.eval_eq_evalFrom]
    | radHigh =>
      rw [TauCeti.DFAO.eval_cons]
      change standardMonitor _ _ = (ex6Moore n).output ((ex6Moore n).evalFrom .highWait xs)
      rw [ex6Moore_evalFrom_highWait]
      by_cases hmv : RoverEvent.moveToDecontamination ∈ xs
      · simp only [hmv, ↓reduceIte]
        have hgood : IsGoodPrefix (Formula.eventLanguage (ex6Formula n)) (.radHigh :: xs) := by
          intro u
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmv
          simp only [ex6Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_untilOp,
            Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually]
          refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
          rw [suffix_zero, concat_cons_zero]
          refine Or.inl ⟨rfl, i + 1, ?_⟩
          rw [suffix_apply, zero_add, concat_cons_succ, concat_get_of_lt hi, heq]
        rw [(standardMonitor_eq_tt_iff _ _).mpr hgood]
        rfl
      · simp only [hmv, ↓reduceIte]
        have hng : ¬ IsGoodPrefix (Formula.eventLanguage (ex6Formula n)) (.radHigh :: xs) := by
          intro hg
          have hv := hg (fun _ => .radLow)
          simp only [ex6Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_untilOp,
            Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually] at hv
          obtain ⟨i, hi_rhs, hi_low⟩ := hv
          cases i with
          | zero =>
            rw [suffix_zero, concat_cons_zero] at hi_rhs
            rcases hi_rhs with ⟨_, k, hk⟩ | ⟨h, _⟩
            · cases k with
              | zero =>
                rw [suffix_zero, concat_cons_zero] at hk
                exact absurd hk (by intro h; cases h)
              | succ m =>
                rw [suffix_apply, zero_add, concat_cons_succ] at hk
                by_cases hlt : m < xs.length
                · rw [concat_get_of_lt hlt] at hk
                  exact hmv (hk ▸ List.getElem_mem hlt)
                · rw [concat_get_of_le (Nat.le_of_not_lt hlt)] at hk
                  exact absurd hk (by intro h; cases h)
            · exact absurd h (by intro h; cases h)
          | succ m =>
            have h0 := hi_low 0 (Nat.zero_lt_succ m)
            rw [suffix_zero, concat_cons_zero] at h0
            exact absurd h0 (by intro h; cases h)
        have hnb : ¬ IsBadPrefix (Formula.eventLanguage (ex6Formula n)) (.radHigh :: xs) := by
          intro hb
          apply hb (fun _ => .moveToDecontamination)
          simp only [ex6Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_untilOp,
            Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually]
          refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
          rw [suffix_zero, concat_cons_zero]
          refine Or.inl ⟨rfl, xs.length + 1, ?_⟩
          rw [suffix_apply, zero_add, concat_cons_succ, concat_get_of_le (le_refl _)]
        rw [(standardMonitor_eq_unknown_iff _ _).mpr (by rintro (h | h) <;> contradiction)]
        rfl
    | radMedium =>
      rw [TauCeti.DFAO.eval_cons]
      change standardMonitor _ _ = (ex6Moore n).output ((ex6Moore n).evalFrom .medTrap xs)
      rw [ex6Moore_evalFrom_medTrap]
      have hugly := ex6Formula_ugly_of_medTrap hn xs
      have hndec : ¬ IsDecisivePrefix (Formula.eventLanguage (ex6Formula n)) (.radMedium :: xs) :=
        fun hdec => hugly hdec.isMonitorableAt
      rw [(standardMonitor_eq_unknown_iff _ _).mpr hndec]
      rfl
    | moveToDecontamination =>
      rw [TauCeti.DFAO.eval_cons]
      change standardMonitor _ _ = (ex6Moore n).output ((ex6Moore n).evalFrom .neg xs)
      rw [ex6Moore_evalFrom_neg]
      have hbad := ex6Formula_bad_of_head_other (a := .moveToDecontamination)
        (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) xs
      rw [(standardMonitor_eq_ff_iff _ _).mpr hbad]
      rfl
    | inspectTank k =>
      rw [TauCeti.DFAO.eval_cons]
      change standardMonitor _ _ = (ex6Moore n).output ((ex6Moore n).evalFrom .neg xs)
      rw [ex6Moore_evalFrom_neg]
      have hbad := ex6Formula_bad_of_head_other (a := .inspectTank k)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) xs
      rw [(standardMonitor_eq_ff_iff _ _).mpr hbad]
      rfl

/-- Applying `toPartialMooreMonitor` to `ex6Moore n` yields the exact four-valued partial monitor
for `ex6Formula n` when `0 < n`. -/
theorem ex6PartialMoore_output_eval {n : ℕ} (hn : 0 < n) (σ : List (RoverEvent n)) :
    (toPartialMooreMonitor (ex6Moore n)).output ((toPartialMooreMonitor (ex6Moore n)).eval σ) =
      Formula.partialEventMonitor (ex6Formula n) σ :=
  toPartialMooreMonitor_output_eval_eq_partialMonitor (ex6Moore n)
    (Formula.eventLanguage (ex6Formula n)) (ex6Moore_output_eval hn) σ

/-- Computable backward-reachability conversion on `ex6Moore n` coincides with
`toPartialMooreMonitor (ex6Moore n)`. -/
theorem ex6PartialMoore_computable_eq (n : ℕ) :
    toPartialMooreMonitorComputable (ex6Moore n) = toPartialMooreMonitor (ex6Moore n) :=
  toPartialMooreMonitorComputable_eq (ex6Moore n)

/-- State-by-state output table of `toPartialMooreMonitor (ex6Moore n)` for any `n > 0`:
`init ↦ ?`, `highWait ↦ ?`, `pos ↦ ⊤`, `neg ↦ ⊥`, and `medTrap ↦ χ`. -/
theorem ex6PartialMoore_outputs {n : ℕ} (hn : 0 < n) :
    (toPartialMooreMonitor (ex6Moore n)).output .init = .unknown ∧
    (toPartialMooreMonitor (ex6Moore n)).output .highWait = .unknown ∧
    (toPartialMooreMonitor (ex6Moore n)).output .pos = .tt ∧
    (toPartialMooreMonitor (ex6Moore n)).output .neg = .ff ∧
    (toPartialMooreMonitor (ex6Moore n)).output .medTrap = .giveUp := by
  have heval : ∀ σ, (toPartialMooreMonitor (ex6Moore n)).eval σ = (ex6Moore n).eval σ :=
    fun σ => by rw [toPartialMooreMonitor_def, TauCeti.DFAO.eval_classifyByReachability]
  have h1 : (toPartialMooreMonitor (ex6Moore n)).output .init =
      Formula.partialEventMonitor (ex6Formula n) [] := by
    have h := ex6PartialMoore_output_eval hn []
    rw [heval, TauCeti.DFAO.eval_nil] at h
    exact h
  have h2 : (toPartialMooreMonitor (ex6Moore n)).output .highWait =
      Formula.partialEventMonitor (ex6Formula n) [.radHigh] := by
    have h := ex6PartialMoore_output_eval hn [.radHigh]
    rw [heval, TauCeti.DFAO.eval_singleton] at h
    exact h
  have h3 : (toPartialMooreMonitor (ex6Moore n)).output .pos =
      Formula.partialEventMonitor (ex6Formula n) [.radHigh, .moveToDecontamination] := by
    have h := ex6PartialMoore_output_eval hn [.radHigh, .moveToDecontamination]
    rw [heval, TauCeti.DFAO.eval_cons] at h
    have hst : (ex6Moore n).evalFrom ((ex6Moore n).step (ex6Moore n).start .radHigh)
        [.moveToDecontamination] = .pos := by
      rw [TauCeti.DFAO.evalFrom_singleton]; rfl
    rwa [hst] at h
  have h4 : (toPartialMooreMonitor (ex6Moore n)).output .neg =
      Formula.partialEventMonitor (ex6Formula n) [.moveToDecontamination] := by
    have h := ex6PartialMoore_output_eval hn [.moveToDecontamination]
    rw [heval, TauCeti.DFAO.eval_singleton] at h
    exact h
  have h5 : (toPartialMooreMonitor (ex6Moore n)).output .medTrap =
      Formula.partialEventMonitor (ex6Formula n) [.radMedium] := by
    have h := ex6PartialMoore_output_eval hn [.radMedium]
    rw [heval, TauCeti.DFAO.eval_singleton] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Formula.partialEventMonitor_def, partialMonitor_eq_unknown_iff]
    refine ⟨?_, [.moveToDecontamination], Or.inr ?_⟩
    · intro hdec
      have hstd := ex6Moore_output_eval hn []
      rw [Formula.standardEventMonitor_def, TauCeti.DFAO.eval_nil] at hstd
      exact ((standardMonitor_eq_unknown_iff _ _).mp hstd.symm) hdec
    · simpa using ex6Formula_bad_of_head_other (a := .moveToDecontamination)
        (n := n) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) []
  · rw [h2, Formula.partialEventMonitor_def, partialMonitor_eq_unknown_iff]
    refine ⟨?_, [.moveToDecontamination], Or.inl ?_⟩
    · intro hdec
      have hstd := ex6Moore_output_eval hn [.radHigh]
      rw [Formula.standardEventMonitor_def, TauCeti.DFAO.eval_singleton] at hstd
      exact ((standardMonitor_eq_unknown_iff _ _).mp hstd.symm) hdec
    · intro u
      simp only [ex6Formula, List.singleton_append, Formula.mem_eventLanguage_iff,
        Formula.satisfiesEvent_untilOp, Formula.satisfiesEvent_or, Formula.satisfiesEvent_and,
        Formula.satisfiesEvent_atom, Formula.satisfiesEvent_eventually]
      refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      rw [suffix_zero, concat_cons_zero]
      exact Or.inl ⟨rfl, 1, by simp⟩
  · rw [h3, Formula.partialEventMonitor_def, partialMonitor_eq_tt_iff]
    intro u
    simp only [ex6Formula, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_untilOp,
      Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
      Formula.satisfiesEvent_eventually]
    refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    rw [suffix_zero, concat_cons_zero]
    exact Or.inl ⟨rfl, 1, by simp⟩
  · rw [h4, Formula.partialEventMonitor_def, partialMonitor_eq_ff_iff]
    exact ex6Formula_bad_of_head_other (a := .moveToDecontamination)
      (n := n) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) []
  · rw [h5, Formula.partialEventMonitor_def, partialMonitor_eq_giveUp_iff]
    exact ex6Formula_ugly_of_medTrap hn []

/-- Counterexample and uniqueness theorem for the omitted `(highWait, radMedium)` transition label:
for every `n > 0` and every target state `qMed ≠ .highWait` in `Ex6State`, `ex6MooreVariant n qMed`
disagrees with `(ex6Formula n).standardEventMonitor` and its reachability partial monitor disagrees
with `(ex6Formula n).partialEventMonitor` on a concrete trace (`[.radHigh, .radMedium]` or
`[.radHigh, .radMedium, .moveToDecontamination]`). -/
theorem ex6MooreVariant_counterexample_of_ne_highWait {n : ℕ} (hn : 0 < n) {qMed : Ex6State}
    (hq : qMed ≠ .highWait) :
    (∃ σ : List (RoverEvent n),
      (ex6MooreVariant n qMed).output ((ex6MooreVariant n qMed).eval σ) ≠
        Formula.standardEventMonitor (ex6Formula n) σ) ∧
    (∃ σ : List (RoverEvent n),
      (toPartialMooreMonitor (ex6MooreVariant n qMed)).output
          ((toPartialMooreMonitor (ex6MooreVariant n qMed)).eval σ) ≠
        Formula.partialEventMonitor (ex6Formula n) σ) := by
  classical
  have hstd_hm :
      Formula.standardEventMonitor (ex6Formula n) [.radHigh, .radMedium] = .unknown := by
    rw [← ex6Moore_output_eval hn [.radHigh, .radMedium], TauCeti.DFAO.eval_cons,
      TauCeti.DFAO.evalFrom_singleton]
    rfl
  have hstd_hmd : Formula.standardEventMonitor (ex6Formula n)
      [.radHigh, .radMedium, .moveToDecontamination] = .tt := by
    rw [← ex6Moore_output_eval hn [.radHigh, .radMedium, .moveToDecontamination],
      TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_singleton]
    rfl
  have hpart_hm :
      Formula.partialEventMonitor (ex6Formula n) [.radHigh, .radMedium] = .unknown := by
    rw [← ex6PartialMoore_output_eval hn [.radHigh, .radMedium],
      toPartialMooreMonitor_def, TauCeti.DFAO.eval_classifyByReachability,
      TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_singleton]
    exact (ex6PartialMoore_outputs hn).2.1
  have hpart_hmd : Formula.partialEventMonitor (ex6Formula n)
      [.radHigh, .radMedium, .moveToDecontamination] = .tt := by
    rw [← ex6PartialMoore_output_eval hn [.radHigh, .radMedium, .moveToDecontamination],
      toPartialMooreMonitor_def, TauCeti.DFAO.eval_classifyByReachability,
      TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_singleton]
    exact (ex6PartialMoore_outputs hn).2.2.1
  have heval2 : (ex6MooreVariant n qMed).eval [.radHigh, .radMedium] = qMed := by
    rw [TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_singleton]
    rfl
  have heval3 : (ex6MooreVariant n qMed).eval [.radHigh, .radMedium, .moveToDecontamination] =
      (ex6MooreVariant n qMed).step qMed .moveToDecontamination := by
    rw [TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_singleton]
    rfl
  cases qMed with
  | highWait => exact False.elim (hq rfl)
  | pos =>
    refine ⟨⟨[.radHigh, .radMedium], ?_⟩, ⟨[.radHigh, .radMedium], ?_⟩⟩
    · rw [heval2, hstd_hm]; intro h; cases h
    · rw [toPartialMooreMonitor_def, TauCeti.DFAO.eval_classifyByReachability, heval2, hpart_hm]
      have hd : (ex6MooreVariant n .pos).output .pos ∈ MonitorVerdict3.decisiveSet := Or.inl rfl
      rw [TauCeti.DFAO.classifyByReachability_output_of_mem _ _ _ _ _ hd]
      intro h; cases h
  | neg =>
    refine ⟨⟨[.radHigh, .radMedium], ?_⟩, ⟨[.radHigh, .radMedium], ?_⟩⟩
    · rw [heval2, hstd_hm]; intro h; cases h
    · rw [toPartialMooreMonitor_def, TauCeti.DFAO.eval_classifyByReachability, heval2, hpart_hm]
      have hd : (ex6MooreVariant n .neg).output .neg ∈ MonitorVerdict3.decisiveSet := Or.inr rfl
      rw [TauCeti.DFAO.classifyByReachability_output_of_mem _ _ _ _ _ hd]
      intro h; cases h
  | init =>
    refine ⟨⟨[.radHigh, .radMedium, .moveToDecontamination], ?_⟩,
      ⟨[.radHigh, .radMedium, .moveToDecontamination], ?_⟩⟩
    · rw [heval3, hstd_hmd]
      have hstep : (ex6MooreVariant n .init).step .init .moveToDecontamination = .neg := rfl
      rw [hstep]
      intro h; cases h
    · rw [toPartialMooreMonitor_def, TauCeti.DFAO.eval_classifyByReachability, heval3, hpart_hmd]
      have hstep : (ex6MooreVariant n .init).step .init .moveToDecontamination = .neg := rfl
      rw [hstep]
      have hd : (ex6MooreVariant n .init).output .neg ∈ MonitorVerdict3.decisiveSet := Or.inr rfl
      rw [TauCeti.DFAO.classifyByReachability_output_of_mem _ _ _ _ _ hd]
      intro h; cases h
  | medTrap =>
    refine ⟨⟨[.radHigh, .radMedium, .moveToDecontamination], ?_⟩,
      ⟨[.radHigh, .radMedium], ?_⟩⟩
    · rw [heval3, hstd_hmd]
      have hstep : (ex6MooreVariant n .medTrap).step .medTrap .moveToDecontamination = .medTrap :=
        rfl
      rw [hstep]
      intro h; cases h
    · rw [toPartialMooreMonitor_def, TauCeti.DFAO.eval_classifyByReachability, heval2, hpart_hm]
      have htrap : ∀ w, (ex6MooreVariant n .medTrap).evalFrom .medTrap w = .medTrap := by
        intro w
        induction w with
        | nil => exact (ex6MooreVariant n .medTrap).evalFrom_nil .medTrap
        | cons a xs ih => rw [(ex6MooreVariant n .medTrap).evalFrom_cons]; exact ih
      have hnreach : ¬ ∃ q' : Ex6State, (ex6MooreVariant n .medTrap).Reachable .medTrap q' ∧
          (ex6MooreVariant n .medTrap).output q' ∈ MonitorVerdict3.decisiveSet := by
        rintro ⟨q', ⟨w, hw⟩, hdec⟩
        rw [htrap w] at hw
        subst hw
        rcases hdec with h | h <;> cases h
      have hndec : (ex6MooreVariant n .medTrap).output .medTrap ∉
          MonitorVerdict3.decisiveSet := by
        rintro (h | h) <;> cases h
      rw [TauCeti.DFAO.classifyByReachability_output_of_not_reachable _ _ _ _ _ hndec hnreach]
      intro h; cases h

end Example6

end Papers.arxiv_2110_12585

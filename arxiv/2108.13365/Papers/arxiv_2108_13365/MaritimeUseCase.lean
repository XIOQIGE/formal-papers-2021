module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manolis Pitsikalis, Alexei Lisitsa, Shan
   Luo, "Representation and Processing of Instantaneous and Durative Temporal Phenomena",
   arXiv:2108.13365, https://arxiv.org/abs/2108.13365. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13365.StreamExecution

import Mathlib.Tactic.Linarith

/-!
# Maritime Surveillance Use Case, Figure 1 Trace & Joint Non-Vacuity Witnesses

This module formalizes Section 3 (`sec:maritime`, `main.tex` lines
428–467) and the Figure 1 (`fig:window-ex`, lines 512, 518–667) sliding-window trace of
*Representation and Processing of Instantaneous and Durative Temporal Phenomena*
(`arXiv:2108.13365`), together with unconditional joint non-vacuity witnesses for the main
theorems and predicates across all modules.

## Main definitions

* `Papers.arxiv_2108_13365.MaritimeEvent`, `MaritimeState`, `MaritimeDynamic`: typed predicate
  vocabularies for AIS events, `stop_start`, `stop_end`, `in_port`, `in_fishing_area`, `underway`,
  `stopped`, `moored`, and `fishing_trip` (Section 3, eqs. (1)–(3)).
* `Papers.arxiv_2108_13365.maritimeProgram`: the Section 3 maritime phenomenon program over
  arbitrary vessel, port, and fishing-area types `(V P A : Type*)`.
* `Papers.arxiv_2108_13365.MaritimePort`, `fig1InputOmega`, `fig1ModelOmega`, `fig1ModelOmega'`:
  concrete Figure 1 (`fig:window-ex`) sliding-window models for windows `ω` and `ω'`.

## Main results

* `Papers.arxiv_2108_13365.maritimeProgram_acyclic`: the Section 3 maritime dependency graph is
  acyclic for arbitrary `(V P A : Type*)`.
* `Papers.arxiv_2108_13365.maritimeProgram_levels`: exact dependency-level stratification
  (level 0: inputs; level 1: `stop_start`, `stop_end`; level 2: `stopped`; level 3: `moored`;
  level 4: `fishing_trip`) via `CslibFrontier.Algorithms.Lean.DFS.topologicalSort`.
* `Papers.arxiv_2108_13365.fig1ModelOmega_eq_evalProgramInOrder`: running Algorithm 1
  (`Program.evalProgramInOrder`) along `fig1EvalOrder` on `fig1InputOmega` produces literally
  `fig1ModelOmega` (which is well-formed).
* `Papers.arxiv_2108_13365.fig1_window_omega_eval`,
  `Papers.arxiv_2108_13365.fig1_window_omega_unknown_and_pruning`, and
  `Papers.arxiv_2108_13365.fig1_window_omega'_eval`: end-to-end verification of Figure 1
  (`fig:window-ex`, lines 512, 518–667), proving complete detections in `ω`, Kleene `.unknown`
  status of `fishing_trip(v, b, f, b)` via `underway contains in_fishing_area`, working-memory
  retention of `moored(v, b)` at `[t₆, t₇]` with pruning of redundant intervals, and the updated
  detections in `ω'`.
* `Papers.arxiv_2108_13365.witness_scanSpec_maxRangeAlg`,
  `Papers.arxiv_2108_13365.witness_boundarySpec_tUnionAlg`,
  `Papers.arxiv_2108_13365.witness_beforeAlg_joint`,
  `Papers.arxiv_2108_13365.witness_beforeII_pruning_soundness`, and
  `Papers.arxiv_2108_13365.witness_maxRange_stream_extension`: unconditional non-degenerate
  joint witnesses demonstrating non-vacuity of the main theorems on intended-domain objects.
-/

namespace Papers.arxiv_2108_13365

public section

/-! ### Section 3 Maritime Vocabulary and Program (`sec:maritime`, lines 428–467) -/

/-- Instantaneous event predicates of the maritime surveillance use case (Section 3, eqs. (1), (3),
lines 435–438, 461): input AIS / speed / vessel-type predicates plus user-defined `stop_start` and
`stop_end`. -/
inductive MaritimeEvent (V : Type*) where
  /-- Input AIS event for vessel `v`. -/
  | ais (v : V)
  /-- Guard `Speed ≤ 0.5` knots on an AIS event for vessel `v`. -/
  | speedLeHalf (v : V)
  /-- Guard `Speed > 0.5` knots on an AIS event for vessel `v`. -/
  | speedGtHalf (v : V)
  /-- Contextual predicate `type(v, Fishing)` (line 461). -/
  | typeFishing (v : V)
  /-- User-defined `stop_start(v)` (line 435). -/
  | stopStart (v : V)
  /-- User-defined `stop_end(v)` (line 437). -/
  | stopEnd (v : V)
  deriving DecidableEq

/-- State predicates of the maritime surveillance use case (Section 3, lines 439–466): input states
`in_port`, `in_fishing_area`, `underway` (whose sub-definition is omitted in the paper at line 466),
and user-defined states `stopped` and `moored`. -/
inductive MaritimeState (V P A : Type*) where
  /-- Input state `in_port(v, p)` (line 454). -/
  | inPort (v : V) (p : P)
  /-- Input state `in_fishing_area(v, a)` (line 466). -/
  | inFishingArea (v : V) (a : A)
  /-- State `underway(v)` (treated as base state since its definition is omitted on line 466). -/
  | underway (v : V)
  /-- User-defined state `stopped(v)` (line 439). -/
  | stopped (v : V)
  /-- User-defined state `moored(v, p)` (`eq:moored`, line 450). -/
  | moored (v : V) (p : P)
  deriving DecidableEq

/-- Dynamic temporal phenomena of the maritime surveillance use case (`eq:fishtrip`, lines
460–463). -/
inductive MaritimeDynamic (V P A : Type*) where
  /-- User-defined dynamic phenomenon `fishing_trip(v, pA, a, pB)`. -/
  | fishingTrip (v : V) (pA : P) (a : A) (pB : P)
  deriving DecidableEq

/-- The Section 3 maritime phenomenon program (`eq:moored`, `eq:fishtrip`, lines 433–466):
* `stop_start(v) := ais(v) ∧ speedLeHalf(v)`
* `stop_end(v) := ais(v) ∧ speedGtHalf(v)`
* `stopped(v) := stop_start(v) ↣ stop_end(v)`
* `moored(v, p) := stopped(v) ⊓ in_port(v, p)`
* `fishing_trip(v, pA, a, pB) := ((end(moored(v, pA)) ∧ typeFishing(v)) before`
  `(underway(v) contains in_fishing_area(v, a))) before start(moored(v, pB))`. -/
def maritimeProgram (V P A : Type*) :
    Program (MaritimeEvent V) (MaritimeState V P A) (MaritimeDynamic V P A) where
  eventBody
    | .ais _ => none
    | .speedLeHalf _ => none
    | .speedGtHalf _ => none
    | .typeFishing _ => none
    | .stopStart v => some (.and (.atom (.ais v)) (.atom (.speedLeHalf v)))
    | .stopEnd v => some (.and (.atom (.ais v)) (.atom (.speedGtHalf v)))
  stateBody
    | .inPort _ _ => none
    | .inFishingArea _ _ => none
    | .underway _ => none
    | .stopped v => some (.maxRange (.atom (.stopStart v)) (.atom (.stopEnd v)))
    | .moored v p => some (.tInter (.atom (.stopped v)) (.atom (.inPort v p)))
  dynamicBody
    | .fishingTrip v pA a pB =>
      let leavePort : InstantFormula (MaritimeEvent V) (MaritimeState V P A) :=
        .and (.endOf (.atom (.moored v pA))) (.atom (.typeFishing v))
      let fishUnderway : DynamicFormula (MaritimeEvent V) (MaritimeState V P A)
          (MaritimeDynamic V P A) :=
        .contains (.state (.atom (.underway v))) (.interval (.state (.atom (.inFishingArea v a))))
      let leg1 : DynamicFormula (MaritimeEvent V) (MaritimeState V P A) (MaritimeDynamic V P A) :=
        .before (.instant leavePort) (.interval (.dynamic fishUnderway))
      some (.before (.interval (.dynamic leg1)) (.instant (.start (.atom (.moored v pB)))))

/-- Explicit dependency rank map assigning levels `0..4` to every maritime phenomenon. -/
def maritimeRank {V P A : Type*} :
    Phenomenon (MaritimeEvent V) (MaritimeState V P A) (MaritimeDynamic V P A) → ℕ
  | .event (.ais _) => 0
  | .event (.speedLeHalf _) => 0
  | .event (.speedGtHalf _) => 0
  | .event (.typeFishing _) => 0
  | .event (.stopStart _) => 1
  | .event (.stopEnd _) => 1
  | .state (.inPort _ _) => 0
  | .state (.inFishingArea _ _) => 0
  | .state (.underway _) => 0
  | .state (.stopped _) => 2
  | .state (.moored _ _) => 3
  | .dynamic (.fishingTrip _ _ _ _) => 4

/-- Every direct dependency of `maritimeProgram V P A` strictly decreases `maritimeRank`. -/
theorem maritimeRank_lt_of_dependsOn {V P A : Type*}
    {p q : Phenomenon (MaritimeEvent V) (MaritimeState V P A) (MaritimeDynamic V P A)}
    (hdep : (maritimeProgram V P A).DependsOn p q) :
    maritimeRank q < maritimeRank p := by
  rw [Program.dependsOn_iff] at hdep
  cases p with
  | event e =>
    cases e with
    | ais _ | speedLeHalf _ | speedGtHalf _ | typeFishing _ =>
      simp [maritimeProgram] at hdep
    | stopStart v | stopEnd v =>
      simp only [Program.depsOf_event, maritimeProgram, Option.elim_some, InstantFormula.deps_and,
        InstantFormula.deps_atom, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hdep
      rcases hdep with rfl | rfl <;> simp [maritimeRank]
  | state s =>
    cases s with
    | inPort _ _ | inFishingArea _ _ | underway _ =>
      simp [maritimeProgram] at hdep
    | stopped v =>
      simp only [Program.depsOf_state, maritimeProgram, Option.elim_some,
        StateFormula.deps_maxRange, InstantFormula.deps_atom, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hdep
      rcases hdep with rfl | rfl <;> simp [maritimeRank]
    | moored v p =>
      simp only [Program.depsOf_state, maritimeProgram, Option.elim_some, StateFormula.deps_tInter,
        StateFormula.deps_atom, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hdep
      rcases hdep with rfl | rfl <;> simp [maritimeRank]
  | dynamic d =>
    cases d
    simp only [Program.depsOf_dynamic, maritimeProgram, Option.elim_some,
      DynamicFormula.deps_before, TemporalFormula.deps_interval, TemporalFormula.deps_instant,
      IntervalFormula.deps_dynamic, IntervalFormula.deps_state, DynamicFormula.deps_contains,
      InstantFormula.deps_and, InstantFormula.deps_endOf, InstantFormula.deps_start,
      InstantFormula.deps_atom, StateFormula.deps_atom, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hdep
    rcases hdep with rfl | rfl | rfl | rfl | rfl <;> simp [maritimeRank]

/-- **Acyclicity of the Maritime Surveillance Program (Section 3 & Section 4.1.1)**:
for arbitrary vessel, port, and fishing-area types `(V P A : Type*)`, `maritimeProgram V P A` has
an acyclic dependency graph. -/
theorem maritimeProgram_acyclic (V P A : Type*) :
    Relation.Acyclic (maritimeProgram V P A).DependsOn := by
  refine ⟨fun v hv => ?_⟩
  have hlt : ∀ a b, Relation.TransGen (maritimeProgram V P A).DependsOn a b →
      maritimeRank b < maritimeRank a := by
    intro a b hab
    induction hab with
    | single h => exact maritimeRank_lt_of_dependsOn h
    | tail _ hbc ih => exact lt_trans (maritimeRank_lt_of_dependsOn hbc) ih
  exact lt_irrefl _ (hlt v v hv)

/-! ### Concrete Two-Port Instance & Exact Topological Level Stratification -/

/-- The two ports `a` and `b` appearing in Figure 1 (`fig:window-ex`, line 512). -/
inductive MaritimePort where
  | a
  | b
  deriving DecidableEq

/-- Exhaustive finite list of all phenomena in the Figure 1 maritime instance (1 vessel, 2 ports,
1 fishing area). -/
def fig1Phenomena :
    List (Phenomenon (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit)) :=
  [ .event (.ais ()), .event (.speedLeHalf ()), .event (.speedGtHalf ()),
    .event (.typeFishing ()), .event (.stopStart ()), .event (.stopEnd ()),
    .state (.inPort () .a), .state (.inPort () .b), .state (.inFishingArea () ()),
    .state (.underway ()), .state (.stopped ()), .state (.moored () .a), .state (.moored () .b),
    .dynamic (.fishingTrip () .a () .a), .dynamic (.fishingTrip () .a () .b),
    .dynamic (.fishingTrip () .b () .a), .dynamic (.fishingTrip () .b () .b) ]

theorem mem_fig1Phenomena :
    ∀ p : Phenomenon (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit), p ∈ fig1Phenomena := by
  intro p
  cases p with
  | event e => cases e with
    | ais u | speedLeHalf u | speedGtHalf u | typeFishing u | stopStart u | stopEnd u =>
      cases u; simp [fig1Phenomena]
  | state s => cases s with
    | inPort u p | moored u p => cases u; cases p <;> simp [fig1Phenomena]
    | inFishingArea u a => cases u; cases a; simp [fig1Phenomena]
    | underway u | stopped u => cases u; simp [fig1Phenomena]
  | dynamic d => cases d with
    | fishingTrip u pA a pB =>
      cases u; cases a; cases pA <;> cases pB <;> simp [fig1Phenomena]

/-- Topological evaluation order computed by `CslibFrontier.Algorithms.Lean.DFS.topologicalSort` on
the concrete maritime surveillance dependency graph. -/
def fig1EvalOrder :
    List (Phenomenon (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit)) :=
  Cslib.Algorithms.Lean.DFS.topologicalSort
    ((maritimeProgram Unit MaritimePort Unit).evalAdj fig1Phenomena) fig1Phenomena

theorem fig1EvalOrder_isTopologicalOrder :
    Cslib.Algorithms.Lean.DFS.IsTopologicalOrder
      ((maritimeProgram Unit MaritimePort Unit).evalAdj fig1Phenomena) fig1EvalOrder := by
  exact (Program.isTopologicalOrder_evalOrder_iff (maritimeProgram Unit MaritimePort Unit)
    mem_fig1Phenomena).mpr (maritimeProgram_acyclic Unit MaritimePort Unit)

/-- **Exact Level Stratification of the Maritime Program (Section 4.1.1, line 484)**:
computing levels along the `CslibFrontier` topological sort matches `maritimeRank` (`0` for input
phenomena, `1` for `stop_start`/`stop_end`, `2` for `stopped`, `3` for `moored`, `4` for
`fishing_trip`). -/
theorem maritimeProgram_levels :
    ∀ p : Phenomenon (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit),
      Program.levelInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder p =
        maritimeRank p := by
  intro p
  have hord := fig1EvalOrder_isTopologicalOrder
  have h0 : ∀ q, (maritimeProgram Unit MaritimePort Unit).depsOf q = [] →
      Program.levelInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder q = 0 :=
    fun q hq => (Program.levelInOrder_eq_zero_iff (maritimeProgram Unit MaritimePort Unit)
      mem_fig1Phenomena hord q).mpr hq
  have hle_rank : ∀ q, Program.levelInOrder (maritimeProgram Unit MaritimePort Unit)
      fig1EvalOrder q ≤ maritimeRank q := by
    intro q
    suffices ∀ k, ∀ r, maritimeRank r = k →
        Program.levelInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder r ≤ k from
      this (maritimeRank q) q rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r hr
      cases hval :
          Program.levelInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder r with
      | zero => exact Nat.zero_le k
      | succ m =>
        obtain ⟨b, hdep, hblvl⟩ := Program.exists_dep_prev_level
          (maritimeProgram Unit MaritimePort Unit) mem_fig1Phenomena hord hval
        have hbr : maritimeRank b < k := hr ▸ maritimeRank_lt_of_dependsOn hdep
        have hbm : m ≤ maritimeRank b := hblvl ▸ ih (maritimeRank b) hbr b rfl
        omega
  have hlt_dep : ∀ a b, (maritimeProgram Unit MaritimePort Unit).DependsOn a b →
      Program.levelInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder b <
        Program.levelInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder a :=
    fun _ _ h => Program.levelInOrder_lt_of_dependsOn (maritimeProgram Unit MaritimePort Unit)
      mem_fig1Phenomena hord h
  have hstopStart : Program.levelInOrder (maritimeProgram Unit MaritimePort Unit)
      fig1EvalOrder (.event (.stopStart ())) = 1 := by
    have h1 := hlt_dep (.event (.stopStart ())) (.event (.ais ()))
      ((Program.dependsOn_iff _ _ _).mpr (by simp [maritimeProgram]))
    have h2 := hle_rank (.event (.stopStart ()))
    simp only [maritimeRank] at h2
    omega
  have hstopEnd : Program.levelInOrder (maritimeProgram Unit MaritimePort Unit)
      fig1EvalOrder (.event (.stopEnd ())) = 1 := by
    have h1 := hlt_dep (.event (.stopEnd ())) (.event (.ais ()))
      ((Program.dependsOn_iff _ _ _).mpr (by simp [maritimeProgram]))
    have h2 := hle_rank (.event (.stopEnd ()))
    simp only [maritimeRank] at h2
    omega
  have hstopped : Program.levelInOrder (maritimeProgram Unit MaritimePort Unit)
      fig1EvalOrder (.state (.stopped ())) = 2 := by
    have h1 := hlt_dep (.state (.stopped ())) (.event (.stopStart ()))
      ((Program.dependsOn_iff _ _ _).mpr (by simp [maritimeProgram]))
    have h2 := hle_rank (.state (.stopped ()))
    simp only [maritimeRank] at h2
    omega
  have hmoored : ∀ q : MaritimePort,
      Program.levelInOrder (maritimeProgram Unit MaritimePort Unit)
        fig1EvalOrder (.state (.moored () q)) = 3 := by
    intro q
    have h1 := hlt_dep (.state (.moored () q)) (.state (.stopped ()))
      ((Program.dependsOn_iff _ _ _).mpr (by simp [maritimeProgram]))
    have h2 := hle_rank (.state (.moored () q))
    simp only [maritimeRank] at h2
    omega
  cases p with
  | event e =>
    cases e with
    | ais u => cases u; exact h0 _ (by simp [maritimeProgram])
    | speedLeHalf u => cases u; exact h0 _ (by simp [maritimeProgram])
    | speedGtHalf u => cases u; exact h0 _ (by simp [maritimeProgram])
    | typeFishing u => cases u; exact h0 _ (by simp [maritimeProgram])
    | stopStart u => cases u; exact hstopStart
    | stopEnd u => cases u; exact hstopEnd
  | state s =>
    cases s with
    | inPort u q => cases u; exact h0 _ (by simp [maritimeProgram])
    | inFishingArea u a => cases u; cases a; exact h0 _ (by simp [maritimeProgram])
    | underway u => cases u; exact h0 _ (by simp [maritimeProgram])
    | stopped u => cases u; exact hstopped
    | moored u q => cases u; exact hmoored q
  | dynamic d =>
    cases d with
    | fishingTrip u pA a pB =>
      have hu : u = () := rfl
      have ha : a = () := rfl
      subst hu; subst ha
      have h1 := hlt_dep (.dynamic (.fishingTrip () pA () pB)) (.state (.moored () pA))
        ((Program.dependsOn_iff _ _ _).mpr (by simp [maritimeProgram]))
      have h2 := hle_rank (.dynamic (.fishingTrip () pA () pB))
      have hm := hmoored pA
      simp only [maritimeRank] at h2 ⊢
      omega

/-- Evaluating `maritimeProgram` along `fig1EvalOrder` on any well-formed input model produces a
well-formed model satisfying every Section 3 rule (so `stopped` and `moored` satisfy
`IsDisjointMaximal`). -/
theorem maritimeProgram_eval_satisfies_and_wellFormed
    (M₀ : Model (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit))
    (hwf : M₀.IsWellFormed) :
    let M := Program.evalProgramInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder M₀
    Program.ModelSatisfiesProgram M M₀ (maritimeProgram Unit MaritimePort Unit) ∧
      M.IsWellFormed :=
  ⟨Program.evalProgramInOrder_satisfies _ mem_fig1Phenomena fig1EvalOrder_isTopologicalOrder M₀,
   Program.evalProgramInOrder_isWellFormed _ mem_fig1Phenomena
     fig1EvalOrder_isTopologicalOrder hwf⟩

/-! ### End-to-End Verification of Figure 1 (`fig:window-ex`, lines 512, 518–667)

We realize the Figure 1 timeline with concrete timestamps preserving all order relationships in
lines 518–667:
* `t₀ = 1`, `t₁ = 2`, `t₂ = 3`, `t₃ = 4`, `t₄ = 5`, `t₅ = 6`, `t₆ = 7`, `t₇ = 8`,
* next window start `t_{q'} - |ω| = 9`, `t₉ = 10`, query time `t_q = 11`,
* second `t_9` label `t₉' = 12`, `t₁₀ = 13`, `t₁₁ = 14`, `t₁₂ = 15`, `t₁₃ = 16`. -/

/-- Sliding window `ω = (0, 11]` of Figure 1 (`t_q = 11`, `|ω| = 11`). -/
def fig1WindowOmega : TimeWindow := ⟨0, 11, by decide⟩

/-- Sliding step `s = 9` advancing `ω = (0, 11]` to `ω' = (9, 20]` (cutoff `9` lies strictly
between `t₇ = 8` and `t₉ = 10`). -/
def fig1SlideStep : ℕ := 9

/-- Input stream model during window `ω = (0, 11]` in Figure 1 (line 512):
* `ais`, `speedLeHalf` at `{1, 7}` and `speedGtHalf` at `{2, 8}` yield `stopped = {[1, 2], [7, 8]}`
* `in_port(v, a) = {[1, 2]}`, `in_port(v, b) = {[7, 8]}` yield `moored(v, a) = {[1, 2]}`,
  `moored(v, b) = {[7, 8]}`
* `underway(v) = {[3, 6], [10, ∞)}`
* `in_fishing_area(v, f) = {[4, 5]}`
* `type(v, Fishing)` holds at all instants. -/
def fig1InputOmega :
    Model (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit) where
  vInstant
    | .ais () => {1, 2, 7, 8}
    | .speedLeHalf () => {1, 7}
    | .speedGtHalf () => {2, 8}
    | .typeFishing () => Set.univ
    | .stopStart () => ∅
    | .stopEnd () => ∅
  vState
    | .inPort () .a => {TimeInterval.finite 1 2 (by decide)}
    | .inPort () .b => {TimeInterval.finite 7 8 (by decide)}
    | .inFishingArea () () => {TimeInterval.finite 4 5 (by decide)}
    | .underway () => {TimeInterval.finite 3 6 (by decide), TimeInterval.infinite 10}
    | .stopped () => ∅
    | .moored () _ => ∅
  vDynamic := fun _ => ∅

/-- Evaluated model during window `ω` in Figure 1 (directly witnessing the exact semantics of
`maritimeProgram` on `fig1InputOmega`). -/
def fig1ModelOmega :
    Model (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit) where
  vInstant
    | .ais () => {1, 2, 7, 8}
    | .speedLeHalf () => {1, 7}
    | .speedGtHalf () => {2, 8}
    | .typeFishing () => Set.univ
    | .stopStart () => {1, 7}
    | .stopEnd () => {2, 8}
  vState
    | .inPort () .a => {TimeInterval.finite 1 2 (by decide)}
    | .inPort () .b => {TimeInterval.finite 7 8 (by decide)}
    | .inFishingArea () () => {TimeInterval.finite 4 5 (by decide)}
    | .underway () => {TimeInterval.finite 3 6 (by decide), TimeInterval.infinite 10}
    | .stopped () => {TimeInterval.finite 1 2 (by decide), TimeInterval.finite 7 8 (by decide)}
    | .moored () .a => {TimeInterval.finite 1 2 (by decide)}
    | .moored () .b => {TimeInterval.finite 7 8 (by decide)}
  vDynamic
    | .fishingTrip () .a () .b => {TimeInterval.finite 2 7 (by decide)}
    | .fishingTrip () .a () .a => ∅
    | .fishingTrip () .b () .a => ∅
    | .fishingTrip () .b () .b => ∅

/-- Extended model during window `ω'` in Figure 1 (lines 566–612):
* `underway(v)` closes `[10, ∞)` to `[10, 14]`,
* `in_fishing_area(v, f)` adds `[12, 13]`,
* `moored(v, b)` adds `[15, 16]`,
* `fishing_trip(v, b, f, b)` now holds on `[8, 15]` (`[t₇, t₁₂]`). -/
def fig1ModelOmega' :
    Model (MaritimeEvent Unit) (MaritimeState Unit MaritimePort Unit)
      (MaritimeDynamic Unit MaritimePort Unit) where
  vInstant
    | .ais () => {1, 2, 7, 8, 15, 16}
    | .speedLeHalf () => {1, 7, 15}
    | .speedGtHalf () => {2, 8, 16}
    | .typeFishing () => Set.univ
    | .stopStart () => {1, 7, 15}
    | .stopEnd () => {2, 8, 16}
  vState
    | .inPort () .a => {TimeInterval.finite 1 2 (by decide)}
    | .inPort () .b => {TimeInterval.finite 7 8 (by decide), TimeInterval.finite 15 16 (by decide)}
    | .inFishingArea () () =>
      {TimeInterval.finite 4 5 (by decide), TimeInterval.finite 12 13 (by decide)}
    | .underway () =>
      {TimeInterval.finite 3 6 (by decide), TimeInterval.finite 10 14 (by decide)}
    | .stopped () =>
      {TimeInterval.finite 1 2 (by decide), TimeInterval.finite 7 8 (by decide),
       TimeInterval.finite 15 16 (by decide)}
    | .moored () .a => {TimeInterval.finite 1 2 (by decide)}
    | .moored () .b => {TimeInterval.finite 7 8 (by decide), TimeInterval.finite 15 16 (by decide)}
  vDynamic
    | .fishingTrip () .a () .b => {TimeInterval.finite 2 7 (by decide)}
    | .fishingTrip () .a () .a => ∅
    | .fishingTrip () .b () .a => ∅
    | .fishingTrip () .b () .b => {TimeInterval.finite 8 15 (by decide)}

private lemma fig1InputOmega_isWellFormed : fig1InputOmega.IsWellFormed := by
  rw [Model.isWellFormed_iff]
  intro s
  cases s with
  | inPort u p =>
    cases u; cases p <;>
    · rw [isDisjointMaximal_iff]
      intro i j hi hj hne
      simp only [fig1InputOmega, Set.mem_singleton_iff] at hi hj
      exact absurd (hi.trans hj.symm) hne
  | inFishingArea u a =>
    cases u; cases a
    rw [isDisjointMaximal_iff]
    intro i j hi hj hne
    simp only [fig1InputOmega, Set.mem_singleton_iff] at hi hj
    exact absurd (hi.trans hj.symm) hne
  | underway u =>
    cases u
    rw [isDisjointMaximal_iff]
    intro i j hi hj hne
    simp only [fig1InputOmega, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hne
    · rw [strictlySeparated_iff]; left
      simp only [TimeInterval.finite_te, TimeInterval.infinite_ts]
      exact ENat.natCast_lt_natCast.mpr (by decide)
    · rw [strictlySeparated_iff]; right
      simp only [TimeInterval.finite_te, TimeInterval.infinite_ts]
      exact ENat.natCast_lt_natCast.mpr (by decide)
    · exact absurd rfl hne
  | stopped u =>
    cases u
    rw [isDisjointMaximal_iff]
    intro i _ hi
    exact absurd hi (Set.notMem_empty i)
  | moored u p =>
    cases u
    rw [isDisjointMaximal_iff]
    intro i _ hi
    exact absurd hi (Set.notMem_empty i)

private lemma startSet_singleton_finite {ts te : ℕ} (h : ts < te) :
    startSet {TimeInterval.finite ts te h} = {ts} := by
  ext t
  simp only [mem_startSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨te', h', heq⟩
    exact congrArg TimeInterval.ts heq
  · rintro rfl
    exact ⟨te, h, rfl⟩

private lemma endSet_singleton_finite {ts te : ℕ} (h : ts < te) :
    endSet {TimeInterval.finite ts te h} = {te} := by
  ext t
  simp only [mem_endSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ts', h', heq⟩
    exact ENat.natCast_inj.mp (congrArg TimeInterval.te heq)
  · rintro rfl
    exact ⟨ts, h, rfl⟩

/-- **Figure 1 Window `ω` Complete Detections (`fig:window-ex`, line 512)**:
in `fig1ModelOmega`:
1. `underway(v) contains in_fishing_area(v, f)` holds on `{[3, 6]}` (`{[t₂, t₅]}`),
2. `fishing_trip(v, a, f, b)` holds on `{[2, 7]}` (`{[t₁, t₆]}`),
3. `fishing_trip(v, b, f, b)` has NO complete detection yet in `ω`. -/
theorem fig1_window_omega_eval :
    let u := fig1ModelOmega.vState (.underway ())
    let f := fig1ModelOmega.vState (.inFishingArea () ())
    let ma := fig1ModelOmega.vState (.moored () .a)
    let mb := fig1ModelOmega.vState (.moored () .b)
    let fishU := containsII u f
    let legA := beforePI (endSet ma ∩ fig1ModelOmega.vInstant (.typeFishing ())) fishU
    let tripAB := beforeIP legA (startSet mb)
    let legB := beforePI (endSet mb ∩ fig1ModelOmega.vInstant (.typeFishing ())) fishU
    let tripBB := beforeIP legB (startSet mb)
    fishU = {TimeInterval.finite 3 6 (by decide)} ∧
    tripAB = {TimeInterval.finite 2 7 (by decide)} ∧
    tripBB = ∅ := by
  intro u f ma mb fishU legA tripAB legB tripBB
  have hfishU : fishU = {TimeInterval.finite 3 6 (by decide)} := by
    ext i
    simp only [fishU, mem_containsII_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hte, hiU, _⟩
      simp only [u, fig1ModelOmega, Set.mem_insert_iff, Set.mem_singleton_iff] at hiU
      rcases hiU with rfl | rfl
      · rfl
      · simp at hte
    · rintro rfl
      exact ⟨6, rfl, Or.inl rfl, 4, 5, by decide, by decide, by decide, rfl⟩
  have hendA : endSet ma ∩ fig1ModelOmega.vInstant (.typeFishing ()) = {2} := by
    simp only [ma, fig1ModelOmega, Set.inter_univ]
    exact endSet_singleton_finite (by decide)
  have hstartB : startSet mb = {7} := startSet_singleton_finite (by decide)
  have hlegA : legA = {TimeInterval.finite 2 6 (by decide)} := by
    ext i
    simp only [legA, hfishU, hendA, mem_beforePI_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hte, b, hb, hlt, hts2, hB, _, _⟩
      have hte6 : te = 6 := ENat.natCast_inj.mp (congrArg TimeInterval.te hB)
      ext
      · exact hts2
      · rw [hte, hte6]; rfl
    · rintro rfl
      refine ⟨6, rfl, 3, by decide, by decide, rfl, rfl, ?_, ?_⟩
      · rintro ⟨t', rfl, h1, _⟩
        simp only [TimeInterval.finite_ts] at h1; omega
      · rintro ⟨b', te', h', hmem, h1, h2⟩
        have : b' = 3 := congrArg TimeInterval.ts hmem
        omega
  have htripAB : tripAB = {TimeInterval.finite 2 7 (by decide)} := by
    ext i
    simp only [tripAB, hlegA, hstartB, mem_beforeIP_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hte, a, ha, hlt, hA, hB, _, _⟩
      have hts2 : i.ts = 2 := congrArg TimeInterval.ts hA
      have hte7 : te = 7 := hB
      ext
      · exact hts2
      · rw [hte, hte7]; rfl
    · rintro rfl
      refine ⟨7, rfl, 6, by decide, by decide, rfl, rfl, ?_, ?_⟩
      · rintro ⟨ts', a', h', hmem, h1, _⟩
        have : a' = 6 := ENat.natCast_inj.mp (congrArg TimeInterval.te hmem)
        omega
      · rintro ⟨te', hmem, h1, h2⟩
        have : te' = 7 := hmem
        omega
  have hendB : endSet mb ∩ fig1ModelOmega.vInstant (.typeFishing ()) = {8} := by
    simp only [mb, fig1ModelOmega, Set.inter_univ]
    exact endSet_singleton_finite (by decide)
  have hlegB : legB = ∅ := by
    ext i
    simp only [legB, hfishU, hendB, mem_beforePI_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, b, _, hlt, hts8, hB, _, _⟩
    have hb3 : b = 3 := congrArg TimeInterval.ts hB
    omega
  have htripBB : tripBB = ∅ := by
    ext i
    simp only [tripBB, hlegB, mem_beforeIP_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, _, hA, _⟩
    exact hA
  exact ⟨hfishU, htripAB, htripBB⟩

/-- **End-to-End Stratified Evaluation of Figure 1 Window `ω` (Algorithm 1 + Section 3)**:
evaluating `maritimeProgram` along `fig1EvalOrder` (computed by `CslibFrontier`'s `topologicalSort`)
on the raw input stream `fig1InputOmega` produces literally `fig1ModelOmega`, and `fig1ModelOmega`
is well-formed (all states satisfy `IsDisjointMaximal`). -/
theorem fig1ModelOmega_eq_evalProgramInOrder :
    Program.evalProgramInOrder (maritimeProgram Unit MaritimePort Unit) fig1EvalOrder
      fig1InputOmega = fig1ModelOmega ∧
    fig1ModelOmega.IsWellFormed := by
  have hsat_eval := Program.evalProgramInOrder_satisfies (maritimeProgram Unit MaritimePort Unit)
    mem_fig1Phenomena fig1EvalOrder_isTopologicalOrder fig1InputOmega
  have hwf_eval := Program.evalProgramInOrder_isWellFormed (maritimeProgram Unit MaritimePort Unit)
    mem_fig1Phenomena fig1EvalOrder_isTopologicalOrder fig1InputOmega_isWellFormed
  have hsat_fig1 : Program.ModelSatisfiesProgram fig1ModelOmega fig1InputOmega
      (maritimeProgram Unit MaritimePort Unit) := by
    rw [Program.modelSatisfiesProgram_iff]
    have hfish := fig1_window_omega_eval
    refine ⟨?_, ?_, ?_⟩
    · intro e
      cases e with
      | ais u | speedLeHalf u | speedGtHalf u | typeFishing u =>
        cases u; simp [maritimeProgram, fig1ModelOmega, fig1InputOmega]
      | stopStart u =>
        cases u
        simp only [maritimeProgram, evalInstant_and, evalInstant_atom, fig1ModelOmega]
        ext t
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      | stopEnd u =>
        cases u
        simp only [maritimeProgram, evalInstant_and, evalInstant_atom, fig1ModelOmega]
        ext t
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
    · intro s
      cases s with
      | inPort u p => cases u; cases p <;> simp [maritimeProgram, fig1ModelOmega, fig1InputOmega]
      | inFishingArea u a =>
        cases u; cases a; simp [maritimeProgram, fig1ModelOmega, fig1InputOmega]
      | underway u => cases u; simp [maritimeProgram, fig1ModelOmega, fig1InputOmega]
      | stopped u =>
        cases u
        simp only [maritimeProgram, evalState_maxRange, evalInstant_atom, fig1ModelOmega]
        ext i
        rw [mem_maxRangeSet_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl)
          · refine ⟨Or.inl rfl, fun ts' hlt hP => ?_, Or.inl rfl, ?_, fun te'' h1 h2 ⟨hQ, _⟩ => ?_⟩
            · simp only [TimeInterval.finite_ts] at hlt
              rcases hP with rfl | rfl <;> omega
            · rintro (h | h) <;> omega
            · simp only [TimeInterval.finite_ts] at h1
              rcases hQ with rfl | rfl <;> omega
          · refine ⟨Or.inr rfl, fun ts' hlt hP => ?_, Or.inr rfl, ?_, fun te'' h1 h2 ⟨hQ, _⟩ => ?_⟩
            · simp only [TimeInterval.finite_ts] at hlt
              rcases hP with rfl | rfl
              · exact ⟨2, by decide, by decide, Or.inl rfl, by rintro (h | h) <;> omega⟩
              · omega
            · rintro (h | h) <;> omega
            · simp only [TimeInterval.finite_ts] at h1
              rcases hQ with rfl | rfl <;> omega
        · rintro ⟨hts, _, hte⟩
          rcases hts with h1 | h7
          · cases hte_eq : i.te with
            | top =>
              exfalso
              rw [hte_eq] at hte
              exact hte 2 (by omega) ⟨Or.inl rfl, by rintro (h | h) <;> omega⟩
            | coe e =>
              rw [hte_eq] at hte
              rcases hte with ⟨hQ, _, hno⟩
              rcases hQ with rfl | rfl
              · left
                exact TimeInterval.ext h1 (by rw [hte_eq]; rfl)
              · exfalso
                exact hno 2 (by omega) (by decide) ⟨Or.inl rfl, by rintro (h | h) <;> omega⟩
          · cases hte_eq : i.te with
            | top =>
              exfalso
              rw [hte_eq] at hte
              exact hte 8 (by omega) ⟨Or.inr rfl, by rintro (h | h) <;> omega⟩
            | coe e =>
              rw [hte_eq] at hte
              rcases hte with ⟨hQ, _, _⟩
              have hlt_e : 7 < e := ENat.natCast_lt_natCast.mp (h7 ▸ hte_eq ▸ i.lt)
              rcases hQ with rfl | rfl
              · omega
              · right
                exact TimeInterval.ext h7 (by rw [hte_eq]; rfl)
      | moored u p =>
        cases u; cases p
        · simp only [maritimeProgram, evalState_tInter, evalState_atom, fig1ModelOmega]
          ext i
          rw [mem_tInterSet_iff, isMaximalInterval_iff]
          have hpts : pointsOf {TimeInterval.finite 1 2 (by decide),
              TimeInterval.finite 7 8 (by decide)} ∩
              pointsOf {TimeInterval.finite 1 2 (by decide)} = {1} := by
            ext t
            simp only [Set.mem_inter_iff, mem_pointsOf_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, TimeInterval.mem_toHalfOpenSet_iff]
            constructor
            · rintro ⟨_, ⟨j, rfl, h1, h2⟩⟩
              simp only [TimeInterval.finite_ts, TimeInterval.finite_te] at h1 h2
              have := ENat.natCast_lt_natCast.mp h2; omega
            · rintro rfl
              exact ⟨⟨TimeInterval.finite 1 2 (by decide), Or.inl rfl, le_rfl,
                ENat.natCast_lt_natCast.mpr (by decide)⟩,
                ⟨TimeInterval.finite 1 2 (by decide), rfl, le_rfl,
                ENat.natCast_lt_natCast.mpr (by decide)⟩⟩
          rw [hpts]
          simp only [Set.mem_singleton_iff]
          constructor
          · rintro rfl
            refine ⟨fun t ht => ?_, fun _ hmem => ?_, fun te hte hmem => ?_⟩
            · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts,
                TimeInterval.finite_te] at ht
              have hlt := ENat.natCast_lt_natCast.mp ht.2
              have hle := ht.1
              simp only [Set.mem_singleton_iff]; omega
            · simp only [TimeInterval.finite_ts] at hmem; omega
            · simp only [TimeInterval.finite_te] at hte
              have := ENat.natCast_inj.mp hte; omega
          · rintro ⟨hsub, _, _⟩
            have hts1 : i.ts = 1 := hsub (TimeInterval.ts_mem_toHalfOpenSet i)
            have hte2 : i.te = 2 := by
              cases hte_eq : i.te with
              | top =>
                exfalso
                have h2 : (2 : ℕ) ∈ i.toHalfOpenSet := by
                  rw [TimeInterval.mem_toHalfOpenSet_iff, hts1, hte_eq]
                  exact ⟨by decide, WithTop.coe_lt_top 2⟩
                have : (2 : ℕ) = 1 := hsub h2
                omega
              | coe e =>
                have hlt : 1 < e := ENat.natCast_lt_natCast.mp (hts1 ▸ hte_eq ▸ i.lt)
                have he_le : e ≤ 2 := by
                  by_contra hgt
                  have h2 : (2 : ℕ) ∈ i.toHalfOpenSet := by
                    rw [TimeInterval.mem_toHalfOpenSet_iff, hts1, hte_eq]
                    exact ⟨by decide, ENat.natCast_lt_natCast.mpr (by omega)⟩
                  have : (2 : ℕ) = 1 := hsub h2
                  omega
                rw [show e = 2 by omega]; rfl
            exact TimeInterval.ext hts1 hte2
        · simp only [maritimeProgram, evalState_tInter, evalState_atom, fig1ModelOmega]
          ext i
          rw [mem_tInterSet_iff, isMaximalInterval_iff]
          have hpts : pointsOf {TimeInterval.finite 1 2 (by decide),
              TimeInterval.finite 7 8 (by decide)} ∩
              pointsOf {TimeInterval.finite 7 8 (by decide)} = {7} := by
            ext t
            simp only [Set.mem_inter_iff, mem_pointsOf_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, TimeInterval.mem_toHalfOpenSet_iff]
            constructor
            · rintro ⟨_, ⟨j, rfl, h1, h2⟩⟩
              simp only [TimeInterval.finite_ts, TimeInterval.finite_te] at h1 h2
              have := ENat.natCast_lt_natCast.mp h2; omega
            · rintro rfl
              exact ⟨⟨TimeInterval.finite 7 8 (by decide), Or.inr rfl, le_rfl,
                ENat.natCast_lt_natCast.mpr (by decide)⟩,
                ⟨TimeInterval.finite 7 8 (by decide), rfl, le_rfl,
                ENat.natCast_lt_natCast.mpr (by decide)⟩⟩
          rw [hpts]
          simp only [Set.mem_singleton_iff]
          constructor
          · rintro rfl
            refine ⟨fun t ht => ?_, fun _ hmem => ?_, fun te hte hmem => ?_⟩
            · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts,
                TimeInterval.finite_te] at ht
              have hlt := ENat.natCast_lt_natCast.mp ht.2
              have hle := ht.1
              simp only [Set.mem_singleton_iff]; omega
            · simp only [TimeInterval.finite_ts] at hmem; omega
            · simp only [TimeInterval.finite_te] at hte
              have := ENat.natCast_inj.mp hte; omega
          · rintro ⟨hsub, _, _⟩
            have hts7 : i.ts = 7 := hsub (TimeInterval.ts_mem_toHalfOpenSet i)
            have hte8 : i.te = 8 := by
              cases hte_eq : i.te with
              | top =>
                exfalso
                have h8 : (8 : ℕ) ∈ i.toHalfOpenSet := by
                  rw [TimeInterval.mem_toHalfOpenSet_iff, hts7, hte_eq]
                  exact ⟨by decide, WithTop.coe_lt_top 8⟩
                have : (8 : ℕ) = 7 := hsub h8
                omega
              | coe e =>
                have hlt : 7 < e := ENat.natCast_lt_natCast.mp (hts7 ▸ hte_eq ▸ i.lt)
                have he_le : e ≤ 8 := by
                  by_contra hgt
                  have h8 : (8 : ℕ) ∈ i.toHalfOpenSet := by
                    rw [TimeInterval.mem_toHalfOpenSet_iff, hts7, hte_eq]
                    exact ⟨by decide, ENat.natCast_lt_natCast.mpr (by omega)⟩
                  have : (8 : ℕ) = 7 := hsub h8
                  omega
                rw [show e = 8 by omega]; rfl
            exact TimeInterval.ext hts7 hte8
    · intro d
      cases d with
      | fishingTrip u pA a pB =>
        cases u; cases a
        simp only [maritimeProgram, evalDynamic_before_ip, evalInterval_dynamic,
          evalDynamic_before_pi, evalInstant_and, evalInstant_endOf, evalInstant_start,
          evalInstant_atom, evalDynamic_contains_interval, evalInterval_state, evalState_atom]
        cases pA <;> cases pB
        · have hstartA : startSet (fig1ModelOmega.vState (.moored () .a)) = {1} :=
            startSet_singleton_finite (by decide)
          rw [hstartA]
          ext i
          simp only [fig1ModelOmega, mem_beforeIP_iff, Set.mem_empty_iff_false, false_iff]
          rintro ⟨te, _, a, ha, hlt, hA, hte1, _, _⟩
          have h1 : te = 1 := hte1
          have : i.ts < a := ha
          omega
        · exact hfish.2.1.symm
        · have hlegB : beforePI
              (endSet (fig1ModelOmega.vState (.moored () .b)) ∩
                fig1ModelOmega.vInstant (.typeFishing ()))
              (containsII (fig1ModelOmega.vState (.underway ()))
                (fig1ModelOmega.vState (.inFishingArea () ()))) = ∅ := by
            rw [hfish.1]
            have hendB : endSet (fig1ModelOmega.vState (.moored () .b)) ∩
                fig1ModelOmega.vInstant (.typeFishing ()) = {8} := by
              simp only [fig1ModelOmega, Set.inter_univ]
              exact endSet_singleton_finite (by decide)
            rw [hendB]
            ext i
            simp only [mem_beforePI_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, _, b, _, hlt, hts8, hB, _, _⟩
            have : b = 3 := congrArg TimeInterval.ts hB
            omega
          rw [hlegB]
          ext i
          simp only [fig1ModelOmega, mem_beforeIP_iff, Set.mem_empty_iff_false, false_iff]
          rintro ⟨_, _, _, _, _, hA, _⟩
          exact hA
        · exact hfish.2.2.symm
  have heq := Program.evalProgram_unique (maritimeProgram Unit MaritimePort Unit)
    mem_fig1Phenomena fig1EvalOrder_isTopologicalOrder hsat_eval hsat_fig1
  exact ⟨heq, heq ▸ hwf_eval⟩

/-- **Figure 1 Kleene `.unknown` Status & Working-Memory Pruning (`fig:window-ex`, lines 512,
671–680)**:
at the end of window `ω` (`t_q = 11`, next-window cutoff `cutoff = 9`):
1. `underway(v) contains in_fishing_area(v, f)` has incomplete interval `[10, (11, ∞))` and Kleene
   status `.unknown`.
2. Propagating via Rule 5 (`propagateBeforePI`, `propagateBeforeIP`) gives `fishing_trip(v,b,f,b)`
   incomplete interval `[8, {u | 12 ≤ u}]` and Kleene status `.unknown`, because `end(moored(v,b))`
   at `t₇ = 8` precedes `[10, t_∘]`.
3. Marking `[7, 8]` (of `moored(v, b)`) non-redundant and pruning at cutoff `9` **retains**
   `[7, 8]` and `[10, ∞)`, while **discarding** the four redundant intervals `[1, 2]`, `[3, 6]`,
   `[4, 5]`, and `[2, 7]`. -/
theorem fig1_window_omega_unknown_and_pruning :
    let u := fig1ModelOmega.vState (.underway ())
    let f := fig1ModelOmega.vState (.inFishingArea () ())
    let mb := fig1ModelOmega.vState (.moored () .b)
    let tq := fig1WindowOmega.tj
    let cutoff := fig1WindowOmega.ti + fig1SlideStep
    let incContains := unknownContainsII u f tq
    let incLegB := propagateBeforePI (endSet mb ∩ fig1ModelOmega.vInstant (.typeFishing ()))
      (containsII u f) incContains
    let incTripBB := propagateBeforeIP incLegB
    let wm : Set TimeInterval :=
      {TimeInterval.finite 1 2 (by decide), TimeInterval.finite 7 8 (by decide),
       TimeInterval.finite 3 6 (by decide), TimeInterval.infinite 10,
       TimeInterval.finite 4 5 (by decide), TimeInterval.finite 2 7 (by decide)}
    let nonRedundant : Set TimeInterval := {TimeInterval.finite 7 8 (by decide)}
    statusOf (containsII u f) incContains = .unknown ∧
    statusOf ∅ incTripBB = .unknown ∧
    pruneWorkingMemory cutoff nonRedundant wm =
      {TimeInterval.finite 7 8 (by decide), TimeInterval.infinite 10} := by
  intro u f mb tq cutoff incContains incLegB incTripBB wm nonRedundant
  have hincC : (⟨10, {x : ℕ | 11 < x}⟩ : IncompleteInterval) ∈ incContains := by
    rw [mem_unknownContainsII_iff]
    refine ⟨Or.inr rfl, ?_, rfl⟩
    rintro ⟨j, hj, hlt⟩
    simp only [f, fig1ModelOmega, Set.mem_singleton_iff] at hj
    subst hj
    simp at hlt
  have hfishU := fig1_window_omega_eval.1
  have hendB : endSet mb ∩ fig1ModelOmega.vInstant (.typeFishing ()) = {8} := by
    simp only [mb, fig1ModelOmega, Set.inter_univ]
    exact endSet_singleton_finite (by decide)
  have hincLegB : (⟨8, {x : ℕ | 11 < x}⟩ : IncompleteInterval) ∈ incLegB := by
    rw [mem_propagateBeforePI_iff, hendB]
    refine ⟨rfl, ⟨10, {x : ℕ | 11 < x}⟩, hincC, by decide, ?_, ?_, rfl⟩
    · rintro ⟨t', ht', h1, _⟩
      dsimp only at h1
      have : t' = 8 := ht'
      omega
    · rintro ⟨j, hj, h1, _⟩
      rw [hfishU] at hj
      simp only [Set.mem_singleton_iff] at hj
      subst hj
      simp at h1
  have hincTripBB :
      (⟨8, {x : ℕ | ∃ d ∈ {y : ℕ | 11 < y}, d < x}⟩ : IncompleteInterval) ∈ incTripBB := by
    rw [mem_propagateBeforeIP_iff]
    exact ⟨⟨8, {x : ℕ | 11 < x}⟩, hincLegB, rfl, rfl⟩
  refine ⟨(statusOf_eq_unknown_iff _ _).mpr ⟨_, hincC⟩,
    (statusOf_eq_unknown_iff _ _).mpr ⟨_, hincTripBB⟩, ?_⟩
  ext i
  rw [mem_pruneWorkingMemory_iff, overlapsNextWindow_iff]
  simp only [wm, nonRedundant, cutoff, fig1WindowOmega, fig1SlideStep,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hi, hov | hnr⟩
    · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; simp only [TimeInterval.finite_te] at hov
        have := ENat.natCast_lt_natCast.mp hov; omega
      · exact Or.inl rfl
      · exfalso; simp only [TimeInterval.finite_te] at hov
        have := ENat.natCast_lt_natCast.mp hov; omega
      · exact Or.inr rfl
      · exfalso; simp only [TimeInterval.finite_te] at hov
        have := ENat.natCast_lt_natCast.mp hov; omega
      · exfalso; simp only [TimeInterval.finite_te] at hov
        have := ENat.natCast_lt_natCast.mp hov; omega
    · exact Or.inl hnr
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inl ?_⟩
      simp only [TimeInterval.infinite_te]
      exact WithTop.coe_lt_top 9

/-- **Figure 1 Window `ω'` Detections (`fig:window-ex`, lines 566–612)**:
after advancing to `ω'`, `underway(v) contains in_fishing_area(v, f)` holds on `{[3, 6], [10, 14]}`,
`fishing_trip(v, b, f, b)` holds on `{[8, 15]}` (`{[t₇, t₁₂]}`), and `fishing_trip(v, a, f, b)`
remains `{[2, 7]}` (in particular `[2, 15]` is NOT detected because `[3, 6]` already intervened
between `t₁ = 2` and `t₉ = 10`). -/
theorem fig1_window_omega'_eval :
    let u' := fig1ModelOmega'.vState (.underway ())
    let f' := fig1ModelOmega'.vState (.inFishingArea () ())
    let ma' := fig1ModelOmega'.vState (.moored () .a)
    let mb' := fig1ModelOmega'.vState (.moored () .b)
    let fishU' := containsII u' f'
    let legA' := beforePI (endSet ma' ∩ fig1ModelOmega'.vInstant (.typeFishing ())) fishU'
    let tripAB' := beforeIP legA' (startSet mb')
    let legB' := beforePI (endSet mb' ∩ fig1ModelOmega'.vInstant (.typeFishing ())) fishU'
    let tripBB' := beforeIP legB' (startSet mb')
    fishU' = {TimeInterval.finite 3 6 (by decide), TimeInterval.finite 10 14 (by decide)} ∧
    tripAB' = {TimeInterval.finite 2 7 (by decide)} ∧
    tripBB' = {TimeInterval.finite 8 15 (by decide)} := by
  intro u' f' ma' mb' fishU' legA' tripAB' legB' tripBB'
  have hfishU' : fishU' =
      {TimeInterval.finite 3 6 (by decide), TimeInterval.finite 10 14 (by decide)} := by
    ext i
    simp only [fishU', mem_containsII_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hiU, _⟩
      exact hiU
    · rintro (rfl | rfl)
      · exact ⟨6, rfl, Or.inl rfl, 4, 5, by decide, by decide, by decide, Or.inl rfl⟩
      · exact ⟨14, rfl, Or.inr rfl, 12, 13, by decide, by decide, by decide, Or.inr rfl⟩
  have hendA' : endSet ma' ∩ fig1ModelOmega'.vInstant (.typeFishing ()) = {2} := by
    simp only [ma', fig1ModelOmega', Set.inter_univ]
    exact endSet_singleton_finite (by decide)
  have hendB' : endSet mb' ∩ fig1ModelOmega'.vInstant (.typeFishing ()) = {8, 16} := by
    ext t
    simp only [mb', fig1ModelOmega', Set.mem_inter_iff, mem_endSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · rintro ⟨ts, hlt, heq | heq⟩
      · left; exact ENat.natCast_inj.mp (congrArg TimeInterval.te heq)
      · right; exact ENat.natCast_inj.mp (congrArg TimeInterval.te heq)
    · rintro (rfl | rfl)
      · exact ⟨7, by decide, Or.inl rfl⟩
      · exact ⟨15, by decide, Or.inr rfl⟩
  have hstartB' : startSet mb' = {7, 15} := by
    ext t
    simp only [mb', fig1ModelOmega', mem_startSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hlt, heq | heq⟩
      · left; exact congrArg TimeInterval.ts heq
      · right; exact congrArg TimeInterval.ts heq
    · rintro (rfl | rfl)
      · exact ⟨8, by decide, Or.inl rfl⟩
      · exact ⟨16, by decide, Or.inr rfl⟩
  have hlegA' : legA' = {TimeInterval.finite 2 6 (by decide)} := by
    ext i
    simp only [legA', hfishU', hendA', mem_beforePI_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hte, b, hb, hlt, hts2, hB, _, hnoB⟩
      rcases hB with hB1 | hB2
      · have hte6 : te = 6 := ENat.natCast_inj.mp (congrArg TimeInterval.te hB1)
        ext
        · exact hts2
        · rw [hte, hte6]; rfl
      · have hb10 : b = 10 := congrArg TimeInterval.ts hB2
        exfalso
        exact hnoB ⟨3, 6, by decide, Or.inl rfl, by omega, by omega⟩
    · rintro rfl
      refine ⟨6, rfl, 3, by decide, by decide, rfl, Or.inl rfl, ?_, ?_⟩
      · rintro ⟨t', rfl, h1, _⟩
        simp only [TimeInterval.finite_ts] at h1; omega
      · rintro ⟨b', te', h', hmem, h1, h2⟩
        rcases hmem with h1' | h2'
        · have : b' = 3 := congrArg TimeInterval.ts h1'; omega
        · have : b' = 10 := congrArg TimeInterval.ts h2'; omega
  have htripAB' : tripAB' = {TimeInterval.finite 2 7 (by decide)} := by
    ext i
    simp only [tripAB', hlegA', hstartB', mem_beforeIP_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hte, a, ha, hlt, hA, hB, _, hnoQ⟩
      have hts2 : i.ts = 2 := congrArg TimeInterval.ts hA
      have ha6 : a = 6 := ENat.natCast_inj.mp (congrArg TimeInterval.te hA)
      rcases hB with hte7 | hte15
      · ext
        · exact hts2
        · rw [hte, hte7]; rfl
      · exfalso; exact hnoQ ⟨7, Or.inl rfl, by omega, by omega⟩
    · rintro rfl
      refine ⟨7, rfl, 6, by decide, by decide, rfl, Or.inl rfl, ?_, ?_⟩
      · rintro ⟨ts', a', h', hmem, h1, _⟩
        have : a' = 6 := ENat.natCast_inj.mp (congrArg TimeInterval.te hmem)
        omega
      · rintro ⟨te', hmem, h1, h2⟩
        rcases hmem with rfl | rfl <;> omega
  have hlegB' : legB' = {TimeInterval.finite 8 14 (by decide)} := by
    ext i
    simp only [legB', hfishU', hendB', mem_beforePI_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hte, b, hb, hlt, hts, hB, _, _⟩
      rcases hB with hB1 | hB2
      · have hb3 : b = 3 := congrArg TimeInterval.ts hB1
        rcases hts with hts8 | hts16 <;> omega
      · have hb10 : b = 10 := congrArg TimeInterval.ts hB2
        have hte14 : te = 14 := ENat.natCast_inj.mp (congrArg TimeInterval.te hB2)
        rcases hts with hts8 | hts16
        · ext
          · exact hts8
          · rw [hte, hte14]; rfl
        · omega
    · rintro rfl
      refine ⟨14, rfl, 10, by decide, by decide, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
      · rintro ⟨t', rfl | rfl, h1, h2⟩ <;>
        · simp only [TimeInterval.finite_ts] at h1; omega
      · rintro ⟨b', te', h', hmem, h1, h2⟩
        simp only [TimeInterval.finite_ts] at h1
        rcases hmem with h1' | h2'
        · have : b' = 3 := congrArg TimeInterval.ts h1'; omega
        · have : b' = 10 := congrArg TimeInterval.ts h2'; omega
  have htripBB' : tripBB' = {TimeInterval.finite 8 15 (by decide)} := by
    ext i
    simp only [tripBB', hlegB', hstartB', mem_beforeIP_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨te, hte, a, ha, hlt, hA, hB, _, _⟩
      have hts8 : i.ts = 8 := congrArg TimeInterval.ts hA
      have ha14 : a = 14 := ENat.natCast_inj.mp (congrArg TimeInterval.te hA)
      rcases hB with hte7 | hte15
      · omega
      · ext
        · exact hts8
        · rw [hte, hte15]; rfl
    · rintro rfl
      refine ⟨15, rfl, 14, by decide, by decide, rfl, Or.inr rfl, ?_, ?_⟩
      · rintro ⟨ts', a', h', hmem, h1, _⟩
        have : a' = 14 := ENat.natCast_inj.mp (congrArg TimeInterval.te hmem)
        omega
      · rintro ⟨te', hmem, h1, h2⟩
        rcases hmem with rfl | rfl <;> omega
  exact ⟨hfishU', htripAB', htripBB'⟩

/-! ### Unconditional Joint Non-Vacuity Witnesses for Main Theorems -/

/-- **Joint Non-Vacuity Witness for Algorithm 2 (`mem_maxRangeAlg_iff`, `ScanSpec`)**:
on `P = {1, 6}`, `Q = {3}`, the scan list `[(1, true, false), (3, false, true), (6, true, false)]`
satisfies `ScanSpec P Q 0`, `maxRangeAlg st` contains both `[1, 3]` and `[6, ∞)` (and nothing else),
and executes in `3` steps. -/
theorem witness_scanSpec_maxRangeAlg :
    let P : Set ℕ := {1, 6}
    let Q : Set ℕ := {3}
    let st : List ScanEntry :=
      [⟨1, true, false⟩, ⟨3, false, true⟩, ⟨6, true, false⟩]
    ScanSpec P Q 0 st ∧
    (∀ i : TimeInterval, i ∈ maxRangeAlg st ↔
      i = TimeInterval.finite 1 3 (by decide) ∨ i = TimeInterval.infinite 6) ∧
    maxRangeAlgSteps st = 3 := by
  intro P Q st
  have hspec : ScanSpec P Q 0 st := by
    rw [scanSpec_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · intro e _; exact Nat.zero_le e.t
    · intro e he
      simp only [st, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [P, Q]
    · intro t _ hPQ
      rcases hPQ with (rfl | rfl) | rfl
      · exact ⟨⟨1, true, false⟩, List.mem_cons_self, rfl⟩
      · exact ⟨⟨6, true, false⟩, by simp [st], rfl⟩
      · exact ⟨⟨3, false, true⟩, by simp [st], rfl⟩
  refine ⟨hspec, fun i => ?_, (maxRangeAlgSteps_eq_length st).trans rfl⟩
  rw [mem_maxRangeAlg_iff hspec, mem_maxRangeSet_iff]
  simp only [P, Q, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hts, _, hte⟩
    rcases hts with h1 | h6
    · left
      cases hte_eq : i.te with
      | top =>
        exfalso
        rw [hte_eq] at hte
        exact hte 3 (by omega) ⟨rfl, by rintro (h | h) <;> omega⟩
      | coe e =>
        rw [hte_eq] at hte
        rcases hte with ⟨rfl, _, _⟩
        exact TimeInterval.ext h1 hte_eq
    · right
      cases hte_eq : i.te with
      | top => exact TimeInterval.ext h6 hte_eq
      | coe e =>
        rw [hte_eq] at hte
        have hlt : 6 < e := ENat.natCast_lt_natCast.mp (h6 ▸ hte_eq ▸ i.lt)
        rcases hte with ⟨rfl, _, _⟩
        omega
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun ts' hlt hP => ?_, rfl, ?_, fun te'' h1 h2 ⟨hQ, _⟩ => ?_⟩
      · simp only [TimeInterval.finite_ts] at hlt
        rcases hP with rfl | rfl <;> omega
      · rintro (h | h) <;> omega
      · simp only [TimeInterval.finite_ts] at h1
        have : te'' = 3 := hQ; omega
    · refine ⟨Or.inr rfl, fun ts' hlt hP => ?_, fun te hlt ⟨hQ, _⟩ => ?_⟩
      · simp only [TimeInterval.infinite_ts] at hlt
        rcases hP with rfl | rfl
        · exact ⟨3, by decide, by decide, rfl, by rintro (h | h) <;> omega⟩
        · omega
      · simp only [TimeInterval.infinite_ts] at hlt
        have : te = 3 := hQ; omega

/-- **Joint Non-Vacuity Witness for Algorithm 3 (`mem_tUnionAlg_iff`, `BoundarySpec`)**:
for Figure 2 intervals `xs = [[1, 3], [4, 6]]`, `ys = [[2, 5]]`, `buildBoundaryList (xs ++ ys)`
satisfies `BoundarySpec (xs ++ ys) 0` and `tUnionAlg` returns exactly `[1, 6]`. -/
theorem witness_boundarySpec_tUnionAlg :
    let xs : List TimeInterval :=
      [TimeInterval.finite 1 3 (by decide), TimeInterval.finite 4 6 (by decide)]
    let ys : List TimeInterval := [TimeInterval.finite 2 5 (by decide)]
    BoundarySpec (xs ++ ys) 0 (buildBoundaryList (xs ++ ys)) ∧
    (∀ i : TimeInterval, i ∈ tUnionAlg (buildBoundaryList (xs ++ ys)) ↔
      i = TimeInterval.finite 1 6 (by decide)) := by
  intro xs ys
  have hspec := boundarySpec_buildBoundaryList (xs ++ ys)
  refine ⟨hspec, fun i => ?_⟩
  rw [mem_tUnionAlg_iff xs ys i, mem_tUnionSet_iff, isMaximalInterval_iff]
  have hpts : pointsOf {j : TimeInterval | j ∈ xs} ∪ pointsOf {j : TimeInterval | j ∈ ys} =
      {t : ℕ | 1 ≤ t ∧ t < 6} := by
    ext t
    simp only [Set.mem_union, mem_pointsOf_iff, Set.mem_ofPred_eq, xs, ys, List.mem_cons,
      List.not_mem_nil, or_false, TimeInterval.mem_toHalfOpenSet_iff]
    constructor
    · rintro (⟨j, rfl | rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩) <;>
      · simp only [TimeInterval.finite_ts, TimeInterval.finite_te] at h1 h2
        have := ENat.natCast_lt_natCast.mp h2
        omega
    · rintro ⟨h1, h2⟩
      by_cases ht3 : t < 3
      · left
        refine ⟨TimeInterval.finite 1 3 (by decide), Or.inl rfl, ?_, ?_⟩
        · simp only [TimeInterval.finite_ts]; omega
        · simp only [TimeInterval.finite_te]; exact ENat.natCast_lt_natCast.mpr ht3
      · by_cases ht5 : t < 5
        · right
          refine ⟨TimeInterval.finite 2 5 (by decide), rfl, ?_, ?_⟩
          · simp only [TimeInterval.finite_ts]; omega
          · simp only [TimeInterval.finite_te]; exact ENat.natCast_lt_natCast.mpr ht5
        · left
          refine ⟨TimeInterval.finite 4 6 (by decide), Or.inr rfl, ?_, ?_⟩
          · simp only [TimeInterval.finite_ts]; omega
          · simp only [TimeInterval.finite_te]; exact ENat.natCast_lt_natCast.mpr h2
  rw [hpts]
  constructor
  · rintro ⟨hsub, hleft, hright⟩
    have hts1 : 1 ≤ i.ts := (hsub (TimeInterval.ts_mem_toHalfOpenSet i)).1
    have hts_le : i.ts ≤ 1 := by
      by_contra hgt
      have hpos : 0 < i.ts := by omega
      have hts_lt6 : i.ts < 6 := (hsub (TimeInterval.ts_mem_toHalfOpenSet i)).2
      exact hleft hpos ⟨by omega, by omega⟩
    have hts_eq : i.ts = 1 := by omega
    have hfin : i.IsFinite := by
      by_contra hinf
      have htop : i.te = ⊤ := by
        rw [TimeInterval.isFinite_iff] at hinf
        cases hte : i.te with
        | top => rfl
        | coe n => exact absurd ⟨n, hte⟩ hinf
      have hmem6 : 6 ∈ i.toHalfOpenSet := by
        rw [TimeInterval.mem_toHalfOpenSet_iff, hts_eq, htop]
        exact ⟨by decide, WithTop.coe_lt_top 6⟩
      have := (hsub hmem6).2
      omega
    obtain ⟨e, he⟩ := (TimeInterval.isFinite_iff i).mp hfin
    have hlt_e : 1 < e := ENat.natCast_lt_natCast.mp (hts_eq ▸ he ▸ i.lt)
    have he_le : e ≤ 6 := by
      have hmem : e - 1 ∈ i.toHalfOpenSet := by
        rw [TimeInterval.mem_toHalfOpenSet_iff, hts_eq, he]
        exact ⟨by omega, ENat.natCast_lt_natCast.mpr (by omega)⟩
      have := (hsub hmem).2
      omega
    have he_ge : 6 ≤ e := by
      by_contra hlt6
      exact hright e he ⟨by omega, by omega⟩
    ext
    · exact hts_eq
    · rw [he, show e = 6 by omega]; rfl
  · rintro rfl
    refine ⟨fun t ht => ?_, fun _ hmem => ?_, fun te hte hmem => ?_⟩
    · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te] at ht
      exact ⟨ht.1, ENat.natCast_lt_natCast.mp ht.2⟩
    · simp only [TimeInterval.finite_ts, Set.mem_ofPred_eq] at hmem; omega
    · simp only [TimeInterval.finite_te] at hte
      simp only [Set.mem_ofPred_eq] at hmem
      have : te = 6 := (ENat.natCast_inj.mp hte).symm
      omega

/-- **Joint Non-Vacuity Witness for Algorithm 4 (`mem_beforeAlg_complete_iff`,
`beforeAlg_incomplete_correct`, `IsOrderedFiniteStateList`)**:
on `phiInts = [[1, 2], [4, 5], [8, 9]]` and `psiInts = [[6, 7]]`, both lists satisfy
`IsOrderedFiniteStateList`, `beforeAlg` detects complete interval `[4, 7]` (and nothing else),
produces incomplete interval `[8, {u | 11 ≤ u}]`, and executes in at most `10` steps. -/
theorem witness_beforeAlg_joint :
    let phiInts : List TimeInterval :=
      [TimeInterval.finite 1 2 (by decide), TimeInterval.finite 4 5 (by decide),
       TimeInterval.finite 8 9 (by decide)]
    let psiInts : List TimeInterval := [TimeInterval.finite 6 7 (by decide)]
    IsOrderedFiniteStateList phiInts ∧
    IsOrderedFiniteStateList psiInts ∧
    (∀ i : TimeInterval, i ∈ (beforeAlg phiInts psiInts 10).complete ↔
      i = TimeInterval.finite 4 7 (by decide)) ∧
    (beforeAlg phiInts psiInts 10).incomplete = [⟨8, {u : ℕ | 11 ≤ u}⟩] ∧
    (beforeAlg phiInts psiInts 10).steps ≤ 3 * phiInts.length + psiInts.length := by
  intro phiInts psiInts
  have hphi : IsOrderedFiniteStateList phiInts := by
    rw [isOrderedFiniteStateList_iff]
    refine ⟨?_, ?_⟩
    · simp only [phiInts, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, fun _ h => False.elim h⟩
      · rintro v (rfl | rfl) <;>
        · simp only [TimeInterval.finite_te, TimeInterval.finite_ts]
          exact ENat.natCast_lt_natCast.mpr (by decide)
      · rintro v rfl
        simp only [TimeInterval.finite_te, TimeInterval.finite_ts]
        exact ENat.natCast_lt_natCast.mpr (by decide)
    · intro x hx
      simp only [phiInts, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact TimeInterval.isFinite_finite _
  have hpsi : IsOrderedFiniteStateList psiInts := by
    rw [isOrderedFiniteStateList_iff]
    refine ⟨by simp [psiInts], fun x hx => ?_⟩
    simp only [psiInts, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact TimeInterval.isFinite_finite _
  refine ⟨hphi, hpsi, fun i => ?_, ?_, beforeAlg_steps_le phiInts psiInts 10⟩
  · rw [mem_beforeAlg_complete_iff 10 hphi hpsi i, mem_beforeII_iff]
    simp only [Set.mem_ofPred_eq, phiInts, psiInts, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨te, hte, a, b, ha, hb, hab, hA, hB, hnoA, _⟩
      have hb6 : b = 6 := congrArg TimeInterval.ts hB
      have hte7 : te = 7 := ENat.natCast_inj.mp (congrArg TimeInterval.te hB)
      rcases hA with h1 | h4 | h8
      · exfalso
        have ha2 : a = 2 := ENat.natCast_inj.mp (congrArg TimeInterval.te h1)
        exact hnoA ⟨4, 5, by decide, Or.inr (Or.inl rfl), by omega, by omega⟩
      · have hts4 : i.ts = 4 := congrArg TimeInterval.ts h4
        ext
        · exact hts4
        · rw [hte, hte7]; rfl
      · have ha9 : a = 9 := ENat.natCast_inj.mp (congrArg TimeInterval.te h8)
        omega
    · rintro rfl
      refine ⟨7, rfl, 5, 6, by decide, by decide, by decide, Or.inr (Or.inl rfl), rfl, ?_, ?_⟩
      · rintro ⟨ts', a', h', hmem, h1, h2⟩
        rcases hmem with h1' | h4' | h8'
        · have : a' = 2 := ENat.natCast_inj.mp (congrArg TimeInterval.te h1'); omega
        · have : a' = 5 := ENat.natCast_inj.mp (congrArg TimeInterval.te h4'); omega
        · have : a' = 9 := ENat.natCast_inj.mp (congrArg TimeInterval.te h8'); omega
      · rintro ⟨b', te', h', hmem, h1, h2⟩
        have : b' = 6 := congrArg TimeInterval.ts hmem; omega
  · rw [beforeAlg_incomplete_correct 10 hphi hpsi]
    have hlast : phiInts.getLast? = some (TimeInterval.finite 8 9 (by decide)) := rfl
    rw [hlast]
    have hall : ∀ y ∈ psiInts, (y.ts : ℕ∞) ≤ (TimeInterval.finite 8 9 (by decide)).te := by
      intro y hy
      simp only [psiInts, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      simp only [TimeInterval.finite_ts, TimeInterval.finite_te]
      exact ENat.natCast_le_natCast.mpr (by decide)
    dsimp only
    rw [ite_eq_left_iff.mpr fun h => absurd hall h]
    exact createIncompleteBefore_singleton_finite (by decide) 10

/-- **Joint Non-Vacuity Witness for `beforeII_pruning_soundness` (Algorithm 1)**:
on `A = {[1, 2], [4, 5]}`, `B = {[6, 7]}`, `A_fut = ∅`, `B_fut = {[12, 13]}`, `tq = 10`,
`cutoff = 9`, `i₀ = [1, 2]` satisfies every hypothesis of `beforeII_pruning_soundness`, and
removing `[1, 2]` preserves the future detection `[4, 13]` overlapping `(9, ∞)`. -/
theorem witness_beforeII_pruning_soundness :
    let A : Set TimeInterval :=
      {TimeInterval.finite 1 2 (by decide), TimeInterval.finite 4 5 (by decide)}
    let B : Set TimeInterval := {TimeInterval.finite 6 7 (by decide)}
    let B_fut : Set TimeInterval := {TimeInterval.finite 12 13 (by decide)}
    let i₀ := TimeInterval.finite 1 2 (by decide)
    let i13 := TimeInterval.finite 4 13 (by decide)
    overlapsNextWindow 9 i13 ∧
    (i13 ∈ beforeII ((A \ {i₀}) ∪ ∅) (B ∪ B_fut) ↔ i13 ∈ beforeII (A ∪ ∅) (B ∪ B_fut)) := by
  intro A B B_fut i₀ i13
  have hov : overlapsNextWindow 9 i13 := by
    rw [overlapsNextWindow_iff]
    simp only [i13, TimeInterval.finite_te]
    exact ENat.natCast_lt_natCast.mpr (by decide)
  refine ⟨hov, beforeII_pruning_soundness (tq := 10) (cutoff := 9) (a₀ := 2) rfl ?_ ?_ ?_ hov⟩
  · exact ⟨4, 5, by decide, Or.inr rfl, by decide, by decide⟩
  · intro b te hb _ hB _ _
    simp only [B, Set.mem_singleton_iff] at hB
    have : te = 7 := ENat.natCast_inj.mp (congrArg TimeInterval.te hB)
    omega
  · intro j hj
    simp only [B_fut, Set.mem_singleton_iff] at hj
    subst hj
    decide

/-- **Joint Non-Vacuity Witness for `maxRange_stream_extension_inertia` (`main.tex:514`)**:
on `P = {3, 10}`, `Q = {6}` up to `tq = 11`, extending with `Q' = {6, 14}` preserves `[3, 6]` and
closes `[10, ∞)` to `[10, 14]` (exact `underway(v)` transition in Figure 1). -/
theorem witness_maxRange_stream_extension :
    let P : Set ℕ := {3, 10}
    let Q : Set ℕ := {6}
    let Q' : Set ℕ := {6, 14}
    TimeInterval.finite 3 6 (by decide) ∈ maxRangeSet P Q ∧
    TimeInterval.infinite 10 ∈ maxRangeSet P Q ∧
    TimeInterval.finite 3 6 (by decide) ∈ maxRangeSet P Q' ∧
    TimeInterval.finite 10 14 (by decide) ∈ maxRangeSet P Q' := by
  intro P Q Q'
  have h36 : TimeInterval.finite 3 6 (by decide) ∈ maxRangeSet P Q := by
    rw [mem_maxRangeSet_iff]
    refine ⟨Or.inl rfl, fun ts' hlt hP => ?_, rfl, by simp [P], fun te'' h1 h2 ⟨hQ, _⟩ => ?_⟩
    · simp only [TimeInterval.finite_ts] at hlt
      rcases hP with rfl | rfl <;> omega
    · simp only [TimeInterval.finite_ts] at h1
      have : te'' = 6 := hQ; omega
  have h10inf : TimeInterval.infinite 10 ∈ maxRangeSet P Q := by
    rw [mem_maxRangeSet_iff]
    refine ⟨Or.inr rfl, fun ts' hlt hP => ?_, fun te hlt ⟨hQ, _⟩ => ?_⟩
    · simp only [TimeInterval.infinite_ts] at hlt
      rcases hP with rfl | rfl
      · exact ⟨6, by decide, by decide, rfl, by simp [P]⟩
      · omega
    · simp only [TimeInterval.infinite_ts] at hlt
      have : te = 6 := hQ; omega
  have hiner := maxRange_stream_extension_inertia P Q P Q' 11
    (fun t ht => by rcases ht with rfl | rfl <;> decide)
    (fun t ht => by rcases ht with rfl; decide)
    (fun _ _ => Iff.rfl)
    (fun t ht => by
      simp only [Q, Q', Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · rfl
        · omega
      · intro h; exact Or.inl h)
  have h1014 : TimeInterval.finite 10 14 (by decide) ∈ maxRangeSet P Q' := by
    rw [mem_maxRangeSet_iff]
    refine ⟨Or.inr rfl, fun ts' hlt hP => ?_, Or.inr rfl, by simp [P],
      fun te'' h1 h2 ⟨hQ', _⟩ => ?_⟩
    · simp only [TimeInterval.finite_ts] at hlt
      rcases hP with rfl | rfl
      · exact ⟨6, by decide, by decide, Or.inl rfl, by simp [P]⟩
      · omega
    · simp only [TimeInterval.finite_ts] at h1
      rcases hQ' with rfl | rfl <;> omega
  exact ⟨h36, h10inf, hiner.1 3 6 (by decide) h36, h1014⟩

end

end Papers.arxiv_2108_13365

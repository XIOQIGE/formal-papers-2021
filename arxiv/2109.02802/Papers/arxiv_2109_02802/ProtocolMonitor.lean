module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannick Chevalier, Michaël Rusinowitch,
   "Implementing Security Protocol Monitors", arXiv:2109.02802,
   https://arxiv.org/abs/2109.02802, DOI: https://doi.org/10.4204/EPTCS.342.3. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2109_02802.Compilation

import TauCeti.ModelTheory.Term.Substitution

/-!
# Protocols, Monitors, Execution Logs, Attack Presentations, and Monitor Synthesis

This module formalizes Section 2.5 ("Protocol implementation and execution"), Section 3
("Protocol monitor"), and Sections 3.1–3.2 ("Attack presentation" and "Monitor Synthesis") of
Chevalier and Rusinowitch, *Implementing Security Protocol Monitors*
(`arXiv:2109.02802`, `main.tex:816-1153`).

## Main definitions

- `Protocol`: a protocol `P = (Ξ_P, tr_P)` (Definition 10, `def:protocol`).
- `ProtocolImplementation`, `ProtocolImplementation.IsImplOf`,
  `ProtocolImplementation.IsPrudentImplOf`: protocol implementations and prudent implementations
  (Definition 11, `def:protocol:implementation`).
- `ProtocolExecution`, `ProtocolExecution.IsExecutionOf`, `ProtocolExecution.IsHonest`: protocol
  executions and honest executions (Definition 12, `def:protocol:execution`).
- `Protocol.IsMonitorFor`: protocol monitors (Definition 13, `def:protocol:monitor`).
- `IsExecutionLog`, `executionLog`: execution logs of `E` for monitor `M` (Definition 14,
  `def:log:execution`).
- `AttackDefinition`, `AttackDefinition.IsAttackOn`, `attackPresentation`,
  `DeductionSystem.IsDetectable`, `DeductionSystem.AttackDetectabilitySet`: attack definitions,
  presentations, and detectability (Definitions 15–16, `def:attack:definition`,
  `def:attack:presentation`, and Decision Problem `AttackDetectability`).

## Main results

- `monitor_frame_accepts_of_prudent`: under a prudent protocol implementation `I_P`, any monitor
  implementation `I_M` automatically accepts every honest participant's inputs.
- `monitor_eval_refines`: Proposition 1 (`prop:unique:input`), showing that
  `Φ_M(R_E(ξ)) · input(tr_E(ξ))` refines `tr_M(R_E(ξ))`.
- `executionLog_exists_unique`: Proposition 2 (`prop:unique:execution:log`), establishing existence
  and uniqueness of the execution log.
- `executionLog_equiv_of_impls`: independence of the execution log (modulo `=_{E}`) from the
  choice of monitor implementation `I_M` under a prudent protocol implementation (`main.tex:1021`).
- `attackPresentation_detectable_iff_of_impls`: attack detectability depends only on the monitor
  `M`, not on its implementation `I_M`.
- `monitor_synthesis_distinguishing_test`: Section 3.2 monitor synthesis (`main.tex:1133-1140`),
  producing a distinguishing equality/disequality test from `P_Λ^f ∪ P_{Λ'}^f` for every
  detectable attack presentation `(Λ, Λ')`.
-/

public section

namespace Papers.arxiv_2109_02802

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Protocols, implementations, and executions (Definitions 10–12) -/

/-- A protocol `P = (Ξ_P, tr_P)` (Definition 10, `def:protocol`) associates a trace to each strand
(role) in a finite set `strands`. -/
@[ext] structure Protocol (D : DeductionSystem.{u}) (Strand : Type v) (α : Type w) :
    Type max u v w where
  /-- Finite set of strands (roles) `Ξ_P`. -/
  strands : Finset Strand
  /-- Role trace map `tr_P`. -/
  trace : Strand → Trace (D.lang.Term α)

namespace Protocol

variable {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}

/-- A strand `ξ` is positive in `P` (`main.tex:842-844`) if `tr_P(ξ)` is a positive trace. -/
def IsPositiveStrand (P : Protocol D Strand α) (ξ : Strand) : Prop :=
  Trace.IsPositive (P.trace ξ)

/-- A protocol `P` is executable if every role trace `tr_P(ξ)` (`ξ ∈ Ξ_P`) is executable. -/
def IsExecutable (P : Protocol D Strand α) : Prop :=
  ∀ ξ ∈ P.strands, D.IsExecutable (P.trace ξ)

end Protocol

/-- A protocol implementation `I_P = (Ξ_P, Φ_P)` (Definition 11, `def:protocol:implementation`)
maps each role `ξ ∈ Ξ_P` to an active frame `Φ_P(ξ)`. -/
structure ProtocolImplementation (D : DeductionSystem.{u}) (Strand : Type v) :
    Type max u v where
  /-- Finite set of roles `Ξ_P`. -/
  strands : Finset Strand
  /-- Length of the active frame assigned to each role. -/
  frameLen : Strand → ℕ
  /-- Active frame `Φ_P(ξ)` assigned to each role `ξ`. -/
  frame : (ξ : Strand) → ActiveFrame D (frameLen ξ)

namespace ProtocolImplementation

variable {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}

/-- `I_P` is an implementation of protocol `P` (Definition 11, `def:protocol:implementation`) if
`I_P.strands = P.strands` and `Φ_P(ξ)` implements `tr_P(ξ)` for every `ξ ∈ Ξ_P`. -/
def IsImplOf (I_P : ProtocolImplementation D Strand) (P : Protocol D Strand α) : Prop :=
  I_P.strands = P.strands ∧ ∀ ξ ∈ P.strands, (I_P.frame ξ).IsImplementation (P.trace ξ)

/-- Semantic characterization of `ProtocolImplementation.IsImplOf`. -/
theorem isImplOf_iff (I_P : ProtocolImplementation D Strand) (P : Protocol D Strand α) :
    I_P.IsImplOf P ↔
      I_P.strands = P.strands ∧ ∀ ξ ∈ P.strands, (I_P.frame ξ).IsImplementation (P.trace ξ) := by
  rfl

/-- `I_P` is a prudent implementation of protocol `P` (Definition 11) if `I_P.strands = P.strands`
and `Φ_P(ξ)` is a prudent implementation of `tr_P(ξ)` for every `ξ ∈ Ξ_P`. -/
def IsPrudentImplOf (I_P : ProtocolImplementation D Strand) (P : Protocol D Strand α) : Prop :=
  I_P.strands = P.strands ∧ ∀ ξ ∈ P.strands, (I_P.frame ξ).IsPrudentImplementation (P.trace ξ)

/-- Semantic characterization of `ProtocolImplementation.IsPrudentImplOf`. -/
theorem isPrudentImplOf_iff (I_P : ProtocolImplementation D Strand) (P : Protocol D Strand α) :
    I_P.IsPrudentImplOf P ↔
      I_P.strands = P.strands ∧
        ∀ ξ ∈ P.strands, (I_P.frame ξ).IsPrudentImplementation (P.trace ξ) := by
  rfl

/-- Every prudent implementation of `P` is an implementation of `P`. -/
theorem IsPrudentImplOf.isImplOf {I_P : ProtocolImplementation D Strand}
    {P : Protocol D Strand α} (h : I_P.IsPrudentImplOf P) : I_P.IsImplOf P :=
  ⟨h.1, fun ξ hξ => ((ActiveFrame.isPrudentImplementation_iff _ _).mp (h.2 ξ hξ)).1⟩

end ProtocolImplementation

/-- A protocol execution triple `E = (Ξ_E, tr_E, R_E)` (Definition 12, `def:protocol:execution`),
where `role ξ = none` denotes the intruder `I` and `role ξ = some r` denotes honest role `r`. -/
@[ext] structure ProtocolExecution (D : DeductionSystem.{u}) (Strand : Type v) (α : Type w) :
    Type max u v w where
  /-- Finite set of participant strands `Ξ_E`. -/
  participants : Finset Strand
  /-- Trace `tr_E(ξ)` executed by each participant `ξ`. -/
  trace : Strand → Trace (D.lang.Term α)
  /-- Role map `R_E : Ξ_E → Ξ_P ∪ {I}`, with `none` representing the intruder `I`. -/
  role : Strand → Option Strand

namespace ProtocolExecution

variable {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}

/-- `E` is a protocol execution of `I_P` (Definition 12, `def:protocol:execution`) if
`Ξ_E` is disjoint from `Ξ_P` and every honest participant `ξ ∈ Ξ_E` with `R_E(ξ) = r` executes
`Φ_P(r)`. -/
def IsExecutionOf (E : ProtocolExecution D Strand α)
    (I_P : ProtocolImplementation D Strand) : Prop :=
  Disjoint E.participants I_P.strands ∧
    ∀ ξ ∈ E.participants, ∀ r, E.role ξ = some r →
      r ∈ I_P.strands ∧ (I_P.frame r).IsExecution (E.trace ξ)

/-- Semantic characterization of `ProtocolExecution.IsExecutionOf`. -/
theorem isExecutionOf_iff (E : ProtocolExecution D Strand α)
    (I_P : ProtocolImplementation D Strand) :
    E.IsExecutionOf I_P ↔
      Disjoint E.participants I_P.strands ∧
        ∀ ξ ∈ E.participants, ∀ r, E.role ξ = some r →
          r ∈ I_P.strands ∧ (I_P.frame r).IsExecution (E.trace ξ) := by
  rfl

/-- A protocol execution is honest (`main.tex:883-884`) if no participant plays the intruder `I`. -/
def IsHonest (E : ProtocolExecution D Strand α) : Prop :=
  ∀ ξ ∈ E.participants, (E.role ξ).isSome

/-- Semantic characterization of `ProtocolExecution.IsHonest`. -/
theorem isHonest_iff (E : ProtocolExecution D Strand α) :
    E.IsHonest ↔ ∀ ξ ∈ E.participants, (E.role ξ).isSome := by
  rfl

/-- Every participant in an honest execution has a non-intruder role. -/
theorem IsHonest.role_isSome {E : ProtocolExecution D Strand α} (hHon : E.IsHonest)
    {ξ : Strand} (hξ : ξ ∈ E.participants) : (E.role ξ).isSome :=
  hHon ξ hξ

/-- The finite set `Ξ_E \ R_E⁻¹(I)` of honest participants in `E`. -/
def honestParticipants (E : ProtocolExecution D Strand α) : Finset Strand :=
  E.participants.filter (fun ξ => (E.role ξ).isSome)

/-- The honest restriction `(Ξ_E \ R_E⁻¹(I), tr_E, R_E)` of an execution `E`. -/
def toHonest (E : ProtocolExecution D Strand α) : ProtocolExecution D Strand α where
  participants := E.honestParticipants
  trace := E.trace
  role := E.role

/-- Participants of `E.toHonest` are `E.honestParticipants`. -/
@[simp] theorem toHonest_participants (E : ProtocolExecution D Strand α) :
    E.toHonest.participants = E.honestParticipants := by
  rfl

/-- Traces of `E.toHonest` coincide with `E.trace`. -/
@[simp] theorem toHonest_trace (E : ProtocolExecution D Strand α) :
    E.toHonest.trace = E.trace := by
  rfl

/-- Role map of `E.toHonest` coincides with `E.role`. -/
@[simp] theorem toHonest_role (E : ProtocolExecution D Strand α) :
    E.toHonest.role = E.role := by
  rfl

/-- `E.toHonest` is always an honest execution. -/
theorem toHonest_isHonest (E : ProtocolExecution D Strand α) : E.toHonest.IsHonest := by
  intro ξ hξ
  simp only [toHonest, honestParticipants, Finset.mem_filter] at hξ
  exact hξ.2

/-- If `E` is an execution of `I_P`, then `E.toHonest` is also an execution of `I_P`. -/
theorem IsExecutionOf.toHonest {E : ProtocolExecution D Strand α}
    {I_P : ProtocolImplementation D Strand} (h : E.IsExecutionOf I_P) :
    E.toHonest.IsExecutionOf I_P := by
  refine ⟨Disjoint.mono_left (Finset.filter_subset _ _) h.1, fun ξ hξ r hr => ?_⟩
  simp only [ProtocolExecution.toHonest, honestParticipants, Finset.mem_filter] at hξ
  exact h.2 ξ hξ.1 r hr

/-- Membership in `E.honestParticipants` means `ξ ∈ E.participants` and `E.role ξ` is `some`. -/
theorem mem_honestParticipants_iff {E : ProtocolExecution D Strand α} {ξ : Strand} :
    ξ ∈ E.honestParticipants ↔ ξ ∈ E.participants ∧ (E.role ξ).isSome :=
  Finset.mem_filter

end ProtocolExecution

/-! ### Protocol monitors and Proposition 1 (`def:protocol:monitor`, `prop:unique:input`) -/

namespace Protocol

variable {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}

/-- `M` is a monitor for protocol `P` (Definition 13, `def:protocol:monitor`) if `Ξ_M = Ξ_P`,
`M` is executable, and `input(tr_M(ξ)) = input(tr_P(ξ))` for every `ξ ∈ Ξ_M`. -/
def IsMonitorFor (M P : Protocol D Strand α) : Prop :=
  M.strands = P.strands ∧ M.IsExecutable ∧
    ∀ ξ ∈ M.strands, Trace.input (M.trace ξ) = Trace.input (P.trace ξ)

/-- Semantic characterization of `Protocol.IsMonitorFor`. -/
theorem isMonitorFor_iff (M P : Protocol D Strand α) :
    M.IsMonitorFor P ↔
      M.strands = P.strands ∧ M.IsExecutable ∧
        ∀ ξ ∈ M.strands, Trace.input (M.trace ξ) = Trace.input (P.trace ξ) := by
  rfl

/-- Semantic characterization of `Protocol.IsExecutable`. -/
theorem isExecutable_iff (P : Protocol D Strand α) :
    P.IsExecutable ↔ ∀ ξ ∈ P.strands, D.IsExecutable (P.trace ξ) := by
  rfl

end Protocol

/-- Under a prudent protocol implementation `I_P`, the input trace `input(tr_E(ξ))` of any honest
participant `ξ` playing role `r` refines `input(tr_M(r))`. -/
theorem honest_input_refines_monitor {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    {P M : Protocol D Strand α} {I_P : ProtocolImplementation D Strand}
    {E : ProtocolExecution D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hExec : E.IsExecutionOf I_P) {ξ r : Strand}
    (hξ : ξ ∈ E.participants) (hr : E.role ξ = some r) :
    D.Refines (Trace.input (E.trace ξ)) (Trace.input (M.trace r)) := by
  obtain ⟨hrIP, hEx⟩ := hExec.2 ξ hξ r hr
  have hrP : r ∈ P.strands := hPrud.1 ▸ hrIP
  have hrM : r ∈ M.strands := hMon.1.symm ▸ hrP
  have hAccEx : (I_P.frame r).Accepts (Trace.input (E.trace ξ)) :=
    ((ActiveFrame.isImplementation_iff _ _).mp hEx).1
  have hRefP : D.Refines (Trace.input (E.trace ξ)) (Trace.input (P.trace r)) :=
    ((ActiveFrame.isPrudentImplementation_iff _ _).mp (hPrud.2 r hrP)).2
      (Trace.input (E.trace ξ)) (Trace.isPositive_input _) hAccEx
  rwa [hMon.2.2 r hrM]

/-- Under a prudent protocol implementation `I_P`, any implementation `I_M` of a monitor `M` for
`P` automatically accepts `input(tr_E(ξ))` for every honest participant `ξ`. -/
theorem monitor_frame_accepts_of_prudent {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {E : ProtocolExecution D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hExec : E.IsExecutionOf I_P) {ξ r : Strand}
    (hξ : ξ ∈ E.participants) (hr : E.role ξ = some r) :
    (I_M.frame r).Accepts (Trace.input (E.trace ξ)) := by
  have hrIP : r ∈ I_P.strands := (hExec.2 ξ hξ r hr).1
  have hrM : r ∈ M.strands := hMon.1.symm ▸ (hPrud.1 ▸ hrIP)
  have hRef := honest_input_refines_monitor hMon hPrud hExec hξ hr
  have hAccM : (I_M.frame r).Accepts (Trace.input (M.trace r)) :=
    ((ActiveFrame.isImplementation_iff _ _).mp (hIM.2 r hrM)).1
  refine ⟨Trace.isPositive_input _, hRef.length_eq.trans hAccM.length_eq, ?_⟩
  rw [D.satisfiesTestSystem_iff]
  intro eq heq
  have hsatM : Trace.SatisfiesEq D (Trace.input (M.trace r))
      (eq.1.relabel (Fin.cast hAccM.length_eq.symm))
      (eq.2.relabel (Fin.cast hAccM.length_eq.symm)) := by
    have hs := (D.satisfiesTestSystem_iff _ _).mp hAccM.satisfiesTests eq heq
    rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq,
      D.evalContext_relabel, D.evalContext_relabel]
    exact hs
  have hsatE := hRef.preserves_eq _ _ hsatM
  rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq,
    Term.relabel_relabel, Term.relabel_relabel,
    D.evalContext_relabel, D.evalContext_relabel] at hsatE
  exact hsatE

/-- **Proposition 1 (`prop:unique:input`, `main.tex:934-980`)**: Let `P` be a protocol, `M` a
monitor of `P`, `I_P` a prudent implementation of `P`, `I_M` any implementation of `M`, and `E`
an honest execution of `I_P`. For every participant `ξ ∈ Ξ_E`, if `Φ_M(R_E(ξ))` accepts
`input(tr_E(ξ))`, then `Φ_M(R_E(ξ)) · input(tr_E(ξ))` refines `tr_M(R_E(ξ))`. -/
theorem monitor_eval_refines {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {E : ProtocolExecution D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hExec : E.IsExecutionOf I_P) (hHon : E.IsHonest)
    {ξ : Strand} (hξ : ξ ∈ E.participants)
    (hAcc : (I_M.frame ((E.role ξ).get (hHon.role_isSome hξ))).Accepts (Trace.input (E.trace ξ))) :
    D.Refines
      ((I_M.frame ((E.role ξ).get (hHon.role_isSome hξ))).eval (Trace.input (E.trace ξ)) hAcc)
      (M.trace ((E.role ξ).get (hHon.role_isSome hξ))) := by
  set r := (E.role ξ).get (hHon.role_isSome hξ)
  have hr : E.role ξ = some r := (Option.some_get (hHon.role_isSome hξ)).symm
  have hrIP : r ∈ I_P.strands := (hExec.2 ξ hξ r hr).1
  have hrM : r ∈ M.strands := hMon.1.symm ▸ (hPrud.1 ▸ hrIP)
  have hRefIn : D.Refines (Trace.input (E.trace ξ)) (Trace.input (M.trace r)) :=
    honest_input_refines_monitor hMon hPrud hExec hξ hr
  obtain ⟨hAccM, hEqM⟩ := (ActiveFrame.isImplementation_iff _ _).mp (hIM.2 r hrM)
  have hLenFrame : I_M.frameLen r = (M.trace r).length :=
    (hIM.2 r hrM).length_eq
  have hLenEval : ((I_M.frame r).eval (Trace.input (E.trace ξ)) hAcc).length =
      (M.trace r).length := by
    rw [ActiveFrame.eval_length, hLenFrame]
  have hPolEval : ((I_M.frame r).eval (Trace.input (E.trace ξ)) hAcc).map LabeledMsg.polarity =
      (M.trace r).map LabeledMsg.polarity := by
    rw [ActiveFrame.eval_polarities, (hIM.2 r hrM).polarities_eq]
  refine ⟨hLenEval, hPolEval, fun c₁ c₂ hSatM => ?_⟩
  let d₁ : D.Context (I_M.frameLen r) := c₁.relabel (Fin.cast hLenFrame.symm)
  let d₂ : D.Context (I_M.frameLen r) := c₂.relabel (Fin.cast hLenFrame.symm)
  -- Step 1: Transfer `M.trace r ⊨ c₁ = c₂` to `Φ_M(r) · input(tr_M(r)) ⊨ c₁ = c₂`.
  have hEvalM_c₁ := hEqM.symm.evalContext c₁
  have hEvalM_c₂ := hEqM.symm.evalContext c₂
  have hSatEvalM : D.EqRel
      (Trace.evalContext D ((I_M.frame r).eval (Trace.input (M.trace r)) hAccM)
        (d₁.relabel (Fin.cast ((I_M.frame r).eval_length (Trace.input (M.trace r)) hAccM).symm)))
      (Trace.evalContext D ((I_M.frame r).eval (Trace.input (M.trace r)) hAccM)
        (d₂.relabel
          (Fin.cast ((I_M.frame r).eval_length (Trace.input (M.trace r)) hAccM).symm))) := by
    have h₁ : d₁.relabel
        (Fin.cast ((I_M.frame r).eval_length (Trace.input (M.trace r)) hAccM).symm) =
        c₁.relabel (Fin.cast hEqM.symm.length_eq) := by
      simp only [d₁, Term.relabel_relabel]
      rfl
    have h₂ : d₂.relabel
        (Fin.cast ((I_M.frame r).eval_length (Trace.input (M.trace r)) hAccM).symm) =
        c₂.relabel (Fin.cast hEqM.symm.length_eq) := by
      simp only [d₂, Term.relabel_relabel]
      rfl
    rw [h₁, h₂]
    exact DeductionSystem.EqRel.trans (DeductionSystem.EqRel.symm hEvalM_c₁)
      (DeductionSystem.EqRel.trans ((Trace.satisfiesEq_iff _ _ _ _).mp hSatM) hEvalM_c₂)
  -- Step 2: Reduce to input variables of `Φ_M(r)` via `evalContext_eval`.
  rw [ActiveFrame.evalContext_eval, ActiveFrame.evalContext_eval] at hSatEvalM
  -- Step 3: Push along the input refinement `input(tr_E(ξ)) ≼ input(tr_M(r))`.
  have hSatInE := hRefIn.preserves_eq _ _ ((Trace.satisfiesEq_iff _ _ _ _).mpr hSatEvalM)
  -- Step 4: Lift back to `Φ_M(r) · input(tr_E(ξ))`.
  have hGoal₁ : Trace.evalContext D ((I_M.frame r).eval (Trace.input (E.trace ξ)) hAcc)
      (c₁.relabel (Fin.cast hLenEval.symm)) =
      Trace.evalContext D (Trace.input (E.trace ξ))
        (((d₁.subst (I_M.frame r).stepContext).relabel (Fin.cast hAccM.length_eq.symm)).relabel
          (Fin.cast hRefIn.length_eq.symm)) := by
    have hrel : c₁.relabel (Fin.cast hLenEval.symm) =
        d₁.relabel
          (Fin.cast ((I_M.frame r).eval_length (Trace.input (E.trace ξ)) hAcc).symm) := by
      simp only [d₁, Term.relabel_relabel]
      rfl
    rw [hrel, ActiveFrame.evalContext_eval]
    simp only [Term.relabel_relabel]
    rfl
  have hGoal₂ : Trace.evalContext D ((I_M.frame r).eval (Trace.input (E.trace ξ)) hAcc)
      (c₂.relabel (Fin.cast hLenEval.symm)) =
      Trace.evalContext D (Trace.input (E.trace ξ))
        (((d₂.subst (I_M.frame r).stepContext).relabel (Fin.cast hAccM.length_eq.symm)).relabel
          (Fin.cast hRefIn.length_eq.symm)) := by
    have hrel : c₂.relabel (Fin.cast hLenEval.symm) =
        d₂.relabel
          (Fin.cast ((I_M.frame r).eval_length (Trace.input (E.trace ξ)) hAcc).symm) := by
      simp only [d₂, Term.relabel_relabel]
      rfl
    rw [hrel, ActiveFrame.evalContext_eval]
    simp only [Term.relabel_relabel]
    rfl
  rw [Trace.satisfiesEq_iff, hGoal₁, hGoal₂]
  exact (Trace.satisfiesEq_iff _ _ _ _).mp hSatInE

/-! ### Execution logs and Proposition 2 (`def:log:execution`, `prop:unique:execution:log`) -/

/-- Specification of an execution log (Definition 14, `def:log:execution`): given a total order
`[LinearOrder Strand]` on participants, `log` is an execution log of `E` for monitor
implementation `I_M` iff `log` is the concatenation, in increasing order over honest participants
`ξ ∈ Ξ_E \ R_E⁻¹(I)`, of `output(Φ_M(R_E(ξ)) · input(tr_E(ξ)))`. -/
def IsExecutionLog {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    (I_M : ProtocolImplementation D Strand) (E : ProtocolExecution D Strand α)
    (log : Trace (D.lang.Term α)) : Prop :=
  ∃ f : Strand → Trace (D.lang.Term α),
    (∀ ξ ∈ E.honestParticipants, ∀ r, E.role ξ = some r →
      ∃ hAcc : (I_M.frame r).Accepts (Trace.input (E.trace ξ)),
        f ξ = Trace.output ((I_M.frame r).eval (Trace.input (E.trace ξ)) hAcc)) ∧
    log = (E.honestParticipants.sort (· ≤ ·)).flatMap f

/-- Semantic characterization of `IsExecutionLog`. -/
theorem isExecutionLog_iff {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    (I_M : ProtocolImplementation D Strand) (E : ProtocolExecution D Strand α)
    (log : Trace (D.lang.Term α)) :
    IsExecutionLog I_M E log ↔
      ∃ f : Strand → Trace (D.lang.Term α),
        (∀ ξ ∈ E.honestParticipants, ∀ r, E.role ξ = some r →
          ∃ hAcc : (I_M.frame r).Accepts (Trace.input (E.trace ξ)),
            f ξ = Trace.output ((I_M.frame r).eval (Trace.input (E.trace ξ)) hAcc)) ∧
        log = (E.honestParticipants.sort (· ≤ ·)).flatMap f := by
  rfl

/-- Constructs the execution log of `E` for monitor implementation `I_M` under a prudent protocol
implementation `I_P` (Definition 14, `def:log:execution`). -/
def executionLog {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {E : ProtocolExecution D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hExec : E.IsExecutionOf I_P) : Trace (D.lang.Term α) :=
  (E.honestParticipants.sort (· ≤ ·)).attach.flatMap fun ⟨ξ, hξ⟩ =>
    have hmem : ξ ∈ E.honestParticipants := (Finset.mem_sort (· ≤ ·)).mp hξ
    have hpart : ξ ∈ E.participants := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).1
    have hsome : (E.role ξ).isSome := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).2
    let r := (E.role ξ).get hsome
    have hr : E.role ξ = some r := (Option.some_get hsome).symm
    let hAcc := monitor_frame_accepts_of_prudent hMon hPrud hIM hExec hpart hr
    Trace.output ((I_M.frame r).eval (Trace.input (E.trace ξ)) hAcc)

/-- Helper: `executionLog` satisfies the `IsExecutionLog` specification. -/
theorem isExecutionLog_executionLog {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {E : ProtocolExecution D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hExec : E.IsExecutionOf I_P) :
    IsExecutionLog I_M E (executionLog hMon hPrud hIM hExec) := by
  classical
  let f : Strand → Trace (D.lang.Term α) := fun ξ =>
    if hmem : ξ ∈ E.honestParticipants then
      let hpart := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).1
      let hsome := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).2
      let r := (E.role ξ).get hsome
      let hr : E.role ξ = some r := (Option.some_get hsome).symm
      Trace.output ((I_M.frame r).eval (Trace.input (E.trace ξ))
        (monitor_frame_accepts_of_prudent hMon hPrud hIM hExec hpart hr))
    else []
  refine ⟨f, ?_, ?_⟩
  · intro ξ hmem r hr
    have hpart := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).1
    have hAcc := monitor_frame_accepts_of_prudent hMon hPrud hIM hExec hpart hr
    refine ⟨hAcc, ?_⟩
    simp only [f, dite_eq_left_of_eq_true (eq_true hmem)]
    have hsome := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).2
    have hreq : (E.role ξ).get hsome = r := Option.some.inj ((Option.some_get hsome).trans hr)
    cases hreq
    rfl
  · simp only [executionLog]
    have hval : (E.honestParticipants.sort (· ≤ ·)).attach.map Subtype.val =
        E.honestParticipants.sort (· ≤ ·) := by
      simpa only [id_eq, List.map_id] using
        (List.attach_map_val (l := E.honestParticipants.sort (· ≤ ·)) (f := id))
    conv_rhs => rw [← hval, List.flatMap_map]
    congr 1
    funext ⟨ξ, hξ⟩
    have hmem : ξ ∈ E.honestParticipants := (Finset.mem_sort (· ≤ ·)).mp hξ
    simp only [f, dite_eq_left_of_eq_true (eq_true hmem)]

/-- Any execution log satisfies uniqueness: two logs satisfying `IsExecutionLog I_M E` are
syntactically equal. -/
theorem isExecutionLog_unique {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {I_M : ProtocolImplementation D Strand} {E : ProtocolExecution D Strand α}
    {log₁ log₂ : Trace (D.lang.Term α)}
    (h₁ : IsExecutionLog I_M E log₁) (h₂ : IsExecutionLog I_M E log₂) :
    log₁ = log₂ := by
  obtain ⟨f₁, hf₁, rfl⟩ := h₁
  obtain ⟨f₂, hf₂, rfl⟩ := h₂
  apply List.flatMap_congr
  intro ξ hξ
  have hmem : ξ ∈ E.honestParticipants := (Finset.mem_sort (· ≤ ·)).mp hξ
  have hsome := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).2
  let r := (E.role ξ).get hsome
  have hr : E.role ξ = some r := (Option.some_get hsome).symm
  obtain ⟨hAcc₁, hEq₁⟩ := hf₁ ξ hmem r hr
  obtain ⟨hAcc₂, hEq₂⟩ := hf₂ ξ hmem r hr
  rw [hEq₁, hEq₂]

/-- **Proposition 2 (`prop:unique:execution:log`, `main.tex:998-1018`)**: Under a prudent protocol
implementation `I_P` (standing hypothesis, `main.tex:866-868`) and arbitrary total order on
participants, there exists a unique execution log of `E` for `I_M`. -/
theorem executionLog_exists_unique {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {E : ProtocolExecution D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hExec : E.IsExecutionOf I_P) :
    ∃! log : Trace (D.lang.Term α), IsExecutionLog I_M E log :=
  ⟨executionLog hMon hPrud hIM hExec, isExecutionLog_executionLog hMon hPrud hIM hExec,
    fun _ h => isExecutionLog_unique h (isExecutionLog_executionLog hMon hPrud hIM hExec)⟩

/-- Helper: `List.flatMap` preserves `Trace.Equiv` when functions agree pointwise modulo `=_{E}`. -/
private theorem traceEquiv_flatMap {D : DeductionSystem.{u}} {ι : Type v} {α : Type w}
    (l : List ι) {f g : ι → Trace (D.lang.Term α)}
    (h : ∀ x ∈ l, Trace.Equiv D (f x) (g x)) :
    Trace.Equiv D (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact Trace.Equiv.nil D
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    exact Trace.Equiv.append (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- **Implementation independence of execution logs (`main.tex:1021-1023`)**: Under a prudent
protocol implementation `I_P`, any two implementations `I_M₁` and `I_M₂` of the same monitor `M`
produce `=_{E}`-equivalent execution logs on `E` (so the log depends only on `M`, not on its
implementation). -/
theorem executionLog_equiv_of_impls {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M₁ I_M₂ : ProtocolImplementation D Strand}
    {E : ProtocolExecution D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM₁ : I_M₁.IsImplOf M) (hIM₂ : I_M₂.IsImplOf M)
    (hExec : E.IsExecutionOf I_P)
    {log₁ log₂ : Trace (D.lang.Term α)}
    (hlog₁ : IsExecutionLog I_M₁ E log₁) (hlog₂ : IsExecutionLog I_M₂ E log₂) :
    Trace.Equiv D log₁ log₂ := by
  obtain ⟨f₁, hf₁, rfl⟩ := hlog₁
  obtain ⟨f₂, hf₂, rfl⟩ := hlog₂
  apply traceEquiv_flatMap
  intro ξ hξ
  have hmem : ξ ∈ E.honestParticipants := (Finset.mem_sort (· ≤ ·)).mp hξ
  have hpart := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).1
  have hsome := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).2
  let r := (E.role ξ).get hsome
  have hr : E.role ξ = some r := (Option.some_get hsome).symm
  obtain ⟨hAcc₁, hEq₁⟩ := hf₁ ξ hmem r hr
  obtain ⟨hAcc₂, hEq₂⟩ := hf₂ ξ hmem r hr
  rw [hEq₁, hEq₂]
  apply Trace.Equiv.output
  have hrM : r ∈ M.strands := hMon.1.symm ▸ (hPrud.1 ▸ (hExec.2 ξ hpart r hr).1)
  obtain ⟨hAccM₁, hEqM₁⟩ := (ActiveFrame.isImplementation_iff _ _).mp (hIM₁.2 r hrM)
  obtain ⟨hAccM₂, hEqM₂⟩ := (ActiveFrame.isImplementation_iff _ _).mp (hIM₂.2 r hrM)
  have hRefIn : D.Refines (Trace.input (E.trace ξ)) (Trace.input (M.trace r)) :=
    honest_input_refines_monitor hMon hPrud hExec hpart hr
  -- Show `Φ_{M₁}(r) · input(tr_E(ξ)) =_{E} Φ_{M₂}(r) · input(tr_E(ξ))` entrywise.
  have hEqM : Trace.Equiv D
      ((I_M₁.frame r).eval (Trace.input (M.trace r)) hAccM₁)
      ((I_M₂.frame r).eval (Trace.input (M.trace r)) hAccM₂) :=
    hEqM₁.trans hEqM₂.symm
  have hLenFrames : I_M₁.frameLen r = I_M₂.frameLen r := by
    have hl := hEqM.length_eq
    simpa only [ActiveFrame.eval_length] using hl
  apply Trace.Equiv.of_getElem (by simp only [ActiveFrame.eval_length, hLenFrames])
  intro i hi₁ hi₂
  have hi₁' : i < I_M₁.frameLen r := by simpa only [ActiveFrame.eval_length] using hi₁
  have hi₂' : i < I_M₂.frameLen r := by simpa only [ActiveFrame.eval_length] using hi₂
  have hpol : ((I_M₁.frame r).eval (Trace.input (E.trace ξ)) hAcc₁)[i].polarity =
      ((I_M₂.frame r).eval (Trace.input (E.trace ξ)) hAcc₂)[i].polarity := by
    have hp := hEqM.polarities_eq
    have hhi₁ : i < ((I_M₁.frame r).eval (Trace.input (M.trace r)) hAccM₁).length := by
      simpa only [ActiveFrame.eval_length] using hi₁'
    have hhi₂ : i < ((I_M₂.frame r).eval (Trace.input (M.trace r)) hAccM₂).length := by
      simpa only [ActiveFrame.eval_length] using hi₂'
    have hget : (((I_M₁.frame r).eval (Trace.input (M.trace r)) hAccM₁).map
          LabeledMsg.polarity)[i]'(by simpa only [List.length_map] using hhi₁) =
        (((I_M₂.frame r).eval (Trace.input (M.trace r)) hAccM₂).map
          LabeledMsg.polarity)[i]'(by simpa only [List.length_map] using hhi₂) := by
      simp only [hp]
    rw [List.getElem_map, List.getElem_map, ActiveFrame.eval_getElem, ActiveFrame.eval_getElem]
      at hget
    rw [ActiveFrame.eval_getElem, ActiveFrame.eval_getElem]
    exact hget
  refine ⟨hpol, ?_⟩
  -- For entry `i`, contexts `stepContext₁ i` and `stepContext₂ i` agree on `input(tr_M(r))`.
  let c₁ : D.Context (Trace.input (M.trace r)).length :=
    ((I_M₁.frame r).stepContext ⟨i, hi₁'⟩).relabel (Fin.cast hAccM₁.length_eq.symm)
  let c₂ : D.Context (Trace.input (M.trace r)).length :=
    ((I_M₂.frame r).stepContext ⟨i, hi₂'⟩).relabel (Fin.cast hAccM₂.length_eq.symm)
  have hSatM : Trace.SatisfiesEq D (Trace.input (M.trace r)) c₁ c₂ := by
    have hhi₁ : i < ((I_M₁.frame r).eval (Trace.input (M.trace r)) hAccM₁).length := by
      simpa only [ActiveFrame.eval_length] using hi₁'
    have hm := hEqM.msg_get ⟨i, hhi₁⟩
    simp only [List.get_eq_getElem, Fin.val_cast] at hm
    rw [ActiveFrame.eval_getElem, ActiveFrame.eval_getElem] at hm
    rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq]
    simp only [c₁, c₂, D.evalContext_relabel]
    exact hm
  have hSatE := hRefIn.preserves_eq c₁ c₂ hSatM
  rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq] at hSatE
  simp only [c₁, c₂, Term.relabel_relabel, D.evalContext_relabel] at hSatE
  rw [ActiveFrame.eval_getElem, ActiveFrame.eval_getElem]
  exact hSatE

/-- Every execution log is a positive trace. -/
theorem isPositive_of_isExecutionLog {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {I_M : ProtocolImplementation D Strand} {E : ProtocolExecution D Strand α}
    {log : Trace (D.lang.Term α)} (hlog : IsExecutionLog I_M E log) :
    Trace.IsPositive log := by
  obtain ⟨f, hf, rfl⟩ := hlog
  rw [Trace.isPositive_iff]
  intro e he
  rw [List.mem_flatMap] at he
  obtain ⟨ξ, hξ, heξ⟩ := he
  have hmem : ξ ∈ E.honestParticipants := (Finset.mem_sort (· ≤ ·)).mp hξ
  have hsome := (ProtocolExecution.mem_honestParticipants_iff.mp hmem).2
  let r := (E.role ξ).get hsome
  have hr : E.role ξ = some r := (Option.some_get hsome).symm
  obtain ⟨hAcc, hEq⟩ := hf ξ hmem r hr
  rw [hEq] at heξ
  exact ((Trace.isPositive_iff _).mp (Trace.isPositive_output _)) e heξ

/-! ### Attack definitions, attack presentations, detectability, and monitor synthesis -/

/-- An attack definition `A = (Ξ_E, tr_A, tr_N, R_E)` on a protocol implementation `I_P`
(Definition 15, `def:attack:definition`). -/
@[ext] structure AttackDefinition (D : DeductionSystem.{u}) (Strand : Type v) (α : Type w) :
    Type max u v w where
  /-- Finite set of participants `Ξ_E` (honest and possibly dishonest). -/
  participants : Finset Strand
  /-- Traces `tr_A` in the attack execution. -/
  attackTrace : Strand → Trace (D.lang.Term α)
  /-- Traces `tr_N` in the expected normal execution of the honest participants. -/
  normalTrace : Strand → Trace (D.lang.Term α)
  /-- Role map `R_E : Ξ_E → Ξ_P ∪ {I}`. -/
  role : Strand → Option Strand

namespace AttackDefinition

variable {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}

/-- The attack execution `(Ξ_E, tr_A, R_E)`. -/
def attackExecution (A : AttackDefinition D Strand α) : ProtocolExecution D Strand α where
  participants := A.participants
  trace := A.attackTrace
  role := A.role

/-- Participants of `A.attackExecution` are `A.participants`. -/
@[simp] theorem attackExecution_participants (A : AttackDefinition D Strand α) :
    A.attackExecution.participants = A.participants := by
  rfl

/-- Traces of `A.attackExecution` are `A.attackTrace`. -/
@[simp] theorem attackExecution_trace (A : AttackDefinition D Strand α) :
    A.attackExecution.trace = A.attackTrace := by
  rfl

/-- Role map of `A.attackExecution` is `A.role`. -/
@[simp] theorem attackExecution_role (A : AttackDefinition D Strand α) :
    A.attackExecution.role = A.role := by
  rfl

/-- The honest-participant normal execution `(Ξ_E \ R_E⁻¹(I), tr_N, R_E)`. -/
def normalExecution (A : AttackDefinition D Strand α) : ProtocolExecution D Strand α where
  participants := A.attackExecution.honestParticipants
  trace := A.normalTrace
  role := A.role

/-- Participants of `A.normalExecution` are the honest participants of `A.attackExecution`. -/
@[simp] theorem normalExecution_participants (A : AttackDefinition D Strand α) :
    A.normalExecution.participants = A.attackExecution.honestParticipants := by
  rfl

/-- Traces of `A.normalExecution` are `A.normalTrace`. -/
@[simp] theorem normalExecution_trace (A : AttackDefinition D Strand α) :
    A.normalExecution.trace = A.normalTrace := by
  rfl

/-- Role map of `A.normalExecution` is `A.role`. -/
@[simp] theorem normalExecution_role (A : AttackDefinition D Strand α) :
    A.normalExecution.role = A.role := by
  rfl

/-- `A` is a valid attack definition on `I_P` (Definition 15, `def:attack:definition`) iff
`(Ξ_E, tr_A, R_E)` is an execution of `I_P` and `(Ξ_E \ R_E⁻¹(I), tr_N, R_E)` is an honest
execution of `I_P`. -/
def IsAttackOn (A : AttackDefinition D Strand α)
    (I_P : ProtocolImplementation D Strand) : Prop :=
  A.attackExecution.IsExecutionOf I_P ∧
    A.normalExecution.IsExecutionOf I_P ∧ A.normalExecution.IsHonest

/-- Semantic characterization of `AttackDefinition.IsAttackOn`. -/
theorem isAttackOn_iff (A : AttackDefinition D Strand α)
    (I_P : ProtocolImplementation D Strand) :
    A.IsAttackOn I_P ↔
      A.attackExecution.IsExecutionOf I_P ∧
        A.normalExecution.IsExecutionOf I_P ∧ A.normalExecution.IsHonest := by
  rfl

/-- Extracts the attack execution witness from `A.IsAttackOn I_P`. -/
theorem IsAttackOn.attackExec {A : AttackDefinition D Strand α}
    {I_P : ProtocolImplementation D Strand} (h : A.IsAttackOn I_P) :
    A.attackExecution.IsExecutionOf I_P :=
  h.1

/-- Extracts the normal execution witness from `A.IsAttackOn I_P`. -/
theorem IsAttackOn.normalExec {A : AttackDefinition D Strand α}
    {I_P : ProtocolImplementation D Strand} (h : A.IsAttackOn I_P) :
    A.normalExecution.IsExecutionOf I_P :=
  h.2.1

end AttackDefinition

/-- The presentation of an attack definition `A` to a monitor `M` (Definition 16,
`def:attack:presentation`): the pair of execution logs for the honest-restricted attack execution
and the normal execution. -/
def attackPresentation {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {A : AttackDefinition D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hAtt : A.IsAttackOn I_P) :
    Trace (D.lang.Term α) × Trace (D.lang.Term α) :=
  (executionLog hMon hPrud hIM hAtt.1.toHonest,
   executionLog hMon hPrud hIM hAtt.2.1)

/-- Semantic characterization of `attackPresentation` as the pair of attack and normal logs. -/
theorem attackPresentation_eq {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {A : AttackDefinition D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hAtt : A.IsAttackOn I_P) :
    attackPresentation hMon hPrud hIM hAtt =
      (executionLog hMon hPrud hIM hAtt.attackExec.toHonest,
       executionLog hMon hPrud hIM hAtt.normalExec) := by
  rfl

/-- Both components of an attack presentation are positive traces. -/
theorem attackPresentation_isPositive {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {A : AttackDefinition D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hAtt : A.IsAttackOn I_P) :
    Trace.IsPositive (attackPresentation hMon hPrud hIM hAtt).1 ∧
      Trace.IsPositive (attackPresentation hMon hPrud hIM hAtt).2 :=
  ⟨isPositive_of_isExecutionLog (isExecutionLog_executionLog hMon hPrud hIM hAtt.1.toHonest),
   isPositive_of_isExecutionLog (isExecutionLog_executionLog hMon hPrud hIM hAtt.2.1)⟩

/-- Helper: the output length of `φ.eval Λ h` depends only on `φ` (number of send steps). -/
private theorem eval_output_length_eq {D : DeductionSystem.{u}} {n : ℕ} {α : Type w}
    (φ : ActiveFrame D n) {Λ₁ Λ₂ : Trace (D.lang.Term α)}
    (h₁ : φ.Accepts Λ₁) (h₂ : φ.Accepts Λ₂) :
    (Trace.output (φ.eval Λ₁ h₁)).length = (Trace.output (φ.eval Λ₂ h₂)).length := by
  have hpol : (φ.eval Λ₁ h₁).map LabeledMsg.polarity =
      (φ.eval Λ₂ h₂).map LabeledMsg.polarity := by
    rw [ActiveFrame.eval_polarities, ActiveFrame.eval_polarities]
  suffices ∀ {l₁ l₂ : Trace (D.lang.Term α)},
      l₁.map LabeledMsg.polarity = l₂.map LabeledMsg.polarity →
      (Trace.output l₁).length = (Trace.output l₂).length from this hpol
  intro l₁ l₂ hp
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp only [List.map_nil, List.map_cons, reduceCtorEq] at hp
  | cons a rest₁ ih =>
    cases l₂ with
    | nil => simp only [List.map_cons, List.map_nil, reduceCtorEq] at hp
    | cons b rest₂ =>
      simp only [List.map_cons, List.cons.injEq] at hp
      obtain ⟨hab, hrest⟩ := hp
      have hsub := ih hrest
      rcases a with ⟨pa, ma⟩
      rcases b with ⟨pb, mb⟩
      dsimp only at hab
      subst hab
      have hsend : ∀ m : D.lang.Term α,
          Trace.output [LabeledMsg.mk Polarity.send m] = [LabeledMsg.mk Polarity.send m] := by
        intro m
        simpa only [List.nil_append, Trace.output_nil] using Trace.output_concat_send [] m
      have hrecv : ∀ m : D.lang.Term α, Trace.output [LabeledMsg.mk Polarity.recv m] = [] := by
        intro m
        simpa only [List.nil_append, Trace.output_nil] using Trace.output_concat_recv [] m
      cases pa with
      | send =>
        change (Trace.output ([LabeledMsg.mk Polarity.send ma] ++ rest₁)).length =
          (Trace.output ([LabeledMsg.mk Polarity.send mb] ++ rest₂)).length
        rw [Trace.output_append, Trace.output_append, hsend ma, hsend mb]
        simp only [List.length_append, List.length_singleton, hsub]
      | recv =>
        change (Trace.output ([LabeledMsg.mk Polarity.recv ma] ++ rest₁)).length =
          (Trace.output ([LabeledMsg.mk Polarity.recv mb] ++ rest₂)).length
        rw [Trace.output_append, Trace.output_append, hrecv ma, hrecv mb]
        simp only [List.length_append, List.length_nil, hsub]

/-- Both logs in an attack presentation have the exact same length. -/
theorem attackPresentation_length_eq {D : DeductionSystem.{u}} {Strand : Type v} {α : Type w}
    [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M : ProtocolImplementation D Strand}
    {A : AttackDefinition D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM : I_M.IsImplOf M) (hAtt : A.IsAttackOn I_P) :
    (attackPresentation hMon hPrud hIM hAtt).1.length =
      (attackPresentation hMon hPrud hIM hAtt).2.length := by
  have hlog₁ := isExecutionLog_executionLog hMon hPrud hIM hAtt.1.toHonest
  have hlog₂ := isExecutionLog_executionLog hMon hPrud hIM hAtt.2.1
  obtain ⟨f₁, hf₁, heq₁⟩ := hlog₁
  obtain ⟨f₂, hf₂, heq₂⟩ := hlog₂
  have hhon : A.attackExecution.toHonest.honestParticipants =
      A.normalExecution.honestParticipants := by
    ext ξ
    simp only [ProtocolExecution.honestParticipants, ProtocolExecution.toHonest,
      AttackDefinition.normalExecution, AttackDefinition.attackExecution]
    rfl
  change (executionLog hMon hPrud hIM hAtt.1.toHonest).length =
    (executionLog hMon hPrud hIM hAtt.2.1).length
  rw [heq₁, heq₂, hhon]
  simp only [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro ξ hξ
  have hmem₂ : ξ ∈ A.normalExecution.honestParticipants := (Finset.mem_sort (· ≤ ·)).mp hξ
  have hmem₁ : ξ ∈ A.attackExecution.toHonest.honestParticipants := hhon.symm ▸ hmem₂
  have hsome : (A.role ξ).isSome := (ProtocolExecution.mem_honestParticipants_iff.mp hmem₂).2
  let r := (A.role ξ).get hsome
  have hr : A.role ξ = some r := (Option.some_get hsome).symm
  obtain ⟨hAcc₁, hEq₁⟩ := hf₁ ξ hmem₁ r hr
  obtain ⟨hAcc₂, hEq₂⟩ := hf₂ ξ hmem₂ r hr
  rw [hEq₁, hEq₂]
  exact eval_output_length_eq (I_M.frame r) hAcc₁ hAcc₂

namespace DeductionSystem

/-- An attack presentation `(Λ₁, Λ₂)` is detectable wrt `D` (`main.tex:1079-1082`) iff `Λ₁` and
`Λ₂` are not equivalent wrt refinement. -/
def IsDetectable (D : DeductionSystem.{u}) {α : Type w}
    (Λ₁ Λ₂ : Trace (D.lang.Term α)) : Prop :=
  ¬ D.RefinementEquiv Λ₁ Λ₂

/-- Semantic characterization of `DeductionSystem.IsDetectable`. -/
theorem isDetectable_iff (D : DeductionSystem.{u}) {α : Type w}
    (Λ₁ Λ₂ : Trace (D.lang.Term α)) :
    D.IsDetectable Λ₁ Λ₂ ↔ ¬ D.RefinementEquiv Λ₁ Λ₂ := by
  rfl

/-- Decision Problem `AttackDetectability_D` (`main.tex:1093-1099`): the set of pairs `(s, s')` of
traces that are detectable (not refinement-equivalent) wrt `D`. -/
def AttackDetectabilitySet (D : DeductionSystem.{u}) (α : Type w) :
    Set (Trace (D.lang.Term α) × Trace (D.lang.Term α)) :=
  { p | D.IsDetectable p.1 p.2 }

/-- Membership characterization for `AttackDetectabilitySet`. -/
theorem mem_attackDetectabilitySet_iff (D : DeductionSystem.{u}) {α : Type w}
    (p : Trace (D.lang.Term α) × Trace (D.lang.Term α)) :
    p ∈ D.AttackDetectabilitySet α ↔ D.IsDetectable p.1 p.2 := by
  rfl

end DeductionSystem

/-- Detectability of an attack presentation depends only on the monitor `M`, not on its
implementation `I_M`. -/
theorem attackPresentation_detectable_iff_of_impls {D : DeductionSystem.{u}} {Strand : Type v}
    {α : Type w} [LinearOrder Strand]
    {P M : Protocol D Strand α} {I_P I_M₁ I_M₂ : ProtocolImplementation D Strand}
    {A : AttackDefinition D Strand α}
    (hMon : M.IsMonitorFor P) (hPrud : I_P.IsPrudentImplOf P)
    (hIM₁ : I_M₁.IsImplOf M) (hIM₂ : I_M₂.IsImplOf M)
    (hAtt : A.IsAttackOn I_P) :
    D.IsDetectable (attackPresentation hMon hPrud hIM₁ hAtt).1
        (attackPresentation hMon hPrud hIM₁ hAtt).2 ↔
      D.IsDetectable (attackPresentation hMon hPrud hIM₂ hAtt).1
        (attackPresentation hMon hPrud hIM₂ hAtt).2 := by
  have hA := executionLog_equiv_of_impls hMon hPrud hIM₁ hIM₂ hAtt.1.toHonest
    (isExecutionLog_executionLog hMon hPrud hIM₁ hAtt.1.toHonest)
    (isExecutionLog_executionLog hMon hPrud hIM₂ hAtt.1.toHonest)
  have hN := executionLog_equiv_of_impls hMon hPrud hIM₁ hIM₂ hAtt.2.1
    (isExecutionLog_executionLog hMon hPrud hIM₁ hAtt.2.1)
    (isExecutionLog_executionLog hMon hPrud hIM₂ hAtt.2.1)
  have hRA := DeductionSystem.refinementEquiv_of_trace_equiv hA
  have hRN := DeductionSystem.refinementEquiv_of_trace_equiv hN
  simp only [DeductionSystem.IsDetectable, attackPresentation]
  exact not_congr ⟨fun h => (hRA.symm.trans h).trans hRN, fun h => (hRA.trans h).trans hRN.symm⟩

/-- **Monitor Synthesis (Section 3.2, `main.tex:1133-1140`)**: If `D` has the finite basis
property and `(Λ₁, Λ₂)` is a detectable pair of positive traces of equal length, then there
exists an equation `(C₁, C₂)` in `P_{Λ₁}^f` satisfied by `Λ₁` and violated by `Λ₂`, OR an
equation `(C₁, C₂)` in `P_{Λ₂}^f` satisfied by `Λ₂` and violated by `Λ₁`. -/
theorem monitor_synthesis_distinguishing_test {D : DeductionSystem.{u}} {α : Type w}
    (FB : D.FiniteBasisProperty α)
    {Λ₁ Λ₂ : Trace (D.lang.Term α)}
    (hpos₁ : Trace.IsPositive Λ₁) (hpos₂ : Trace.IsPositive Λ₂)
    (hlen : Λ₁.length = Λ₂.length)
    (hDet : D.IsDetectable Λ₁ Λ₂) :
    (∃ eq ∈ FB.basis Λ₁,
      Trace.SatisfiesEq D Λ₁ eq.1 eq.2 ∧
      ¬ Trace.SatisfiesEq D Λ₂ (eq.1.relabel (Fin.cast hlen)) (eq.2.relabel (Fin.cast hlen))) ∨
    (∃ eq ∈ FB.basis Λ₂,
      Trace.SatisfiesEq D Λ₂ eq.1 eq.2 ∧
      ¬ Trace.SatisfiesEq D Λ₁ (eq.1.relabel (Fin.cast hlen.symm))
          (eq.2.relabel (Fin.cast hlen.symm))) := by
  classical
  by_contra hNeither
  push Not at hNeither
  obtain ⟨hNo₁, hNo₂⟩ := hNeither
  apply hDet
  rw [DeductionSystem.refinementEquiv_iff]
  constructor
  · rw [FB.basis_iff hpos₂ hpos₁ hlen, D.satisfiesTestSystem_iff]
    intro eq heq
    have hsat₂ := FB.basis_subset_eqPairs hpos₂ eq heq
    have hsat₁ := hNo₂ eq heq hsat₂
    rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq,
      D.evalContext_relabel, D.evalContext_relabel] at hsat₁
    exact hsat₁
  · rw [FB.basis_iff hpos₁ hpos₂ hlen.symm, D.satisfiesTestSystem_iff]
    intro eq heq
    have hsat₁ := FB.basis_subset_eqPairs hpos₁ eq heq
    have hsat₂ := hNo₁ eq heq hsat₁
    rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq,
      D.evalContext_relabel, D.evalContext_relabel] at hsat₂
    exact hsat₂

end Papers.arxiv_2109_02802

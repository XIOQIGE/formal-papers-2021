module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2101_04485.Basic
public import Papers.arxiv_2101_04485.Hermite

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
# Step Functions, Rollback Semantics, and JFM / Fixed-Point Callbacks

Formalization of Sections 2.5–2.6, 3.1–3.3, and 4.1 of Yohan Eguillon, Bruno Lacabanne, and
Damien Tromeur-Dervout, *IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc*
(`arXiv:2101.04485v1`,
`EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex`).

## Main declarations

- **Step functions (Eqs. (11)–(13))**:
  `Papers.«arxiv-2101.04485».ExplicitSystem.IsIdealStep`,
  `Papers.«arxiv-2101.04485».ExplicitSystem.IsExtendedStep`,
  `Papers.«arxiv-2101.04485».ExplicitSystem.IsExtendedStep.isIdealStep`.
- **Worker checkpoint/rollback semantics (Eqs. (18)–(20), (22), Sec. 3.1.3, Sec. 3.3)**:
  `Papers.«arxiv-2101.04485».CallKind`, `Papers.«arxiv-2101.04485».WorkerState`,
  `Papers.«arxiv-2101.04485».initWorkerState`, `Papers.«arxiv-2101.04485».classifyCall`,
  `Papers.«arxiv-2101.04485».zetaInputVec`, `Papers.«arxiv-2101.04485».contDiff_zetaInputVec`,
  `Papers.«arxiv-2101.04485».zetaEval`,
  `Papers.«arxiv-2101.04485».zetaEval_replay_preserves_ckpt`,
  `Papers.«arxiv-2101.04485».zetaEval_replay_indep`,
  `Papers.«arxiv-2101.04485».zetaEval_post_converged_then_movingOn`,
  `Papers.«arxiv-2101.04485».contDiff_one_glue_converged_next`.
- **JFM and fixed-point callbacks (Eqs. (24)–(26))**:
  `Papers.«arxiv-2101.04485».splitStack`, `Papers.«arxiv-2101.04485».splitStack_stackVec`,
  `Papers.«arxiv-2101.04485».fixedPointCallback`, `Papers.«arxiv-2101.04485».jfmCallback`,
  `Papers.«arxiv-2101.04485».fixedPointIter`, `Papers.«arxiv-2101.04485».fixedPointCallback_eq`,
  `Papers.«arxiv-2101.04485».fixedPointCallback_eq_sub_jfmCallback`,
  `Papers.«arxiv-2101.04485».jfmCallback_eq_zero_iff_fixedPoint`,
  `Papers.«arxiv-2101.04485».jfmCallback_eq_zero_iff_couplingCondition`,
  `Papers.«arxiv-2101.04485».jfmCallback_replay_indep`.

## Source correspondence

- Section 2.5–2.6 (Eqs. (11)–(13)): `ExplicitSystem.IsIdealStep`,
  `ExplicitSystem.IsExtendedStep`, `ExplicitSystem.IsExtendedStep.isIdealStep`.
- Section 3.1 (Eqs. (18)–(20), (22), Section 3.1.3): `CallKind`, `WorkerState`, `classifyCall`,
  `zetaInputVec`, `zetaEval`, `contDiff_one_glue_converged_next`.
- Section 3.2 (Eqs. (24)–(26)): `fixedPointCallback`, `jfmCallback`, `fixedPointIter`,
  and their algebraic/coupling characterizations.
- Section 3.3 & 4.1: `zetaEval_replay_preserves_ckpt`,
  `zetaEval_replay_indep`, `zetaEval_post_converged_then_movingOn`, `jfmCallback_replay_indep`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_04485

open Matrix

public section

/-! ### 1. Ideal and extended step functions -/

/-- Specification of an ideal step function $S_k$ for an explicit ODE system `S` on `[tInit, tEnd]`:
given a macro-step `τ`, a smooth input trajectory `u`, and an initial state `x₀` at `τ.tStart`,
`step τ u x₀` returns `(y(τ.tStop), x(τ.tStop))` along a solution `(x, u, y)` of `S` on
`[τ.tStart, τ.tStop]`. -/
def ExplicitSystem.IsIdealStep {nSt nIn nOut : ℕ} (S : ExplicitSystem nSt nIn nOut)
    (tInit tEnd : ℝ)
    (step : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      (Fin nOut → ℝ) × (Fin nSt → ℝ)) : Prop :=
  ∀ (τ : MacroStep tInit tEnd) (u : ℝ → Fin nIn → ℝ), ContDiff ℝ ⊤ u →
    ∀ x₀ : Fin nSt → ℝ,
      ∃ x : ℝ → Fin nSt → ℝ,
        x τ.tStart = x₀ ∧
        S.IsSolution (Set.Icc τ.tStart τ.tStop) x u (fun t ↦ S.out t (x t) (u t)) ∧
        step τ u x₀ = (S.out τ.tStop (x τ.tStop) (u τ.tStop), x τ.tStop)

theorem ExplicitSystem.isIdealStep_def {nSt nIn nOut : ℕ} (S : ExplicitSystem nSt nIn nOut)
    (tInit tEnd : ℝ)
    (step : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      (Fin nOut → ℝ) × (Fin nSt → ℝ)) :
    S.IsIdealStep tInit tEnd step ↔
      ∀ (τ : MacroStep tInit tEnd) (u : ℝ → Fin nIn → ℝ), ContDiff ℝ ⊤ u →
        ∀ x₀ : Fin nSt → ℝ,
          ∃ x : ℝ → Fin nSt → ℝ,
            x τ.tStart = x₀ ∧
            S.IsSolution (Set.Icc τ.tStart τ.tStop) x u (fun t ↦ S.out t (x t) (u t)) ∧
            step τ u x₀ = (S.out τ.tStop (x τ.tStop) (u τ.tStop), x τ.tStop) := by
  exact Iff.rfl

/-- Specification of an extended step function returning both the output value and output time
derivative at `τ.tStop`, together with the advanced state `x(τ.tStop)`. -/
def ExplicitSystem.IsExtendedStep {nSt nIn nOut : ℕ} (S : ExplicitSystem nSt nIn nOut)
    (tInit tEnd : ℝ)
    (extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ)) : Prop :=
  ∀ (τ : MacroStep tInit tEnd) (u : ℝ → Fin nIn → ℝ), ContDiff ℝ ⊤ u →
    ∀ x₀ : Fin nSt → ℝ,
      ∃ x : ℝ → Fin nSt → ℝ,
        x τ.tStart = x₀ ∧
        S.IsSolution (Set.Icc τ.tStart τ.tStop) x u (fun t ↦ S.out t (x t) (u t)) ∧
        HasDerivAt (fun t ↦ S.out t (x t) (u t)) (extStep τ u x₀).1.2 τ.tStop ∧
        (extStep τ u x₀).1.1 = S.out τ.tStop (x τ.tStop) (u τ.tStop) ∧
        (extStep τ u x₀).2 = x τ.tStop

theorem ExplicitSystem.isExtendedStep_def {nSt nIn nOut : ℕ} (S : ExplicitSystem nSt nIn nOut)
    (tInit tEnd : ℝ)
    (extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ)) :
    S.IsExtendedStep tInit tEnd extStep ↔
      ∀ (τ : MacroStep tInit tEnd) (u : ℝ → Fin nIn → ℝ), ContDiff ℝ ⊤ u →
        ∀ x₀ : Fin nSt → ℝ,
          ∃ x : ℝ → Fin nSt → ℝ,
            x τ.tStart = x₀ ∧
            S.IsSolution (Set.Icc τ.tStart τ.tStop) x u (fun t ↦ S.out t (x t) (u t)) ∧
            HasDerivAt (fun t ↦ S.out t (x t) (u t)) (extStep τ u x₀).1.2 τ.tStop ∧
            (extStep τ u x₀).1.1 = S.out τ.tStop (x τ.tStop) (u τ.tStop) ∧
            (extStep τ u x₀).2 = x τ.tStop := by
  exact Iff.rfl

/-- Dropping the output time-derivative component from an extended step function yields an ideal
step function. -/
theorem ExplicitSystem.IsExtendedStep.isIdealStep {nSt nIn nOut : ℕ}
    {S : ExplicitSystem nSt nIn nOut} {tInit tEnd : ℝ}
    {extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ)}
    (h : S.IsExtendedStep tInit tEnd extStep) :
    S.IsIdealStep tInit tEnd (fun τ u x₀ ↦ ((extStep τ u x₀).1.1, (extStep τ u x₀).2)) := by
  intro τ u hu x₀
  obtain ⟨x, hx0, hsol, _, hy, hx⟩ := h τ u hu x₀
  refine ⟨x, hx0, hsol, ?_⟩
  ext <;> simp [hy, hx]

/-! ### 2. Worker checkpoint/rollback semantics for $\zeta_k$ (Sections 3.1 & 3.3) -/

/-- Classification of a worker call to $\zeta_k$ according to the previous macro-step. -/
inductive CallKind where
  /-- Case 3 (first call or rejected first step): `[tInit, tStop[` with degree-0 input. -/
  | firstStepInit
  /-- Case 3 (replay on first step): same `[tInit, tStop[` with degree-2 input. -/
  | firstStepReplay
  /-- Case 1 (moving on): `prev.tStop = τ.tStart` with degree-2 input. -/
  | movingOn
  /-- Case 2.1 (step replay): same `[tStart, tStop[` (`tStart ≠ tInit`) with cubic Hermite input. -/
  | stepReplay
  /-- Case 2.2 (step rejection): same `tStart ≠ tInit` with different `tStop`, resetting. -/
  | stepReject
  /-- Out-of-order macro-step call not matching any valid co-simulation transition. -/
  | invalid
  deriving DecidableEq

/-- Internal state of a single worker process holding the checkpointed state and left-endpoint
interface data at the beginning of the active macro-step, the previous macro-step interval, and the
latest trial state and right-endpoint input values. -/
@[ext]
structure WorkerState (tInit tEnd : ℝ) (nSt nIn : ℕ) where
  /-- Checkpointed state vector at the start of the active macro-step (or `tInit`). -/
  xCkpt : Fin nSt → ℝ
  /-- Left-endpoint input value at the start of the active macro-step. -/
  uLeft : Fin nIn → ℝ
  /-- Left-endpoint input time derivative at the start of the active macro-step. -/
  duLeft : Fin nIn → ℝ
  /-- Previous macro-step passed to $\zeta_k$, or `none` before the initial call. -/
  prevStep : Option (MacroStep tInit tEnd)
  /-- State vector produced at the right endpoint of the latest trial call. -/
  xTrial : Fin nSt → ℝ
  /-- Right-endpoint input value from the latest trial call. -/
  uTrial : Fin nIn → ℝ
  /-- Right-endpoint input time derivative from the latest trial call. -/
  duTrial : Fin nIn → ℝ

/-- Initial worker state at time `tInit` before any call to $\zeta_k$. -/
def initWorkerState {tInit tEnd : ℝ} {nSt nIn : ℕ}
    (xInit : Fin nSt → ℝ) (uInit : Fin nIn → ℝ) : WorkerState tInit tEnd nSt nIn where
  xCkpt := xInit
  uLeft := uInit
  duLeft := 0
  prevStep := none
  xTrial := xInit
  uTrial := uInit
  duTrial := 0

/-- Classify a call to $\zeta_k$ on macro-step `τ` given the current worker state `w`. -/
noncomputable def classifyCall {tInit tEnd : ℝ} {nSt nIn : ℕ}
    (w : WorkerState tInit tEnd nSt nIn) (τ : MacroStep tInit tEnd) : CallKind :=
  match w.prevStep with
  | none =>
    @ite _ (τ.tStart = tInit) (Classical.propDecidable _)
      CallKind.firstStepInit CallKind.invalid
  | some prev =>
    @ite _ (prev.tStop = τ.tStart) (Classical.propDecidable _)
      CallKind.movingOn
      (@ite _ (prev.tStart = τ.tStart) (Classical.propDecidable _)
        (@ite _ (prev.tStop = τ.tStop) (Classical.propDecidable _)
          (@ite _ (τ.tStart = tInit) (Classical.propDecidable _)
            CallKind.firstStepReplay CallKind.stepReplay)
          (@ite _ (τ.tStart = tInit) (Classical.propDecidable _)
            CallKind.firstStepInit CallKind.stepReject))
        CallKind.invalid)

@[simp]
theorem classifyCall_none {tInit tEnd : ℝ} {nSt nIn : ℕ}
    {w : WorkerState tInit tEnd nSt nIn} (hnone : w.prevStep = none)
    {τ : MacroStep tInit tEnd} (ht : τ.tStart = tInit) :
    classifyCall w τ = CallKind.firstStepInit := by
  simp [classifyCall, hnone, ht]

@[simp]
theorem classifyCall_movingOn {tInit tEnd : ℝ} {nSt nIn : ℕ}
    {w : WorkerState tInit tEnd nSt nIn} {prev τ : MacroStep tInit tEnd}
    (hprev : w.prevStep = some prev) (hmove : prev.tStop = τ.tStart) :
    classifyCall w τ = CallKind.movingOn := by
  simp [classifyCall, hprev, hmove]

@[simp]
theorem classifyCall_firstStepReplay {tInit tEnd : ℝ} {nSt nIn : ℕ}
    {w : WorkerState tInit tEnd nSt nIn} {τ : MacroStep tInit tEnd}
    (hprev : w.prevStep = some τ) (ht : τ.tStart = tInit) :
    classifyCall w τ = CallKind.firstStepReplay := by
  have hne : τ.tStop ≠ tInit := ne_of_gt (by linarith [τ.tStart_lt])
  simp [classifyCall, hprev, ht, hne]

@[simp]
theorem classifyCall_stepReplay {tInit tEnd : ℝ} {nSt nIn : ℕ}
    {w : WorkerState tInit tEnd nSt nIn} {τ : MacroStep tInit tEnd}
    (hprev : w.prevStep = some τ) (ht : τ.tStart ≠ tInit) :
    classifyCall w τ = CallKind.stepReplay := by
  have hne : τ.tStop ≠ τ.tStart := ne_of_gt τ.tStart_lt
  simp [classifyCall, hprev, hne, ht]

@[simp]
theorem classifyCall_stepReject {tInit tEnd : ℝ} {nSt nIn : ℕ}
    {w : WorkerState tInit tEnd nSt nIn} {prev τ : MacroStep tInit tEnd}
    (hprev : w.prevStep = some prev) (hstart : prev.tStart = τ.tStart)
    (hstop : prev.tStop ≠ τ.tStop) (ht : τ.tStart ≠ tInit) :
    classifyCall w τ = CallKind.stepReject := by
  have hne : prev.tStop ≠ τ.tStart := by
    rw [← hstart]
    exact ne_of_gt prev.tStart_lt
  simp [classifyCall, hprev, hne, hstart, hstop, ht]

@[simp]
theorem classifyCall_firstStepReject {tInit tEnd : ℝ} {nSt nIn : ℕ}
    {w : WorkerState tInit tEnd nSt nIn} {prev τ : MacroStep tInit tEnd}
    (hprev : w.prevStep = some prev) (hstart : prev.tStart = τ.tStart)
    (hstop : prev.tStop ≠ τ.tStop) (ht : τ.tStart = tInit) :
    classifyCall w τ = CallKind.firstStepInit := by
  have hne : prev.tStop ≠ tInit := ne_of_gt (by linarith [prev.tStart_lt])
  simp [classifyCall, hprev, hstart, hstop, ht, hne]

/-- Polynomial input trajectory constructed by $\zeta_k$ on macro-step `τ` given worker state `w`
and requested right-endpoint values `(u₁, du₁)`. -/
noncomputable def zetaInputVec {tInit tEnd : ℝ} {nSt nIn : ℕ}
    (w : WorkerState tInit tEnd nSt nIn) (τ : MacroStep tInit tEnd)
    (u₁ du₁ : Fin nIn → ℝ) : ℝ → Fin nIn → ℝ :=
  match classifyCall w τ with
  | CallKind.firstStepInit => firstStepInitVec w.uLeft
  | CallKind.firstStepReplay => firstStepReplayVec τ.tStart τ.tStop w.uLeft u₁ du₁
  | CallKind.movingOn => movingOnVec τ.tStart τ.tStop w.uTrial w.duTrial
  | CallKind.stepReplay => cubicHermiteVec τ.tStart τ.tStop w.uLeft w.duLeft u₁ du₁
  | CallKind.stepReject => movingOnVec τ.tStart τ.tStop w.uLeft w.duLeft
  | CallKind.invalid => firstStepInitVec w.uLeft

theorem zetaInputVec_def {tInit tEnd : ℝ} {nSt nIn : ℕ}
    (w : WorkerState tInit tEnd nSt nIn) (τ : MacroStep tInit tEnd)
    (u₁ du₁ : Fin nIn → ℝ) :
    zetaInputVec w τ u₁ du₁ =
      match classifyCall w τ with
      | CallKind.firstStepInit => firstStepInitVec w.uLeft
      | CallKind.firstStepReplay => firstStepReplayVec τ.tStart τ.tStop w.uLeft u₁ du₁
      | CallKind.movingOn => movingOnVec τ.tStart τ.tStop w.uTrial w.duTrial
      | CallKind.stepReplay => cubicHermiteVec τ.tStart τ.tStop w.uLeft w.duLeft u₁ du₁
      | CallKind.stepReject => movingOnVec τ.tStart τ.tStop w.uLeft w.duLeft
      | CallKind.invalid => firstStepInitVec w.uLeft := by
  rfl

/-- Every polynomial input trajectory produced by `zetaInputVec` is infinitely differentiable
(`C^∞`) on `ℝ`. -/
theorem contDiff_zetaInputVec {tInit tEnd : ℝ} {nSt nIn : ℕ}
    (w : WorkerState tInit tEnd nSt nIn) (τ : MacroStep tInit tEnd)
    (u₁ du₁ : Fin nIn → ℝ) :
    ContDiff ℝ ⊤ (zetaInputVec w τ u₁ du₁) := by
  rw [zetaInputVec_def]
  cases classifyCall w τ
  · exact contDiff_firstStepInitVec w.uLeft
  · exact contDiff_firstStepReplayVec τ.tStart τ.tStop w.uLeft u₁ du₁
  · exact contDiff_movingOnVec τ.tStart τ.tStop w.uTrial w.duTrial
  · exact contDiff_cubicHermiteVec τ.tStart τ.tStop w.uLeft w.duLeft u₁ du₁
  · exact contDiff_movingOnVec τ.tStart τ.tStop w.uLeft w.duLeft
  · exact contDiff_firstStepInitVec w.uLeft

/-- Stateful evaluation of $\zeta_k(\tau, \tilde{u}_k, \tilde{\dot{u}}_k)$ backed by an extended
step function `extStep`: commits the checkpoint if moving on (otherwise rolls back to `w.xCkpt`),
integrates `zetaInputVec w τ u₁ du₁` over `τ`, and returns `((y, dy), wNext)`. -/
noncomputable def zetaEval {tInit tEnd : ℝ} {nSt nIn nOut : ℕ}
    (extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ))
    (τ : MacroStep tInit tEnd) (w : WorkerState tInit tEnd nSt nIn)
    (uPair : (Fin nIn → ℝ) × (Fin nIn → ℝ)) :
    ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × WorkerState tInit tEnd nSt nIn :=
  let kind := classifyCall w τ
  let xBase := match kind with
    | CallKind.movingOn => w.xTrial
    | _ => w.xCkpt
  let uBase := match kind with
    | CallKind.movingOn => w.uTrial
    | _ => w.uLeft
  let duBase := match kind with
    | CallKind.movingOn => w.duTrial
    | _ => w.duLeft
  let stepRes := extStep τ (zetaInputVec w τ uPair.1 uPair.2) xBase
  let uRight := match kind with
    | CallKind.firstStepInit => w.uLeft
    | CallKind.firstStepReplay => uPair.1
    | CallKind.movingOn => w.uTrial
    | CallKind.stepReplay => uPair.1
    | CallKind.stepReject => w.uLeft
    | CallKind.invalid => w.uLeft
  let duRight := match kind with
    | CallKind.firstStepInit => 0
    | CallKind.firstStepReplay => uPair.2
    | CallKind.movingOn => -w.duTrial
    | CallKind.stepReplay => uPair.2
    | CallKind.stepReject => -w.duLeft
    | CallKind.invalid => 0
  let wNext : WorkerState tInit tEnd nSt nIn := {
    xCkpt := xBase
    uLeft := uBase
    duLeft := duBase
    prevStep := some τ
    xTrial := stepRes.2
    uTrial := uRight
    duTrial := duRight
  }
  (stepRes.1, wNext)

theorem zetaEval_def {tInit tEnd : ℝ} {nSt nIn nOut : ℕ}
    (extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ))
    (τ : MacroStep tInit tEnd) (w : WorkerState tInit tEnd nSt nIn)
    (uPair : (Fin nIn → ℝ) × (Fin nIn → ℝ)) :
    zetaEval extStep τ w uPair =
      let kind := classifyCall w τ
      let xBase := match kind with
        | CallKind.movingOn => w.xTrial
        | _ => w.xCkpt
      let uBase := match kind with
        | CallKind.movingOn => w.uTrial
        | _ => w.uLeft
      let duBase := match kind with
        | CallKind.movingOn => w.duTrial
        | _ => w.duLeft
      let stepRes := extStep τ (zetaInputVec w τ uPair.1 uPair.2) xBase
      let uRight := match kind with
        | CallKind.firstStepInit => w.uLeft
        | CallKind.firstStepReplay => uPair.1
        | CallKind.movingOn => w.uTrial
        | CallKind.stepReplay => uPair.1
        | CallKind.stepReject => w.uLeft
        | CallKind.invalid => w.uLeft
      let duRight := match kind with
        | CallKind.firstStepInit => 0
        | CallKind.firstStepReplay => uPair.2
        | CallKind.movingOn => -w.duTrial
        | CallKind.stepReplay => uPair.2
        | CallKind.stepReject => -w.duLeft
        | CallKind.invalid => 0
      (stepRes.1, {
        xCkpt := xBase
        uLeft := uBase
        duLeft := duBase
        prevStep := some τ
        xTrial := stepRes.2
        uTrial := uRight
        duTrial := duRight
      }) := by
  rfl

/-- Pure replay input trajectory on `τ` after an initial pre-solver call: `firstStepReplayVec`
when `τ.tStart = tInit`, and `cubicHermiteVec` otherwise. -/
noncomputable def replayInputVec {tInit tEnd : ℝ} {nIn : ℕ}
    (τ : MacroStep tInit tEnd) (uLeft duLeft u₁ du₁ : Fin nIn → ℝ) : ℝ → Fin nIn → ℝ :=
  @ite _ (τ.tStart = tInit) (Classical.propDecidable _)
    (firstStepReplayVec τ.tStart τ.tStop uLeft u₁ du₁)
    (cubicHermiteVec τ.tStart τ.tStop uLeft duLeft u₁ du₁)

theorem replayInputVec_def {tInit tEnd : ℝ} {nIn : ℕ}
    (τ : MacroStep tInit tEnd) (uLeft duLeft u₁ du₁ : Fin nIn → ℝ) :
    replayInputVec τ uLeft duLeft u₁ du₁ =
      @ite _ (τ.tStart = tInit) (Classical.propDecidable _)
        (firstStepReplayVec τ.tStart τ.tStop uLeft u₁ du₁)
        (cubicHermiteVec τ.tStart τ.tStop uLeft duLeft u₁ du₁) := by
  rfl

/-- Once `w.prevStep = some τ` (from the pre-solver initialization call), every replay call to
`zetaEval` on `τ` preserves the checkpointed state `(xCkpt, uLeft, duLeft)` and `prevStep = some τ`,
records `uTrial = uPair.1` and `duTrial = uPair.2`, and uses `replayInputVec`. -/
theorem zetaEval_replay_preserves_ckpt {tInit tEnd : ℝ} {nSt nIn nOut : ℕ}
    (extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ))
    {τ : MacroStep tInit tEnd} {w : WorkerState tInit tEnd nSt nIn}
    (hprev : w.prevStep = some τ) (uPair : (Fin nIn → ℝ) × (Fin nIn → ℝ)) :
    let res := zetaEval extStep τ w uPair
    res.1 = (extStep τ (replayInputVec τ w.uLeft w.duLeft uPair.1 uPair.2) w.xCkpt).1 ∧
    res.2.xCkpt = w.xCkpt ∧
    res.2.uLeft = w.uLeft ∧
    res.2.duLeft = w.duLeft ∧
    res.2.prevStep = some τ ∧
    res.2.uTrial = uPair.1 ∧
    res.2.duTrial = uPair.2 := by
  by_cases ht : τ.tStart = tInit
  · have hkind : classifyCall w τ = CallKind.firstStepReplay :=
      classifyCall_firstStepReplay hprev ht
    have hin : zetaInputVec w τ uPair.1 uPair.2 =
        replayInputVec τ w.uLeft w.duLeft uPair.1 uPair.2 := by
      rw [zetaInputVec_def, hkind, replayInputVec_def]
      simp [ht]
    rw [zetaEval_def]
    dsimp only
    rw [hkind, hin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hkind : classifyCall w τ = CallKind.stepReplay :=
      classifyCall_stepReplay hprev ht
    have hin : zetaInputVec w τ uPair.1 uPair.2 =
        replayInputVec τ w.uLeft w.duLeft uPair.1 uPair.2 := by
      rw [zetaInputVec_def, hkind, replayInputVec_def]
      simp [ht]
    rw [zetaEval_def]
    dsimp only
    rw [hkind, hin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- During JFM iterations on `τ` after the pre-solver call, the output of `zetaEval` depends only
on the checkpointed `(xCkpt, uLeft, duLeft)` and the trial `(u₁, du₁)`, and is completely
independent of previous JFM trials. -/
theorem zetaEval_replay_indep {tInit tEnd : ℝ} {nSt nIn nOut : ℕ}
    (extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ))
    {τ : MacroStep tInit tEnd} {w₁ w₂ : WorkerState tInit tEnd nSt nIn}
    (h₁ : w₁.prevStep = some τ) (h₂ : w₂.prevStep = some τ)
    (hx : w₁.xCkpt = w₂.xCkpt) (hu : w₁.uLeft = w₂.uLeft) (hdu : w₁.duLeft = w₂.duLeft)
    (uPair : (Fin nIn → ℝ) × (Fin nIn → ℝ)) :
    (zetaEval extStep τ w₁ uPair).1 = (zetaEval extStep τ w₂ uPair).1 := by
  have hr₁ := (zetaEval_replay_preserves_ckpt extStep h₁ uPair).1
  have hr₂ := (zetaEval_replay_preserves_ckpt extStep h₂ uPair).1
  rw [hr₁, hr₂, hx, hu, hdu]

/-- After the final post-convergence call on `τ` with `(uStar, duStar)`, moving on to the next
macro-step `τ'` (`τ'.tStart = τ.tStop`) hits `CallKind.movingOn`, commits the converged state
`xTrial` and interface data `(uStar, duStar)` to the checkpoint, and ignores its dummy trial
arguments `(uAny, duAny)`. -/
theorem zetaEval_post_converged_then_movingOn {tInit tEnd : ℝ} {nSt nIn nOut : ℕ}
    (extStep : MacroStep tInit tEnd → (ℝ → Fin nIn → ℝ) → (Fin nSt → ℝ) →
      ((Fin nOut → ℝ) × (Fin nOut → ℝ)) × (Fin nSt → ℝ))
    {τ τ' : MacroStep tInit tEnd} {w : WorkerState tInit tEnd nSt nIn}
    (hprev : w.prevStep = some τ) (hnext : τ.tStop = τ'.tStart)
    (uStar duStar uAny duAny : Fin nIn → ℝ) :
    let wFinal := (zetaEval extStep τ w (uStar, duStar)).2
    let afterMove := zetaEval extStep τ' wFinal (uAny, duAny)
    afterMove.1 =
      (extStep τ' (movingOnVec τ'.tStart τ'.tStop uStar duStar) wFinal.xTrial).1 ∧
    afterMove.2.xCkpt = wFinal.xTrial ∧
    afterMove.2.uLeft = uStar ∧
    afterMove.2.duLeft = duStar ∧
    afterMove.2.prevStep = some τ' := by
  have hrep := zetaEval_replay_preserves_ckpt extStep hprev (uStar, duStar)
  obtain ⟨_, _, _, _, hprevF, huF, hduF⟩ := hrep
  dsimp only
  set wFinal := (zetaEval extStep τ w (uStar, duStar)).2
  have hkind : classifyCall wFinal τ' = CallKind.movingOn :=
    classifyCall_movingOn hprevF hnext
  have hin : zetaInputVec wFinal τ' uAny duAny =
      movingOnVec τ'.tStart τ'.tStop uStar duStar := by
    rw [zetaInputVec_def, hkind, huF, hduF]
  rw [zetaEval_def]
  dsimp only
  rw [hkind, hin, huF, hduF]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Left $C^1$ smoothness across macro-steps (Eq. (18)): gluing the
converged input trajectory on `τ` (ending with `(uStar, duStar)`) at `τ.tStop = τ'.tStart` with
either the Case 1 moving-on quadratic or any Case 2.1 cubic Hermite replay trajectory on `τ'` yields
a globally `ContDiff ℝ 1` input trajectory. -/
theorem contDiff_one_glue_converged_next {tInit tEnd : ℝ} {nIn : ℕ}
    {τ τ' : MacroStep tInit tEnd} (hnext : τ.tStop = τ'.tStart)
    (uPrev duPrev uStar duStar uNext duNext : Fin nIn → ℝ) :
    ContDiff ℝ 1 (fun t ↦
      if t < τ'.tStart then
        replayInputVec τ uPrev duPrev uStar duStar t
      else
        movingOnVec τ'.tStart τ'.tStop uStar duStar t) ∧
    ContDiff ℝ 1 (fun t ↦
      if t < τ'.tStart then
        replayInputVec τ uPrev duPrev uStar duStar t
      else
        cubicHermiteVec τ'.tStart τ'.tStop uStar duStar uNext duNext t) := by
  have hτ : τ.tStart ≠ τ.tStop := ne_of_lt τ.tStart_lt
  have hτ' : τ'.tStart ≠ τ'.tStop := ne_of_lt τ'.tStart_lt
  rw [← hnext]
  constructor
  · by_cases ht : τ.tStart = tInit
    · have hrep : replayInputVec τ uPrev duPrev uStar duStar =
          firstStepReplayVec τ.tStart τ.tStop uPrev uStar duStar := by
        rw [replayInputVec_def]; simp [ht]
      rw [hrep]
      refine contDiff_one_piecewise_of_match
        ((contDiff_firstStepReplayVec τ.tStart τ.tStop uPrev uStar duStar).of_le le_top)
        ((contDiff_movingOnVec τ.tStop τ'.tStop uStar duStar).of_le le_top) ?_ ?_
      · rw [firstStepReplayVec_right, hnext, movingOnVec_left]
      · rw [(hasDerivAt_firstStepReplayVec_right τ.tStart τ.tStop uPrev uStar duStar).deriv,
          hnext, (hasDerivAt_movingOnVec_left τ'.tStart τ'.tStop uStar duStar).deriv]
    · have hrep : replayInputVec τ uPrev duPrev uStar duStar =
          cubicHermiteVec τ.tStart τ.tStop uPrev duPrev uStar duStar := by
        rw [replayInputVec_def]; simp [ht]
      rw [hrep]
      simpa [hnext] using
        contDiff_one_glue_cubicHermite_movingOn hτ uPrev duPrev uStar duStar
  · by_cases ht : τ.tStart = tInit
    · have hrep : replayInputVec τ uPrev duPrev uStar duStar =
          firstStepReplayVec τ.tStart τ.tStop uPrev uStar duStar := by
        rw [replayInputVec_def]; simp [ht]
      rw [hrep]
      refine contDiff_one_piecewise_of_match
        ((contDiff_firstStepReplayVec τ.tStart τ.tStop uPrev uStar duStar).of_le le_top)
        ((contDiff_cubicHermiteVec τ.tStop τ'.tStop uStar duStar uNext duNext).of_le le_top)
        ?_ ?_
      · rw [firstStepReplayVec_right, hnext, cubicHermiteVec_left]
      · have hτ'2 : τ.tStop ≠ τ'.tStop := by rw [hnext]; exact hτ'
        rw [(hasDerivAt_firstStepReplayVec_right τ.tStart τ.tStop uPrev uStar duStar).deriv,
          hnext, (hasDerivAt_cubicHermiteVec_left (by rw [← hnext]; exact hτ'2)
            uStar duStar uNext duNext).deriv]
    · have hrep : replayInputVec τ uPrev duPrev uStar duStar =
          cubicHermiteVec τ.tStart τ.tStop uPrev duPrev uStar duStar := by
        rw [replayInputVec_def]; simp [ht]
      rw [hrep]
      have hτ'2 : τ.tStop ≠ τ'.tStop := by rw [hnext]; exact hτ'
      simpa [hnext] using
        contDiff_one_glue_cubicHermite_cubicHermite hτ hτ'2 uPrev duPrev uStar duStar uNext duNext

/-! ### 3. JFM callback $\gamma_\tau$ and fixed-point callback $\Psi_\tau$ (Section 3.2) -/

/-- Split a stacked vector of length `totalDim dims + totalDim dims` into its value component
(first `totalDim dims` coordinates) and its derivative component (last `totalDim dims`
coordinates). -/
def splitStack {nSys : ℕ} (dims : Fin nSys → ℕ)
    (v : Fin (totalDim dims + totalDim dims) → ℝ) :
    (Fin (totalDim dims) → ℝ) × (Fin (totalDim dims) → ℝ) :=
  (fun i ↦ v ⟨i.val, by omega⟩, fun i ↦ v ⟨totalDim dims + i.val, by omega⟩)

theorem splitStack_def {nSys : ℕ} (dims : Fin nSys → ℕ)
    (v : Fin (totalDim dims + totalDim dims) → ℝ) :
    splitStack dims v =
      (fun i ↦ v ⟨i.val, by omega⟩, fun i ↦ v ⟨totalDim dims + i.val, by omega⟩) := by
  rfl

/-- Splitting `stackVec dims y dy` recovers `(concatVec dims y, concatVec dims dy)`. -/
@[simp, grind =]
theorem splitStack_stackVec {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) :
    splitStack dims (stackVec dims y dy) = (concatVec dims y, concatVec dims dy) := by
  rw [Prod.ext_iff]
  constructor <;> funext i
  · rw [splitStack_def, stackVec_def]
    dsimp only
    have hi : i.val < totalDim dims := i.isLt
    simp only [hi, ↓reduceDIte]
  · rw [splitStack_def, stackVec_def]
    dsimp only
    have hnot : ¬ totalDim dims + i.val < totalDim dims := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    apply Fin.ext
    simp

/-- The IFOSMONDI fixed-point callback $\Psi_\tau$ (Eq. (25)): extracts
subsystem inputs via `extractorMatrix`, evaluates each subsystem's extended step function `ζ k`,
reorders interleaved outputs and derivatives via `rearrangementMatrix`, and dispatches them via
`Φᵀ`. -/
noncomputable def fixedPointCallback {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ) :=
  let uLoc : ∀ k, Fin (nInDims k) → ℝ := fun k ↦ extractorMatrix nInDims k *ᵥ z.1
  let duLoc : ∀ k, Fin (nInDims k) → ℝ := fun k ↦ extractorMatrix nInDims k *ᵥ z.2
  let yLoc : ∀ k, Fin (nOutDims k) → ℝ := fun k ↦ (ζ k (uLoc k) (duLoc k)).1
  let dyLoc : ∀ k, Fin (nOutDims k) → ℝ := fun k ↦ (ζ k (uLoc k) (duLoc k)).2
  let stacked := rearrangementMatrix nOutDims *ᵥ interleaveVec nOutDims yLoc dyLoc
  let split := splitStack nOutDims stacked
  (dispatch Φ split.1, dispatch Φ split.2)

theorem fixedPointCallback_def {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    fixedPointCallback Φ ζ z =
      let uLoc : ∀ k, Fin (nInDims k) → ℝ := fun k ↦ extractorMatrix nInDims k *ᵥ z.1
      let duLoc : ∀ k, Fin (nInDims k) → ℝ := fun k ↦ extractorMatrix nInDims k *ᵥ z.2
      let yLoc : ∀ k, Fin (nOutDims k) → ℝ := fun k ↦ (ζ k (uLoc k) (duLoc k)).1
      let dyLoc : ∀ k, Fin (nOutDims k) → ℝ := fun k ↦ (ζ k (uLoc k) (duLoc k)).2
      let stacked := rearrangementMatrix nOutDims *ᵥ interleaveVec nOutDims yLoc dyLoc
      let split := splitStack nOutDims stacked
      (dispatch Φ split.1, dispatch Φ split.2) := by
  rfl

/-- Simplified form of `fixedPointCallback` using `rearrangementMatrix_mulVec_interleaveVec` and
`extractorMatrix_mulVec`. -/
theorem fixedPointCallback_eq {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    fixedPointCallback Φ ζ z =
      (dispatch Φ (concatVec nOutDims
          (fun k ↦ (ζ k (restrictVec nInDims k z.1) (restrictVec nInDims k z.2)).1)),
       dispatch Φ (concatVec nOutDims
          (fun k ↦ (ζ k (restrictVec nInDims k z.1) (restrictVec nInDims k z.2)).2))) := by
  rw [fixedPointCallback_def]
  dsimp only
  rw [rearrangementMatrix_mulVec_interleaveVec, splitStack_stackVec]
  simp only [extractorMatrix_mulVec]

/-- The JFM residual callback $\gamma_\tau = I - \Psi_\tau$ (Eq. (24)). -/
noncomputable def jfmCallback {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ) :=
  z - fixedPointCallback Φ ζ z

theorem jfmCallback_def {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    jfmCallback Φ ζ z = z - fixedPointCallback Φ ζ z := by
  rfl

/-- Exact algebraic link (Eq. (25)) between $\Psi_\tau$ and $\gamma_\tau$:
$\Psi_\tau(z) = z - \gamma_\tau(z)$. -/
theorem fixedPointCallback_eq_sub_jfmCallback {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    fixedPointCallback Φ ζ z = z - jfmCallback Φ ζ z := by
  rw [jfmCallback_def]
  exact (sub_sub_cancel z (fixedPointCallback Φ ζ z)).symm

/-- Zeros of the JFM callback $\gamma_\tau$ coincide with fixed points of $\Psi_\tau$. -/
theorem jfmCallback_eq_zero_iff_fixedPoint {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    jfmCallback Φ ζ z = 0 ↔ fixedPointCallback Φ ζ z = z := by
  rw [jfmCallback_def, sub_eq_zero, eq_comm]

/-- A vector `(u, du)` is a zero of $\gamma_\tau$ if and only if the coupling condition holds
simultaneously on the input/output values and on the input/output time derivatives. -/
theorem jfmCallback_eq_zero_iff_couplingCondition {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (u du : Fin (totalDim nInDims) → ℝ) :
    jfmCallback Φ ζ (u, du) = 0 ↔
      CouplingCondition Φ u
          (concatVec nOutDims
            (fun k ↦ (ζ k (restrictVec nInDims k u) (restrictVec nInDims k du)).1)) ∧
        CouplingCondition Φ du
          (concatVec nOutDims
            (fun k ↦ (ζ k (restrictVec nInDims k u) (restrictVec nInDims k du)).2)) := by
  rw [jfmCallback_eq_zero_iff_fixedPoint, fixedPointCallback_eq, Prod.ext_iff,
    couplingCondition_iff_eq_dispatch, couplingCondition_iff_eq_dispatch, eq_comm (b := u),
    eq_comm (b := du)]

/-- Classical IFOSMONDI fixed-point iteration (Eq. (26)):
${}^{[m+1]}z = \Psi_\tau({}^{[m]}z)$. -/
noncomputable def fixedPointIter {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z₀ : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) (m : ℕ) :
    (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ) :=
  (fixedPointCallback Φ ζ)^[m] z₀

theorem fixedPointIter_succ {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    (z₀ : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) (m : ℕ) :
    fixedPointIter Φ ζ z₀ (m + 1) = fixedPointCallback Φ ζ (fixedPointIter Φ ζ z₀ m) := by
  exact Function.iterate_succ_apply' _ _ _

/-- If `z₀` is a zero of `jfmCallback`, then `fixedPointIter` remains constant at `z₀`. -/
theorem fixedPointIter_of_jfmCallback_eq_zero {nSys : ℕ} {nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (ζ : ∀ k : Fin nSys, (Fin (nInDims k) → ℝ) → (Fin (nInDims k) → ℝ) →
      (Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ))
    {z₀ : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)}
    (hz : jfmCallback Φ ζ z₀ = 0) (m : ℕ) :
    fixedPointIter Φ ζ z₀ m = z₀ := by
  have hfix : fixedPointCallback Φ ζ z₀ = z₀ :=
    (jfmCallback_eq_zero_iff_fixedPoint Φ ζ z₀).mp hz
  exact Function.iterate_fixed hfix m

/-- After the mandatory pre-solver call (`∀ k, (w k).prevStep = some τ`), evaluating the stateful
`jfmCallback` across all `nSys` workers coincides with evaluating `jfmCallback` on the stateless
checkpointed replay map. -/
theorem jfmCallback_replay_indep {tInit tEnd : ℝ} {nSys : ℕ}
    {nStDims nInDims nOutDims : Fin nSys → ℕ}
    (Φ : Matrix (Fin (totalDim nOutDims)) (Fin (totalDim nInDims)) ℝ)
    (extStep : ∀ k, MacroStep tInit tEnd → (ℝ → Fin (nInDims k) → ℝ) → (Fin (nStDims k) → ℝ) →
      ((Fin (nOutDims k) → ℝ) × (Fin (nOutDims k) → ℝ)) × (Fin (nStDims k) → ℝ))
    {τ : MacroStep tInit tEnd}
    (w : ∀ k, WorkerState tInit tEnd (nStDims k) (nInDims k))
    (hprev : ∀ k, (w k).prevStep = some τ)
    (z : (Fin (totalDim nInDims) → ℝ) × (Fin (totalDim nInDims) → ℝ)) :
    jfmCallback Φ (fun k u_k du_k ↦ (zetaEval (extStep k) τ (w k) (u_k, du_k)).1) z =
      jfmCallback Φ
        (fun k u_k du_k ↦
          (extStep k τ (replayInputVec τ (w k).uLeft (w k).duLeft u_k du_k) (w k).xCkpt).1)
        z := by
  have hζ : ∀ k u_k du_k,
      (zetaEval (extStep k) τ (w k) (u_k, du_k)).1 =
        (extStep k τ (replayInputVec τ (w k).uLeft (w k).duLeft u_k du_k) (w k).xCkpt).1 :=
    fun k u_k du_k ↦ (zetaEval_replay_preserves_ckpt (extStep k) (hprev k) (u_k, du_k)).1
  simp only [jfmCallback_def, fixedPointCallback_eq, hζ]

end

end Papers.arxiv_2101_04485

module

/- Source paper attribution (adapted work):
   Adapted from: Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger,
   "Physics-informed Neural Networks-based Model Predictive Control for Multi-link
   Manipulators", arXiv:2109.10793 (v1), https://arxiv.org/abs/2109.10793.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2109_10793.ControlSystem

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.ODE.Regularity

/-!
# Sampled-Data Discretization, Zero-Order Hold, and Piecewise Smoothness

Exact sampled-data discretization, zero-order hold (ZOH) reduction, and interval-wise regularity
from Section 3 (*Methods*) and Section 3.3 (*PINN-based MPC*) of
Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger, *Physics-informed Neural
Networks-based Model Predictive Control for Multi-link Manipulators* (`arXiv:2109.10793v1`):

1. **Equidistant time grids and shifted control inputs**: the grid `timeGrid t₀ τ k = k * τ + t₀`,
   the literal offset-free shift `literalShiftedInput u τ k = u (· + k * τ)`, and the corrected
   initial-time-aware shift `shiftedInput u t₀ τ k = u (· + timeGrid t₀ τ k)`.
2. **Nonzero-$t_0$ discrepancy counterexample and repaired cocycle theorem**: explicit
   counterexample at `t₀ = 1`, `τ = 1 / 5` (`integratorControlField`, `stepAtOneControl`) showing
   that both `elapsedFlow` and `controlFlow` applied to `literalShiftedInput` fail to reproduce the
   true Carathéodory state at `timeGrid 1 (1 / 5) 1`, followed by the repaired
   translation-invariance, one-step `elapsedFlow`, and multi-step `Dynamics.stateRollout`
   identities (specializing to `literalShiftedInput` when `t₀ = 0`).
3. **Zero-order hold controls, $L^\infty$ isometry, and piecewise smoothness vs. switching
   nondifferentiability**: piecewise-constant ZOH inputs `zohControl`, admissibility on
   `[t₀, t_N]`, discrete one-step propagator `zohStep` and `Dynamics.stateRollout` equivalence, the
   isometric Banach embedding `constControlLp : ℝᵐ →ₗᵢ[ℝ] L^\infty([0, τ], ℝᵐ)`, $C^\infty$
   regularity (`ContDiffOn ℝ (⊤ : ℕ∞)`) on every open sampling interval `(t_k, t_{k+1})`, and
   nondifferentiability at control-switching grid instants (with an explicit witness on
   `integratorControlField`).

## Main declarations

- **Time grid and shifted inputs**: `Papers.arxiv_2109_10793.timeGrid`,
  `Papers.arxiv_2109_10793.literalShiftedInput`, `Papers.arxiv_2109_10793.shiftedInput`,
  `Papers.arxiv_2109_10793.strictMono_timeGrid`, `Papers.arxiv_2109_10793.monotone_timeGrid`.
- **Nonzero-$t_0$ counterexample**: `Papers.arxiv_2109_10793.integratorControlField`,
  `Papers.arxiv_2109_10793.stepAtOneControl`,
  `Papers.arxiv_2109_10793.contDiff_integratorControlField`,
  `Papers.arxiv_2109_10793.lipschitzWith_integratorControlField`,
  `Papers.arxiv_2109_10793.isAdmissibleControlOn_stepAtOneControl`,
  `Papers.arxiv_2109_10793.existsUnique_caratheodory_stepAtOneControl`,
  `Papers.arxiv_2109_10793.nonzero_init_literalShiftedInput_discrepancy`.
- **Sampled-data cocycle and `Dynamics.stateRollout`**:
  `Papers.arxiv_2109_10793.memLp_shiftedInput`,
  `Papers.arxiv_2109_10793.isAdmissibleControlOn_shiftedInput`,
  `Papers.arxiv_2109_10793.isCaratheodorySolutionOn_shifted`,
  `Papers.arxiv_2109_10793.caratheodory_step_eq_elapsedFlow`,
  `Papers.arxiv_2109_10793.caratheodory_grid_eq_stateRollout`,
  `Papers.arxiv_2109_10793.caratheodory_grid_zero_init_eq_literal`.
- **Zero-order hold and $L^\infty$ reduction**: `Papers.arxiv_2109_10793.zohControl`,
  `Papers.arxiv_2109_10793.zohControl_apply_of_mem_Ico`,
  `Papers.arxiv_2109_10793.shiftedInput_zohControl_of_mem_Ico`,
  `Papers.arxiv_2109_10793.hasDerivAt_shiftedInput_zohControl_zero`,
  `Papers.arxiv_2109_10793.memLp_zohControl`,
  `Papers.arxiv_2109_10793.isAdmissibleControlOn_zohControl`,
  `Papers.arxiv_2109_10793.zohStep`, `Papers.arxiv_2109_10793.caratheodory_zoh_step_eq_zohStep`,
  `Papers.arxiv_2109_10793.caratheodory_zoh_grid_eq_stateRollout`,
  `Papers.arxiv_2109_10793.constControlLp`, `Papers.arxiv_2109_10793.norm_constControlLp`,
  `Papers.arxiv_2109_10793.constControlLp_injective`.
- **Smoothness vs. switching nondifferentiability**:
  `Papers.arxiv_2109_10793.contDiffOn_Ioo_of_isCaratheodorySolutionOn_zoh`,
  `Papers.arxiv_2109_10793.not_differentiableAt_timeGrid_succ_of_zoh_jump`,
  `Papers.arxiv_2109_10793.not_differentiableAt_timeGrid_of_zoh_jump`,
  `Papers.arxiv_2109_10793.exists_zoh_trajectory_not_differentiableAt`.

## Source correspondence

Corresponds to `NicKFU21.tex` (`arXiv:2109.10793v1`):

- Section 3 (*Methods*, Equation (4), lines 262–271):
  `timeGrid`, `literalShiftedInput`, `shiftedInput`, `memLp_shiftedInput`,
  `isAdmissibleControlOn_shiftedInput`, `isCaratheodorySolutionOn_shifted`,
  `caratheodory_step_eq_elapsedFlow`, `caratheodory_grid_eq_stateRollout`,
  `caratheodory_grid_zero_init_eq_literal`, `zohControl`,
  `hasDerivAt_shiftedInput_zohControl_zero`, `zohStep`, `caratheodory_zoh_step_eq_zohStep`,
  `caratheodory_zoh_grid_eq_stateRollout`.
- Section 3.3 (*PINN-based MPC*, lines 366–369): `constControlLp`,
  `norm_constControlLp`, `constControlLp_injective`,
  `contDiffOn_Ioo_of_isCaratheodorySolutionOn_zoh`,
  `not_differentiableAt_timeGrid_of_zoh_jump`, `exists_zoh_trajectory_not_differentiableAt`.

## Formalization Notes

- **Omitted initial-time offset in shifted controls** (`arXiv:2109.10793v1`, Section 3,
  Equation (4), lines 266–270): the text introduces the equidistant grid
  $t_k = k\tau + t_0$ alongside the shifted control $\boldsymbol{u}_k \coloneqq
  \boldsymbol{u}(\cdot + k\tau)$ and discrete transition $\boldsymbol{x}_{k+1} =
  \boldsymbol{\varphi}(\tau, \boldsymbol{u}_k, \boldsymbol{x}_k)$. For $t_0 \neq 0$,
  $\boldsymbol{u}(\cdot + k\tau)$ lacks the initial-time shift $+ t_0$ (and evaluating the flow
  at absolute time $\tau$ from $t_0$ reverses the interval when $\tau < t_0$), as witnessed at
  $t_0 = 1$, $\tau = 1 / 5$, $k = 0$ by `nonzero_init_literalShiftedInput_discrepancy`. Replacing
  `literalShiftedInput` with `shiftedInput u t₀ τ k = u (· + timeGrid t₀ τ k)` and integrating on
  $[0, \tau]$ via `elapsedFlow` restores the exact discrete cocycle
  (`caratheodory_step_eq_elapsedFlow`, `caratheodory_grid_eq_stateRollout`), matching the
  source formula at `t₀ = 0` (`caratheodory_grid_zero_init_eq_literal`).
-/

public section

open Filter Function MeasureTheory Set intervalIntegral PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2109_10793

/-! ### Section 1: Equidistant Time Grids and Shifted Control Inputs -/

section TimeGrid

/-- Equidistant sampling time grid `t_k = k * τ + t₀` starting at initial time `t₀` with sampling
period `τ`. -/
@[expose] def timeGrid (t₀ τ : ℝ) (k : ℕ) : ℝ := (k : ℝ) * τ + t₀

/-- Definitional expansion of `timeGrid`. -/
theorem timeGrid_def (t₀ τ : ℝ) (k : ℕ) : timeGrid t₀ τ k = (k : ℝ) * τ + t₀ := rfl

@[simp, grind =]
theorem timeGrid_zero (t₀ τ : ℝ) : timeGrid t₀ τ 0 = t₀ := by simp [timeGrid]

/-- One-step recurrence `timeGrid t₀ τ (k + 1) = timeGrid t₀ τ k + τ`. -/
theorem timeGrid_succ (t₀ τ : ℝ) (k : ℕ) : timeGrid t₀ τ (k + 1) = timeGrid t₀ τ k + τ := by
  simp only [timeGrid, Nat.cast_add, Nat.cast_one]; ring

/-- Multi-step additive shift `timeGrid t₀ τ (j + k) = timeGrid t₀ τ j + k * τ`. -/
theorem timeGrid_add (t₀ τ : ℝ) (j k : ℕ) :
    timeGrid t₀ τ (j + k) = timeGrid t₀ τ j + (k : ℝ) * τ := by
  simp only [timeGrid, Nat.cast_add]; ring

@[simp, grind =]
theorem timeGrid_zero_init (τ : ℝ) (k : ℕ) : timeGrid 0 τ k = (k : ℝ) * τ := by
  simp [timeGrid]

/-- Re-indexing `timeGrid` from an intermediate grid point `timeGrid t₀ τ j`. -/
theorem timeGrid_timeGrid (t₀ τ : ℝ) (j k : ℕ) :
    timeGrid (timeGrid t₀ τ j) τ k = timeGrid t₀ τ (j + k) := by
  simp only [timeGrid, Nat.cast_add]; ring

/-- For strictly positive sampling period `0 < τ`, `timeGrid t₀ τ` is strictly increasing. -/
theorem strictMono_timeGrid (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) : StrictMono (timeGrid t₀ τ) := by
  intro j k hjk
  simp only [timeGrid]
  gcongr

/-- For nonnegative sampling period `0 ≤ τ`, `timeGrid t₀ τ` is monotone nondecreasing. -/
theorem monotone_timeGrid (t₀ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : Monotone (timeGrid t₀ τ) := by
  intro j k hjk
  simp only [timeGrid]
  gcongr

private lemma timeGrid_le_self_of_le {t₀ τ : ℝ} (hτ : 0 ≤ τ) {k N : ℕ} (hk : k ≤ N) :
    timeGrid t₀ τ k ≤ timeGrid t₀ τ N :=
  monotone_timeGrid t₀ hτ hk

private lemma timeGrid_Icc_succ_subset {t₀ τ : ℝ} (hτ : 0 ≤ τ) {k N : ℕ} (hk : k < N) :
    Icc (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1)) ⊆ Icc t₀ (timeGrid t₀ τ N) := by
  refine Icc_subset_Icc ?_ (timeGrid_le_self_of_le hτ hk)
  simpa only [timeGrid_zero] using timeGrid_le_self_of_le hτ (Nat.zero_le k)

end TimeGrid

section ShiftedInput

variable {U : Type*}

/-- Literal source shifted control input `u_k(s) = u(s + k * τ)` without initial-time offset
`t₀`. -/
@[expose] def literalShiftedInput (u : ℝ → U) (τ : ℝ) (k : ℕ) : ℝ → U :=
  fun s ↦ u (s + (k : ℝ) * τ)

/-- Definitional expansion of `literalShiftedInput`. -/
theorem literalShiftedInput_def (u : ℝ → U) (τ : ℝ) (k : ℕ) :
    literalShiftedInput u τ k = fun s ↦ u (s + (k : ℝ) * τ) := rfl

@[simp, grind =]
theorem literalShiftedInput_apply (u : ℝ → U) (τ : ℝ) (k : ℕ) (s : ℝ) :
    literalShiftedInput u τ k s = u (s + (k : ℝ) * τ) := rfl

/-- At `k = 0`, `literalShiftedInput u τ 0` equals `u`. -/
theorem literalShiftedInput_zero (u : ℝ → U) (τ : ℝ) : literalShiftedInput u τ 0 = u := by
  funext s; simp [literalShiftedInput]

/-- Initial-time-aware shifted control input `u_k(s) = u(s + timeGrid t₀ τ k) = u(s + k * τ + t₀)`.
-/
@[expose] def shiftedInput (u : ℝ → U) (t₀ τ : ℝ) (k : ℕ) : ℝ → U :=
  fun s ↦ u (s + timeGrid t₀ τ k)

/-- Definitional expansion of `shiftedInput`. -/
theorem shiftedInput_def (u : ℝ → U) (t₀ τ : ℝ) (k : ℕ) :
    shiftedInput u t₀ τ k = fun s ↦ u (s + timeGrid t₀ τ k) := rfl

@[simp, grind =]
theorem shiftedInput_apply (u : ℝ → U) (t₀ τ : ℝ) (k : ℕ) (s : ℝ) :
    shiftedInput u t₀ τ k s = u (s + timeGrid t₀ τ k) := rfl

@[simp, grind =]
theorem shiftedInput_zero_init (u : ℝ → U) (τ : ℝ) (k : ℕ) :
    shiftedInput u 0 τ k = literalShiftedInput u τ k := by
  funext s; simp [shiftedInput, literalShiftedInput]

end ShiftedInput

/-! ### Section 2: Nonzero-$t_0$ Discrepancy Counterexample -/

section NonzeroInitCounterexample

/-- Pure scalar integrator control vector field `f(x, u) = u` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def integratorControlField :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ u ↦ u

/-- Definitional expansion of `integratorControlField`. -/
theorem integratorControlField_def (x u : EuclideanSpace ℝ (Fin 1)) :
    integratorControlField x u = u := rfl

@[simp, grind =]
theorem integratorControlField_apply (x u : EuclideanSpace ℝ (Fin 1)) :
    integratorControlField x u = u := rfl

/-- `uncurry integratorControlField` is jointly real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_integratorControlField : ContDiff ℝ ⊤ (uncurry integratorControlField) := by
  change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2)
  exact contDiff_snd

/-- For every control `v`, `x ↦ integratorControlField x v` is constant, hence `0`-Lipschitz. -/
theorem lipschitzWith_integratorControlField (v : EuclideanSpace ℝ (Fin 1)) :
    LipschitzWith 0 (fun x ↦ integratorControlField x v) :=
  LipschitzWith.const v

/-- Unit step control switching on at `t = 1`: `1` for `1 ≤ t` and `0` for `t < 1`. -/
@[expose] noncomputable def stepAtOneControl (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if 1 ≤ t then WithLp.toLp 2 (fun _ ↦ 1) else 0

/-- Definitional expansion of `stepAtOneControl`. -/
theorem stepAtOneControl_def (t : ℝ) :
    stepAtOneControl t = if 1 ≤ t then WithLp.toLp 2 (fun _ ↦ 1) else 0 := rfl

/-- On `[1, ∞)`, `stepAtOneControl` evaluates to the unit vector `WithLp.toLp 2 (fun _ ↦ 1)`. -/
theorem stepAtOneControl_of_le {t : ℝ} (ht : 1 ≤ t) :
    stepAtOneControl t = WithLp.toLp 2 (fun _ ↦ 1) := by
  simp [stepAtOneControl, ht]

/-- On `(-∞, 1)`, `stepAtOneControl` vanishes identically. -/
theorem stepAtOneControl_of_lt {t : ℝ} (ht : t < 1) : stepAtOneControl t = 0 := by
  simp [stepAtOneControl, ht.not_ge]

private lemma memLp_stepAtOneControl (T : Set ℝ) :
    MemLp stepAtOneControl ⊤ (volume.restrict T) := by
  have hmeas : Measurable stepAtOneControl :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 1 ≤ t
  · rw [stepAtOneControl_of_le ht, EuclideanSpace.norm_eq]
    simp
  · rw [stepAtOneControl_of_lt (lt_of_not_ge ht), norm_zero]; norm_num

/-- `stepAtOneControl` is admissible in $L^\infty([1, 6/5], \{u : u_0 \in [0, 1]\})$. -/
theorem isAdmissibleControlOn_stepAtOneControl :
    IsAdmissibleControlOn (Icc 1 (6 / 5))
      ((Icc (0 : ℝ) 1).preimage fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0)
      stepAtOneControl := by
  rw [isAdmissibleControlOn_iff]
  refine ⟨memLp_stepAtOneControl (Icc 1 (6 / 5)), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [mem_preimage, stepAtOneControl_of_le ht.1]
  norm_num

/-- On `[1, 6/5]`, the pure integrator driven by `stepAtOneControl` from `x₀ = 0` admits a unique
Carathéodory trajectory. -/
theorem existsUnique_caratheodory_stepAtOneControl :
    ∃! x : C(Icc (1 : ℝ) (6 / 5), EuclideanSpace ℝ (Fin 1)),
      IsCaratheodorySolutionOn integratorControlField stepAtOneControl 1 (6 / 5) 0
        (IccExtend (by norm_num) x) :=
  existsUnique_caratheodory_Icc (by norm_num) contDiff_integratorControlField.continuous
    (memLp_stepAtOneControl (Icc 1 (6 / 5))) lipschitzWith_integratorControlField 0

private lemma isCaratheodorySolutionOn_stepAtOneControl_explicit :
    IsCaratheodorySolutionOn integratorControlField stepAtOneControl 1 (timeGrid 1 (1 / 5) 1) 0
      (fun t ↦ (t - 1) • WithLp.toLp 2 (fun _ ↦ 1)) := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t - 1) • e1
  have hgrid : timeGrid 1 (1 / 5) 1 = (6 / 5 : ℝ) := by norm_num [timeGrid]
  rw [hgrid]
  refine isCaratheodorySolutionOn_of_hasDerivWithinAt
    (Continuous.continuousOn (by fun_prop)) (fun t ht ↦ ?_) ?_ (by simp)
  · rw [integratorControlField_apply, stepAtOneControl_of_le ht.1]
    have hd : HasDerivAt x e1 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).smul_const e1
    exact hd.hasDerivWithinAt
  · refine IntegrableOn.congr_fun (f := fun _ ↦ e1)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun t ht ↦ ?_) measurableSet_Icc
    rw [integratorControlField_apply, stepAtOneControl_of_le ht.1]

/-- Any Carathéodory solution of `integratorControlField` under `stepAtOneControl` on
`[1, timeGrid 1 (1 / 5) 1]` from `x₀ = 0` reaches `(1 / 5)` (hence is nonzero) at
`timeGrid 1 (1 / 5) 1`. -/
theorem caratheodory_stepAtOneControl_eval {x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hx : IsCaratheodorySolutionOn integratorControlField stepAtOneControl 1
      (timeGrid 1 (1 / 5) 1) 0 x) :
    x (timeGrid 1 (1 / 5) 1) = WithLp.toLp 2 (fun _ ↦ 1 / 5) ∧
      x (timeGrid 1 (1 / 5) 1) ≠ 0 := by
  have hgrid : timeGrid 1 (1 / 5) 1 = (6 / 5 : ℝ) := by norm_num [timeGrid]
  have heq : EqOn x (fun t ↦ (t - 1) • WithLp.toLp 2 (fun _ ↦ 1))
      (Icc 1 (timeGrid 1 (1 / 5) 1)) :=
    eqOn_of_isCaratheodorySolutionOn_locallyLipschitz
      (memLp_stepAtOneControl (Icc 1 (timeGrid 1 (1 / 5) 1)))
      (fun _ _ ↦ ⟨0, fun v _ ↦ (lipschitzWith_integratorControlField v).lipschitzOnWith⟩)
      hx isCaratheodorySolutionOn_stepAtOneControl_explicit
  have hxval : x (timeGrid 1 (1 / 5) 1) = WithLp.toLp 2 (fun _ ↦ 1 / 5) := by
    rw [heq ⟨by norm_num [timeGrid], le_rfl⟩, hgrid]
    ext i
    simp
    norm_num
  refine ⟨hxval, ?_⟩
  rw [hxval]
  intro h0
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
  norm_num at hcoord

/-- Using the literal offset-free shifted control `literalShiftedInput stepAtOneControl (1 / 5) 0`
and `elapsedFlow` over `[0, 1/5]` yields `0` instead of `1/5`. -/
theorem elapsedFlow_literalShiftedInput_stepAtOneControl :
    elapsedFlow integratorControlField (1 / 5)
      (literalShiftedInput stepAtOneControl (1 / 5) 0) 0 = 0 := by
  have hsol : IsCaratheodorySolutionOn integratorControlField
      (literalShiftedInput stepAtOneControl (1 / 5) 0) 0 (1 / 5) 0 (fun _ ↦ 0) := by
    refine isCaratheodorySolutionOn_of_hasDerivWithinAt continuousOn_const (fun t ht ↦ ?_) ?_ rfl
    · rw [integratorControlField_apply, literalShiftedInput_zero,
        stepAtOneControl_of_lt (ht.2.trans_lt (by norm_num))]
      exact (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).hasDerivWithinAt
    · refine IntegrableOn.congr_fun (f := fun _ ↦ 0) integrableOn_zero (fun t ht ↦ ?_)
        measurableSet_Icc
      rw [integratorControlField_apply, literalShiftedInput_zero,
        stepAtOneControl_of_lt (ht.2.trans_lt (by norm_num))]
  rw [elapsedFlow_def]
  exact controlFlow_eq_of_isCaratheodorySolutionOn ⟨by norm_num, le_rfl⟩
    (by rw [literalShiftedInput_zero]; exact memLp_stepAtOneControl (Icc 0 (1 / 5)))
    (fun _ _ ↦ ⟨0, fun v _ ↦ (lipschitzWith_integratorControlField v).lipschitzOnWith⟩) hsol

/-- Evaluating `controlFlow integratorControlField 1 (1 / 5)` at absolute time `1 / 5 < 1 = t₀`
degenerates to the initial state `0`. -/
theorem controlFlow_literalShiftedInput_stepAtOneControl :
    controlFlow integratorControlField 1 (1 / 5)
      (literalShiftedInput stepAtOneControl (1 / 5) 0) 0 = 0 :=
  dite_eq_right (by rintro ⟨h1, _⟩; norm_num at h1)

/-- **Nonzero-$t_0$ source discrepancy counterexample**: on `[1, 6/5]` (`t₀ = 1`, `τ = 1/5`,
`k = 0`), `integratorControlField` under the admissible control `stepAtOneControl` has a unique
Carathéodory solution `x` with `x (timeGrid 1 (1 / 5) 1) = (1 / 5) ≠ 0`, yet both literal
expressions with `literalShiftedInput stepAtOneControl (1 / 5) 0` evaluate to `0`. -/
theorem nonzero_init_literalShiftedInput_discrepancy :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsCaratheodorySolutionOn integratorControlField stepAtOneControl 1
        (timeGrid 1 (1 / 5) 1) 0 x ∧
      (∀ y, IsCaratheodorySolutionOn integratorControlField stepAtOneControl 1
          (timeGrid 1 (1 / 5) 1) 0 y → EqOn y x (Icc 1 (timeGrid 1 (1 / 5) 1))) ∧
      x (timeGrid 1 (1 / 5) 1) = WithLp.toLp 2 (fun _ ↦ 1 / 5) ∧
      x (timeGrid 1 (1 / 5) 1) ≠ 0 ∧
      elapsedFlow integratorControlField (1 / 5)
        (literalShiftedInput stepAtOneControl (1 / 5) 0) 0 = 0 ∧
      elapsedFlow integratorControlField (1 / 5)
        (literalShiftedInput stepAtOneControl (1 / 5) 0) 0 ≠ x (timeGrid 1 (1 / 5) 1) ∧
      controlFlow integratorControlField 1 (1 / 5)
        (literalShiftedInput stepAtOneControl (1 / 5) 0) 0 = 0 ∧
      controlFlow integratorControlField 1 (1 / 5)
        (literalShiftedInput stepAtOneControl (1 / 5) 0) 0 ≠ x (timeGrid 1 (1 / 5) 1) := by
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t - 1) • WithLp.toLp 2 (fun _ ↦ 1)
  have hx := isCaratheodorySolutionOn_stepAtOneControl_explicit
  have ⟨hxval, hxne⟩ := caratheodory_stepAtOneControl_eval hx
  have helapsed := elapsedFlow_literalShiftedInput_stepAtOneControl
  have hctrl := controlFlow_literalShiftedInput_stepAtOneControl
  refine ⟨x, hx, fun y hy ↦ ?_, hxval, hxne, helapsed, ?_, hctrl, ?_⟩
  · exact eqOn_of_isCaratheodorySolutionOn_locallyLipschitz
      (memLp_stepAtOneControl (Icc 1 (timeGrid 1 (1 / 5) 1)))
      (fun _ _ ↦ ⟨0, fun v _ ↦ (lipschitzWith_integratorControlField v).lipschitzOnWith⟩) hy hx
  · rw [helapsed]; exact hxne.symm
  · rw [hctrl]; exact hxne.symm

end NonzeroInitCounterexample

/-! ### Section 3: Repaired Sampled-Data Cocycle and `Dynamics.stateRollout` -/

section SampledDataCocycle

private lemma measurePreserving_add_timeGrid (t₀ τ : ℝ) (k : ℕ) :
    MeasurePreserving (fun s : ℝ ↦ s + timeGrid t₀ τ k)
      (volume.restrict (Icc 0 τ))
      (volume.restrict (Icc (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1)))) := by
  let c : ℝ := timeGrid t₀ τ k
  have hpre : (fun s : ℝ ↦ s + c) ⁻¹' Icc c (timeGrid t₀ τ (k + 1)) = Icc 0 τ := by
    ext s
    rw [mem_preimage, mem_Icc, mem_Icc, timeGrid_succ]
    constructor <;> intro hs <;> constructor <;> linarith
  have hmp := (measurePreserving_add_right volume c).restrict_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding (Icc c (timeGrid t₀ τ (k + 1)))
  rwa [hpre] at hmp

/-- Time-shifting a control in $L^\infty([t_0, t_N])$ by `timeGrid t₀ τ k` (`0 ≤ τ`, `k < N`)
produces a control in $L^\infty([0, \tau])$. -/
theorem memLp_shiftedInput {m : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    (hτ : 0 ≤ τ) (hk : k < N) (hu : MemLp u ⊤ (volume.restrict (Icc t₀ (timeGrid t₀ τ N)))) :
    MemLp (shiftedInput u t₀ τ k) ⊤ (volume.restrict (Icc 0 τ)) := by
  have hu_sub : MemLp u ⊤ (volume.restrict (Icc (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1)))) :=
    hu.mono_measure (Measure.restrict_mono (timeGrid_Icc_succ_subset hτ hk) le_rfl)
  exact hu_sub.comp_measurePreserving (measurePreserving_add_timeGrid t₀ τ k)

/-- Control admissibility on `[t₀, timeGrid t₀ τ N]` transfers under `shiftedInput u t₀ τ k`
(`0 ≤ τ`, `k < N`) to admissibility on `[0, τ]`. -/
theorem isAdmissibleControlOn_shiftedInput {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ} (hτ : 0 ≤ τ) (hk : k < N)
    (hu : IsAdmissibleControlOn (Icc t₀ (timeGrid t₀ τ N)) U u) :
    IsAdmissibleControlOn (Icc 0 τ) U (shiftedInput u t₀ τ k) := by
  rw [isAdmissibleControlOn_iff] at hu ⊢
  refine ⟨memLp_shiftedInput hτ hk hu.1, ?_⟩
  have hsub := timeGrid_Icc_succ_subset (t₀ := t₀) hτ hk
  have hae_sub : ∀ᵐ t ∂(volume.restrict (Icc (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1)))),
      u t ∈ U :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hu.2
  exact (measurePreserving_add_timeGrid t₀ τ k).quasiMeasurePreserving.ae hae_sub

/-- Shifting a Carathéodory solution on `[t₀, timeGrid t₀ τ N]` by `timeGrid t₀ τ k` (`0 ≤ τ`,
`k < N`) gives a Carathéodory solution on `[0, τ]` under `shiftedInput u t₀ τ k` starting from
`x (timeGrid t₀ τ k)`. -/
theorem isCaratheodorySolutionOn_shifted {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 ≤ τ) (hk : k < N)
    (hx : IsCaratheodorySolutionOn f u t₀ (timeGrid t₀ τ N) x₀ x) :
    IsCaratheodorySolutionOn f (shiftedInput u t₀ τ k) 0 τ (x (timeGrid t₀ τ k))
      (fun s ↦ x (s + timeGrid t₀ τ k)) := by
  rw [isCaratheodorySolutionOn_iff] at hx
  have hsub := timeGrid_Icc_succ_subset (t₀ := t₀) hτ hk
  have hcont : ContinuousOn (fun s ↦ x (s + timeGrid t₀ τ k)) (Icc 0 τ) := by
    refine hx.1.comp (continuousOn_id.add continuousOn_const) fun s hs ↦ hsub ?_
    rw [timeGrid_succ]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint : IntegrableOn
      (fun s ↦ f (x (s + timeGrid t₀ τ k)) (shiftedInput u t₀ τ k s)) (Icc 0 τ) :=
    ((measurePreserving_add_timeGrid t₀ τ k).integrable_comp_emb
      (MeasurableEquiv.addRight (timeGrid t₀ τ k)).measurableEmbedding).2
      (hx.2.1.mono_set hsub)
  rw [isCaratheodorySolutionOn_iff]
  refine ⟨hcont, hint, fun s hs ↦ ?_⟩
  have htk : timeGrid t₀ τ k ∈ Icc t₀ (timeGrid t₀ τ N) :=
    hsub ⟨le_rfl, by rw [timeGrid_succ]; linarith⟩
  have hsk : s + timeGrid t₀ τ k ∈ Icc t₀ (timeGrid t₀ τ N) :=
    hsub ⟨by linarith [hs.1], by rw [timeGrid_succ]; linarith [hs.2]⟩
  have hint_a : IntervalIntegrable (fun r ↦ f (x r) (u r)) volume t₀ (timeGrid t₀ τ k) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htk.1).2
      (hx.2.1.mono_set (Icc_subset_Icc_right htk.2))
  have hint_b :
      IntervalIntegrable (fun r ↦ f (x r) (u r)) volume (timeGrid t₀ τ k) (s + timeGrid t₀ τ k) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hs.1])).2
      (hx.2.1.mono_set (Icc_subset_Icc htk.1 hsk.2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
  have htrans : (∫ r in (0 : ℝ)..s, f (x (r + timeGrid t₀ τ k)) (shiftedInput u t₀ τ k r)) =
      ∫ r in timeGrid t₀ τ k..(s + timeGrid t₀ τ k), f (x r) (u r) := by
    have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := s)
      (fun r ↦ f (x r) (u r)) (timeGrid t₀ τ k)
    simpa only [shiftedInput_apply, zero_add] using hcomp
  rw [hx.2.2 (s + timeGrid t₀ τ k) hsk, hx.2.2 (timeGrid t₀ τ k) htk, ← hsplit, htrans, add_assoc]

/-- **One-step exact sampled-data discretization**: under local state Lipschitz continuity and
$L^\infty$ control regularity, any Carathéodory solution on `[t₀, timeGrid t₀ τ N]` satisfies
`x (timeGrid t₀ τ (k + 1)) = elapsedFlow f τ (shiftedInput u t₀ τ k) (x (timeGrid t₀ τ k))`
for all `k < N`. -/
theorem caratheodory_step_eq_elapsedFlow {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 ≤ τ) (hk : k < N)
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ (timeGrid t₀ τ N))))
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hx : IsCaratheodorySolutionOn f u t₀ (timeGrid t₀ τ N) x₀ x) :
    x (timeGrid t₀ τ (k + 1)) =
      elapsedFlow f τ (shiftedInput u t₀ τ k) (x (timeGrid t₀ τ k)) := by
  have hshift := isCaratheodorySolutionOn_shifted hτ hk hx
  have hflow := controlFlow_eq_of_isCaratheodorySolutionOn (t := τ) ⟨hτ, le_rfl⟩
    (memLp_shiftedInput hτ hk hu) hLip hshift
  rw [elapsedFlow_def, hflow, add_comm τ (timeGrid t₀ τ k), ← timeGrid_succ]

/-- **Multi-step exact sampled-data discretization**: along any Carathéodory solution `x` on
`[t₀, timeGrid t₀ τ N]`, the grid samples `k ↦ x (timeGrid t₀ τ k)` for `k ≤ N` coincide with
`Dynamics.stateRollout` under `elapsedFlow f τ` and `shiftedInput u t₀ τ`. -/
theorem caratheodory_grid_eq_stateRollout {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 ≤ τ) (hk : k ≤ N)
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ (timeGrid t₀ τ N))))
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hx : IsCaratheodorySolutionOn f u t₀ (timeGrid t₀ τ N) x₀ x) :
    x (timeGrid t₀ τ k) =
      Dynamics.stateRollout (fun _ xk uk ↦ elapsedFlow f τ uk xk) x₀ (shiftedInput u t₀ τ) k := by
  refine Dynamics.eq_stateRollout_of_lt (x := fun j ↦ x (timeGrid t₀ τ j)) (T := N) ?_
    (fun j hj ↦ ?_) hk
  · rw [timeGrid_zero]
    exact hx.init (by simpa only [timeGrid_zero] using timeGrid_le_self_of_le hτ (Nat.zero_le N))
  · exact caratheodory_step_eq_elapsedFlow hτ hj hu hLip hx

/-- Specialization of exact sampled-data discretization at `t₀ = 0`, recovering the source paper's
literal shifted control `literalShiftedInput u τ`. -/
theorem caratheodory_grid_zero_init_eq_literal {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {τ : ℝ} {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 ≤ τ) (hu : MemLp u ⊤ (volume.restrict (Icc 0 ((N : ℝ) * τ))))
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hx : IsCaratheodorySolutionOn f u 0 ((N : ℝ) * τ) x₀ x) :
    (∀ k ≤ N, x ((k : ℝ) * τ) =
      Dynamics.stateRollout (fun _ xk uk ↦ elapsedFlow f τ uk xk) x₀
        (literalShiftedInput u τ) k) ∧
    (∀ k < N, x (((k + 1 : ℕ) : ℝ) * τ) =
      elapsedFlow f τ (literalShiftedInput u τ k) (x ((k : ℝ) * τ))) := by
  have hshift_eq : shiftedInput u 0 τ = literalShiftedInput u τ :=
    funext fun k ↦ shiftedInput_zero_init u τ k
  have hu' : MemLp u ⊤ (volume.restrict (Icc 0 (timeGrid 0 τ N))) := by
    simpa only [timeGrid_zero_init] using hu
  have hx' : IsCaratheodorySolutionOn f u 0 (timeGrid 0 τ N) x₀ x := by
    simpa only [timeGrid_zero_init] using hx
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [timeGrid_zero_init, hshift_eq] using
      caratheodory_grid_eq_stateRollout hτ hk hu' hLip hx'
  · simpa only [timeGrid_zero_init, hshift_eq] using
      caratheodory_step_eq_elapsedFlow hτ hk hu' hLip hx'

end SampledDataCocycle

/-! ### Section 4: Zero-Order Hold Controls, $L^\infty$ Isometry, and `zohStep` -/

section ZeroOrderHold

variable {n m : ℕ}

/-- Piecewise-constant zero-order hold (ZOH) control signal associated with discrete sequence
`uSeq : ℕ → EuclideanSpace ℝ (Fin m)` on grid `timeGrid t₀ τ`: constant `uSeq k` on each
half-open sampling interval `[t_k, t_{k+1})` and `uSeq 0` before `t₀`. -/
@[expose] noncomputable def zohControl (t₀ τ : ℝ) (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  if t < t₀ then uSeq 0 else uSeq ⌊(t - t₀) / τ⌋₊

/-- Definitional expansion of `zohControl`. -/
theorem zohControl_def (t₀ τ : ℝ) (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    zohControl t₀ τ uSeq t = if t < t₀ then uSeq 0 else uSeq ⌊(t - t₀) / τ⌋₊ := rfl

/-- On `[timeGrid t₀ τ k, timeGrid t₀ τ (k + 1))` with `0 < τ`, `zohControl` equals `uSeq k`. -/
theorem zohControl_apply_of_mem_Ico {t₀ τ : ℝ} (hτ : 0 < τ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1))) :
    zohControl t₀ τ uSeq t = uSeq k := by
  have htk : t₀ ≤ timeGrid t₀ τ k := by
    simpa only [timeGrid_zero] using timeGrid_le_self_of_le hτ.le (Nat.zero_le k)
  have ht₀ : t₀ ≤ t := htk.trans ht.1
  have hfloor : ⌊(t - t₀) / τ⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.2 ht₀) hτ.le)]
    refine ⟨(le_div_iff₀ hτ).2 ?_, (div_lt_iff₀ hτ).2 ?_⟩
    · linarith [ht.1, timeGrid_def t₀ τ k]
    · have hlt := ht.2
      rw [timeGrid_def, Nat.cast_add, Nat.cast_one] at hlt
      linarith
  rw [zohControl_def, ite_eq_right ht₀.not_gt, hfloor]

/-- On `[0, τ)` with `0 < τ`, the shifted ZOH control `shiftedInput (zohControl t₀ τ uSeq) t₀ τ k`
takes the constant value `uSeq k`. -/
theorem shiftedInput_zohControl_of_mem_Ico {t₀ τ : ℝ} (hτ : 0 < τ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) {s : ℝ} (hs : s ∈ Ico 0 τ) :
    shiftedInput (zohControl t₀ τ uSeq) t₀ τ k s = uSeq k := by
  rw [shiftedInput_apply]
  refine zohControl_apply_of_mem_Ico hτ uSeq ⟨?_, ?_⟩
  · linarith [hs.1]
  · rw [timeGrid_succ]; linarith [hs.2]

/-- On `(0, τ)` with `0 < τ`, the shifted ZOH control has zero time derivative (`d/dt u_k = 0`). -/
theorem hasDerivAt_shiftedInput_zohControl_zero {t₀ τ : ℝ} (hτ : 0 < τ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 τ) :
    HasDerivAt (shiftedInput (zohControl t₀ τ uSeq) t₀ τ k) 0 s := by
  refine (hasDerivAt_const s (uSeq k)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  exact shiftedInput_zohControl_of_mem_Ico hτ uSeq k (Ioo_subset_Ico_self hr)

/-- Every zero-order hold signal `zohControl t₀ τ uSeq` belongs to
$L^\infty([t_0, \mathrm{timeGrid}\,t_0\,\tau\,N])$ when `0 < τ`. -/
theorem memLp_zohControl {t₀ τ : ℝ} (hτ : 0 < τ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    MemLp (zohControl t₀ τ uSeq) ⊤ (volume.restrict (Icc t₀ (timeGrid t₀ τ N))) := by
  have hmeas_floor : Measurable (fun t : ℝ ↦ ⌊(t - t₀) / τ⌋₊) :=
    Nat.measurable_floor.comp ((measurable_id.sub_const t₀).div_const τ)
  have hmeas : Measurable (zohControl t₀ τ uSeq) :=
    Measurable.ite measurableSet_Iio measurable_const
      ((measurable_of_countable uSeq).comp hmeas_floor)
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    (fun k ↦ ‖uSeq k‖)
  refine memLp_top_of_bound hmeas.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hk_le : ⌊(t - t₀) / τ⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hτ]
    have hle := ht.2
    rw [timeGrid_def] at hle
    linarith
  rw [zohControl_def, ite_eq_right ht.1.not_gt]
  exact Finset.le_sup' (fun k ↦ ‖uSeq k‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hk_le))

/-- If `uSeq k ∈ U` for all `k < N` and `0 < τ`, then `zohControl t₀ τ uSeq` is admissible on
`[t₀, timeGrid t₀ τ N]`. -/
theorem isAdmissibleControlOn_zohControl {U : Set (EuclideanSpace ℝ (Fin m))} {t₀ τ : ℝ}
    (hτ : 0 < τ) {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {N : ℕ} (hu : ∀ k < N, uSeq k ∈ U) :
    IsAdmissibleControlOn (Icc t₀ (timeGrid t₀ τ N)) U (zohControl t₀ τ uSeq) := by
  rw [isAdmissibleControlOn_iff]
  refine ⟨memLp_zohControl hτ uSeq N, ?_⟩
  have hne : ∀ᵐ t ∂volume, t ≠ timeGrid t₀ τ N := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with t ht htne
  have htlt : t < timeGrid t₀ τ N := lt_of_le_of_ne ht.2 htne
  have hk_lt : ⌊(t - t₀) / τ⌋₊ < N := by
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 ht.1) hτ.le), div_lt_iff₀ hτ]
    rw [timeGrid_def] at htlt
    linarith
  rw [zohControl_def, ite_eq_right ht.1.not_gt]
  exact hu _ hk_lt

/-- Discrete-time zero-order hold one-step transition map `zohStep f τ x u`, advancing state `x`
over duration `τ` under the constant control `fun _ ↦ u`. -/
@[expose] noncomputable def zohStep
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  elapsedFlow f τ (fun _ ↦ u) x

/-- Definitional expansion of `zohStep`. -/
theorem zohStep_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    zohStep f τ x u = elapsedFlow f τ (fun _ ↦ u) x := rfl

@[simp, grind =]
theorem zohStep_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    zohStep f 0 x u = x := by
  rw [zohStep_def, elapsedFlow_zero]

/-- For `0 ≤ τ` and a globally state-Lipschitz field `f`, `zohStep f τ x u` equals the
autonomous Lipschitz flow `TauCeti.flowOfLipschitz (fun y ↦ f y u) hf τ x`. -/
theorem zohStep_eq_flowOfLipschitz
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} {K : ℝ≥0} {τ : ℝ} (hτ : 0 ≤ τ)
    (hLip : ∀ R ≥ 0, ∃ L : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith L (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hf : LipschitzWith K (fun x ↦ f x u)) (x : EuclideanSpace ℝ (Fin n)) :
    zohStep f τ x u = TauCeti.flowOfLipschitz (fun y ↦ f y u) hf τ x :=
  elapsedFlow_const_eq_flowOfLipschitz hτ hLip hf x

private lemma isCaratheodorySolutionOn_shifted_zoh_const
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hk : k < N)
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x) :
    IsCaratheodorySolutionOn f (fun _ ↦ uSeq k) 0 τ (x (timeGrid t₀ τ k))
      (fun s ↦ x (s + timeGrid t₀ τ k)) := by
  have hshift := isCaratheodorySolutionOn_shifted hτ.le hk hx
  rw [isCaratheodorySolutionOn_iff] at hshift ⊢
  have hae : ∀ᵐ s ∂(volume.restrict (Icc 0 τ)),
      f (x (s + timeGrid t₀ τ k)) (shiftedInput (zohControl t₀ τ uSeq) t₀ τ k s) =
        f (x (s + timeGrid t₀ τ k)) (uSeq k) := by
    have hne : ∀ᵐ s ∂volume, s ≠ τ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs hsne
    rw [shiftedInput_zohControl_of_mem_Ico hτ uSeq k ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩]
  refine ⟨hshift.1, hshift.2.1.congr_fun_ae hae, fun t ht ↦ ?_⟩
  rw [hshift.2.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ τ := by rw [ae_iff]; simp
  filter_upwards [hne] with s hsne hsIoc
  rw [uIoc_of_le ht.1] at hsIoc
  rw [shiftedInput_zohControl_of_mem_Ico hτ uSeq k
    ⟨hsIoc.1.le, lt_of_le_of_ne (hsIoc.2.trans ht.2) hsne⟩]

/-- **One-step exact ZOH discretization**: under `0 < τ` and local state Lipschitz continuity, any
Carathéodory solution driven by `zohControl t₀ τ uSeq` satisfies
`x (timeGrid t₀ τ (k + 1)) = zohStep f τ (x (timeGrid t₀ τ k)) (uSeq k)` for all `k < N`. -/
theorem caratheodory_zoh_step_eq_zohStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hk : k < N)
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x) :
    x (timeGrid t₀ τ (k + 1)) = zohStep f τ (x (timeGrid t₀ τ k)) (uSeq k) := by
  have hconst := isCaratheodorySolutionOn_shifted_zoh_const hτ hk hx
  have hflow := controlFlow_eq_of_isCaratheodorySolutionOn (t := τ) ⟨hτ.le, le_rfl⟩
    (memLp_top_const (uSeq k)) hLip hconst
  rw [zohStep_def, elapsedFlow_def, hflow, add_comm τ (timeGrid t₀ τ k), ← timeGrid_succ]

/-- **Multi-step ZOH `Dynamics.stateRollout` characterization**: under `0 < τ` and local state
Lipschitz continuity, the sampled grid values of any ZOH Carathéodory solution coincide with
`Dynamics.stateRollout (fun _ ↦ zohStep f τ) x₀ uSeq k` for all `k ≤ N`. -/
theorem caratheodory_zoh_grid_eq_stateRollout
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hk : k ≤ N)
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x) :
    x (timeGrid t₀ τ k) = Dynamics.stateRollout (fun _ ↦ zohStep f τ) x₀ uSeq k := by
  refine Dynamics.eq_stateRollout_of_lt (x := fun j ↦ x (timeGrid t₀ τ j)) (T := N) ?_
    (fun j hj ↦ ?_) hk
  · rw [timeGrid_zero]
    exact hx.init (by simpa only [timeGrid_zero] using timeGrid_le_self_of_le hτ.le (Nat.zero_le N))
  · exact caratheodory_zoh_step_eq_zohStep hτ hj hLip hx

end ZeroOrderHold

section ConstControlLp

variable {m : ℕ}

/-- Isometric linear embedding of `ℝᵐ` into $L^\infty([0, \tau], \mathbb{R}^m)$ (`0 < τ`) sending
a constant vector `u₀` to the equivalence class of `fun _ ↦ u₀`. -/
@[expose] noncomputable def constControlLp (τ : ℝ) (hτ : 0 < τ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ]
      MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) ⊤ (volume.restrict (Icc 0 τ)) where
  toFun u₀ := (memLp_top_const u₀).toLp (fun _ ↦ u₀)
  map_add' u₁ u₂ := (MemLp.toLp_add (memLp_top_const u₁) (memLp_top_const u₂)).symm
  map_smul' c u₀ := (MemLp.toLp_const_smul c (memLp_top_const u₀)).symm
  norm_map' u₀ := by
    have hμ : volume.restrict (Icc 0 τ) ≠ 0 := by
      intro hzero
      have h0 : (volume.restrict (Icc 0 τ)) univ = 0 := by simp [hzero]
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at h0
      exact hτ.not_ge h0
    change ‖(memLp_top_const u₀).toLp (fun _ ↦ u₀)‖ = ‖u₀‖
    rw [Lp.norm_toLp, eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const u₀ hμ,
      toReal_eNorm]

/-- Definitional expansion of `constControlLp`. -/
theorem constControlLp_def {τ : ℝ} (hτ : 0 < τ) (u₀ : EuclideanSpace ℝ (Fin m)) :
    constControlLp τ hτ u₀ = (memLp_top_const u₀).toLp (fun _ ↦ u₀) := rfl

/-- Almost-everywhere evaluation of `constControlLp τ hτ u₀` on `[0, τ]`. -/
theorem constControlLp_apply_ae {τ : ℝ} (hτ : 0 < τ) (u₀ : EuclideanSpace ℝ (Fin m)) :
    constControlLp τ hτ u₀ =ᵐ[volume.restrict (Icc 0 τ)] fun _ ↦ u₀ :=
  (memLp_top_const u₀).coeFn_toLp

/-- Norm preservation `‖constControlLp τ hτ u₀‖ = ‖u₀‖` in $L^\infty([0, \tau], \mathbb{R}^m)$. -/
theorem norm_constControlLp {τ : ℝ} (hτ : 0 < τ) (u₀ : EuclideanSpace ℝ (Fin m)) :
    ‖constControlLp τ hτ u₀‖ = ‖u₀‖ :=
  (constControlLp τ hτ).norm_map u₀

/-- Injectivity of the constant-control embedding `constControlLp τ hτ`. -/
theorem constControlLp_injective {m : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    Function.Injective (constControlLp (m := m) τ hτ) :=
  (constControlLp (m := m) τ hτ).injective

end ConstControlLp

/-! ### Section 5: Piecewise $C^\infty$ Smoothness vs. Switching Nondifferentiability -/

section PiecewiseRegularity

variable {n m : ℕ}

private lemma hasDerivWithinAt_Icc_of_isCaratheodorySolutionOn_zoh
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hk : k < N) (hf_cont : Continuous (uncurry f))
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x) :
    ∀ t ∈ Icc (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1)),
      HasDerivWithinAt x (f (x t) (uSeq k)) (Icc (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1))) t := by
  rw [isCaratheodorySolutionOn_iff] at hx
  let a : ℝ := timeGrid t₀ τ k
  let b : ℝ := timeGrid t₀ τ (k + 1)
  have hab : a < b := by rw [show b = a + τ from timeGrid_succ t₀ τ k]; linarith
  have hsub : Icc a b ⊆ Icc t₀ (timeGrid t₀ τ N) := timeGrid_Icc_succ_subset hτ.le hk
  have hx_cont_ab : ContinuousOn x (Icc a b) := hx.1.mono hsub
  have hint_const : ∀ t ∈ Icc a b,
      x t = x a + ∫ s in a..t, f (x s) (uSeq k) := fun t ht ↦ by
    have hat : a ∈ Icc t₀ (timeGrid t₀ τ N) := hsub ⟨le_rfl, hab.le⟩
    have htt : t ∈ Icc t₀ (timeGrid t₀ τ N) := hsub ht
    have hint_a : IntervalIntegrable
        (fun s ↦ f (x s) (zohControl t₀ τ uSeq s)) volume t₀ a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hat.1).2
        (hx.2.1.mono_set (Icc_subset_Icc_right hat.2))
    have hint_b : IntervalIntegrable
        (fun s ↦ f (x s) (zohControl t₀ τ uSeq s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
        (hx.2.1.mono_set (Icc_subset_Icc hat.1 htt.2))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
    have hcongr : (∫ s in a..t, f (x s) (zohControl t₀ τ uSeq s)) =
        ∫ s in a..t, f (x s) (uSeq k) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
      filter_upwards [hne] with s hsne hsIoc
      rw [uIoc_of_le ht.1] at hsIoc
      rw [zohControl_apply_of_mem_Ico hτ uSeq
        ⟨hsIoc.1.le, lt_of_le_of_ne (hsIoc.2.trans ht.2) hsne⟩]
    rw [hx.2.2 t htt, hx.2.2 a hat, ← hsplit, add_assoc, hcongr]
  let xMap : C(Icc a b, EuclideanSpace ℝ (Fin n)) :=
    ⟨(Icc a b).domRestrict x, hx_cont_ab.domRestrict⟩
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f (IccExtend hab.le xMap s) (uSeq k)
  have hg_cont : Continuous g :=
    hf_cont.comp ((xMap.continuous.Icc_extend').prodMk continuous_const)
  intro t ht
  have hg_deriv : HasDerivAt (fun r ↦ x a + ∫ s in a..r, g s) (g t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt).const_add (x a)
  have hgt : g t = f (x t) (uSeq k) := by
    change f (IccExtend hab.le xMap t) (uSeq k) = f (x t) (uSeq k)
    rw [IccExtend_of_mem hab.le xMap ht]
    rfl
  rw [← hgt]
  refine hg_deriv.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
  · rw [hint_const r hr]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
    dsimp only [g]
    rw [IccExtend_of_mem hab.le xMap hs_ab]
    rfl
  · rw [hint_const t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only [g]
    rw [IccExtend_of_mem hab.le xMap hs_ab]
    rfl

/-- On every open sampling interval `(timeGrid t₀ τ k, timeGrid t₀ τ (k + 1))` (`0 < τ`, `k < N`),
a Carathéodory solution driven by `zohControl t₀ τ uSeq` satisfies the classical ODE
`HasDerivAt x (f (x t) (uSeq k)) t`. -/
theorem hasDerivAt_Ioo_of_isCaratheodorySolutionOn_zoh
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hk : k < N) (hf_cont : Continuous (uncurry f))
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x)
    {t : ℝ} (ht : t ∈ Ioo (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1))) :
    HasDerivAt x (f (x t) (uSeq k)) t :=
  (hasDerivWithinAt_Icc_of_isCaratheodorySolutionOn_zoh hτ hk hf_cont hx t
    (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Piecewise $C^\infty$ smoothness under zero-order hold**: if `0 < τ`, `k < N`, `uncurry f` is
$C^\infty$ (`ContDiff ℝ (⊤ : ℕ∞)`), and `x` is a Carathéodory solution under `zohControl t₀ τ uSeq`
on `[t₀, timeGrid t₀ τ N]`, then `x` is $C^\infty$ on the open sampling interval
`(timeGrid t₀ τ k, timeGrid t₀ τ (k + 1))`. -/
theorem contDiffOn_Ioo_of_isCaratheodorySolutionOn_zoh
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hk : k < N) (hf : ContDiff ℝ (⊤ : ℕ∞) (uncurry f))
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x) :
    ContDiffOn ℝ (⊤ : ℕ∞) x (Ioo (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1))) := by
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ f z (uSeq k)) univ :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hderiv : ∀ t ∈ Ioo (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1)),
      HasDerivWithinAt x (f (x t) (uSeq k)) (Ioo (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1))) t :=
    fun t ht ↦
      (hasDerivAt_Ioo_of_isCaratheodorySolutionOn_zoh hτ hk hf.continuous hx ht).hasDerivWithinAt
  have hres := TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp
    isOpen_Ioo.uniqueDiffOn hv (mapsTo_univ _ _) hderiv
  simpa using hres

/-- **Nondifferentiability at any interior control-switching grid point** `timeGrid t₀ τ (k + 1)`
(`k + 1 < N`): if `0 < τ`, `uncurry f` is continuous, `x` is a Carathéodory solution under
`zohControl t₀ τ uSeq` on `[t₀, timeGrid t₀ τ N]`, and
`f (x (timeGrid t₀ τ (k + 1))) (uSeq k) ≠ f (x (timeGrid t₀ τ (k + 1))) (uSeq (k + 1))`, then `x`
is not differentiable at `timeGrid t₀ τ (k + 1)`. -/
theorem not_differentiableAt_timeGrid_succ_of_zoh_jump
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hk : k + 1 < N) (hf_cont : Continuous (uncurry f))
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x)
    (hjump : f (x (timeGrid t₀ τ (k + 1))) (uSeq k) ≠
      f (x (timeGrid t₀ τ (k + 1))) (uSeq (k + 1))) :
    ¬ DifferentiableAt ℝ x (timeGrid t₀ τ (k + 1)) := by
  intro hdiff
  let t₁ : ℝ := timeGrid t₀ τ (k + 1)
  have hleft_lt : timeGrid t₀ τ k < t₁ := by
    dsimp only [t₁]; rw [timeGrid_succ]; linarith
  have hright_lt : t₁ < timeGrid t₀ τ (k + 2) := by
    rw [show timeGrid t₀ τ (k + 2) = t₁ + τ from timeGrid_succ t₀ τ (k + 1)]
    linarith
  have hderiv_left :
      HasDerivWithinAt x (f (x t₁) (uSeq k)) (Icc (timeGrid t₀ τ k) t₁) t₁ :=
    hasDerivWithinAt_Icc_of_isCaratheodorySolutionOn_zoh hτ (Nat.lt_of_succ_lt hk) hf_cont hx
      t₁ ⟨hleft_lt.le, le_rfl⟩
  have hderiv_right :
      HasDerivWithinAt x (f (x t₁) (uSeq (k + 1))) (Icc t₁ (timeGrid t₀ τ (k + 2))) t₁ :=
    hasDerivWithinAt_Icc_of_isCaratheodorySolutionOn_zoh hτ hk hf_cont hx t₁
      ⟨le_rfl, hright_lt.le⟩
  have huniq_left : UniqueDiffWithinAt ℝ (Icc (timeGrid t₀ τ k) t₁) t₁ :=
    (uniqueDiffOn_Icc hleft_lt) t₁ ⟨hleft_lt.le, le_rfl⟩
  have huniq_right : UniqueDiffWithinAt ℝ (Icc t₁ (timeGrid t₀ τ (k + 2))) t₁ :=
    (uniqueDiffOn_Icc hright_lt) t₁ ⟨le_rfl, hright_lt.le⟩
  have hd_left : deriv x t₁ = f (x t₁) (uSeq k) :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huniq_left).symm.trans
      (hderiv_left.derivWithin huniq_left)
  have hd_right : deriv x t₁ = f (x t₁) (uSeq (k + 1)) :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huniq_right).symm.trans
      (hderiv_right.derivWithin huniq_right)
  exact hjump (hd_left.symm.trans hd_right)

/-- **Nondifferentiability at the first switching grid point** `timeGrid t₀ τ 1` (`2 ≤ N`) when
the ZOH vector field jumps across the switch `uSeq 0 ↦ uSeq 1`. -/
theorem not_differentiableAt_timeGrid_of_zoh_jump
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 < τ) (hN : 2 ≤ N) (hf_cont : Continuous (uncurry f))
    (hx : IsCaratheodorySolutionOn f (zohControl t₀ τ uSeq) t₀ (timeGrid t₀ τ N) x₀ x)
    (hjump : f (x (timeGrid t₀ τ 1)) (uSeq 0) ≠ f (x (timeGrid t₀ τ 1)) (uSeq 1)) :
    ¬ DifferentiableAt ℝ x (timeGrid t₀ τ 1) :=
  not_differentiableAt_timeGrid_succ_of_zoh_jump hτ (by omega) hf_cont hx hjump

/-- Concrete witness on `integratorControlField` (`t₀ = 0`, `τ = 1`, `N = 2`, `x₀ = 0`) whose ZOH
trajectory is $C^\infty$ on `(0, 1)` and `(1, 2)` yet fails to be differentiable at the switching
instant `timeGrid 0 1 1 = 1`. -/
theorem exists_zoh_trajectory_not_differentiableAt :
    ∃ (uSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (x : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsCaratheodorySolutionOn integratorControlField (zohControl 0 1 uSeq) 0 (timeGrid 0 1 2) 0 x ∧
      ContDiffOn ℝ (⊤ : ℕ∞) x (Ioo (timeGrid 0 1 0) (timeGrid 0 1 1)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) x (Ioo (timeGrid 0 1 1) (timeGrid 0 1 2)) ∧
      ¬ DifferentiableAt ℝ x (timeGrid 0 1 1) := by
  let uSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ if k = 0 then 0 else WithLp.toLp 2 (fun _ ↦ 1)
  let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ controlFlow integratorControlField 0 t (zohControl 0 1 uSeq) 0
  have hx : IsCaratheodorySolutionOn integratorControlField (zohControl 0 1 uSeq) 0
      (timeGrid 0 1 2) 0 x :=
    isCaratheodorySolutionOn_controlFlow (by norm_num [timeGrid])
      contDiff_integratorControlField.continuous (memLp_zohControl zero_lt_one uSeq 2)
      lipschitzWith_integratorControlField 0
  have hf_inf : ContDiff ℝ (⊤ : ℕ∞) (uncurry integratorControlField) :=
    contDiff_integratorControlField.of_le le_top
  have hjump : integratorControlField (x (timeGrid 0 1 1)) (uSeq 0) ≠
      integratorControlField (x (timeGrid 0 1 1)) (uSeq 1) := by
    simp only [integratorControlField_apply, uSeq, ↓reduceIte, one_ne_zero]
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    norm_num at hcoord
  refine ⟨uSeq, x, hx, ?_, ?_, ?_⟩
  · exact contDiffOn_Ioo_of_isCaratheodorySolutionOn_zoh zero_lt_one (by omega) hf_inf hx
  · exact contDiffOn_Ioo_of_isCaratheodorySolutionOn_zoh zero_lt_one (by omega) hf_inf hx
  · exact not_differentiableAt_timeGrid_of_zoh_jump zero_lt_one (by omega)
      contDiff_integratorControlField.continuous hx hjump

end PiecewiseRegularity

end Papers.arxiv_2109_10793

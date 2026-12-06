module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Andreas A.
   Malikopoulos, "A Platoon Formation Framework in a Mixed Traffic Environment",
   arXiv:2103.03393, https://arxiv.org/abs/2103.03393. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Order.Interval.Finite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Mixed-Traffic Corridor Geometry, Double-Integrator Dynamics, and Car-Following Models

Foundational definitions and piecewise-smooth kinematic calculus for the mixed-traffic platoon
formation framework (`arXiv:2103.03393v2`, Section II and Section III-A).

## Main declarations

- `Papers.arxiv_2103_03393.MixedTrafficCorridor`: single-lane roadway corridor divided into a
  buffer zone of length `L_b > 0` and a control zone of length `L_c > 0`, together with entry/exit
  times `0 ≤ t^b < t^c < t^f`, speed limits `0 < v_min < v_max`, acceleration limits
  `u_min < 0 < u_max`, vehicle length `l_c > 0`, standstill spacing `s_0 ≥ 0`, driver sensitivity
  `α > 0`, perception-delay bound `η_bar ≥ 0`, and response time `τ^r ≥ 0`.
- `Papers.arxiv_2103_03393.twoVehicleCorridor`,
  `Papers.arxiv_2103_03393.sectionFourCorridor`: concrete non-degenerate corridor instances.
- `Papers.arxiv_2103_03393.VehicleState`, `Papers.arxiv_2103_03393.stateVec`: two-dimensional
  Euclidean longitudinal state `[p_i(t), v_i(t)]^T` in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2103_03393.DoubleIntegratorOn`: piecewise-smooth double-integrator dynamics
  `p' = v` and `v' = u` off finitely many switching times, with constant-acceleration integration
  (`DoubleIntegratorOn.vel_eq_of_const_acc`, `DoubleIntegratorOn.pos_eq_of_const_acc`) and
  monotonicity (`DoubleIntegratorOn.vel_mono_of_nonneg`,
  `DoubleIntegratorOn.pos_strictMono_of_pos`).
- `Papers.arxiv_2103_03393.bangCoastControl`, `Papers.arxiv_2103_03393.bangCoastVel`,
  `Papers.arxiv_2103_03393.bangCoastPos`,
  `Papers.arxiv_2103_03393.doubleIntegratorOn_bangCoast`: explicit piecewise-constant CAV
  deceleration-and-coast control law and its exact double-integrator trajectory realization.
- `Papers.arxiv_2103_03393.dynamicSpacing`, `Papers.arxiv_2103_03393.platoonGap`,
  `Papers.arxiv_2103_03393.ovmEquilibriumSpeed`, `Papers.arxiv_2103_03393.ovmFreeFlowSpeed`,
  `Papers.arxiv_2103_03393.OVMFollowingOn`, `Papers.arxiv_2103_03393.OVMFreeFlowOn`,
  `Papers.arxiv_2103_03393.SteadyStateFlowOn`, `Papers.arxiv_2103_03393.TwoModeFollowingOn`,
  `Papers.arxiv_2103_03393.cavInformationSet`, `Papers.arxiv_2103_03393.StateControlBoundsOn`,
  `Papers.arxiv_2103_03393.PlatoonFormation`: car-following spacing, platoon gap, optimal
  velocity model (OVM) and two-mode dynamics, steady-state flow, information set, and platoon
  formation problem.

## Source correspondence

- `LCSS_revision_FINAL.tex` (`arXiv:2103.03393v2`):
  - Section II: roadway subdivision (`MixedTrafficCorridor`), longitudinal double-integrator
    dynamics ((1), `DoubleIntegratorOn`), state and control constraints ((2),
    `StateControlBoundsOn`), dynamic following spacing (Definition 1, (3), `dynamicSpacing`),
    platoon gap (Definition 2, (4), `platoonGap`), OVM car-following dynamics ((5)–(6),
    `ovmEquilibriumSpeed`, `OVMFollowingOn`), two-mode abstraction (Remark 1, `TwoModeFollowingOn`),
    uncontrolled CAV dynamics (Remark 4, `OVMFreeFlowOn`), information set (Definition 3,
    `cavInformationSet`), steady-state traffic flow (Definition 4, `SteadyStateFlowOn`), and
    platoon formation problem (Problem 1, (9), `PlatoonFormation`).
  - Section III-A: transition and stabilization durations (Definition 5, Remark 5,
    `stabilizationDuration`), and CAV control structure ((10), `bangCoastControl`).

## Formalization notes

None in the definitions of this module; see `README.md#formalization-notes` for compiled-source
discrepancies analyzed in the companion modules.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2103_03393

/-! ### 1. Roadway Corridor Parameters -/

/-- Single-lane mixed-traffic corridor parameters: buffer-zone length `bufferLength` (`L_b > 0`),
control-zone length `controlLength` (`L_c > 0`), time landmarks `0 ≤ t^b < t^c < t^f`, speed
bounds `0 < v_min < v_max`, acceleration bounds `u_min < 0 < u_max`, vehicle length `l_c > 0`,
standstill spacing `s_0 ≥ 0`, OVM sensitivity `α > 0`, perception-delay upper bound `η_bar ≥ 0`,
and response time `τ^r ≥ 0`. -/
@[ext]
structure MixedTrafficCorridor where
  /-- Length `L_b` of the upstream buffer zone. -/
  bufferLength : ℝ
  /-- Length `L_c` of the downstream control zone. -/
  controlLength : ℝ
  /-- Time `t^b` when the CAV enters the buffer zone. -/
  entryBufferTime : ℝ
  /-- Time `t^c` when the CAV enters the control zone. -/
  entryControlTime : ℝ
  /-- Time `t^f` when the CAV exits the control zone. -/
  exitControlTime : ℝ
  /-- Minimum allowable roadway speed `v_min`. -/
  vMin : ℝ
  /-- Maximum allowable roadway speed `v_max`. -/
  vMax : ℝ
  /-- Minimum allowable vehicle acceleration `u_min`. -/
  uMin : ℝ
  /-- Maximum allowable vehicle acceleration `u_max`. -/
  uMax : ℝ
  /-- Uniform vehicle length `l_c`. -/
  vehLength : ℝ
  /-- Standstill bumper-to-bumper spacing `s_0`. -/
  standstillGap : ℝ
  /-- Optimal-velocity driver sensitivity coefficient `α`. -/
  sensitivity : ℝ
  /-- Upper bound `η_bar` on HDV perception delay. -/
  maxDelay : ℝ
  /-- Post-transition car-following response time `τ^r`. -/
  responseTime : ℝ
  bufferLength_pos : 0 < bufferLength
  controlLength_pos : 0 < controlLength
  entryBufferTime_nonneg : 0 ≤ entryBufferTime
  entryBufferTime_lt_entryControlTime : entryBufferTime < entryControlTime
  entryControlTime_lt_exitControlTime : entryControlTime < exitControlTime
  vMin_pos : 0 < vMin
  vMin_lt_vMax : vMin < vMax
  uMin_neg : uMin < 0
  uMax_pos : 0 < uMax
  vehLength_pos : 0 < vehLength
  standstillGap_nonneg : 0 ≤ standstillGap
  sensitivity_pos : 0 < sensitivity
  maxDelay_nonneg : 0 ≤ maxDelay
  responseTime_nonneg : 0 ≤ responseTime

namespace MixedTrafficCorridor

/-- Total roadway length `L = L_b + L_c`. -/
def totalLength (c : MixedTrafficCorridor) : ℝ :=
  c.bufferLength + c.controlLength

theorem totalLength_def (c : MixedTrafficCorridor) :
    c.totalLength = c.bufferLength + c.controlLength := by rfl

theorem totalLength_pos (c : MixedTrafficCorridor) : 0 < c.totalLength :=
  add_pos c.bufferLength_pos c.controlLength_pos

/-- Platoon stabilization duration `τ^s = η_bar + τ^r`
(Definition 5, `LCSS_revision_FINAL.tex:302-304`;
Remark 5, `LCSS_revision_FINAL.tex:306-310`). -/
def stabilizationDuration (c : MixedTrafficCorridor) : ℝ :=
  c.maxDelay + c.responseTime

theorem stabilizationDuration_def (c : MixedTrafficCorridor) :
    c.stabilizationDuration = c.maxDelay + c.responseTime := by rfl

theorem stabilizationDuration_nonneg (c : MixedTrafficCorridor) :
    0 ≤ c.stabilizationDuration :=
  add_nonneg c.maxDelay_nonneg c.responseTime_nonneg

theorem vMax_pos (c : MixedTrafficCorridor) : 0 < c.vMax :=
  c.vMin_pos.trans c.vMin_lt_vMax

theorem entryControlTime_pos (c : MixedTrafficCorridor) : 0 < c.entryControlTime :=
  lt_of_le_of_lt c.entryBufferTime_nonneg c.entryBufferTime_lt_entryControlTime

theorem exitControlTime_pos (c : MixedTrafficCorridor) : 0 < c.exitControlTime :=
  c.entryControlTime_pos.trans c.entryControlTime_lt_exitControlTime

end MixedTrafficCorridor

/-- Concrete non-degenerate corridor parameters for a two-vehicle mixed-traffic platoon
(`L_b = 300`, `L_c = 1000`, `t^b = 0`, `t^c = 10`, `t^f = 60`, `v_min = 24`, `v_max = 30`,
`u_min = -3`, `u_max = 2`, `l_c = 4`, `s_0 = 2`, `α = 1`, `η_bar = 1`, `τ^r = 4`). -/
@[expose] def twoVehicleCorridor : MixedTrafficCorridor where
  bufferLength := 300
  controlLength := 1000
  entryBufferTime := 0
  entryControlTime := 10
  exitControlTime := 60
  vMin := 24
  vMax := 30
  uMin := -3
  uMax := 2
  vehLength := 4
  standstillGap := 2
  sensitivity := 1
  maxDelay := 1
  responseTime := 4
  bufferLength_pos := by norm_num
  controlLength_pos := by norm_num
  entryBufferTime_nonneg := by norm_num
  entryBufferTime_lt_entryControlTime := by norm_num
  entryControlTime_lt_exitControlTime := by norm_num
  vMin_pos := by norm_num
  vMin_lt_vMax := by norm_num
  uMin_neg := by norm_num
  uMax_pos := by norm_num
  vehLength_pos := by norm_num
  standstillGap_nonneg := by norm_num
  sensitivity_pos := by norm_num
  maxDelay_nonneg := by norm_num
  responseTime_nonneg := by norm_num

/-- Concrete non-degenerate corridor parameters matching the three-vehicle simulation setup
(`L_b = 300`, `L_c = 1300`, `t^b = 0`, `t^c = 10`, `t^f = 60`, `v_min = 24`, `v_max = 30`,
`u_min = -3`, `u_max = 2`, `l_c = 4`, `s_0 = 2`, `α = 1`, `η_bar = 1`, `τ^r = 4`, so `τ^s = 5`
and `t^p = t^c + 47.2 ≤ t^f`). -/
@[expose] def sectionFourCorridor : MixedTrafficCorridor where
  bufferLength := 300
  controlLength := 1300
  entryBufferTime := 0
  entryControlTime := 10
  exitControlTime := 60
  vMin := 24
  vMax := 30
  uMin := -3
  uMax := 2
  vehLength := 4
  standstillGap := 2
  sensitivity := 1
  maxDelay := 1
  responseTime := 4
  bufferLength_pos := by norm_num
  controlLength_pos := by norm_num
  entryBufferTime_nonneg := by norm_num
  entryBufferTime_lt_entryControlTime := by norm_num
  entryControlTime_lt_exitControlTime := by norm_num
  vMin_pos := by norm_num
  vMin_lt_vMax := by norm_num
  uMin_neg := by norm_num
  uMax_pos := by norm_num
  vehLength_pos := by norm_num
  standstillGap_nonneg := by norm_num
  sensitivity_pos := by norm_num
  maxDelay_nonneg := by norm_num
  responseTime_nonneg := by norm_num

/-! ### 2. Vehicle State Vectors and Piecewise-Smooth Double-Integrator Dynamics -/

/-- Two-dimensional longitudinal state space `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) for vehicle state
vectors `x_i(t) = [p_i(t), v_i(t)]^T`. -/
abbrev VehicleState : Type := EuclideanSpace ℝ (Fin 2)

/-- Longitudinal state vector `[p(t), v(t)]^T` in `EuclideanSpace ℝ (Fin 2)`. -/
def stateVec (p v : ℝ → ℝ) (t : ℝ) : VehicleState :=
  !₂[p t, v t]

theorem stateVec_def (p v : ℝ → ℝ) (t : ℝ) :
    stateVec p v t = !₂[p t, v t] := by rfl

@[simp]
theorem stateVec_apply_zero (p v : ℝ → ℝ) (t : ℝ) :
    stateVec p v t 0 = p t := by rfl

@[simp]
theorem stateVec_apply_one (p v : ℝ → ℝ) (t : ℝ) :
    stateVec p v t 1 = v t := by rfl

/-- Longitudinal double-integrator trajectory predicate on `[a, b]`: position `p` and velocity `v`
are continuous on `[a, b]`, `p'(t) = v(t)` on `(a, b)`, and `v'(t) = u(t)` on `(a, b)` outside a
finite set `F` of control-switching breakpoints
(Eq. (1), `LCSS_revision_FINAL.tex:140-143`). -/
@[expose] def DoubleIntegratorOn (p v u : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn p (Icc a b) ∧
    (∀ t ∈ Ioo a b, HasDerivAt p (v t) t) ∧
    ContinuousOn v (Icc a b) ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt v (u t) t

theorem doubleIntegratorOn_def (p v u : ℝ → ℝ) (a b : ℝ) :
    DoubleIntegratorOn p v u a b =
      (ContinuousOn p (Icc a b) ∧
        (∀ t ∈ Ioo a b, HasDerivAt p (v t) t) ∧
        ContinuousOn v (Icc a b) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt v (u t) t) := by rfl

@[grind =]
theorem doubleIntegratorOn_iff (p v u : ℝ → ℝ) (a b : ℝ) :
    DoubleIntegratorOn p v u a b ↔
      ContinuousOn p (Icc a b) ∧
        (∀ t ∈ Ioo a b, HasDerivAt p (v t) t) ∧
        ContinuousOn v (Icc a b) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt v (u t) t := Iff.rfl

/-- Smooth (`C²`-type) everywhere-differentiable trajectories satisfy `DoubleIntegratorOn`. -/
theorem DoubleIntegratorOn.of_hasDerivAt {p v u : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (v t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (u t) t) :
    DoubleIntegratorOn p v u a b :=
  ⟨fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt,
   fun t ht ↦ hp t (Ioo_subset_Icc_self ht),
   fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt,
   ⟨∅, fun t ht ↦ hv t (Ioo_subset_Icc_self ht.1)⟩⟩

/-- Restricting a double-integrator trajectory to a closed subinterval `[c, d] ⊆ [a, b]`. -/
theorem DoubleIntegratorOn.mono {p v u : ℝ → ℝ} {a b c d : ℝ}
    (h : DoubleIntegratorOn p v u a b) (hsub : Icc c d ⊆ Icc a b) :
    DoubleIntegratorOn p v u c d := by
  obtain ⟨hp_cont, hp_deriv, hv_cont, F, hv_deriv⟩ := h
  have hIoo : Ioo c d ⊆ Ioo a b := by
    rcases le_or_gt c d with hcd | hdc
    · intro t ht
      have hc : a ≤ c := (hsub ⟨le_rfl, hcd⟩).1
      have hd : d ≤ b := (hsub ⟨hcd, le_rfl⟩).2
      exact ⟨hc.trans_lt ht.1, ht.2.trans_le hd⟩
    · intro t ht
      exact False.elim (hdc.not_gt (ht.1.trans ht.2))
  exact ⟨hp_cont.mono hsub, fun t ht ↦ hp_deriv t (hIoo ht),
    hv_cont.mono hsub, ⟨F, fun t ht ↦ hv_deriv t ⟨hIoo ht.1, ht.2⟩⟩⟩

private lemma eq_of_continuousOn_hasDerivAt_zero_on_Icc {g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hcont : ContinuousOn g (Icc c d)) (hderiv : ∀ t ∈ Ioo c d, HasDerivAt g 0 t) :
    g d = g c := by
  have hle : g c ≤ g d :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c d) hcont
      (fun t ht ↦ (hderiv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  have hge : g d ≤ g c :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d) hcont
      (fun t ht ↦ (hderiv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  exact le_antisymm hge hle

private lemma eq_of_continuousOn_hasDerivAt_zero_off_finset {g : ℝ → ℝ} {a b : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt g 0 t) :
    g b = g a := by
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := F) (s := Icc a b)
    (Q := fun c d ↦ g d = g c) (fun c d hcd hsub hdisj ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁) hab Subset.rfl
  refine eq_of_continuousOn_hasDerivAt_zero_on_Icc hcd (hcont.mono hsub) fun t ht ↦ ?_
  have ht_ab : t ∈ Ioo a b :=
    ⟨(hsub ⟨le_rfl, hcd⟩).1.trans_lt ht.1, ht.2.trans_le (hsub ⟨hcd, le_rfl⟩).2⟩
  exact hderiv t ⟨ht_ab, fun hF ↦ Set.disjoint_left.mp hdisj hF ht⟩

/-- **Constant-acceleration velocity law**: if `(p, v, u)` satisfies `DoubleIntegratorOn p v u a b`
and `u(t) = u₀` on `(a, b)` outside a finite set `F₀`, then `v(t) = v(a) + u₀ * (t - a)` for all
`t ∈ [a, b]`. -/
theorem DoubleIntegratorOn.vel_eq_of_const_acc {p v u : ℝ → ℝ} {a b u₀ : ℝ} {F₀ : Finset ℝ}
    (h : DoubleIntegratorOn p v u a b) (hu : ∀ t ∈ Ioo a b \ (F₀ : Set ℝ), u t = u₀)
    {t : ℝ} (ht : t ∈ Icc a b) :
    v t = v a + u₀ * (t - a) := by
  classical
  obtain ⟨_, _, hv_cont, F, hv_deriv⟩ := h
  let g : ℝ → ℝ := fun s ↦ v s - u₀ * s
  have hg_cont : ContinuousOn g (Icc a b) :=
    hv_cont.sub (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Ioo a b \ ((F ∪ F₀ : Finset ℝ) : Set ℝ), HasDerivAt g 0 s := by
    intro s hs
    simp only [Finset.coe_union, Set.mem_sdiff, mem_union, Finset.mem_coe, not_or] at hs
    have h1 := hv_deriv s ⟨hs.1, hs.2.1⟩
    have h2 := hu s ⟨hs.1, hs.2.2⟩
    rw [h2] at h1
    have h3 : HasDerivAt (fun x : ℝ ↦ u₀ * x) u₀ s := by
      simpa using (hasDerivAt_id s).const_mul u₀
    convert h1.sub h3 using 1
    ring
  have hgb := eq_of_continuousOn_hasDerivAt_zero_off_finset ht.1
    (hg_cont.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦
      hg_deriv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩
  dsimp [g] at hgb
  linarith

/-- **Constant-acceleration position law**: if `(p, v, u)` satisfies `DoubleIntegratorOn p v u a b`
and `u(t) = u₀` on `(a, b)` outside a finite set `F₀`, then
`p(t) = p(a) + v(a) * (t - a) + (1 / 2) * u₀ * (t - a)^2` for all `t ∈ [a, b]`. -/
theorem DoubleIntegratorOn.pos_eq_of_const_acc {p v u : ℝ → ℝ} {a b u₀ : ℝ} {F₀ : Finset ℝ}
    (h : DoubleIntegratorOn p v u a b) (hu : ∀ t ∈ Ioo a b \ (F₀ : Set ℝ), u t = u₀)
    {t : ℝ} (ht : t ∈ Icc a b) :
    p t = p a + v a * (t - a) + (1 / 2) * u₀ * (t - a) ^ 2 := by
  have hvel : ∀ s ∈ Icc a b, v s = v a + u₀ * (s - a) := fun s hs ↦
    DoubleIntegratorOn.vel_eq_of_const_acc h hu hs
  obtain ⟨hp_cont, hp_deriv, _, _⟩ := h
  let q : ℝ → ℝ := fun s ↦ p s - (v a * (s - a) + (1 / 2) * u₀ * (s - a) ^ 2)
  have hq_cont : ContinuousOn q (Icc a t) := by
    refine (hp_cont.mono (Icc_subset_Icc_right ht.2)).sub ?_
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hq_deriv : ∀ s ∈ Ioo a t, HasDerivAt q 0 s := by
    intro s hs
    have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hvs : v s = v a + u₀ * (s - a) := hvel s hs_ab
    have hp_s := hp_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hlin : HasDerivAt (fun x : ℝ ↦ v a * (x - a)) (v a) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (v a)
    have hquad : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * u₀ * (x - a) ^ 2)
        (u₀ * (s - a)) s := by
      have hp2 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2)
          ((2 : ℕ) * (s - a) ^ (2 - 1) * 1) s :=
        ((hasDerivAt_id s).sub_const a).pow 2
      convert hp2.const_mul ((1 / 2 : ℝ) * u₀) using 1
      ring
    convert hp_s.sub (hlin.add hquad) using 1
    linarith
  have hqt := eq_of_continuousOn_hasDerivAt_zero_on_Icc ht.1 hq_cont hq_deriv
  dsimp [q] at hqt
  linarith

/-- **Velocity monotonicity under nonnegative acceleration**: if `(p, v, u)` satisfies
`DoubleIntegratorOn p v u a b` and `0 ≤ u(t)` on `(a, b)` outside a finite set `F₀`, then `v` is
monotone on `[a, b]`. -/
theorem DoubleIntegratorOn.vel_mono_of_nonneg {p v u : ℝ → ℝ} {a b : ℝ} {F₀ : Finset ℝ}
    (h : DoubleIntegratorOn p v u a b) (hu : ∀ t ∈ Ioo a b \ (F₀ : Set ℝ), 0 ≤ u t) :
    MonotoneOn v (Icc a b) := by
  classical
  obtain ⟨_, _, hv_cont, F, hv_deriv⟩ := h
  intro x hx y hy hxy
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := F ∪ F₀) (s := Icc a b)
    (Q := fun c d ↦ v c ≤ v d) (fun c d hcd hsub hdisj ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) hxy (Icc_subset_Icc hx.1 hy.2)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c d) (hv_cont.mono hsub)
    (f' := u) (fun t ht ↦ ?_) (fun t ht ↦ ?_) ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  · have ht' : t ∈ Ioo c d := (interior_Icc (α := ℝ)) ▸ ht
    have ht_ab : t ∈ Ioo a b :=
      ⟨(hsub ⟨le_rfl, hcd⟩).1.trans_lt ht'.1, ht'.2.trans_le (hsub ⟨hcd, le_rfl⟩).2⟩
    have htF : t ∉ (F : Set ℝ) := fun hF ↦
      Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_union_left F₀ hF)) ht'
    exact (hv_deriv t ⟨ht_ab, htF⟩).hasDerivWithinAt
  · have ht' : t ∈ Ioo c d := (interior_Icc (α := ℝ)) ▸ ht
    have ht_ab : t ∈ Ioo a b :=
      ⟨(hsub ⟨le_rfl, hcd⟩).1.trans_lt ht'.1, ht'.2.trans_le (hsub ⟨hcd, le_rfl⟩).2⟩
    have htF : t ∉ (F : Set ℝ) := fun hF ↦
      Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_union_left F₀ hF)) ht'
    have htF₀ : t ∉ (F₀ : Set ℝ) := fun hF ↦
      Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_union_right F hF)) ht'
    exact hu t ⟨ht_ab, htF₀⟩

/-- **Position monotonicity under nonnegative velocity**. -/
theorem DoubleIntegratorOn.pos_mono_of_nonneg {p v u : ℝ → ℝ} {a b : ℝ}
    (h : DoubleIntegratorOn p v u a b) (hv : ∀ t ∈ Ioo a b, 0 ≤ v t) :
    MonotoneOn p (Icc a b) := by
  obtain ⟨hp_cont, hp_deriv, _, _⟩ := h
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hp_cont (f' := v)
    (fun t ht ↦ (hp_deriv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt) (fun t ht ↦ ?_)
  exact hv t ((interior_Icc (α := ℝ)) ▸ ht)

/-- **Strict position monotonicity under strictly positive velocity**. -/
theorem DoubleIntegratorOn.pos_strictMono_of_pos {p v u : ℝ → ℝ} {a b : ℝ}
    (h : DoubleIntegratorOn p v u a b) (hv : ∀ t ∈ Ioo a b, 0 < v t) :
    StrictMonoOn p (Icc a b) := by
  obtain ⟨hp_cont, hp_deriv, _, _⟩ := h
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hp_cont (f' := v)
    (fun t ht ↦ (hp_deriv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt) (fun t ht ↦ ?_)
  exact hv t ((interior_Icc (α := ℝ)) ▸ ht)

/-! ### 3. Piecewise-Constant CAV Control Structure and Explicit Trajectory -/

/-- Piecewise-constant CAV acceleration input `u_1(t) = u_p` for `t ≤ t^s` and `u_1(t) = 0` for
`t > t^s` (Eq. (10), `LCSS_revision_FINAL.tex:313-321`). -/
noncomputable def bangCoastControl (t_s u_p : ℝ) (t : ℝ) : ℝ :=
  if t ≤ t_s then u_p else 0

theorem bangCoastControl_def (t_s u_p : ℝ) :
    bangCoastControl t_s u_p = fun t ↦ if t ≤ t_s then u_p else 0 := by rfl

@[simp]
theorem bangCoastControl_apply_le {t_s u_p t : ℝ} (ht : t ≤ t_s) :
    bangCoastControl t_s u_p t = u_p := by
  unfold bangCoastControl
  split_ifs
  rfl

@[simp]
theorem bangCoastControl_apply_gt {t_s u_p t : ℝ} (ht : t_s < t) :
    bangCoastControl t_s u_p t = 0 := by
  unfold bangCoastControl
  split_ifs
  · linarith
  · rfl

/-- Continuous velocity profile generated by `bangCoastControl t_s u_p` from initial velocity
`v₀` at time `t_c`. -/
noncomputable def bangCoastVel (t_c t_s v₀ u_p : ℝ) (t : ℝ) : ℝ :=
  if t ≤ t_s then v₀ + u_p * (t - t_c) else v₀ + u_p * (t_s - t_c)

theorem bangCoastVel_def (t_c t_s v₀ u_p : ℝ) :
    bangCoastVel t_c t_s v₀ u_p =
      fun t ↦ if t ≤ t_s then v₀ + u_p * (t - t_c) else v₀ + u_p * (t_s - t_c) := by rfl

@[simp]
theorem bangCoastVel_apply_le {t_c t_s v₀ u_p t : ℝ} (ht : t ≤ t_s) :
    bangCoastVel t_c t_s v₀ u_p t = v₀ + u_p * (t - t_c) := by
  unfold bangCoastVel
  split_ifs
  rfl

@[simp]
theorem bangCoastVel_apply_gt {t_c t_s v₀ u_p t : ℝ} (ht : t_s < t) :
    bangCoastVel t_c t_s v₀ u_p t = v₀ + u_p * (t_s - t_c) := by
  unfold bangCoastVel
  split_ifs
  · linarith
  · rfl

theorem bangCoastVel_apply_ge {t_c t_s v₀ u_p t : ℝ} (ht : t_s ≤ t) :
    bangCoastVel t_c t_s v₀ u_p t = v₀ + u_p * (t_s - t_c) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · simp [hlt]

/-- Continuously differentiable position trajectory generated by `bangCoastControl t_s u_p`
from initial state `(p₀, v₀)` at time `t_c`. -/
noncomputable def bangCoastPos (t_c t_s p₀ v₀ u_p : ℝ) (t : ℝ) : ℝ :=
  if t ≤ t_s then
    p₀ + v₀ * (t - t_c) + (1 / 2) * u_p * (t - t_c) ^ 2
  else
    p₀ + v₀ * (t_s - t_c) + (1 / 2) * u_p * (t_s - t_c) ^ 2 +
      (v₀ + u_p * (t_s - t_c)) * (t - t_s)

theorem bangCoastPos_def (t_c t_s p₀ v₀ u_p : ℝ) :
    bangCoastPos t_c t_s p₀ v₀ u_p = fun t ↦
      if t ≤ t_s then
        p₀ + v₀ * (t - t_c) + (1 / 2) * u_p * (t - t_c) ^ 2
      else
        p₀ + v₀ * (t_s - t_c) + (1 / 2) * u_p * (t_s - t_c) ^ 2 +
          (v₀ + u_p * (t_s - t_c)) * (t - t_s) := by rfl

@[simp]
theorem bangCoastPos_apply_le {t_c t_s p₀ v₀ u_p t : ℝ} (ht : t ≤ t_s) :
    bangCoastPos t_c t_s p₀ v₀ u_p t =
      p₀ + v₀ * (t - t_c) + (1 / 2) * u_p * (t - t_c) ^ 2 := by
  unfold bangCoastPos
  split_ifs
  rfl

@[simp]
theorem bangCoastPos_apply_gt {t_c t_s p₀ v₀ u_p t : ℝ} (ht : t_s < t) :
    bangCoastPos t_c t_s p₀ v₀ u_p t =
      p₀ + v₀ * (t_s - t_c) + (1 / 2) * u_p * (t_s - t_c) ^ 2 +
        (v₀ + u_p * (t_s - t_c)) * (t - t_s) := by
  unfold bangCoastPos
  split_ifs
  · linarith
  · rfl

theorem bangCoastPos_apply_ge {t_c t_s p₀ v₀ u_p t : ℝ} (ht : t_s ≤ t) :
    bangCoastPos t_c t_s p₀ v₀ u_p t =
      p₀ + v₀ * (t_s - t_c) + (1 / 2) * u_p * (t_s - t_c) ^ 2 +
        (v₀ + u_p * (t_s - t_c)) * (t - t_s) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · simp [hlt]

theorem continuous_bangCoastVel (t_c t_s v₀ u_p : ℝ) :
    Continuous (bangCoastVel t_c t_s v₀ u_p) := by
  refine continuous_if_le continuous_id continuous_const ?_ ?_ fun x hx ↦ ?_
  · exact (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn
  · exact continuousOn_const
  · simp [hx]

theorem hasDerivAt_bangCoastVel_of_ne (t_c t_s v₀ u_p : ℝ) {t : ℝ} (ht : t ≠ t_s) :
    HasDerivAt (bangCoastVel t_c t_s v₀ u_p) (bangCoastControl t_s u_p t) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have h_ev : bangCoastVel t_c t_s v₀ u_p =ᶠ[𝓝 t] fun x ↦ v₀ + u_p * (x - t_c) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact bangCoastVel_apply_le hx.le
    rw [bangCoastControl_apply_le hlt.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev
    simpa using (((hasDerivAt_id t).sub_const t_c).const_mul u_p).const_add v₀
  · have h_ev : bangCoastVel t_c t_s v₀ u_p =ᶠ[𝓝 t] fun _ ↦ v₀ + u_p * (t_s - t_c) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact bangCoastVel_apply_gt hx
    rw [bangCoastControl_apply_gt hgt]
    exact (hasDerivAt_const t _).congr_of_eventuallyEq h_ev

theorem hasDerivAt_bangCoastPos (t_c t_s p₀ v₀ u_p t : ℝ) :
    HasDerivAt (bangCoastPos t_c t_s p₀ v₀ u_p) (bangCoastVel t_c t_s v₀ u_p t) t := by
  let p_s : ℝ := p₀ + v₀ * (t_s - t_c) + (1 / 2) * u_p * (t_s - t_c) ^ 2
  let v_s : ℝ := v₀ + u_p * (t_s - t_c)
  let f₁ : ℝ → ℝ := fun x ↦ p₀ + v₀ * (x - t_c) + (1 / 2) * u_p * (x - t_c) ^ 2
  let f₂ : ℝ → ℝ := fun x ↦ p_s + v_s * (x - t_s)
  have hf₁ : ∀ x, HasDerivAt f₁ (v₀ + u_p * (x - t_c)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ p₀ + v₀ * (y - t_c)) v₀ x := by
      simpa using (((hasDerivAt_id x).sub_const t_c).const_mul v₀).const_add p₀
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * u_p * (y - t_c) ^ 2)
        (u_p * (x - t_c)) x := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ (y - t_c) ^ 2)
          ((2 : ℕ) * (x - t_c) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id x).sub_const t_c).pow 2
      convert hp2.const_mul ((1 / 2 : ℝ) * u_p) using 1
      ring
    exact h1.add h2
  have hf₂ : ∀ x, HasDerivAt f₂ v_s x := by
    intro x
    simpa [f₂] using (((hasDerivAt_id x).sub_const t_s).const_mul v_s).const_add p_s
  rcases lt_trichotomy t t_s with hlt | rfl | hgt
  · have h_ev : bangCoastPos t_c t_s p₀ v₀ u_p =ᶠ[𝓝 t] f₁ := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact bangCoastPos_apply_le hx.le
    rw [bangCoastVel_apply_le hlt.le]
    exact (hf₁ t).congr_of_eventuallyEq h_ev
  · have hleft : HasDerivWithinAt (bangCoastPos t_c t p₀ v₀ u_p) v_s (Iic t) t := by
      refine (hf₁ t).hasDerivWithinAt.congr (fun x hx ↦ bangCoastPos_apply_le hx) ?_
      exact bangCoastPos_apply_le le_rfl
    have hright : HasDerivWithinAt (bangCoastPos t_c t p₀ v₀ u_p) v_s (Ici t) t := by
      refine (hf₂ t).hasDerivWithinAt.congr (fun x hx ↦ bangCoastPos_apply_ge hx) ?_
      simp [f₂, p_s]
    rw [bangCoastVel_apply_le (le_rfl : t ≤ t)]
    have hunion : HasDerivWithinAt (bangCoastPos t_c t p₀ v₀ u_p) v_s (Iic t ∪ Ici t) t :=
      hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have h_ev : bangCoastPos t_c t_s p₀ v₀ u_p =ᶠ[𝓝 t] f₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact bangCoastPos_apply_gt hx
    rw [bangCoastVel_apply_gt hgt]
    exact (hf₂ t).congr_of_eventuallyEq h_ev

/-- The explicit bang-coast trajectory satisfies `DoubleIntegratorOn` on every interval `[a, b]`.
-/
theorem doubleIntegratorOn_bangCoast (t_c t_s p₀ v₀ u_p a b : ℝ) :
    DoubleIntegratorOn (bangCoastPos t_c t_s p₀ v₀ u_p) (bangCoastVel t_c t_s v₀ u_p)
      (bangCoastControl t_s u_p) a b :=
  ⟨fun t _ ↦ (hasDerivAt_bangCoastPos t_c t_s p₀ v₀ u_p t).continuousAt.continuousWithinAt,
   fun t _ ↦ hasDerivAt_bangCoastPos t_c t_s p₀ v₀ u_p t,
   (continuous_bangCoastVel t_c t_s v₀ u_p).continuousOn,
   ⟨{t_s}, fun t ht ↦ hasDerivAt_bangCoastVel_of_ne t_c t_s v₀ u_p (by simpa using ht.2)⟩⟩

/-! ### 4. Spacing, Platoon Gap, OVM Dynamics, Two-Mode Model, and Platoon Formation -/

/-- Dynamic following spacing `s_i(t) = ρ_i * v_i(t) + s_0` between vehicle `i` and its
predecessor (Definition 1, Eq. (3), `LCSS_revision_FINAL.tex:163-169`). -/
def dynamicSpacing (ρ s₀ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ * v t + s₀

theorem dynamicSpacing_def (ρ s₀ : ℝ) (v : ℝ → ℝ) :
    dynamicSpacing ρ s₀ v = fun t ↦ ρ * v t + s₀ := by rfl

@[simp, grind =]
theorem dynamicSpacing_apply (ρ s₀ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    dynamicSpacing ρ s₀ v t = ρ * v t + s₀ := by rfl

/-- Platoon gap `δ_i(t) = p_{i-1}(t) - p_i(t) - s_i(t) - l_c` between consecutive vehicles
`i - 1` and `i` (Definition 2, Eq. (4), `LCSS_revision_FINAL.tex:171-177`). -/
def platoonGap (l_c ρ s₀ : ℝ) (p_prev p_curr v_curr : ℝ → ℝ) (t : ℝ) : ℝ :=
  p_prev t - p_curr t - dynamicSpacing ρ s₀ v_curr t - l_c

theorem platoonGap_def (l_c ρ s₀ : ℝ) (p_prev p_curr v_curr : ℝ → ℝ) :
    platoonGap l_c ρ s₀ p_prev p_curr v_curr =
      fun t ↦ p_prev t - p_curr t - dynamicSpacing ρ s₀ v_curr t - l_c := by rfl

@[simp, grind =]
theorem platoonGap_apply (l_c ρ s₀ : ℝ) (p_prev p_curr v_curr : ℝ → ℝ) (t : ℝ) :
    platoonGap l_c ρ s₀ p_prev p_curr v_curr t =
      p_prev t - p_curr t - (ρ * v_curr t + s₀) - l_c := by rfl

/-- Optimal velocity equilibrium speed-spacing function
`V_i(δ, s) = (v_max / 2) * (tanh δ + tanh s)` (Eq. (6), `LCSS_revision_FINAL.tex:184-191`). -/
noncomputable def ovmEquilibriumSpeed (vMax δ s : ℝ) : ℝ :=
  (vMax / 2) * (Real.tanh δ + Real.tanh s)

theorem ovmEquilibriumSpeed_def (vMax δ s : ℝ) :
    ovmEquilibriumSpeed vMax δ s = (vMax / 2) * (Real.tanh δ + Real.tanh s) := by rfl

/-- Free-flow limit `δ → +∞` of the optimal velocity speed function:
`V_1(∞, s) = (v_max / 2) * (1 + tanh s)` (Remark 1, `LCSS_revision_FINAL.tex:193-199`). -/
noncomputable def ovmFreeFlowSpeed (vMax s : ℝ) : ℝ :=
  (vMax / 2) * (1 + Real.tanh s)

theorem ovmFreeFlowSpeed_def (vMax s : ℝ) :
    ovmFreeFlowSpeed vMax s = (vMax / 2) * (1 + Real.tanh s) := by rfl

/-- Every finite input gives `ovmEquilibriumSpeed vMax δ s < vMax` strictly when `0 < vMax`. -/
theorem ovmEquilibriumSpeed_lt_vMax {vMax : ℝ} (hv : 0 < vMax) (δ s : ℝ) :
    ovmEquilibriumSpeed vMax δ s < vMax := by
  have h1 : Real.tanh δ < 1 := (abs_lt.mp (Real.abs_tanh_lt_one δ)).2
  have h2 : Real.tanh s < 1 := (abs_lt.mp (Real.abs_tanh_lt_one s)).2
  rw [ovmEquilibriumSpeed_def]
  nlinarith

/-- Every finite input gives `ovmFreeFlowSpeed vMax s < vMax` strictly when `0 < vMax`. -/
theorem ovmFreeFlowSpeed_lt_vMax {vMax : ℝ} (hv : 0 < vMax) (s : ℝ) :
    ovmFreeFlowSpeed vMax s < vMax := by
  have h2 : Real.tanh s < 1 := (abs_lt.mp (Real.abs_tanh_lt_one s)).2
  rw [ovmFreeFlowSpeed_def]
  nlinarith

/-- Delayed optimal velocity car-following law on `[a, b]` for an HDV with desired time gap `ρ`
and perception delay `η` (Eq. (5), `LCSS_revision_FINAL.tex:180-182`). -/
def OVMFollowingOn (c : MixedTrafficCorridor) (ρ η : ℝ)
    (p_prev p_curr v_curr u_curr : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    u_curr t = c.sensitivity *
      (ovmEquilibriumSpeed c.vMax
        (platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr (t - η))
        (dynamicSpacing ρ c.standstillGap v_curr (t - η)) - v_curr (t - η))

theorem ovmFollowingOn_def (c : MixedTrafficCorridor) (ρ η : ℝ)
    (p_prev p_curr v_curr u_curr : ℝ → ℝ) (a b : ℝ) :
    OVMFollowingOn c ρ η p_prev p_curr v_curr u_curr a b =
      (∀ t ∈ Icc a b,
        u_curr t = c.sensitivity *
          (ovmEquilibriumSpeed c.vMax
            (platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr (t - η))
            (dynamicSpacing ρ c.standstillGap v_curr (t - η)) - v_curr (t - η))) := by rfl

/-- Delayed free-flow optimal velocity law on `[a, b]` for an uncontrolled leading vehicle without
a predecessor (`δ = ∞`, Remark 4, `LCSS_revision_FINAL.tex:263-265`). -/
def OVMFreeFlowOn (c : MixedTrafficCorridor) (ρ η : ℝ) (v u : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    u t = c.sensitivity *
      (ovmFreeFlowSpeed c.vMax (dynamicSpacing ρ c.standstillGap v (t - η)) - v (t - η))

theorem ovmFreeFlowOn_def (c : MixedTrafficCorridor) (ρ η : ℝ) (v u : ℝ → ℝ) (a b : ℝ) :
    OVMFreeFlowOn c ρ η v u a b =
      (∀ t ∈ Icc a b, u t = c.sensitivity *
        (ovmFreeFlowSpeed c.vMax (dynamicSpacing ρ c.standstillGap v (t - η)) - v (t - η))) :=
  by rfl

/-- Steady-state traffic flow between consecutive vehicles on `[a, b]`: constant platoon gap
`δ_i(t) = c_i` and zero speed fluctuation `v_i(t) - v_{i-1}(t) = 0`
(Definition 4, `LCSS_revision_FINAL.tex:219-224`). -/
@[expose] def SteadyStateFlowOn (c : MixedTrafficCorridor) (ρ : ℝ)
    (p_prev p_curr v_prev v_curr : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∃ c_gap : ℝ, ∀ t ∈ Icc a b,
    platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr t = c_gap) ∧
    (∀ t ∈ Icc a b, v_curr t - v_prev t = 0)

theorem steadyStateFlowOn_def (c : MixedTrafficCorridor) (ρ : ℝ)
    (p_prev p_curr v_prev v_curr : ℝ → ℝ) (a b : ℝ) :
    SteadyStateFlowOn c ρ p_prev p_curr v_prev v_curr a b =
      ((∃ c_gap : ℝ, ∀ t ∈ Icc a b,
        platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr t = c_gap) ∧
        (∀ t ∈ Icc a b, v_curr t - v_prev t = 0)) := by rfl

/-- Two-mode car-following behavior on `[a, b]`: in decoupled free-flow mode (`δ_i(t) > 0`), the
vehicle cruises at `v_max`; in coupled following mode (`δ_i(t) ≤ 0`), its speed matches the
preceding vehicle (Remark 1, `LCSS_revision_FINAL.tex:193-199`). -/
@[expose] def TwoModeFollowingOn (c : MixedTrafficCorridor) (ρ : ℝ)
    (p_prev p_curr v_prev v_curr : ℝ → ℝ) (a b : ℝ) : Prop :=
  ((∀ t ∈ Icc a b, 0 < platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr t) →
    ∀ t ∈ Icc a b, v_curr t = c.vMax) ∧
  ((∀ t ∈ Icc a b, platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr t ≤ 0) →
    ∀ t ∈ Icc a b, v_curr t = v_prev t)

theorem twoModeFollowingOn_def (c : MixedTrafficCorridor) (ρ : ℝ)
    (p_prev p_curr v_prev v_curr : ℝ → ℝ) (a b : ℝ) :
    TwoModeFollowingOn c ρ p_prev p_curr v_prev v_curr a b =
      (((∀ t ∈ Icc a b, 0 < platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr t) →
        ∀ t ∈ Icc a b, v_curr t = c.vMax) ∧
      ((∀ t ∈ Icc a b, platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr t ≤ 0) →
        ∀ t ∈ Icc a b, v_curr t = v_prev t)) := by rfl

/-- Information set `I_1(t) = {x_1(t), x_{2:N}(t)}` transmitted to the CAV for `t ∈ [t^b, t^c]`
(Definition 3, `LCSS_revision_FINAL.tex:210-217`). -/
noncomputable def cavInformationSet (N : ℕ) (p v : ℕ → ℝ → ℝ) (t : ℝ) : ℕ → VehicleState :=
  fun i ↦ if i ∈ Finset.Icc 1 N then stateVec (p i) (v i) t else 0

theorem cavInformationSet_def (N : ℕ) (p v : ℕ → ℝ → ℝ) (t : ℝ) :
    cavInformationSet N p v t =
      fun i ↦ if i ∈ Finset.Icc 1 N then stateVec (p i) (v i) t else 0 := by rfl

@[simp]
theorem cavInformationSet_apply_mem {N i : ℕ} (hi : i ∈ Finset.Icc 1 N)
    (p v : ℕ → ℝ → ℝ) (t : ℝ) :
    cavInformationSet N p v t i = stateVec (p i) (v i) t := by
  unfold cavInformationSet
  split_ifs
  rfl

/-- State speed bounds `v_min ≤ v(t) ≤ v_max` and acceleration bounds `u_min ≤ u(t) ≤ u_max`
on `[a, b]` (Eq. (2), `LCSS_revision_FINAL.tex:151-154`). -/
@[expose] def StateControlBoundsOn (c : MixedTrafficCorridor) (v u : ℝ → ℝ) (a b : ℝ) :
    Prop :=
  (∀ t ∈ Icc a b, c.vMin ≤ v t ∧ v t ≤ c.vMax) ∧
    (∀ t ∈ Icc a b, c.uMin ≤ u t ∧ u t ≤ c.uMax)

theorem stateControlBoundsOn_def (c : MixedTrafficCorridor) (v u : ℝ → ℝ) (a b : ℝ) :
    StateControlBoundsOn c v u a b =
      ((∀ t ∈ Icc a b, c.vMin ≤ v t ∧ v t ≤ c.vMax) ∧
        (∀ t ∈ Icc a b, c.uMin ≤ u t ∧ u t ≤ c.uMax)) := by rfl

/-- Platoon formation predicate on `[t^c, t^f]` with completion time `t^p ∈ (t^c, t^f]`:
every vehicle satisfies the double-integrator dynamics and state/control bounds, the CAV travels
distance `p_1(t^p) - p_1(t^c) ≤ L_c` within the control zone, and for all `t ≥ t^p` all vehicles
maintain a common equilibrium speed `v_eq` with non-positive constant platoon gaps
`δ_i(t) = c_i ≤ 0` (Problem 1, Eq. (9), `LCSS_revision_FINAL.tex:230-237`). -/
def PlatoonFormation (c : MixedTrafficCorridor) (N : ℕ) (ρ : ℕ → ℝ)
    (p v u : ℕ → ℝ → ℝ) (t_p : ℝ) : Prop :=
  t_p ∈ Ioc c.entryControlTime c.exitControlTime ∧
    (∀ i ∈ Finset.Icc 1 N,
      DoubleIntegratorOn (p i) (v i) (u i) c.entryControlTime c.exitControlTime) ∧
    (∀ i ∈ Finset.Icc 1 N,
      StateControlBoundsOn c (v i) (u i) c.entryControlTime c.exitControlTime) ∧
    p 1 t_p - p 1 c.entryControlTime ≤ c.controlLength ∧
    ∃ v_eq : ℝ,
      (∀ i ∈ Finset.Icc 1 N, ∀ t ≥ t_p, v i t = v_eq) ∧
      (∀ i ∈ Finset.Icc 2 N, ∃ c_i ≤ 0,
        ∀ t ≥ t_p,
          platoonGap c.vehLength (ρ i) c.standstillGap (p (i - 1)) (p i) (v i) t = c_i)

theorem platoonFormation_def (c : MixedTrafficCorridor) (N : ℕ) (ρ : ℕ → ℝ)
    (p v u : ℕ → ℝ → ℝ) (t_p : ℝ) :
    PlatoonFormation c N ρ p v u t_p =
      (t_p ∈ Ioc c.entryControlTime c.exitControlTime ∧
        (∀ i ∈ Finset.Icc 1 N,
          DoubleIntegratorOn (p i) (v i) (u i) c.entryControlTime c.exitControlTime) ∧
        (∀ i ∈ Finset.Icc 1 N,
          StateControlBoundsOn c (v i) (u i) c.entryControlTime c.exitControlTime) ∧
        p 1 t_p - p 1 c.entryControlTime ≤ c.controlLength ∧
        ∃ v_eq : ℝ,
          (∀ i ∈ Finset.Icc 1 N, ∀ t ≥ t_p, v i t = v_eq) ∧
          (∀ i ∈ Finset.Icc 2 N, ∃ c_i ≤ 0,
            ∀ t ≥ t_p,
              platoonGap c.vehLength (ρ i) c.standstillGap (p (i - 1)) (p i) (v i) t = c_i)) :=
  by rfl

end Papers.arxiv_2103_03393

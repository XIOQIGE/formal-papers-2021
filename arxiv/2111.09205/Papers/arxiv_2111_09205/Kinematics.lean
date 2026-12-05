/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dorothy, Dipankar Maity, Daigo
   Shishika, Alexander Von Moll, "One Apollonius Circle is Enough for Many Pursuit-Evasion
   Games", arXiv:2111.09205, https://arxiv.org/abs/2111.09205. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Simple-Motion Agent Kinematics, Control Trajectories, and Unit-Vector Regularity

Foundational kinematic infrastructure for single-integrator pursuit-evasion games with bounded
instantaneous velocity (`arXiv:2111.09205`, Sections 2–3):

1. **Simple-motion curves and Carathéodory control trajectories**:
   `IsSimpleMotionCurve x₀ t₀ ν x` formalizes the integrated speed-bound condition
   `x t₀ = x₀` and `‖x t - x s‖ ≤ ν * |t - s|` on `[t₀, ∞)`, while
   `IsControlTrajectory x₀ t₀ v ν x` formalizes Carathéodory solutions `x t = x₀ + ∫_{t₀}^t v`
   with interval-integrable velocities satisfying `‖v t‖ ≤ ν` almost everywhere. We prove that
   every control trajectory is a simple-motion curve (`IsControlTrajectory.to_isSimpleMotionCurve`),
   characterize control trajectories via `AbsolutelyContinuousOnInterval` and a.e. `HasDerivAt`,
   and establish the converse for finite-dimensional spaces
   (`IsSimpleMotionCurve.exists_isControlTrajectory`) via Rademacher's theorem. We also bridge
   classical right-differentiable curves with bounded derivatives (`HasDerivWithinAt`) to
   `IsSimpleMotionCurve`.
2. **Straight-line-then-wait trajectories**:
   `straightLineWait x₀ x₁ t₀ ν` moves at constant speed `ν` along the straight segment from
   `x₀` to `x₁` over `[t₀, t₀ + ‖x₁ - x₀‖ / ν]` and remains at `x₁` thereafter. We prove exact
   endpoint/arrival identities, global `ν`-Lipschitz continuity, and realization as an
   `IsControlTrajectory` with explicit piecewise-constant velocity `straightLineWaitVel`.
3. **Unit-vector normalization regularity**:
   For `unitVec u = ‖u‖⁻¹ • u`, we prove the elementary global bound
   `‖unitVec u - unitVec v‖ ≤ 2 * ‖u‖⁻¹ * ‖u - v‖` for `u ≠ 0` (`norm_unitVec_sub_unitVec_le`),
   explicit Lipschitz constants on norm-lower-bounded sets (`lipschitzOnWith_unitVec_of_norm_ge`),
   `LocallyLipschitzOn {u | u ≠ 0} unitVec`, continuity off `0`, and composition lemmas with
   locally Lipschitz and Lipschitz trajectories.

## Main declarations

* `Papers.arxiv_2111_09205.IsSimpleMotionCurve`, `isSimpleMotionCurve_def`,
  `isSimpleMotionCurve_iff`, `IsSimpleMotionCurve.lipschitzOnWith`,
  `IsSimpleMotionCurve.continuousOn`, `IsSimpleMotionCurve.mono_speed`
* `Papers.arxiv_2111_09205.IsControlTrajectory`, `isControlTrajectory_def`,
  `isControlTrajectory_iff`, `isControlTrajectory_iff_absolutelyContinuousOnInterval`,
  `IsControlTrajectory.to_lipschitzOnWith`, `IsControlTrajectory.to_isSimpleMotionCurve`,
  `IsSimpleMotionCurve.exists_isControlTrajectory`,
  `isSimpleMotionCurve_iff_exists_isControlTrajectory`
* `Papers.arxiv_2111_09205.lipschitzOnWith_of_hasDerivWithinAt_norm_le`,
  `Papers.arxiv_2111_09205.isSimpleMotionCurve_of_hasDerivWithinAt_norm_le`
* `Papers.arxiv_2111_09205.straightLineWait`, `straightLineWaitVel`,
  `straightLineWait_at_arrival`, `straightLineWait_of_ge`, `lipschitzWith_straightLineWait`,
  `isSimpleMotionCurve_straightLineWait`, `isControlTrajectory_straightLineWait`
* `Papers.arxiv_2111_09205.unitVec`, `norm_unitVec_sub_unitVec_le`,
  `lipschitzOnWith_unitVec_of_norm_ge`, `locallyLipschitzOn_unitVec`, `continuousOn_unitVec`,
  `locallyLipschitzOn_comp`, `locallyLipschitzOn_unitVec_comp`, `lipschitzOnWith_unitVec_comp`

## Source correspondence

* `Sections/Main_result.tex`: simple-motion kinematics
  $\dot{\mathbf{x}}_E = \mathbf{v}_E$, $\|\mathbf{v}_E\| \le \nu$, $\dot{\mathbf{x}}_P =
  \mathbf{v}_P$, $\|\mathbf{v}_P\| \le 1$, and unit-vector notation $\hat{\mathbf{x}}$.
* `Sections/Implications.tex`: straight-line-then-wait
  evader trajectories in the dominance region.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2111_09205

/-! ### 1. Simple-Motion Curves and Control Trajectories -/

section Trajectories

variable {E : Type*} [NormedAddCommGroup E]

/-- A curve `x : ℝ → E` is a **simple-motion curve** starting at `x₀` at time `t₀` with speed
bound `ν` if `x t₀ = x₀` and `‖x t - x s‖ ≤ ν * |t - s|` for all `s, t ∈ [t₀, ∞)`. -/
def IsSimpleMotionCurve (x₀ : E) (t₀ ν : ℝ) (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ ∀ s ∈ Ici t₀, ∀ t ∈ Ici t₀, ‖x t - x s‖ ≤ ν * |t - s|

/-- Defining equality for `IsSimpleMotionCurve`. -/
theorem isSimpleMotionCurve_def (x₀ : E) (t₀ ν : ℝ) (x : ℝ → E) :
    IsSimpleMotionCurve x₀ t₀ ν x =
      (x t₀ = x₀ ∧ ∀ s ∈ Ici t₀, ∀ t ∈ Ici t₀, ‖x t - x s‖ ≤ ν * |t - s|) := rfl

/-- Unfolding equivalence for `IsSimpleMotionCurve`. -/
@[simp, grind =]
theorem isSimpleMotionCurve_iff (x₀ : E) (t₀ ν : ℝ) (x : ℝ → E) :
    IsSimpleMotionCurve x₀ t₀ ν x ↔
      x t₀ = x₀ ∧ ∀ s ∈ Ici t₀, ∀ t ∈ Ici t₀, ‖x t - x s‖ ≤ ν * |t - s| := Iff.rfl

namespace IsSimpleMotionCurve

variable {x₀ : E} {t₀ ν : ℝ} {x : ℝ → E}

theorem apply_init (hx : IsSimpleMotionCurve x₀ t₀ ν x) : x t₀ = x₀ := hx.1

theorem norm_sub_le (hx : IsSimpleMotionCurve x₀ t₀ ν x) {s t : ℝ} (hs : t₀ ≤ s) (ht : t₀ ≤ t) :
    ‖x t - x s‖ ≤ ν * |t - s| := hx.2 s hs t ht

theorem speed_nonneg (hx : IsSimpleMotionCurve x₀ t₀ ν x) : 0 ≤ ν := by
  have h := hx.norm_sub_le le_rfl (by linarith : t₀ ≤ t₀ + 1)
  have habs : |(t₀ + 1) - t₀| = 1 := by norm_num
  rw [habs, mul_one] at h
  exact (norm_nonneg _).trans h

theorem lipschitzOnWith (hx : IsSimpleMotionCurve x₀ t₀ ν x) :
    LipschitzOnWith (Real.toNNReal ν) x (Ici t₀) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hx.speed_nonneg]
  simpa only [norm_sub_rev, abs_sub_comm] using hx.norm_sub_le hs ht

theorem lipschitzOnWith_nnreal {ν : ℝ≥0} (hx : IsSimpleMotionCurve x₀ t₀ ν x) :
    LipschitzOnWith ν x (Ici t₀) := by
  simpa only [Real.toNNReal_coe] using hx.lipschitzOnWith

theorem continuousOn (hx : IsSimpleMotionCurve x₀ t₀ ν x) : ContinuousOn x (Ici t₀) :=
  hx.lipschitzOnWith.continuousOn

theorem absolutelyContinuousOnInterval (hx : IsSimpleMotionCurve x₀ t₀ ν x) {T : ℝ}
    (hT : t₀ ≤ T) : AbsolutelyContinuousOnInterval x t₀ T := by
  have hsub : uIcc t₀ T ⊆ Ici t₀ := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
  exact (hx.lipschitzOnWith.mono hsub).absolutelyContinuousOnInterval

theorem mono_speed (hx : IsSimpleMotionCurve x₀ t₀ ν x) {ν' : ℝ} (hν : ν ≤ ν') :
    IsSimpleMotionCurve x₀ t₀ ν' x :=
  ⟨hx.1, fun s hs t ht ↦ (hx.2 s hs t ht).trans (mul_le_mul_of_nonneg_right hν (abs_nonneg _))⟩

end IsSimpleMotionCurve

/-- Equivalent characterization of `IsSimpleMotionCurve` via `LipschitzOnWith`. -/
theorem isSimpleMotionCurve_iff_lipschitzOnWith (x₀ : E) (t₀ ν : ℝ) (x : ℝ → E) :
    IsSimpleMotionCurve x₀ t₀ ν x ↔
      0 ≤ ν ∧ x t₀ = x₀ ∧ LipschitzOnWith (Real.toNNReal ν) x (Ici t₀) := by
  refine ⟨fun hx ↦ ⟨hx.speed_nonneg, hx.apply_init, hx.lipschitzOnWith⟩, ?_⟩
  rintro ⟨hν, hx₀, hlip⟩
  refine ⟨hx₀, fun s hs t ht ↦ ?_⟩
  have hd := hlip.dist_le_mul t ht s hs
  rwa [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hν] at hd

/-- If a curve has a right-interval derivative `x' t` within `Ici t₀` satisfying `‖x' t‖ ≤ M`
everywhere on `Ici t₀`, then it is `M`-Lipschitz on `Ici t₀`. -/
theorem lipschitzOnWith_of_hasDerivWithinAt_norm_le [NormedSpace ℝ E] {x x' : ℝ → E} {t₀ M : ℝ}
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (x' t) (Ici t₀) t)
    (hbound : ∀ t ∈ Ici t₀, ‖x' t‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal M) x (Ici t₀) := by
  refine (convex_Ici t₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hderiv fun t ht ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hbound t ht).trans (Real.le_coe_toNNReal M)

/-- A curve satisfying `HasDerivWithinAt x (x' t) (Ici t₀) t` and `‖x' t‖ ≤ M` on `[t₀, ∞)`
(with `0 ≤ M`) is a simple-motion curve with speed bound `M`. -/
theorem isSimpleMotionCurve_of_hasDerivWithinAt_norm_le [NormedSpace ℝ E]
    {x x' : ℝ → E} {t₀ M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (x' t) (Ici t₀) t)
    (hbound : ∀ t ∈ Ici t₀, ‖x' t‖ ≤ M) :
    IsSimpleMotionCurve (x t₀) t₀ M x :=
  (isSimpleMotionCurve_iff_lipschitzOnWith (x t₀) t₀ M x).mpr
    ⟨hM, rfl, lipschitzOnWith_of_hasDerivWithinAt_norm_le hderiv hbound⟩

/-- A pair `(v, x)` is a **Carathéodory control trajectory** starting at `x₀` at time `t₀` with
speed bound `ν` if for every horizon `T ≥ t₀`, `v` is interval-integrable on `[t₀, T]`,
`‖v t‖ ≤ ν` almost everywhere on `[t₀, T]`, and `x t = x₀ + ∫ s in t₀..t, v s` for all
`t ∈ [t₀, T]`. -/
def IsControlTrajectory [NormedSpace ℝ E] (x₀ : E) (t₀ : ℝ) (v : ℝ → E) (ν : ℝ)
    (x : ℝ → E) : Prop :=
  ∀ T, t₀ ≤ T →
    IntervalIntegrable v volume t₀ T ∧
    (∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖v t‖ ≤ ν) ∧
    ∀ t ∈ Icc t₀ T, x t = x₀ + ∫ s in t₀..t, v s

/-- Defining equality for `IsControlTrajectory`. -/
theorem isControlTrajectory_def [NormedSpace ℝ E] (x₀ : E) (t₀ : ℝ) (v : ℝ → E) (ν : ℝ)
    (x : ℝ → E) :
    IsControlTrajectory x₀ t₀ v ν x =
      (∀ T, t₀ ≤ T →
        IntervalIntegrable v volume t₀ T ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖v t‖ ≤ ν) ∧
        ∀ t ∈ Icc t₀ T, x t = x₀ + ∫ s in t₀..t, v s) := rfl

/-- Unfolding equivalence for `IsControlTrajectory`. -/
@[simp, grind =]
theorem isControlTrajectory_iff [NormedSpace ℝ E] (x₀ : E) (t₀ : ℝ) (v : ℝ → E) (ν : ℝ)
    (x : ℝ → E) :
    IsControlTrajectory x₀ t₀ v ν x ↔
      ∀ T, t₀ ≤ T →
        IntervalIntegrable v volume t₀ T ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖v t‖ ≤ ν) ∧
        ∀ t ∈ Icc t₀ T, x t = x₀ + ∫ s in t₀..t, v s := Iff.rfl

namespace IsControlTrajectory

variable [NormedSpace ℝ E] {x₀ : E} {t₀ : ℝ} {v : ℝ → E} {ν : ℝ} {x : ℝ → E}

theorem intervalIntegrable (hx : IsControlTrajectory x₀ t₀ v ν x) {T : ℝ} (hT : t₀ ≤ T) :
    IntervalIntegrable v volume t₀ T := (hx T hT).1

theorem ae_norm_le (hx : IsControlTrajectory x₀ t₀ v ν x) {T : ℝ} (hT : t₀ ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖v t‖ ≤ ν := (hx T hT).2.1

theorem eq_add_intervalIntegral (hx : IsControlTrajectory x₀ t₀ v ν x) {T t : ℝ} (hT : t₀ ≤ T)
    (ht : t ∈ Icc t₀ T) : x t = x₀ + ∫ s in t₀..t, v s := (hx T hT).2.2 t ht

theorem apply_init (hx : IsControlTrajectory x₀ t₀ v ν x) : x t₀ = x₀ := by
  have h := hx.eq_add_intervalIntegral le_rfl (left_mem_Icc.mpr le_rfl)
  simpa only [intervalIntegral.integral_same, add_zero] using h

theorem speed_nonneg (hx : IsControlTrajectory x₀ t₀ v ν x) : 0 ≤ ν := by
  have hne : volume.restrict (Icc t₀ (t₀ + 1)) ≠ 0 := by
    intro h0
    have h1 : volume (Icc t₀ (t₀ + 1)) = 0 := by
      have := congrArg (fun μ : Measure ℝ ↦ μ (Icc t₀ (t₀ + 1))) h0
      simpa only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] using this
    simp [Real.volume_Icc] at h1
  have : NeZero (volume.restrict (Icc t₀ (t₀ + 1))) := ⟨hne⟩
  obtain ⟨_, ht⟩ := (hx.ae_norm_le (by linarith : t₀ ≤ t₀ + 1)).exists
  exact (norm_nonneg _).trans ht

theorem mono_speed (hx : IsControlTrajectory x₀ t₀ v ν x) {ν' : ℝ} (hν : ν ≤ ν') :
    IsControlTrajectory x₀ t₀ v ν' x := fun _ hT ↦
  ⟨hx.intervalIntegrable hT, (hx.ae_norm_le hT).mono fun _ h ↦ h.trans hν,
    fun _ ht ↦ hx.eq_add_intervalIntegral hT ht⟩

/-- Every Carathéodory control trajectory with velocity bounded a.e. by `ν` is `ν`-Lipschitz on
`[t₀, ∞)`. -/
theorem to_lipschitzOnWith (hx : IsControlTrajectory x₀ t₀ v ν x) :
    LipschitzOnWith (Real.toNNReal ν) x (Ici t₀) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  have hT : t₀ ≤ max s t := le_max_of_le_left hs
  have hsI : s ∈ Icc t₀ (max s t) := ⟨hs, le_max_left s t⟩
  have htI : t ∈ Icc t₀ (max s t) := ⟨ht, le_max_right s t⟩
  have hint := hx.intervalIntegrable hT
  have hints : IntervalIntegrable v volume t₀ s :=
    hint.mono_set (by
      rw [uIcc_of_le hs, uIcc_of_le hT]
      exact Icc_subset_Icc_right (le_max_left s t))
  have hintt : IntervalIntegrable v volume t₀ t :=
    hint.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le hT]
      exact Icc_subset_Icc_right (le_max_right s t))
  have hdiff : x t - x s = ∫ u in s..t, v u := by
    rw [hx.eq_add_intervalIntegral hT htI, hx.eq_add_intervalIntegral hT hsI,
      add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hintt hints]
  have hae : ∀ᵐ u, u ∈ uIoc s t → ‖v u‖ ≤ ν := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hx.ae_norm_le hT)] with u hu hmem
    have hsub : uIoc s t ⊆ Icc t₀ (max s t) :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc hsI htI)
    exact hu (hsub hmem)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rw [← hdiff] at hbound
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, norm_sub_rev,
    Real.coe_toNNReal _ hx.speed_nonneg]
  simpa only [abs_sub_comm] using hbound

/-- Every Carathéodory control trajectory with velocity bounded a.e. by `ν` is a simple-motion
curve with speed bound `ν`. -/
theorem to_isSimpleMotionCurve (hx : IsControlTrajectory x₀ t₀ v ν x) :
    IsSimpleMotionCurve x₀ t₀ ν x :=
  (isSimpleMotionCurve_iff_lipschitzOnWith x₀ t₀ ν x).mpr
    ⟨hx.speed_nonneg, hx.apply_init, hx.to_lipschitzOnWith⟩

theorem continuousOn (hx : IsControlTrajectory x₀ t₀ v ν x) : ContinuousOn x (Ici t₀) :=
  hx.to_isSimpleMotionCurve.continuousOn

end IsControlTrajectory

/-- **AC-to-integral characterization of control trajectories** in a real Banach space:
`IsControlTrajectory x₀ t₀ v ν x` holds if and only if `x t₀ = x₀` and on every compact horizon
`[t₀, T]`, `v` is interval-integrable, `x` is absolutely continuous, `HasDerivAt x (v t) t` holds
a.e., and `‖v t‖ ≤ ν` a.e. -/
theorem isControlTrajectory_iff_absolutelyContinuousOnInterval [NormedSpace ℝ E] [CompleteSpace E]
    (x₀ : E) (t₀ : ℝ) (v : ℝ → E) (ν : ℝ) (x : ℝ → E) :
    IsControlTrajectory x₀ t₀ v ν x ↔
      x t₀ = x₀ ∧ ∀ T, t₀ ≤ T →
        IntervalIntegrable v volume t₀ T ∧
        AbsolutelyContinuousOnInterval x t₀ T ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt x (v t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖v t‖ ≤ ν) := by
  constructor
  · intro hx
    refine ⟨hx.apply_init, fun T hT ↦ ?_⟩
    have hv_int := hx.intervalIntegrable hT
    have hv_on : IntegrableOn v (Icc t₀ T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hv_int
    have heq : ∀ t ∈ Icc t₀ T, x t = x t₀ + ∫ s in t₀..t, v s := fun t ht ↦ by
      rw [hx.apply_init]
      exact hx.eq_add_intervalIntegral hT ht
    have hAC :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT hv_on).mpr heq
    exact ⟨hv_int, hAC.1, hAC.2, hx.ae_norm_le hT⟩
  · rintro ⟨hx₀, h⟩ T hT
    rcases h T hT with ⟨hv_int, hAC, hderiv, hbound⟩
    have hv_on : IntegrableOn v (Icc t₀ T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hv_int
    have heq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT hv_on).mp ⟨hAC, hderiv⟩
    exact ⟨hv_int, hbound, fun t ht ↦ by rw [← hx₀]; exact heq t ht⟩

/-- In a finite-dimensional real normed space, every simple-motion curve `x` is realized as a
Carathéodory control trajectory with velocity `v = deriv x`. -/
theorem IsSimpleMotionCurve.exists_isControlTrajectory [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x₀ : E} {t₀ ν : ℝ} {x : ℝ → E} (hx : IsSimpleMotionCurve x₀ t₀ ν x) :
    IsControlTrajectory x₀ t₀ (deriv x) ν x := by
  intro T hT
  have hAC : AbsolutelyContinuousOnInterval x t₀ T := hx.absolutelyContinuousOnInterval hT
  refine ⟨hAC.intervalIntegrable_deriv_of_finiteDimensional, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc, hne]
      with t hdiff hnt htI
    have hmem : t ∈ uIcc t₀ T := by rw [uIcc_of_le hT]; exact htI
    have ht_gt : t₀ < t := lt_of_le_of_ne htI.1 hnt.symm
    have hderiv : HasDerivAt x (deriv x t) t := (hdiff hmem).hasDerivAt
    have htend : Tendsto (fun s ↦ ‖slope x t s‖) (𝓝[≠] t) (𝓝 ‖deriv x t‖) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
    refine le_of_tendsto htend ?_
    have hnhds : Ioi t₀ \ {t} ∈ 𝓝[≠] t :=
      mem_nhdsWithin.mpr ⟨Ioi t₀, isOpen_Ioi, ht_gt, fun _ hu ↦ ⟨hu.1, hu.2⟩⟩
    filter_upwards [hnhds] with s hs
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← div_eq_inv_mul]
    exact div_le_of_le_mul₀ (abs_nonneg _) hx.speed_nonneg
      (hx.norm_sub_le ht_gt.le hs.1.le)
  · intro t ht
    have hsub : uIcc t₀ t ⊆ uIcc t₀ T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    have hftc := (hAC.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
    rw [hftc, hx.apply_init]
    abel

/-- In a finite-dimensional real normed space, `IsSimpleMotionCurve` is equivalent to the
existence of a bounded Carathéodory velocity control realizing `x`. -/
theorem isSimpleMotionCurve_iff_exists_isControlTrajectory [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) (t₀ ν : ℝ) (x : ℝ → E) :
    IsSimpleMotionCurve x₀ t₀ ν x ↔ ∃ v : ℝ → E, IsControlTrajectory x₀ t₀ v ν x :=
  ⟨fun hx ↦ ⟨deriv x, hx.exists_isControlTrajectory⟩,
    fun ⟨_, hv⟩ ↦ hv.to_isSimpleMotionCurve⟩

end Trajectories

/-! ### 2. Straight-Line-Then-Wait Trajectories -/

section StraightLineWait

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical straight-line-then-wait trajectory from `x₀` to `x₁` starting at time `t₀` with
speed `ν`. For `t ∈ [t₀, t₀ + ‖x₁ - x₀‖ / ν]` it interpolates linearly from `x₀` to `x₁` at
speed `ν`, and for `t ≥ t₀ + ‖x₁ - x₀‖ / ν` it remains stationary at `x₁`. -/
noncomputable def straightLineWait (x₀ x₁ : E) (t₀ ν t : ℝ) : E :=
  x₀ + min 1 (max 0 ((t - t₀) / (‖x₁ - x₀‖ / ν))) • (x₁ - x₀)

/-- Defining equality for `straightLineWait`. -/
theorem straightLineWait_def (x₀ x₁ : E) (t₀ ν t : ℝ) :
    straightLineWait x₀ x₁ t₀ ν t =
      x₀ + min 1 (max 0 ((t - t₀) / (‖x₁ - x₀‖ / ν))) • (x₁ - x₀) := rfl

/-- Piecewise-constant velocity control generating `straightLineWait x₀ x₁ t₀ ν`. -/
noncomputable def straightLineWaitVel (x₀ x₁ : E) (t₀ ν t : ℝ) : E :=
  if t ∈ Ico t₀ (t₀ + ‖x₁ - x₀‖ / ν) then
    (ν * ‖x₁ - x₀‖⁻¹) • (x₁ - x₀)
  else 0

/-- Defining equality for `straightLineWaitVel`. -/
theorem straightLineWaitVel_def (x₀ x₁ : E) (t₀ ν t : ℝ) :
    straightLineWaitVel x₀ x₁ t₀ ν t =
      if t ∈ Ico t₀ (t₀ + ‖x₁ - x₀‖ / ν) then
        (ν * ‖x₁ - x₀‖⁻¹) • (x₁ - x₀)
      else 0 := rfl

theorem straightLineWait_of_le (x₀ x₁ : E) (t₀ : ℝ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : t ≤ t₀) :
    straightLineWait x₀ x₁ t₀ ν t = x₀ := by
  rw [straightLineWait_def]
  have hdiv : (t - t₀) / (‖x₁ - x₀‖ / ν) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (div_nonneg (norm_nonneg _) hν)
  simp [max_eq_left hdiv]

@[simp]
theorem straightLineWait_init (x₀ x₁ : E) (t₀ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    straightLineWait x₀ x₁ t₀ ν t₀ = x₀ :=
  straightLineWait_of_le x₀ x₁ t₀ hν le_rfl

theorem straightLineWait_of_mem_Icc {x₀ x₁ : E} {t₀ ν t : ℝ} (hν : 0 < ν) (hne : x₁ ≠ x₀)
    (ht : t ∈ Icc t₀ (t₀ + ‖x₁ - x₀‖ / ν)) :
    straightLineWait x₀ x₁ t₀ ν t =
      x₀ + ((t - t₀) / (‖x₁ - x₀‖ / ν)) • (x₁ - x₀) := by
  have hT : 0 < ‖x₁ - x₀‖ / ν := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hν
  have h0 : 0 ≤ (t - t₀) / (‖x₁ - x₀‖ / ν) := div_nonneg (sub_nonneg.mpr ht.1) hT.le
  have h1 : (t - t₀) / (‖x₁ - x₀‖ / ν) ≤ 1 :=
    (div_le_one hT).mpr (sub_le_iff_le_add'.mpr ht.2)
  rw [straightLineWait_def, max_eq_right h0, min_eq_right h1]

theorem straightLineWait_of_ge (x₀ : E) {x₁ : E} {t₀ ν t : ℝ} (hν : 0 < ν)
    (ht : t₀ + ‖x₁ - x₀‖ / ν ≤ t) :
    straightLineWait x₀ x₁ t₀ ν t = x₁ := by
  by_cases hne : x₁ = x₀
  · subst hne; simp [straightLineWait_def]
  have hT : 0 < ‖x₁ - x₀‖ / ν := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hν
  have h1 : 1 ≤ (t - t₀) / (‖x₁ - x₀‖ / ν) :=
    (one_le_div hT).mpr (le_sub_left_of_add_le ht)
  rw [straightLineWait_def, max_eq_right (zero_le_one.trans h1), min_eq_left h1, one_smul]
  abel

theorem straightLineWait_at_arrival (x₀ x₁ : E) {t₀ ν : ℝ} (hν : 0 < ν) :
    straightLineWait x₀ x₁ t₀ ν (t₀ + ‖x₁ - x₀‖ / ν) = x₁ :=
  straightLineWait_of_ge x₀ hν le_rfl

theorem norm_straightLineWaitVel_le (x₀ x₁ : E) (t₀ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) :
    ‖straightLineWaitVel x₀ x₁ t₀ ν t‖ ≤ ν := by
  rw [straightLineWaitVel_def]
  split_ifs with ht
  · have hT : 0 < ‖x₁ - x₀‖ / ν := by linarith [ht.1, ht.2]
    have hnorm : ‖x₁ - x₀‖ ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hT
      exact lt_irrefl 0 hT
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hν (inv_nonneg.mpr (norm_nonneg _))),
      mul_assoc, inv_mul_cancel₀ hnorm, mul_one]
  · simpa only [norm_zero] using hν

theorem lipschitzWith_straightLineWait (x₀ x₁ : E) (t₀ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    LipschitzWith (Real.toNNReal ν) (straightLineWait x₀ x₁ t₀ ν) := by
  refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hν]
  by_cases hnorm : ‖x₁ - x₀‖ = 0
  · have heq : x₁ - x₀ = 0 := norm_eq_zero.mp hnorm
    simp only [straightLineWait_def, heq, smul_zero, sub_self, norm_zero]
    exact mul_nonneg hν (abs_nonneg _)
  have hnorm_pos : 0 < ‖x₁ - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
  by_cases hν0 : ν = 0
  · subst hν0
    simp only [straightLineWait_def, div_zero, max_self, sub_self, norm_zero, zero_mul, le_rfl]
  have hν_pos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
  let T := ‖x₁ - x₀‖ / ν
  have hT_pos : 0 < T := div_pos hnorm_pos hν_pos
  let α : ℝ → ℝ := fun r ↦ min 1 (max 0 ((r - t₀) / T))
  have h1 : |α t - α s| ≤ |max 0 ((t - t₀) / T) - max 0 ((s - t₀) / T)| := by
    have h := (LipschitzWith.id.const_min 1).dist_le_mul (max 0 ((t - t₀) / T))
      (max 0 ((s - t₀) / T))
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using h
  have h2 : |max 0 ((t - t₀) / T) - max 0 ((s - t₀) / T)| ≤ |(t - t₀) / T - (s - t₀) / T| := by
    have h := (LipschitzWith.id.const_max 0).dist_le_mul ((t - t₀) / T) ((s - t₀) / T)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using h
  have h3 : |(t - t₀) / T - (s - t₀) / T| = T⁻¹ * |t - s| := by
    rw [show (t - t₀) / T - (s - t₀) / T = (t - s) / T by ring, abs_div, abs_of_pos hT_pos,
      div_eq_inv_mul]
  have hα_bound : |α t - α s| ≤ T⁻¹ * |t - s| := h1.trans (h2.trans_eq h3)
  calc ‖straightLineWait x₀ x₁ t₀ ν t - straightLineWait x₀ x₁ t₀ ν s‖
      = ‖(α t - α s) • (x₁ - x₀)‖ := by
        simp only [straightLineWait_def, α, T, sub_smul]
        abel_nf
    _ = |α t - α s| * ‖x₁ - x₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (T⁻¹ * |t - s|) * ‖x₁ - x₀‖ := mul_le_mul_of_nonneg_right hα_bound (norm_nonneg _)
    _ = ν * |t - s| := by
        dsimp only [T]
        field_simp [hnorm_pos.ne', hν_pos.ne']

theorem isSimpleMotionCurve_straightLineWait (x₀ x₁ : E) (t₀ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    IsSimpleMotionCurve x₀ t₀ ν (straightLineWait x₀ x₁ t₀ ν) :=
  (isSimpleMotionCurve_iff_lipschitzOnWith x₀ t₀ ν _).mpr
    ⟨hν, straightLineWait_init x₀ x₁ t₀ hν,
      (lipschitzWith_straightLineWait x₀ x₁ t₀ hν).lipschitzOnWith⟩

theorem hasDerivAt_straightLineWait_Ioo {x₀ x₁ : E} {t₀ ν t : ℝ} (hν : 0 < ν) (hne : x₁ ≠ x₀)
    (ht : t ∈ Ioo t₀ (t₀ + ‖x₁ - x₀‖ / ν)) :
    HasDerivAt (straightLineWait x₀ x₁ t₀ ν) ((ν * ‖x₁ - x₀‖⁻¹) • (x₁ - x₀)) t := by
  have hT : 0 < ‖x₁ - x₀‖ / ν := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hν
  have hlin : HasDerivAt (fun r ↦ x₀ + ((r - t₀) / (‖x₁ - x₀‖ / ν)) • (x₁ - x₀))
      ((ν * ‖x₁ - x₀‖⁻¹) • (x₁ - x₀)) t := by
    have hd : HasDerivAt (fun r ↦ (r - t₀) / (‖x₁ - x₀‖ / ν)) (‖x₁ - x₀‖ / ν)⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).div_const (‖x₁ - x₀‖ / ν)
    have hsmul := (hd.smul_const (x₁ - x₀)).const_add x₀
    convert hsmul using 2
    rw [inv_div, div_eq_mul_inv]
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact straightLineWait_of_mem_Icc hν hne (Ioo_subset_Icc_self hr)

/-- `straightLineWait x₀ x₁ t₀ ν` is a Carathéodory control trajectory generated by the explicit
piecewise-constant velocity `straightLineWaitVel x₀ x₁ t₀ ν`. -/
theorem isControlTrajectory_straightLineWait [CompleteSpace E] (x₀ x₁ : E) (t₀ : ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) :
    IsControlTrajectory x₀ t₀ (straightLineWaitVel x₀ x₁ t₀ ν) ν
      (straightLineWait x₀ x₁ t₀ ν) := by
  let T_tr : ℝ := ‖x₁ - x₀‖ / ν
  let v₀ : E := (ν * ‖x₁ - x₀‖⁻¹) • (x₁ - x₀)
  have hv_eq : straightLineWaitVel x₀ x₁ t₀ ν =
      (Ico t₀ (t₀ + T_tr)).indicator (fun _ ↦ v₀) := by
    ext t
    simp only [straightLineWaitVel_def, Set.indicator_apply, T_tr, v₀]
  intro T hT
  have hv_int : IntervalIntegrable (straightLineWaitVel x₀ x₁ t₀ ν) volume t₀ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT, hv_eq]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico
  refine ⟨hv_int, Eventually.of_forall fun t ↦ norm_straightLineWaitVel_le x₀ x₁ t₀ hν t, ?_⟩
  intro t ht
  by_cases hT0 : T_tr ≤ 0
  · have h_empty : Ico t₀ (t₀ + T_tr) = ∅ := Ico_eq_empty (by linarith)
    have hvel0 : straightLineWaitVel x₀ x₁ t₀ ν = 0 := by
      rw [hv_eq, h_empty, Set.indicator_empty]; rfl
    simp only [hvel0, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
    rcases hν.eq_or_lt with rfl | hν_pos
    · simp [straightLineWait_def]
    · have hnorm0 : ‖x₁ - x₀‖ = 0 := by
        have h0le : 0 ≤ T_tr := div_nonneg (norm_nonneg _) hν
        have hTeq : ‖x₁ - x₀‖ / ν = 0 := le_antisymm hT0 h0le
        exact (div_eq_zero_iff.mp hTeq).resolve_right hν_pos.ne'
      have hx10 : x₁ = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      subst hx10; simp [straightLineWait_def]
  have hT_pos : 0 < T_tr := lt_of_not_ge hT0
  have hν_pos : 0 < ν := by
    by_contra hle
    have : ν = 0 := le_antisymm (not_lt.mp hle) hν
    simp [T_tr, this] at hT_pos
  have hnorm_ne : ‖x₁ - x₀‖ ≠ 0 := by
    intro h0
    simp [T_tr, h0] at hT_pos
  have hne : x₁ ≠ x₀ := fun h ↦ hnorm_ne (by simp [h])
  have hint_seg : ∀ u, t₀ ≤ u → u ≤ t₀ + T_tr →
      ∫ s in t₀..u, straightLineWaitVel x₀ x₁ t₀ ν s = (u - t₀) • v₀ := by
    intro u hu0 hu1
    have hcongr : ∀ᵐ s ∂volume, s ∈ uIoc t₀ u → straightLineWaitVel x₀ x₁ t₀ ν s = v₀ := by
      filter_upwards [volume.ae_ne (t₀ + T_tr)] with s hs hmem
      rw [uIoc_of_le hu0] at hmem
      have hmem' : s ∈ Ico t₀ (t₀ + T_tr) := ⟨hmem.1.le, lt_of_le_of_ne (hmem.2.trans hu1) hs⟩
      rw [straightLineWaitVel_def]
      split_ifs with hif
      · rfl
      · exact absurd hmem' hif
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
  rcases le_total t (t₀ + T_tr) with hle | hge
  · rw [hint_seg t ht.1 hle, straightLineWait_of_mem_Icc hν_pos hne ⟨ht.1, hle⟩]
    dsimp only [v₀, T_tr]
    rw [smul_smul]
    congr 2
    field_simp [hnorm_ne, hν_pos.ne']
  · have hsplit :
        (∫ s in t₀..t, straightLineWaitVel x₀ x₁ t₀ ν s) =
          (∫ s in t₀..(t₀ + T_tr), straightLineWaitVel x₀ x₁ t₀ ν s) +
            ∫ s in (t₀ + T_tr)..t, straightLineWaitVel x₀ x₁ t₀ ν s := by
      have h1 : IntervalIntegrable (straightLineWaitVel x₀ x₁ t₀ ν) volume t₀ (t₀ + T_tr) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), hv_eq]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico
      have h2 : IntervalIntegrable (straightLineWaitVel x₀ x₁ t₀ ν) volume (t₀ + T_tr) t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hge, hv_eq]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have htail : ∫ s in (t₀ + T_tr)..t, straightLineWaitVel x₀ x₁ t₀ ν s = 0 := by
      have hcongr : ∀ᵐ s ∂volume, s ∈ uIoc (t₀ + T_tr) t →
          straightLineWaitVel x₀ x₁ t₀ ν s = 0 := by
        filter_upwards with s hs
        rw [uIoc_of_le hge] at hs
        rw [straightLineWaitVel_def]
        split_ifs with hmem
        · exact absurd hmem.2 (not_lt_of_ge hs.1.le)
        · rfl
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    rw [hsplit, htail, add_zero, hint_seg (t₀ + T_tr) (by linarith) le_rfl,
      straightLineWait_of_ge x₀ hν_pos hge]
    have hfull : (t₀ + T_tr - t₀) • v₀ = x₁ - x₀ := by
      dsimp only [v₀, T_tr]
      rw [add_sub_cancel_left, smul_smul]
      have hcoef : (‖x₁ - x₀‖ / ν) * (ν * ‖x₁ - x₀‖⁻¹) = 1 := by
        field_simp [hnorm_ne, hν_pos.ne']
      rw [hcoef, one_smul]
    rw [hfull]
    abel

end StraightLineWait

/-! ### 3. Unit-Vector Normalization Regularity and Lipschitz Compositions -/

section UnitVec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized direction vector `‖u‖⁻¹ • u` (evaluating to `0` at `u = 0`). -/
noncomputable def unitVec (u : E) : E := ‖u‖⁻¹ • u

/-- Defining equality for `unitVec`. -/
theorem unitVec_def (u : E) : unitVec u = ‖u‖⁻¹ • u := rfl

@[simp]
theorem unitVec_zero : unitVec (0 : E) = 0 := by
  simp [unitVec_def]

theorem norm_unitVec {u : E} (hu : u ≠ 0) : ‖unitVec u‖ = 1 := by
  rw [unitVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem norm_unitVec_le_one (u : E) : ‖unitVec u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (norm_unitVec hu).le

/-- Elementary Lipschitz estimate for the unit-vector map off `0`:
for `u ≠ 0` and any `v : E`, `‖unitVec u - unitVec v‖ ≤ 2 * ‖u‖⁻¹ * ‖u - v‖`. -/
theorem norm_unitVec_sub_unitVec_le {u : E} (hu : u ≠ 0) (v : E) :
    ‖unitVec u - unitVec v‖ ≤ 2 * ‖u‖⁻¹ * ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_cases hv : v = 0
  · subst hv
    rw [unitVec_zero, sub_zero, sub_zero, norm_unitVec hu, mul_assoc, inv_mul_cancel₀ hu_pos.ne',
      mul_one]
    norm_num
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hid : unitVec u - unitVec v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    simp only [unitVec_def, smul_sub, sub_smul]
    abel
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ = ‖u‖⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hu_pos.le)]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖u‖⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hu_pos.ne' hv_pos.ne', abs_div,
      abs_of_pos (mul_pos hu_pos hv_pos)]
    calc |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖
        = |‖u‖ - ‖v‖| * ‖u‖⁻¹ := by
          rw [abs_sub_comm]
          field_simp [hu_pos.ne', hv_pos.ne']
      _ ≤ ‖u - v‖ * ‖u‖⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) (inv_nonneg.mpr hu_pos.le)
      _ = ‖u‖⁻¹ * ‖u - v‖ := mul_comm _ _
  calc ‖unitVec u - unitVec v‖
      = ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by rw [hid]
    _ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * ‖u - v‖ := add_le_add h1.le h2
    _ = 2 * ‖u‖⁻¹ * ‖u - v‖ := by ring

/-- Symmetric version of `norm_unitVec_sub_unitVec_le` for `u ≠ 0` and `v ≠ 0`:
`‖unitVec u - unitVec v‖ ≤ (2 / min ‖u‖ ‖v‖) * ‖u - v‖`. -/
theorem norm_unitVec_sub_unitVec_le_min {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖unitVec u - unitVec v‖ ≤ 2 / min ‖u‖ ‖v‖ * ‖u - v‖ := by
  have hmin : 0 < min ‖u‖ ‖v‖ := lt_min (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  refine (norm_unitVec_sub_unitVec_le hu v).trans ?_
  rw [div_eq_mul_inv]
  gcongr
  exact min_le_left _ _

/-- Explicit Lipschitz constant for `unitVec` on any subset bounded away from `0` by `r > 0`. -/
theorem lipschitzOnWith_unitVec_of_norm_ge {s : Set E} {r : ℝ} (hr : 0 < r)
    (hnorm : ∀ u ∈ s, r ≤ ‖u‖) :
    LipschitzOnWith (Real.toNNReal (2 / r)) unitVec s := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  have hu_pos : 0 < ‖u‖ := hr.trans_le (hnorm u hu)
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  have hle : 2 * ‖u‖⁻¹ ≤ 2 / r := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (hnorm u hu)) (by norm_num)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact (norm_unitVec_sub_unitVec_le hu_ne v).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- `unitVec : u ↦ ‖u‖⁻¹ • u` is locally Lipschitz on `{u : E | u ≠ 0}`. -/
theorem locallyLipschitzOn_unitVec : LocallyLipschitzOn {u : E | u ≠ 0} unitVec := by
  intro x hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ / 2 := half_pos hx_pos
  refine ⟨Real.toNNReal (2 / (‖x‖ / 2)), Metric.ball x (‖x‖ / 2),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr),
    lipschitzOnWith_unitVec_of_norm_ge hr fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
  have := norm_sub_norm_le x y
  linarith

/-- Explicit form of `locallyLipschitzOn_unitVec` for `fun u ↦ ‖u‖⁻¹ • u`. -/
theorem locallyLipschitzOn_inv_norm_smul :
    LocallyLipschitzOn {u : E | u ≠ 0} (fun u : E ↦ ‖u‖⁻¹ • u) :=
  locallyLipschitzOn_unitVec

/-- `unitVec` is continuous on `{u : E | u ≠ 0}`. -/
theorem continuousOn_unitVec : ContinuousOn unitVec {u : E | u ≠ 0} :=
  locallyLipschitzOn_unitVec.continuousOn

/-- `unitVec` is continuous at every nonzero vector `u ≠ 0`. -/
theorem continuousAt_unitVec {u : E} (hu : u ≠ 0) : ContinuousAt unitVec u :=
  continuousOn_unitVec.continuousAt (isOpen_ne.mem_nhds hu)

end UnitVec

section Compositions

variable {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]

/-- Composition of locally Lipschitz maps on subsets. -/
theorem locallyLipschitzOn_comp {s : Set α} {t : Set β} {f : α → β} {g : β → γ}
    (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (hm : MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨Kg, ug, hug_nhds, hg_lip⟩ := hg (hm hx)
  obtain ⟨Kf, uf, huf_nhds, hf_lip⟩ := hf hx
  have hcont : ContinuousWithinAt f s x := hf.continuousOn x hx
  have hf_pre : f ⁻¹' ug ∈ 𝓝[s] x :=
    hcont.preimage_mem_nhdsWithin' (nhdsWithin_mono _ hm.image_subset hug_nhds)
  refine ⟨Kg * Kf, uf ∩ (f ⁻¹' ug), Filter.inter_mem huf_nhds hf_pre, ?_⟩
  exact (hg_lip.mono (by simp)).comp (hf_lip.mono inter_subset_left) (fun _ hy ↦ hy.2)

/-- Composing a locally Lipschitz trajectory/map `γ` avoiding `0` with `unitVec` yields a locally
Lipschitz map. -/
theorem locallyLipschitzOn_unitVec_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} {γ : α → E} (hγ : LocallyLipschitzOn s γ) (hne : ∀ a ∈ s, γ a ≠ 0) :
    LocallyLipschitzOn s (fun a ↦ unitVec (γ a)) :=
  locallyLipschitzOn_comp locallyLipschitzOn_unitVec hγ fun a ha ↦ hne a ha

/-- Composing a `L`-Lipschitz trajectory/map `γ` satisfying `r ≤ ‖γ a‖` (`0 < r`) on `s` with
`unitVec` yields a `(2 / r) * L`-Lipschitz map on `s`. -/
theorem lipschitzOnWith_unitVec_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} {γ : α → E} {L : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hγ : LipschitzOnWith L γ s) (hnorm : ∀ a ∈ s, r ≤ ‖γ a‖) :
    LipschitzOnWith (Real.toNNReal (2 / r) * L) (fun a ↦ unitVec (γ a)) s :=
  (lipschitzOnWith_unitVec_of_norm_ge (s := {u : E | r ≤ ‖u‖}) hr fun _ hu ↦ hu).comp
    hγ (fun a ha ↦ hnorm a ha)

end Compositions

end Papers.arxiv_2111_09205

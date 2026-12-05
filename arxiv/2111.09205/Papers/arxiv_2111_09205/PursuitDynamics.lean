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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2111_09205.Apollonius
public import Papers.arxiv_2111_09205.Kinematics

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Closed-Loop Pursuit Dynamics, Finite-Time Capture, and Theorem 1

This module develops the closed-loop pursuit feedback policy, well-posedness and finite-time
exit analysis via Lyapunov exponential growth and the Compact-Exit Theorem, and Theorem 1
(together with Remark 2) from `arXiv:2111.09205` (Section 2) in any real Hilbert space `E`:

1. **Closed-loop feedback law and solution predicate**:
   `pursuitFeedbackLaw ν xE₀ xP₀ δ xE xP = unitVec (zPursuer ν x_C R_C xE xP)` and
   `IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture`, together with `pursuitLawVel` and the
   realization `IsClosedLoopPursuitSol.isControlTrajectory`.
2. **Fréchet derivative and Lyapunov Grönwall lower bound**:
   Exact Fréchet derivative of `lyapG ν xC RC (xE, xP) = lyapV ν xC RC xE xP` away from capture
   (`hasFDerivAt_lyapG`), right-Dini differential inequality along any `ν`-simple-motion evader
   curve and pursuit ODE trajectory, nonvanishing of `dMin`, and exponential growth
   `δ ^ 2 * Real.exp (ν * (t - t₀) / ((1 + ν) * R_C)) ≤ lyapV(t)`.
3. **Augmented ODE well-posedness and finite-time capture**:
   Local Lipschitz continuity of the augmented autonomous field on the non-capture / non-singular
   open domain `Ω ⊆ ℝ × E`, impossibility of global `[0, ∞)` existence in `Ω`, finite-time
   compact exit (`ODE.exists_globalForwardODESol_or_compact_exit`), limit convergence at `T_max⁻`,
   and capture `xP tCapture = xE tCapture` within `t₀ + 2 * (1 + ν⁻¹) * R_C * log (R_C / δ)`
   (`theorem_pursuer_strategy`, `theorem_pursuer_strategy_of_control`, and
   `theorem_pursuer_strategy_of_le_speed`).

## Main declarations

* `Papers.arxiv_2111_09205.pursuitFeedbackLaw`, `IsClosedLoopPursuitSol`, `pursuitLawVel`
* `Papers.arxiv_2111_09205.lyapG`, `lyapDF`, `hasFDerivAt_lyapG`,
  `lyapV_exp_lower_bound_of_sol`
* `Papers.arxiv_2111_09205.theorem_pursuer_strategy`,
  `theorem_pursuer_strategy_of_control`, `theorem_pursuer_strategy_of_le_speed`

## Source correspondence

* `Sections/Main_result.tex`: Theorem 1
  (``) and Remark 2 (``).
  (Degenerate base cases, Lemma 1, Remark 1, Corollary 2, and the repaired Corollary 1 with its
  counterexample witness live in `Papers.arxiv_2111_09205.PursuitCorollaries`.)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09205

/-! ### 1. Closed-Loop Pursuit Feedback Law and Solution Predicate -/

section FeedbackDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-loop pursuit feedback velocity `v_P = \hat{z}_P = unitVec (zPursuer ν x_C R_C xE xP)`
anchored at the initial state `(xE₀, xP₀)` and capture radius inflation `δ`. -/
def pursuitFeedbackLaw (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) (xE xP : E) : E :=
  unitVec (zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP)

/-- Defining equality for `pursuitFeedbackLaw`. -/
theorem pursuitFeedbackLaw_def (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) (xE xP : E) :
    pursuitFeedbackLaw ν xE₀ xP₀ δ xE xP =
      unitVec (zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP) :=
  rfl

/-- The feedback law has norm at most `1` everywhere. -/
theorem norm_pursuitFeedbackLaw_le_one (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) (xE xP : E) :
    ‖pursuitFeedbackLaw ν xE₀ xP₀ δ xE xP‖ ≤ 1 :=
  norm_unitVec_le_one _

/-- The feedback law has unit norm wherever `z_P ≠ 0`. -/
theorem norm_pursuitFeedbackLaw {ν : ℝ} {xE₀ xP₀ : E} {δ : ℝ} {xE xP : E}
    (hz : zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP ≠ 0) :
    ‖pursuitFeedbackLaw ν xE₀ xP₀ δ xE xP‖ = 1 :=
  norm_unitVec hz

/-- At `ν = 0`, `z_P = (‖xE₀ - xP₀‖ + δ) • r̂`, so `pursuitFeedbackLaw 0` points directly from
`xP` toward `xE` whenever `‖xE₀ - xP₀‖ + δ > 0`. -/
theorem pursuitFeedbackLaw_zero {xE₀ xP₀ : E} {δ : ℝ} (hδ : 0 < δ) (xE xP : E) :
    pursuitFeedbackLaw 0 xE₀ xP₀ δ xE xP = unitVec (xE - xP) := by
  rw [pursuitFeedbackLaw_def, zPursuer_eq, zero_smul, add_zero, captureRadius_def, apRadius_zero,
    zero_add, apRadius_zero, sub_zero]
  by_cases h : xE - xP = 0
  · simp [h]
  · rw [unitVec_def, norm_smul_of_nonneg hδ.le, norm_unitVec h, mul_one,
      smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]

/-- Predicate characterizing a **closed-loop pursuit-capture trajectory** `(xP, tCapture)` solving
the feedback ODE `ẋ_P = pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)` on `[t₀, tCapture)` against
an evader trajectory `xE`:
1. `t₀ ≤ tCapture`,
2. `IsSimpleMotionCurve xP₀ t₀ 1 xP` (so `xP t₀ = xP₀` and `xP` has speed at most `1` on `[t₀, ∞)`),
3. `HasDerivWithinAt xP (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ico t₀ tCapture) t` for
   all `t ∈ [t₀, tCapture)`,
4. `xP tCapture = xE tCapture` (capture at `tCapture`),
5. `xP t ≠ xE t` and `zPursuer ν x_C R_C (xE t) (xP t) ≠ 0` for all `t ∈ [t₀, tCapture)`. -/
def IsClosedLoopPursuitSol (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE xP : ℝ → E) (tCapture : ℝ) : Prop :=
  t₀ ≤ tCapture ∧
  IsSimpleMotionCurve xP₀ t₀ 1 xP ∧
  (∀ t ∈ Ico t₀ tCapture,
    HasDerivWithinAt xP (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ico t₀ tCapture) t) ∧
  xP tCapture = xE tCapture ∧
  (∀ t ∈ Ico t₀ tCapture,
    xP t ≠ xE t ∧
      zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (xE t) (xP t) ≠ 0)

/-- Defining equality for `IsClosedLoopPursuitSol`. -/
theorem isClosedLoopPursuitSol_def (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE xP : ℝ → E) (tCapture : ℝ) :
    IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture =
      (t₀ ≤ tCapture ∧
      IsSimpleMotionCurve xP₀ t₀ 1 xP ∧
      (∀ t ∈ Ico t₀ tCapture,
        HasDerivWithinAt xP (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t))
          (Ico t₀ tCapture) t) ∧
      xP tCapture = xE tCapture ∧
      (∀ t ∈ Ico t₀ tCapture,
        xP t ≠ xE t ∧
          zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
            (xE t) (xP t) ≠ 0)) :=
  rfl

/-- Unfolding equivalence for `IsClosedLoopPursuitSol`. -/
@[simp, grind =]
theorem isClosedLoopPursuitSol_iff (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE xP : ℝ → E) (tCapture : ℝ) :
    IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ↔
      t₀ ≤ tCapture ∧
      IsSimpleMotionCurve xP₀ t₀ 1 xP ∧
      (∀ t ∈ Ico t₀ tCapture,
        HasDerivWithinAt xP (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t))
          (Ico t₀ tCapture) t) ∧
      xP tCapture = xE tCapture ∧
      (∀ t ∈ Ico t₀ tCapture,
        xP t ≠ xE t ∧
          zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
            (xE t) (xP t) ≠ 0) :=
  Iff.rfl

namespace IsClosedLoopPursuitSol

variable {ν t₀ δ : ℝ} {xE₀ xP₀ : E} {xE xP : ℝ → E} {tCapture : ℝ}

theorem le_capture (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) : t₀ ≤ tCapture :=
  h.1

theorem simpleMotion (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) :
    IsSimpleMotionCurve xP₀ t₀ 1 xP :=
  h.2.1

theorem apply_init (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) : xP t₀ = xP₀ :=
  h.2.1.apply_init

theorem hasDerivWithinAt (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) {t : ℝ}
    (ht : t ∈ Ico t₀ tCapture) :
    HasDerivWithinAt xP (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ico t₀ tCapture) t :=
  h.2.2.1 t ht

theorem hasDerivWithinAt_Ici (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) {t : ℝ}
    (ht : t ∈ Ico t₀ tCapture) :
    HasDerivWithinAt xP (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ici t) t :=
  ((h.hasDerivWithinAt ht).mono (Ico_subset_Ico_left ht.1)).mono_of_mem_nhdsWithin <|
    mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨hs.1, hs.2⟩

theorem capture (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) :
    xP tCapture = xE tCapture :=
  h.2.2.2.1

theorem ne_of_mem_Ico (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) {t : ℝ}
    (ht : t ∈ Ico t₀ tCapture) : xP t ≠ xE t :=
  (h.2.2.2.2 t ht).1

theorem zPursuer_ne_zero (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) {t : ℝ}
    (ht : t ∈ Ico t₀ tCapture) :
    zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (xE t) (xP t) ≠ 0 :=
  (h.2.2.2.2 t ht).2

theorem continuousOn (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) :
    ContinuousOn xP (Ici t₀) :=
  h.simpleMotion.continuousOn

end IsClosedLoopPursuitSol

/-- Explicit velocity control realizing a closed-loop pursuit trajectory up to capture time
`tCapture` (and `0` after capture): equals `pursuitFeedbackLaw ... (xE t) (xP t)` on
`[t₀, tCapture)` and `0` elsewhere. -/
def pursuitLawVel (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE xP : ℝ → E) (tCapture t : ℝ) : E :=
  if t ∈ Ico t₀ tCapture then pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t) else 0

/-- Defining equality for `pursuitLawVel`. -/
theorem pursuitLawVel_def (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE xP : ℝ → E) (tCapture t : ℝ) :
    pursuitLawVel ν t₀ δ xE₀ xP₀ xE xP tCapture t =
      if t ∈ Ico t₀ tCapture then pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t) else 0 :=
  rfl

theorem norm_pursuitLawVel_le_one (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE xP : ℝ → E) (tCapture t : ℝ) :
    ‖pursuitLawVel ν t₀ δ xE₀ xP₀ xE xP tCapture t‖ ≤ 1 := by
  rw [pursuitLawVel_def]
  split_ifs
  · exact norm_pursuitFeedbackLaw_le_one _ _ _ _ _ _
  · simp

/-- If `xE` is continuous on `[t₀, ∞)` and `(xP, tCapture)` is a closed-loop pursuit solution
that stays constant (`xP t = xP tCapture`) after `tCapture`, then `xP` is a Carathéodory
control trajectory (`IsControlTrajectory`) with velocity `pursuitLawVel`. -/
theorem IsClosedLoopPursuitSol.isControlTrajectory [CompleteSpace E]
    {ν t₀ δ : ℝ} {xE₀ xP₀ : E} {xE xP : ℝ → E} {tCapture : ℝ}
    (h : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture)
    (hxE_cont : ContinuousOn xE (Ici t₀))
    (hstay : ∀ t, tCapture ≤ t → xP t = xP tCapture) :
    IsControlTrajectory xP₀ t₀ (pursuitLawVel ν t₀ δ xE₀ xP₀ xE xP tCapture) 1 xP := by
  let vP : ℝ → E := pursuitLawVel ν t₀ δ xE₀ xP₀ xE xP tCapture
  have hvP_cont : ContinuousOn vP (Ico t₀ tCapture) := by
    refine ContinuousOn.congr (f := fun t ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t))
      (fun t ht ↦ ?_) (fun t ht ↦ ite_eq_left ht)
    have hcont_pair : ContinuousWithinAt (fun s ↦ (xE s, xP s)) (Ico t₀ tCapture) t :=
      (hxE_cont.mono Ico_subset_Ici_self t ht).prodMk
        (h.continuousOn.mono Ico_subset_Ici_self t ht)
    have hlaw : ContinuousAt
        (fun q : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2) (xE t, xP t) :=
      continuousAt_pursuitLaw ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
        (h.ne_of_mem_Ico ht).symm (h.zPursuer_ne_zero ht)
    exact ContinuousWithinAt.comp
      (f := fun s ↦ (xE s, xP s)) (g := fun q : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2)
      hlaw.continuousWithinAt hcont_pair (mapsTo_univ _ _)
  have hint_pre : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ tCapture → IntervalIntegrable vP volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
    have hcont_oo : ContinuousOn vP (Ioo a b) :=
      hvP_cont.mono (fun s hs ↦ ⟨ha.trans hs.1.le, hs.2.trans_le hb⟩)
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (hcont_oo.aestronglyMeasurable measurableSet_Ioo) 1 ?_
    exact Eventually.of_forall fun s ↦ norm_pursuitLawVel_le_one ν t₀ δ xE₀ xP₀ xE xP tCapture s
  have hint_post : ∀ a b, tCapture ≤ a → a ≤ b → IntervalIntegrable vP volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have h0 : IntegrableOn (fun _ : ℝ ↦ (0 : E)) (Ioc a b) volume :=
      (integrableOn_zero (μ := volume)).mono_set (subset_univ _)
    refine h0.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have hnot : ¬ (s ∈ Ico t₀ tCapture) := fun hm ↦ absurd (ha.trans_lt hs.1) (not_lt.mpr hm.2.le)
    simp only [vP, pursuitLawVel_def, ite_eq_right hnot]
  have hseg_pre : ∀ t, t₀ ≤ t → t ≤ tCapture → xP t = xP₀ + ∫ s in t₀..t, vP s := by
    intro t ht0 htt
    have hint : IntervalIntegrable vP volume t₀ t := hint_pre t₀ t le_rfl ht0 htt
    have hftc : ∫ s in t₀..t, vP s = xP t - xP t₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 ?_ (fun s hs ↦ ?_) hint
      · exact h.continuousOn.mono Icc_subset_Ici_self
      · have hs_ico : s ∈ Ico t₀ tCapture := ⟨hs.1.le, hs.2.trans_le htt⟩
        have hd := h.hasDerivWithinAt_Ici hs_ico
        have hioi : HasDerivWithinAt xP (vP s) (Ioi s) s := by
          rw [show vP s = pursuitFeedbackLaw ν xE₀ xP₀ δ (xE s) (xP s) from ite_eq_left hs_ico]
          exact hd.mono Ioi_subset_Ici_self
        exact hioi
    rw [hftc, h.apply_init, add_sub_cancel]
  intro T hT
  have hintT : IntervalIntegrable vP volume t₀ T := by
    rcases le_total T tCapture with hTc | hTc
    · exact hint_pre t₀ T le_rfl hT hTc
    · exact (hint_pre t₀ tCapture le_rfl h.le_capture le_rfl).trans
        (hint_post tCapture T le_rfl hTc)
  refine ⟨hintT, Eventually.of_forall fun t ↦
      norm_pursuitLawVel_le_one ν t₀ δ xE₀ xP₀ xE xP tCapture t, ?_⟩
  intro t ht
  rcases le_total t tCapture with htc | htc
  · exact hseg_pre t ht.1 htc
  · have h1 := hint_pre t₀ tCapture le_rfl h.le_capture le_rfl
    have h2 := hint_post tCapture t le_rfl htc
    have htail : ∫ s in tCapture..t, vP s = 0 := by
      have hcongr : ∀ᵐ s ∂volume, s ∈ uIoc tCapture t → vP s = 0 := by
        filter_upwards with s hs
        rw [uIoc_of_le htc] at hs
        have hnot : ¬ (s ∈ Ico t₀ tCapture) := fun hm ↦ absurd hs.1 (not_lt.mpr hm.2.le)
        simp only [vP, pursuitLawVel_def, ite_eq_right hnot]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, htail, add_zero,
      ← hseg_pre tCapture h.le_capture le_rfl, hstay t htc]

end FeedbackDefs

/-! ### 2. Fréchet Derivative of `V` and Exponential Grönwall Lower Bound -/

section LyapunovDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product-space Lyapunov function `(xE, xP) ↦ lyapV ν xC RC xE xP` on `E × E`. -/
def lyapG (ν : ℝ) (xC : E) (RC : ℝ) (q : E × E) : ℝ :=
  (RC - apRadius ν q.1 q.2) ^ 2 - ‖centerShift ν xC q.1 q.2‖ ^ 2

theorem lyapG_eq_lyapV (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    lyapG ν xC RC (xE, xP) = lyapV ν xC RC xE xP := by
  rw [lyapG, lyapV_eq_sub_sq]

/-- Explicit Fréchet derivative linear functional of `lyapG` at `(xE, xP)`:
`(Δe, Δp) ↦ 2 * γ * ⟪z_P, Δp⟫ - 2 * α * ⟪z_E, Δe⟫`. -/
def lyapDF (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) : E × E →L[ℝ] ℝ :=
  (2 * apGamma ν) • (innerSL ℝ (zPursuer ν xC RC xE xP)).comp (ContinuousLinearMap.snd ℝ E E) -
    (2 * apAlpha ν) • (innerSL ℝ (zEvader ν xC RC xE xP)).comp (ContinuousLinearMap.fst ℝ E E)

theorem lyapDF_apply (ν : ℝ) (xC : E) (RC : ℝ) (xE xP Δe Δp : E) :
    lyapDF ν xC RC xE xP (Δe, Δp) =
      2 * apGamma ν * ⟪zPursuer ν xC RC xE xP, Δp⟫ -
        2 * apAlpha ν * ⟪zEvader ν xC RC xE xP, Δe⟫ := by
  simp [lyapDF, mul_assoc]

/-- Exact Fréchet derivative of `lyapG` on `E × E` away from capture `xE ≠ xP`. -/
theorem hasFDerivAt_lyapG (ν : ℝ) (xC : E) (RC : ℝ) {xE xP : E} (hne : xE ≠ xP) :
    HasFDerivAt (lyapG ν xC RC) (lyapDF ν xC RC xE xP) (xE, xP) := by
  have hdiff : xE - xP ≠ 0 := sub_ne_zero.mpr hne
  let rMap : E × E →L[ℝ] E :=
    ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  have hr : HasFDerivAt (fun q : E × E ↦ q.1 - q.2) rMap (xE, xP) :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.sub
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have hnorm : HasFDerivAt (fun q : E × E ↦ ‖q.1 - q.2‖)
      ((‖xE - xP‖⁻¹ • innerSL ℝ (xE - xP)).comp rMap) (xE, xP) :=
    (TauCeti.hasFDerivAt_norm_of_ne hdiff).comp (xE, xP) hr
  have hsubR : HasFDerivAt (fun q : E × E ↦ RC - apRadius ν q.1 q.2)
      (-(apGamma ν • ((‖xE - xP‖⁻¹ • innerSL ℝ (xE - xP)).comp rMap))) (xE, xP) := by
    have hsub : HasFDerivAt (fun q : E × E ↦ RC - apRadius ν q.1 q.2)
        (0 - apGamma ν • ((‖xE - xP‖⁻¹ • innerSL ℝ (xE - xP)).comp rMap)) (xE, xP) :=
      (hasFDerivAt_const RC (xE, xP)).sub (hnorm.const_smul (apGamma ν))
    simpa only [zero_sub] using hsub
  have hsq1 := hsubR.pow 2
  let yMap : E × E →L[ℝ] E :=
    apAlpha ν • ContinuousLinearMap.fst ℝ E E - apBeta ν • ContinuousLinearMap.snd ℝ E E
  have hy : HasFDerivAt (fun q : E × E ↦ centerShift ν xC q.1 q.2) yMap (xE, xP) := by
    have hy0 : (fun q : E × E ↦ centerShift ν xC q.1 q.2) = fun q : E × E ↦ yMap q - xC := by
      ext q; rfl
    rw [hy0]
    have hsuby : HasFDerivAt (fun q : E × E ↦ yMap q - xC) (yMap - 0) (xE, xP) :=
      yMap.hasFDerivAt.sub (hasFDerivAt_const xC (xE, xP))
    simpa only [sub_zero] using hsuby
  have hsq2 : HasFDerivAt (fun q : E × E ↦ ‖centerShift ν xC q.1 q.2‖ ^ 2)
      (2 • (innerSL ℝ (centerShift ν xC xE xP)).comp yMap) (xE, xP) :=
    hy.norm_sq
  refine (hsq1.sub hsq2).congr_fderiv ?_
  rw [ContinuousLinearMap.ext_iff]
  rintro ⟨Δe, Δp⟩
  change (((2 • (RC - apRadius ν xE xP) ^ (2 - 1)) •
          -(apGamma ν • (‖xE - xP‖⁻¹ • innerSL ℝ (xE - xP)) ∘SL rMap) -
        2 • (innerSL ℝ (centerShift ν xC xE xP)) ∘SL yMap) (Δe, Δp)) =
    lyapDF ν xC RC xE xP (Δe, Δp)
  rw [sub_apply, smul_apply, smul_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simp only [rMap, yMap, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, lyapDF_apply]
  have hzp : zPursuer ν xC RC xE xP =
      (RC - apRadius ν xE xP) • unitVec (xE - xP) + ν • centerShift ν xC xE xP := rfl
  have hze : zEvader ν xC RC xE xP =
      (ν * (RC - apRadius ν xE xP)) • unitVec (xE - xP) + centerShift ν xC xE xP := rfl
  simp only [hzp, hze, unitVec_def, inner_add_left, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right]
  have hβ : apBeta ν = ν * apGamma ν := apBeta_eq_nu_mul_apGamma ν
  have hγ : apGamma ν = ν * apAlpha ν := apGamma_eq_nu_mul_apAlpha ν
  rw [hβ, hγ]
  ring

/-- Right-Dini differential inequality for `-lyapV` along any `ν`-simple-motion curve `e` and
right-differentiable pursuit curve `p` solving `unitVec (zPursuer ... (e s) (p s))`.
Note that `e` need not be differentiable anywhere; Lipschitz speed `ν` suffices via `HasFDerivAt`
and worst-case Cauchy–Schwarz. -/
theorem liminf_slope_neg_lyapV_le {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xC : E} {RC : ℝ}
    {e p : ℝ → E} {a b : ℝ}
    (he_lip : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → ‖e t - e s‖ ≤ ν * |t - s|)
    (hp_deriv : ∀ s ∈ Ico a b,
      HasDerivWithinAt p (unitVec (zPursuer ν xC RC (e s) (p s))) (Ici s) s)
    (hne : ∀ s ∈ Ico a b, e s ≠ p s)
    (hz : ∀ s ∈ Ico a b, zPursuer ν xC RC (e s) (p s) ≠ 0)
    (hRC : ∀ s ∈ Ico a b, 0 < dMin ν xC RC (e s) (p s)) (hRC_pos : 0 < RC) :
    let f : ℝ → ℝ := fun s ↦ -lyapV ν xC RC (e s) (p s)
    let K : ℝ := ν / ((1 + ν) * RC)
    ∀ s ∈ Ico a b, ∀ r : ℝ, K * f s < r → ∃ᶠ u in 𝓝[>] s, slope f s u < r := by
  intro f K s hs r hr
  have hs_icc : s ∈ Icc a b := Ico_subset_Icc_self hs
  have hV_pos : 0 < lyapV ν xC RC (e s) (p s) := lyapV_pos_of_dMin_pos (hRC s hs)
  have hz_sum_pos : 0 < ‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖ := by
    have hzp : 0 < ‖zPursuer ν xC RC (e s) (p s)‖ := norm_pos_iff.mpr (hz s hs)
    linarith [norm_nonneg (zEvader ν xC RC (e s) (p s))]
  have hz_sum_le :
      ‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖ ≤ 2 * (1 + ν) * RC := by
    have hp_le := norm_zPursuer_le hν₀ hν₁ (hRC s hs).le (xC := xC) (RC := RC) (xE := e s)
      (xP := p s)
    have he_le := norm_zEvader_le hν₀ hν₁ (hRC s hs).le (xC := xC) (RC := RC) (xE := e s)
      (xP := p s)
    linarith
  have hD_bound :
      -2 * ν * lyapV ν xC RC (e s) (p s) /
          (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖) ≤ K * f s := by
    have hnum_nn : 0 ≤ 2 * ν * lyapV ν xC RC (e s) (p s) := by positivity
    have hden_pos : 0 < 2 * (1 + ν) * RC := by positivity
    have hdiv :
        2 * ν * lyapV ν xC RC (e s) (p s) / (2 * (1 + ν) * RC) ≤
          2 * ν * lyapV ν xC RC (e s) (p s) /
            (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖) :=
      div_le_div_of_nonneg_left hnum_nn hz_sum_pos hz_sum_le
    have hleft :
        2 * ν * lyapV ν xC RC (e s) (p s) / (2 * (1 + ν) * RC) =
          -(K * f s) := by
      dsimp only [K, f]
      field_simp
    have hneg_eq :
        -2 * ν * lyapV ν xC RC (e s) (p s) /
          (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖) =
        -(2 * ν * lyapV ν xC RC (e s) (p s) /
          (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖)) := by ring
    linarith
  set D_val : ℝ :=
    -2 * ν * lyapV ν xC RC (e s) (p s) /
      (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖)
  have hDr : D_val < r := hD_bound.trans_lt hr
  set ε₀ : ℝ := (r - D_val) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (sub_pos.mpr hDr)
  have hg_fderiv :
      HasFDerivAt (lyapG ν xC RC) (lyapDF ν xC RC (e s) (p s)) (e s, p s) :=
    hasFDerivAt_lyapG ν xC RC (hne s hs)
  set c_err : ℝ := ε₀ / (2 * (ν + 2))
  have hc_err_pos : 0 < c_err := by positivity
  have hlo := hg_fderiv.isLittleO.bound hc_err_pos
  have he_cont : ContinuousWithinAt e (Icc a b) s := fun U hU ↦ by
    rcases Metric.mem_nhds_iff.mp hU with ⟨ρ, hρ, hρU⟩
    refine mem_nhdsWithin.mpr ⟨Metric.ball s (ρ / (ν + 1)), isOpen_ball,
      Metric.mem_ball_self (by positivity), fun u hu ↦ hρU ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := he_lip s u hs_icc hu.2
    have h2 : |u - s| < ρ / (ν + 1) := by simpa [Real.dist_eq] using hu.1
    have h3 : ν * |u - s| ≤ ν * (ρ / (ν + 1)) := mul_le_mul_of_nonneg_left h2.le hν₀
    have h4 : ν * (ρ / (ν + 1)) < ρ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact h1.trans_lt (h3.trans_lt h4)
  have hq_tend : Tendsto (fun u ↦ (e u, p u)) (𝓝[>] s) (𝓝 (e s, p s)) := by
    have he_nhds : Icc a b ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem hs
    have he_t : Tendsto e (𝓝[>] s) (𝓝 (e s)) :=
      (he_cont.tendsto).mono_left (nhdsWithin_le_of_mem he_nhds)
    have hp_t : Tendsto p (𝓝[>] s) (𝓝 (p s)) :=
      ((hp_deriv s hs).continuousWithinAt.tendsto).mono_left
        (nhdsWithin_mono s Ioi_subset_Ici_self)
    exact he_t.prodMk_nhds hp_t
  have hlo_ev : ∀ᶠ u in 𝓝[>] s,
      ‖lyapG ν xC RC (e u, p u) - lyapG ν xC RC (e s, p s) -
        lyapDF ν xC RC (e s) (p s) (e u - e s, p u - p s)‖ ≤
        c_err * ‖(e u - e s, p u - p s)‖ := by
    filter_upwards [hq_tend.eventually hlo] with u hu
    simpa only [Prod.mk_sub_mk] using hu
  have hp_slope :
      Tendsto (fun u ↦ (u - s)⁻¹ • (p u - p s)) (𝓝[>] s)
        (𝓝 (unitVec (zPursuer ν xC RC (e s) (p s)))) :=
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp ((hp_deriv s hs).Ioi_of_Ici)).congr
      fun _ ↦ by simp [slope_def_module]
  have hp_norm_ev : ∀ᶠ u in 𝓝[>] s, ‖p u - p s‖ ≤ 2 * (u - s) := by
    have hball : ∀ᶠ u in 𝓝[>] s,
        ‖(u - s)⁻¹ • (p u - p s) - unitVec (zPursuer ν xC RC (e s) (p s))‖ < 1 := by
      simpa only [dist_eq_norm] using hp_slope.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with u hu (hus : s < u)
    have hu_pos : 0 < u - s := sub_pos.mpr hus
    have hnorm_smul : ‖(u - s)⁻¹ • (p u - p s)‖ ≤ 2 := by
      calc ‖(u - s)⁻¹ • (p u - p s)‖
          ≤ ‖(u - s)⁻¹ • (p u - p s) - unitVec (zPursuer ν xC RC (e s) (p s))‖ +
            ‖unitVec (zPursuer ν xC RC (e s) (p s))‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + 1 := add_le_add hu.le (norm_unitVec_le_one _)
        _ = 2 := by norm_num
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_le_iff₀ hu_pos]
      at hnorm_smul
    linarith
  have hp_inner_ev : ∀ᶠ u in 𝓝[>] s,
      2 * apGamma ν * ⟪zPursuer ν xC RC (e s) (p s), (u - s)⁻¹ • (p u - p s)⟫ ≥
        2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖ - ε₀ / 2 := by
    have hcont_in :
        Tendsto (fun v : E ↦ 2 * apGamma ν * ⟪zPursuer ν xC RC (e s) (p s), v⟫)
          (𝓝 (unitVec (zPursuer ν xC RC (e s) (p s))))
          (𝓝 (2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖)) := by
      have hid : 2 * apGamma ν *
          ⟪zPursuer ν xC RC (e s) (p s), unitVec (zPursuer ν xC RC (e s) (p s))⟫ =
          2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖ := by
        rw [unitVec_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hzp_ne : ‖zPursuer ν xC RC (e s) (p s)‖ ≠ 0 := norm_ne_zero_iff.mpr (hz s hs)
        field_simp [hzp_ne]
      rw [← hid]
      exact (continuous_const.mul (continuous_const.inner continuous_id)).tendsto _
    have hlt : ∀ᶠ u in 𝓝[>] s,
        2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖ - ε₀ / 2 <
          2 * apGamma ν * ⟪zPursuer ν xC RC (e s) (p s), (u - s)⁻¹ • (p u - p s)⟫ :=
      (hcont_in.comp hp_slope) (Ioi_mem_nhds (by linarith))
    exact hlt.mono fun _ hu ↦ le_of_lt hu
  have hmem_Icc : ∀ᶠ u in 𝓝[>] s, u ∈ Icc a b := Icc_mem_nhdsGT_of_mem hs
  have hev_all : ∀ᶠ u in 𝓝[>] s, slope f s u < r := by
    filter_upwards [hlo_ev, hp_norm_ev, hp_inner_ev, hmem_Icc, self_mem_nhdsWithin]
      with u hlo_u hp_u hin_u hu_icc (hus : s < u)
    have hu_pos : 0 < u - s := sub_pos.mpr hus
    have he_u : ‖e u - e s‖ ≤ ν * (u - s) := by
      have := he_lip s u hs_icc hu_icc
      rwa [abs_of_pos hu_pos] at this
    have hq_norm : ‖(e u - e s, p u - p s)‖ ≤ (ν + 2) * (u - s) := by
      rw [Prod.norm_def]
      exact max_le (he_u.trans (by nlinarith)) (hp_u.trans (by nlinarith))
    have hrem : |lyapG ν xC RC (e u, p u) - lyapG ν xC RC (e s, p s) -
        lyapDF ν xC RC (e s) (p s) (e u - e s, p u - p s)| ≤ (ε₀ / 2) * (u - s) := by
      calc _ ≤ c_err * ‖(e u - e s, p u - p s)‖ := hlo_u
        _ ≤ c_err * ((ν + 2) * (u - s)) := mul_le_mul_of_nonneg_left hq_norm hc_err_pos.le
        _ = (ε₀ / 2) * (u - s) := by dsimp [c_err]; field_simp
    have hze_bound : 2 * apAlpha ν * ⟪zEvader ν xC RC (e s) (p s), e u - e s⟫ ≤
        2 * apAlpha ν * ν * ‖zEvader ν xC RC (e s) (p s)‖ * (u - s) := by
      have hα_nonneg : 0 ≤ 2 * apAlpha ν := by linarith [apAlpha_pos hν₀ hν₁]
      have hcs : ⟪zEvader ν xC RC (e s) (p s), e u - e s⟫ ≤
          ‖zEvader ν xC RC (e s) (p s)‖ * ‖e u - e s‖ := real_inner_le_norm _ _
      have h1 : ⟪zEvader ν xC RC (e s) (p s), e u - e s⟫ ≤
          ‖zEvader ν xC RC (e s) (p s)‖ * (ν * (u - s)) :=
        hcs.trans (mul_le_mul_of_nonneg_left he_u (norm_nonneg _))
      nlinarith
    have hzp_bound :
        2 * apGamma ν * ⟪zPursuer ν xC RC (e s) (p s), p u - p s⟫ ≥
          (2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖ - ε₀ / 2) * (u - s) := by
      have hmul := mul_le_mul_of_nonneg_right hin_u hu_pos.le
      rw [real_inner_smul_right] at hmul
      have hrew : 2 * apGamma ν * ((u - s)⁻¹ * ⟪zPursuer ν xC RC (e s) (p s), p u - p s⟫) *
          (u - s) = 2 * apGamma ν * ⟪zPursuer ν xC RC (e s) (p s), p u - p s⟫ := by
        field_simp [hu_pos.ne']
      linarith
    have hD_diff :
        lyapDF ν xC RC (e s) (p s) (e u - e s, p u - p s) ≥
          (2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖ -
            2 * apAlpha ν * ν * ‖zEvader ν xC RC (e s) (p s)‖ - ε₀ / 2) * (u - s) := by
      rw [lyapDF_apply]
      nlinarith
    have halg : 2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖ -
        2 * apAlpha ν * ν * ‖zEvader ν xC RC (e s) (p s)‖ = -D_val := by
      have hsq : ‖zPursuer ν xC RC (e s) (p s)‖ ^ 2 - ‖zEvader ν xC RC (e s) (p s)‖ ^ 2 =
          (1 - ν ^ 2) * lyapV ν xC RC (e s) (p s) :=
        norm_zPursuer_sq_sub_norm_zEvader_sq ν xC RC (hne s hs)
      have hγ : apGamma ν = ν * apAlpha ν := apGamma_eq_nu_mul_apAlpha ν
      have h1sub : (1 - ν ^ 2) * apGamma ν = ν :=
        one_sub_sq_mul_apGamma (one_sub_sq_ne_zero hν₀ hν₁)
      have hdiff_sq :
          (‖zPursuer ν xC RC (e s) (p s)‖ - ‖zEvader ν xC RC (e s) (p s)‖) *
            (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖) =
            (1 - ν ^ 2) * lyapV ν xC RC (e s) (p s) := by linarith
      have hdiff :
          ‖zPursuer ν xC RC (e s) (p s)‖ - ‖zEvader ν xC RC (e s) (p s)‖ =
            (1 - ν ^ 2) * lyapV ν xC RC (e s) (p s) /
              (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖) := by
        rw [eq_div_iff hz_sum_pos.ne']
        exact hdiff_sq
      calc 2 * apGamma ν * ‖zPursuer ν xC RC (e s) (p s)‖ -
            2 * apAlpha ν * ν * ‖zEvader ν xC RC (e s) (p s)‖
          = 2 * apGamma ν * (‖zPursuer ν xC RC (e s) (p s)‖ - ‖zEvader ν xC RC (e s) (p s)‖) := by
            rw [hγ]; ring
        _ = 2 * apGamma ν * ((1 - ν ^ 2) * lyapV ν xC RC (e s) (p s) /
              (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖)) := by
            rw [hdiff]
        _ = 2 * ((1 - ν ^ 2) * apGamma ν) * lyapV ν xC RC (e s) (p s) /
              (‖zPursuer ν xC RC (e s) (p s)‖ + ‖zEvader ν xC RC (e s) (p s)‖) := by
            ring
        _ = -D_val := by rw [h1sub]; dsimp [D_val]; ring
    have hV_diff :
        lyapV ν xC RC (e u) (p u) - lyapV ν xC RC (e s) (p s) ≥
          (-D_val - ε₀) * (u - s) := by
      rw [← lyapG_eq_lyapV, ← lyapG_eq_lyapV]
      have h1 := (abs_le.mp hrem).1
      have h2 : (-D_val - ε₀ / 2) * (u - s) ≤
          lyapDF ν xC RC (e s) (p s) (e u - e s, p u - p s) := by
        nlinarith [halg]
      have h3 : (-D_val - ε₀) * (u - s) =
          (-D_val - ε₀ / 2) * (u - s) - (ε₀ / 2) * (u - s) := by ring
      linarith
    have hf_slope : slope f s u ≤ D_val + ε₀ := by
      rw [slope_def_field, div_le_iff₀ hu_pos]
      dsimp [f]
      linarith
    exact hf_slope.trans_lt (by dsimp [ε₀]; linarith)
  exact hev_all.frequently

/-- Along any continuous pursuit curve `p` on `[0, T]` starting at `p 0 = xP₀` and satisfying the
feedback ODE on `[0, T)` against a `ν`-simple-motion curve `e` on `[0, T]` with `e 0 = xE₀`,
`δ > 0`, `ν ∈ [0, 1)`:
- `dMin` remains strictly positive on `[0, T]`,
- `zPursuer` remains nonzero on `[0, T]`,
- `lyapV` satisfies the exact exponential lower bound
  `δ ^ 2 * Real.exp (ν * s / ((1 + ν) * R_C)) ≤ lyapV(s)` for all `s ∈ [0, T]`. -/
theorem lyapV_exp_lower_bound_of_sol {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ : E} {δ : ℝ} (hδ : 0 < δ)
    {e p : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (he₀ : e 0 = xE₀) (hp₀ : p 0 = xP₀)
    (he_lip : ∀ s t, s ∈ Icc 0 T → t ∈ Icc 0 T → ‖e t - e s‖ ≤ ν * |t - s|)
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt p
        (unitVec (zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (e s) (p s)))
        (Ici s) s)
    (hne : ∀ s ∈ Ico 0 T, e s ≠ p s) :
    let xC := captureCenter ν xE₀ xP₀
    let RC := captureRadius ν xE₀ xP₀ δ
    (∀ s ∈ Icc 0 T, 0 < dMin ν xC RC (e s) (p s)) ∧
      (∀ s ∈ Icc 0 T, δ ^ 2 * Real.exp (ν * s / ((1 + ν) * RC)) ≤ lyapV ν xC RC (e s) (p s)) := by
  intro xC RC
  have hRC_pos : 0 < RC := captureRadius_pos hν₀ hν₁ xE₀ xP₀ hδ
  have he_cont : ContinuousOn e (Icc 0 T) := fun s hs ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (ν + 1), by positivity, fun t ht hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖e t - e s‖ ≤ ν * |t - s| := he_lip s t hs ht
      _ ≤ ν * (ε / (ν + 1)) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hdist.le) hν₀
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hd_cont : ContinuousOn (fun s ↦ dMin ν xC RC (e s) (p s)) (Icc 0 T) :=
    (continuous_dMin ν xC RC).comp_continuousOn (he_cont.prodMk hp_cont)
  have hV_cont : ContinuousOn (fun s ↦ -lyapV ν xC RC (e s) (p s)) (Icc 0 T) :=
    ((continuous_lyapV ν xC RC).comp_continuousOn (he_cont.prodMk hp_cont)).neg
  have hV_bound_on : ∀ τ ∈ Icc 0 T,
      (∀ s ∈ Ico 0 τ, 0 < dMin ν xC RC (e s) (p s)) →
      ∀ s ∈ Icc 0 τ, δ ^ 2 * Real.exp (ν * s / ((1 + ν) * RC)) ≤ lyapV ν xC RC (e s) (p s) := by
    intro τ hτ hd_pos s hs
    let f : ℝ → ℝ := fun u ↦ -lyapV ν xC RC (e u) (p u)
    let K : ℝ := ν / ((1 + ν) * RC)
    have hf_cont : ContinuousOn f (Icc 0 τ) := hV_cont.mono (Icc_subset_Icc_right hτ.2)
    have hf_lim : ∀ u ∈ Ico 0 τ, ∀ r : ℝ, K * f u < r → ∃ᶠ z in 𝓝[>] u, slope f u z < r :=
      fun u hu r hr ↦ by
        exact liminf_slope_neg_lyapV_le hν₀ hν₁ (a := 0) (b := τ)
          (fun a1 a2 ha1 ha2 ↦
            he_lip a1 a2 (Icc_subset_Icc_right hτ.2 ha1) (Icc_subset_Icc_right hτ.2 ha2))
          (fun x hx ↦ hp_deriv x ⟨hx.1, hx.2.trans_le hτ.2⟩)
          (fun x hx ↦ hne x ⟨hx.1, hx.2.trans_le hτ.2⟩)
          (fun x hx ↦ zPursuer_ne_zero_of_dMin_pos hν₀ hν₁.le
            (hne x ⟨hx.1, hx.2.trans_le hτ.2⟩) (hd_pos x hx))
          hd_pos hRC_pos u hu r hr
    have hf0 : f 0 ≤ -(δ ^ 2) := by
      dsimp [f]; rw [he₀, hp₀, lyapV_init]
    have hgr := le_gronwallBound_of_liminf_deriv_right_le hf_cont
      (fun u hu r hr ↦ by
        simpa only [slope_def_field, inv_mul_eq_div, mul_comm] using hf_lim u hu r hr)
      hf0 (fun u _ ↦ by rw [add_zero]) s hs
    rw [sub_zero, gronwallBound_ε0] at hgr
    have hrew : K * s = ν * s / ((1 + ν) * RC) := by dsimp [K]; ring
    rw [hrew] at hgr
    dsimp [f] at hgr
    linarith
  have hd_all : ∀ s ∈ Icc 0 T, 0 < dMin ν xC RC (e s) (p s) := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Icc 0 T ∩ (fun s ↦ dMin ν xC RC (e s) (p s)) ⁻¹' Iic 0
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨s, hs, hle⟩
      exact ⟨s, hs, hle⟩
    have hS_cl : IsClosed S :=
      hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hτ_icc : τ ∈ Icc 0 T := hτ_mem.1
    have hτ_le : dMin ν xC RC (e τ) (p τ) ≤ 0 := hτ_mem.2
    have hτ_pos : 0 < τ := by
      rcases hτ_icc.1.eq_or_lt with h0 | h0
      · exfalso
        have hd0 : dMin ν xC RC (e 0) (p 0) = δ := by rw [he₀, hp₀, dMin_init]
        rw [← h0, hd0] at hτ_le
        linarith
      · exact h0
    have hd_lt : ∀ s ∈ Ico 0 τ, 0 < dMin ν xC RC (e s) (p s) := fun s hs ↦ by
      by_contra hle
      push Not at hle
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτ_icc.2⟩, hle⟩
      exact (csInf_le hS_bdd hsS).not_gt hs.2
    have hd0 : 0 ≤ dMin ν xC RC (e τ) (p τ) := by
      have hτ_lim : Tendsto (fun s ↦ dMin ν xC RC (e s) (p s)) (𝓝[Ico 0 τ] τ)
          (𝓝 (dMin ν xC RC (e τ) (p τ))) :=
        (hd_cont τ hτ_icc).mono_left (nhdsWithin_mono τ fun s hs ↦ ⟨hs.1, hs.2.le.trans hτ_icc.2⟩)
      have hne_f : (𝓝[Ico (0 : ℝ) τ] τ).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hτ_pos]
        infer_instance
      exact ge_of_tendsto hτ_lim (eventually_mem_nhdsWithin.mono fun s hs ↦ (hd_lt s hs).le)
    have hd_eq : dMin ν xC RC (e τ) (p τ) = 0 := le_antisymm hτ_le hd0
    have hV0 : lyapV ν xC RC (e τ) (p τ) = 0 := by rw [lyapV_def, hd_eq, mul_zero]
    have hV_pos : 0 < δ ^ 2 * Real.exp (ν * τ / ((1 + ν) * RC)) := by positivity
    have hV_ge := hV_bound_on τ hτ_icc hd_lt τ ⟨hτ_icc.1, le_rfl⟩
    linarith
  exact ⟨hd_all, hV_bound_on T ⟨hT, le_rfl⟩ (fun s hs ↦ hd_all s (Ico_subset_Icc_self hs))⟩

end LyapunovDerivative

/-! ### 3. Augmented Autonomous ODE Well-Posedness and Finite-Time Capture -/

section AugmentedODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Clamped extension of an evader curve `xE` to all of `ℝ`:
`clampedEvader t₀ xE s = xE (t₀ + max s 0)`.
Agrees with `xE (t₀ + s)` for `s ≥ 0` and is globally `ν`-Lipschitz on all of `ℝ` whenever `xE`
is `ν`-Lipschitz on `[t₀, ∞)`. -/
def clampedEvader (t₀ : ℝ) (xE : ℝ → E) (s : ℝ) : E :=
  xE (t₀ + max s 0)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem clampedEvader_of_nonneg (t₀ : ℝ) (xE : ℝ → E) {s : ℝ} (hs : 0 ≤ s) :
    clampedEvader t₀ xE s = xE (t₀ + s) := by
  rw [clampedEvader, max_eq_left hs]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem lipschitzWith_clampedEvader {xE₀ : E} {t₀ ν : ℝ} {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    LipschitzWith (Real.toNNReal ν) (clampedEvader t₀ xE) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hxE.speed_nonneg]
  have hs0 : t₀ ≤ t₀ + max s 0 := le_add_of_nonneg_right (le_max_right s 0)
  have ht0 : t₀ ≤ t₀ + max t 0 := le_add_of_nonneg_right (le_max_right t 0)
  have h1 := hxE.norm_sub_le ht0 hs0
  have h2 : |(t₀ + max s 0) - (t₀ + max t 0)| ≤ |s - t| := by
    rw [show (t₀ + max s 0) - (t₀ + max t 0) = max s 0 - max t 0 by ring]
    have hmax := (LipschitzWith.id (α := ℝ)).const_max 0 |>.dist_le_mul s t
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq, max_comm _ (0 : ℝ)] using hmax
  rw [norm_sub_rev] at h1
  calc ‖clampedEvader t₀ xE s - clampedEvader t₀ xE t‖
      = ‖xE (t₀ + max s 0) - xE (t₀ + max t 0)‖ := rfl
    _ ≤ ν * |(t₀ + max s 0) - (t₀ + max t 0)| := by rwa [norm_sub_rev]
    _ ≤ ν * |s - t| := mul_le_mul_of_nonneg_left h2 hxE.speed_nonneg

/-- Open non-capture / non-singular domain in `ℝ × E` for the augmented autonomous ODE. -/
def augDomain (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE : ℝ → E) : Set (ℝ × E) :=
  {q : ℝ × E |
    q.2 ≠ clampedEvader t₀ xE q.1 ∧
    zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
      (clampedEvader t₀ xE q.1) q.2 ≠ 0}

/-- Augmented autonomous vector field `(1, unitVec (zPursuer ... (clampedEvader t₀ xE q.1) q.2))`
on `ℝ × E`. -/
def augField (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE : ℝ → E) (q : ℝ × E) : ℝ × E :=
  (1, pursuitFeedbackLaw ν xE₀ xP₀ δ (clampedEvader t₀ xE q.1) q.2)

omit [CompleteSpace E] in
theorem isOpen_augDomain {ν t₀ δ : ℝ} {xE₀ xP₀ : E} {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    IsOpen (augDomain ν t₀ δ xE₀ xP₀ xE) := by
  have he_cont : Continuous (clampedEvader t₀ xE) :=
    (lipschitzWith_clampedEvader hxE).continuous
  have hdiff_cont : Continuous (fun q : ℝ × E ↦ q.2 - clampedEvader t₀ xE q.1) :=
    continuous_snd.sub (he_cont.comp continuous_fst)
  have h1 : IsOpen {q : ℝ × E | q.2 ≠ clampedEvader t₀ xE q.1} := by
    have heq : {q : ℝ × E | q.2 ≠ clampedEvader t₀ xE q.1} =
        (fun q : ℝ × E ↦ q.2 - clampedEvader t₀ xE q.1) ⁻¹' {u : E | u ≠ 0} := by
      ext q; simp [sub_ne_zero]
    rw [heq]
    exact isOpen_ne.preimage hdiff_cont
  have hz_cont : ContinuousOn
      (fun q : ℝ × E ↦ zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
        (clampedEvader t₀ xE q.1) q.2)
      {q : ℝ × E | q.2 ≠ clampedEvader t₀ xE q.1} := fun q hq ↦ by
    have hpair : ContinuousAt (fun p : ℝ × E ↦ (clampedEvader t₀ xE p.1, p.2)) q :=
      (he_cont.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
    have hz_at : ContinuousAt
        (fun p : E × E ↦ zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) p.1 p.2)
        (clampedEvader t₀ xE q.1, q.2) :=
      continuousAt_zPursuer ν _ _ (Ne.symm hq)
    exact (ContinuousAt.comp (f := fun p : ℝ × E ↦ (clampedEvader t₀ xE p.1, p.2))
      hz_at hpair).continuousWithinAt
  exact hz_cont.isOpen_inter_preimage h1 isOpen_ne

omit [CompleteSpace E] in
theorem init_mem_augDomain {ν t₀ δ : ℝ} {xE₀ xP₀ : E} {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) (hne : xE₀ ≠ xP₀) (hδ : δ ≠ 0) :
    (0, xP₀) ∈ augDomain ν t₀ δ xE₀ xP₀ xE := by
  have he0 : clampedEvader t₀ xE 0 = xE₀ := by
    rw [clampedEvader_of_nonneg t₀ xE le_rfl, add_zero, hxE.apply_init]
  refine ⟨?_, ?_⟩
  · rw [he0]; exact hne.symm
  · rw [he0]; exact zPursuer_init_ne_zero ν hne hδ

omit [CompleteSpace E] in
theorem locallyLipschitzOn_augField {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ : E} {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    LocallyLipschitzOn (augDomain ν t₀ δ xE₀ xP₀ xE) (augField ν t₀ δ xE₀ xP₀ xE) := by
  let xC := captureCenter ν xE₀ xP₀
  let RC := captureRadius ν xE₀ xP₀ δ
  let e : ℝ → E := clampedEvader t₀ xE
  have he_lip : LipschitzWith (Real.toNNReal ν) e := lipschitzWith_clampedEvader hxE
  have hz_lip : LocallyLipschitzOn {q : ℝ × E | q.2 ≠ e q.1}
      (fun q : ℝ × E ↦ zPursuer ν xC RC (e q.1) q.2) := by
    intro q₀ hq₀
    let d₀ : ℝ := ‖e q₀.1 - q₀.2‖
    have hd₀_pos : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hq₀))
    let r : ℝ := d₀ / (2 * (ν + 1))
    have hr_pos : 0 < r := by positivity
    have hnb : Metric.ball q₀ r ∈ 𝓝[{q : ℝ × E | q.2 ≠ e q.1}] q₀ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds q₀ hr_pos)
    let M : ℝ := |RC| + apGamma ν * (d₀ + (ν + 1) * r)
    let Lz : ℝ :=
      (apGamma ν * (ν + 1) + (2 / (d₀ / 2)) * M * (ν + 1)) +
        ν * (apAlpha ν * ν + apBeta ν)
    have hLz_nonneg : 0 ≤ Lz := by
      have hα := (apAlpha_pos hν₀ hν₁).le
      have hβ := apBeta_nonneg hν₀ hν₁
      have hγ := apGamma_nonneg hν₀ hν₁
      have hM : 0 ≤ M := by dsimp [M]; positivity
      positivity
    refine ⟨Real.toNNReal Lz, Metric.ball q₀ r, hnb,
      LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLz_nonneg]
    have h_diff : ∀ q ∈ Metric.ball q₀ r,
        (ν + 1) * r = d₀ / 2 →
        d₀ / 2 ≤ ‖e q.1 - q.2‖ ∧ |RC - apRadius ν (e q.1) q.2| ≤ M := by
      intro q hq heq_r
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hq
      have hq1 : |q.1 - q₀.1| ≤ r := (max_lt_iff.mp hq).1.le
      have hq2 : ‖q.2 - q₀.2‖ ≤ r := (max_lt_iff.mp hq).2.le
      have he_dist : ‖e q.1 - e q₀.1‖ ≤ ν * r := by
        have := he_lip.dist_le_mul q.1 q₀.1
        rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hν₀] at this
        exact this.trans (mul_le_mul_of_nonneg_left hq1 hν₀)
      have hdiff_sub : ‖(e q.1 - q.2) - (e q₀.1 - q₀.2)‖ ≤ (ν + 1) * r := by
        rw [show (e q.1 - q.2) - (e q₀.1 - q₀.2) = (e q.1 - e q₀.1) - (q.2 - q₀.2) by abel]
        exact (norm_sub_le _ _).trans (by nlinarith)
      have hlb : d₀ / 2 ≤ ‖e q.1 - q.2‖ := by
        have := norm_sub_norm_le (e q₀.1 - q₀.2) (e q.1 - q.2)
        rw [norm_sub_rev] at hdiff_sub
        linarith
      have hub : ‖e q.1 - q.2‖ ≤ d₀ + (ν + 1) * r := by
        have := norm_sub_norm_le (e q.1 - q.2) (e q₀.1 - q₀.2)
        linarith
      have hR_le : |RC - apRadius ν (e q.1) q.2| ≤ M := by
        have hRa : 0 ≤ apRadius ν (e q.1) q.2 := apRadius_nonneg hν₀ hν₁ _ _
        have hγ := apGamma_nonneg hν₀ hν₁
        have hmul_nn : 0 ≤ apGamma ν * ‖e q.1 - q.2‖ := mul_nonneg hγ (norm_nonneg _)
        calc |RC - apRadius ν (e q.1) q.2|
            ≤ |RC| + |apRadius ν (e q.1) q.2| := abs_sub _ _
          _ = |RC| + apGamma ν * ‖e q.1 - q.2‖ := by
              rw [apRadius_def, abs_of_nonneg hmul_nn]
          _ ≤ |RC| + apGamma ν * (d₀ + (ν + 1) * r) := by gcongr
      exact ⟨hlb, hR_le⟩
    have heq_r : (ν + 1) * r = d₀ / 2 := by
      dsimp [r]; field_simp [show (ν + 1) ≠ 0 by positivity]
    obtain ⟨hlb₁, hM₁⟩ := h_diff q₁ hq₁ heq_r
    obtain ⟨_, _⟩ := h_diff q₂ hq₂ heq_r
    have hq_norm1 : |q₁.1 - q₂.1| ≤ ‖q₁ - q₂‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    have hq_norm2 : ‖q₁.2 - q₂.2‖ ≤ ‖q₁ - q₂‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    have hdiff_12 : ‖(e q₁.1 - q₁.2) - (e q₂.1 - q₂.2)‖ ≤ (ν + 1) * ‖q₁ - q₂‖ := by
      have he_12 : ‖e q₁.1 - e q₂.1‖ ≤ ν * ‖q₁ - q₂‖ := by
        have := he_lip.dist_le_mul q₁.1 q₂.1
        rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hν₀] at this
        exact this.trans (mul_le_mul_of_nonneg_left hq_norm1 hν₀)
      rw [show (e q₁.1 - q₁.2) - (e q₂.1 - q₂.2) = (e q₁.1 - e q₂.1) - (q₁.2 - q₂.2) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hr1_ne : e q₁.1 - q₁.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlb₁)
    have hu_12 : ‖unitVec (e q₁.1 - q₁.2) - unitVec (e q₂.1 - q₂.2)‖ ≤
        (2 / (d₀ / 2)) * ((ν + 1) * ‖q₁ - q₂‖) := by
      have hu := norm_unitVec_sub_unitVec_le hr1_ne (e q₂.1 - q₂.2)
      have hinv : 2 * ‖e q₁.1 - q₁.2‖⁻¹ ≤ 2 / (d₀ / 2) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlb₁) (by norm_num)
      calc ‖unitVec (e q₁.1 - q₁.2) - unitVec (e q₂.1 - q₂.2)‖
          ≤ 2 * ‖e q₁.1 - q₁.2‖⁻¹ * ‖(e q₁.1 - q₁.2) - (e q₂.1 - q₂.2)‖ := hu
        _ ≤ (2 / (d₀ / 2)) * ((ν + 1) * ‖q₁ - q₂‖) :=
            mul_le_mul hinv hdiff_12 (norm_nonneg _) (by positivity)
    have hR_12 : |(RC - apRadius ν (e q₁.1) q₁.2) - (RC - apRadius ν (e q₂.1) q₂.2)| ≤
        apGamma ν * ((ν + 1) * ‖q₁ - q₂‖) := by
      rw [show (RC - apRadius ν (e q₁.1) q₁.2) - (RC - apRadius ν (e q₂.1) q₂.2) =
        apGamma ν * (‖e q₂.1 - q₂.2‖ - ‖e q₁.1 - q₁.2‖) by simp only [apRadius_def]; ring,
        abs_mul, abs_of_nonneg (apGamma_nonneg hν₀ hν₁), abs_sub_comm]
      have hγ := apGamma_nonneg hν₀ hν₁
      exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans hdiff_12) hγ
    have hy_12 : ‖centerShift ν xC (e q₁.1) q₁.2 - centerShift ν xC (e q₂.1) q₂.2‖ ≤
        (apAlpha ν * ν + apBeta ν) * ‖q₁ - q₂‖ := by
      have he_12 : ‖e q₁.1 - e q₂.1‖ ≤ ν * ‖q₁ - q₂‖ := by
        have := he_lip.dist_le_mul q₁.1 q₂.1
        rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hν₀] at this
        exact this.trans (mul_le_mul_of_nonneg_left hq_norm1 hν₀)
      have hid : centerShift ν xC (e q₁.1) q₁.2 - centerShift ν xC (e q₂.1) q₂.2 =
          apAlpha ν • (e q₁.1 - e q₂.1) - apBeta ν • (q₁.2 - q₂.2) := by
        simp only [centerShift_def, apCenter_def]
        module
      rw [hid]
      calc ‖apAlpha ν • (e q₁.1 - e q₂.1) - apBeta ν • (q₁.2 - q₂.2)‖
          ≤ ‖apAlpha ν • (e q₁.1 - e q₂.1)‖ + ‖apBeta ν • (q₁.2 - q₂.2)‖ := norm_sub_le _ _
        _ = apAlpha ν * ‖e q₁.1 - e q₂.1‖ + apBeta ν * ‖q₁.2 - q₂.2‖ := by
            rw [norm_smul_of_nonneg (apAlpha_pos hν₀ hν₁).le,
              norm_smul_of_nonneg (apBeta_nonneg hν₀ hν₁)]
        _ ≤ apAlpha ν * (ν * ‖q₁ - q₂‖) + apBeta ν * ‖q₁ - q₂‖ := by
            have hα := (apAlpha_pos hν₀ hν₁).le
            have hβ := apBeta_nonneg hν₀ hν₁
            gcongr
        _ = (apAlpha ν * ν + apBeta ν) * ‖q₁ - q₂‖ := by ring
    have hsplit : zPursuer ν xC RC (e q₁.1) q₁.2 - zPursuer ν xC RC (e q₂.1) q₂.2 =
        ((RC - apRadius ν (e q₁.1) q₁.2) - (RC - apRadius ν (e q₂.1) q₂.2)) •
          unitVec (e q₂.1 - q₂.2) +
        (RC - apRadius ν (e q₁.1) q₁.2) •
          (unitVec (e q₁.1 - q₁.2) - unitVec (e q₂.1 - q₂.2)) +
        ν • (centerShift ν xC (e q₁.1) q₁.2 - centerShift ν xC (e q₂.1) q₂.2) := by
      simp only [zPursuer_eq]
      module
    rw [hsplit]
    have hγ := apGamma_nonneg hν₀ hν₁
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans hM₁
    calc ‖_‖
        ≤ ‖((RC - apRadius ν (e q₁.1) q₁.2) - (RC - apRadius ν (e q₂.1) q₂.2)) •
              unitVec (e q₂.1 - q₂.2) +
            (RC - apRadius ν (e q₁.1) q₁.2) •
              (unitVec (e q₁.1 - q₁.2) - unitVec (e q₂.1 - q₂.2))‖ +
          ‖ν • (centerShift ν xC (e q₁.1) q₁.2 - centerShift ν xC (e q₂.1) q₂.2)‖ :=
            norm_add_le _ _
      _ ≤ (‖((RC - apRadius ν (e q₁.1) q₁.2) - (RC - apRadius ν (e q₂.1) q₂.2)) •
              unitVec (e q₂.1 - q₂.2)‖ +
            ‖(RC - apRadius ν (e q₁.1) q₁.2) •
              (unitVec (e q₁.1 - q₁.2) - unitVec (e q₂.1 - q₂.2))‖) +
          ν * ‖centerShift ν xC (e q₁.1) q₁.2 - centerShift ν xC (e q₂.1) q₂.2‖ := by
            gcongr
            · exact norm_add_le _ _
            · rw [norm_smul_of_nonneg hν₀]
      _ ≤ (|(RC - apRadius ν (e q₁.1) q₁.2) - (RC - apRadius ν (e q₂.1) q₂.2)| * 1 +
            |RC - apRadius ν (e q₁.1) q₁.2| *
              ‖unitVec (e q₁.1 - q₁.2) - unitVec (e q₂.1 - q₂.2)‖) +
          ν * ((apAlpha ν * ν + apBeta ν) * ‖q₁ - q₂‖) := by
            gcongr
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (norm_unitVec_le_one _) (abs_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (apGamma ν * ((ν + 1) * ‖q₁ - q₂‖) * 1 +
            M * ((2 / (d₀ / 2)) * ((ν + 1) * ‖q₁ - q₂‖))) +
          ν * ((apAlpha ν * ν + apBeta ν) * ‖q₁ - q₂‖) := by gcongr
      _ = Lz * ‖q₁ - q₂‖ := by dsimp [Lz]; ring
  have hlaw_lip : LocallyLipschitzOn (augDomain ν t₀ δ xE₀ xP₀ xE)
      (fun q : ℝ × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ (e q.1) q.2) :=
    locallyLipschitzOn_unitVec_comp
      (hz_lip.mono fun _ h ↦ h.1) (fun _ h ↦ h.2)
  intro q hq
  obtain ⟨K, u, hu, hlip⟩ := hlaw_lip hq
  refine ⟨K, u, hu, LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  rw [dist_eq_norm, Prod.norm_def, show (augField ν t₀ δ xE₀ xP₀ xE q₁ -
    augField ν t₀ δ xE₀ xP₀ xE q₂).1 = 0 by simp [augField], norm_zero]
  have hnorm_le : ‖(pursuitFeedbackLaw ν xE₀ xP₀ δ (e q₁.1) q₁.2 -
      pursuitFeedbackLaw ν xE₀ xP₀ δ (e q₂.1) q₂.2)‖ ≤ K * dist q₁ q₂ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul q₁ hq₁ q₂ hq₂
  simpa [augField] using hnorm_le

omit [CompleteSpace E] in
/-- First coordinate of any forward solution of `augField` starting at `(0, xP₀)` satisfies
`q s = (s, (q s).2)`. -/
private lemma fst_eq_of_isLocalForwardODESol_aug {ν t₀ δ : ℝ} {xE₀ xP₀ : E} {xE : ℝ → E}
    {Ω : Set (ℝ × E)} {T : ℝ} {q : ℝ → ℝ × E}
    (hq : ODE.IsLocalForwardODESol (augField ν t₀ δ xE₀ xP₀ xE) Ω (0, xP₀) T q) :
    ∀ s ∈ Icc 0 T, (q s).1 = s := by
  let f : ℝ → ℝ := fun s ↦ (q s).1 - s
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (continuous_fst.comp_continuousOn hq.continuousOn).sub continuousOn_id
  have hf_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt f 0 (Ici s) s := fun s hs ↦ by
    have hd1 : HasDerivWithinAt (fun u ↦ (q u).1) 1 (Ici s) s := by
      have hd := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s
        (hq.hasDerivWithinAt_Ici hs)
      change HasDerivWithinAt (fun u ↦ (q u).1) ((ContinuousLinearMap.fst ℝ ℝ E) _) (Ici s) s
        at hd
      simpa [augField] using hd
    have hd2 := hd1.sub ((hasDerivAt_id s).hasDerivWithinAt (s := Ici s))
    change HasDerivWithinAt f (1 - 1) (Ici s) s at hd2
    simpa using hd2
  have hf0 := constant_of_has_deriv_right_zero hf_cont hf_deriv
  intro s hs
  have h := hf0 s hs
  simp [f, hq.apply_zero] at h
  linarith

omit [CompleteSpace E] in
/-- Same first-coordinate identity for half-open forward solutions on `[0, T)`. -/
private lemma fst_eq_of_isForwardODESolIco_aug {ν t₀ δ : ℝ} {xE₀ xP₀ : E} {xE : ℝ → E}
    {Ω : Set (ℝ × E)} {T : ℝ} {q : ℝ → ℝ × E}
    (hq : ODE.IsForwardODESolIco (augField ν t₀ δ xE₀ xP₀ xE) Ω (0, xP₀) T q) :
    ∀ s ∈ Ico 0 T, (q s).1 = s := fun s hs ↦
  fst_eq_of_isLocalForwardODESol_aug (hq.restrict_Icc hs.1 hs.2) s ⟨hs.1, le_rfl⟩

/-- **Main Closed-Loop Pursuit Strategy Theorem (Theorem 1)**:
For any real Hilbert space `E`, speed ratio `ν ∈ (0, 1)`, inflation `δ > 0`, distinct initial
positions `xE₀ ≠ xP₀`, initial time `t₀`, and any `ν`-simple-motion evader trajectory `xE`
starting at `xE t₀ = xE₀`, there exist a finite capture time `tCapture ≥ t₀` and a closed-loop
pursuit trajectory `xP` solving `ẋ_P = pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)` such that:
1. `IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture` (and `xP` stays at `xE tCapture` for
   `t ≥ tCapture`, making it a global `1`-Carathéodory control trajectory),
2. **Invariance**: `apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ)` for all
   `t ∈ [t₀, tCapture]` (and for all `t ∈ (t₀, tCapture]`),
3. **Finite-time capture bound**:
   `xP tCapture = xE tCapture` with
   `tCapture ≤ t₀ + 2 * (1 + ν⁻¹) * R_C * Real.log (R_C / δ)`,
4. **Lyapunov exponential growth**: for all `t ∈ [t₀, tCapture]`,
   `δ ^ 2 * Real.exp (ν * (t - t₀) / ((1 + ν) * R_C)) ≤ lyapV ν x_C R_C (xE t) (xP t)`. -/
theorem theorem_pursuer_strategy {ν t₀ δ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hδ : 0 < δ)
    {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t, tCapture ≤ t → xP t = xP tCapture) ∧
      (∀ t ∈ Icc t₀ tCapture, apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ)) ∧
      (∀ t ∈ Icc t₀ tCapture,
        δ ^ 2 * Real.exp (ν * (t - t₀) / ((1 + ν) * captureRadius ν xE₀ xP₀ δ)) ≤
          lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (xE t) (xP t)) ∧
      tCapture ≤ t₀ + 2 * (1 + ν⁻¹) * captureRadius ν xE₀ xP₀ δ *
        Real.log (captureRadius ν xE₀ xP₀ δ / δ) := by
  let xC := captureCenter ν xE₀ xP₀
  let RC := captureRadius ν xE₀ xP₀ δ
  have hRC_pos : 0 < RC := captureRadius_pos hν₀.le hν₁ xE₀ xP₀ hδ
  let Ω := augDomain ν t₀ δ xE₀ xP₀ xE
  let v := augField ν t₀ δ xE₀ xP₀ xE
  have hΩ_open : IsOpen Ω := isOpen_augDomain hxE
  have hv_lip : LocallyLipschitzOn Ω v := locallyLipschitzOn_augField hν₀.le hν₁ hxE
  have h0_mem : (0, xP₀) ∈ Ω := init_mem_augDomain hxE hne hδ.ne'
  have hno_global : ¬ ∃ q : ℝ → ℝ × E, ODE.IsGlobalForwardODESol v Ω (0, xP₀) q := by
    rintro ⟨q, hq⟩
    have hV_on : ∀ s : ℝ, 0 ≤ s →
        0 < dMin ν xC RC (clampedEvader t₀ xE s) (q s).2 ∧
        δ ^ 2 * Real.exp (ν * s / ((1 + ν) * RC)) ≤
          lyapV ν xC RC (clampedEvader t₀ xE s) (q s).2 := by
      intro s hs
      have hloc := hq.restrict_Icc hs
      have hp_cont : ContinuousOn (fun u ↦ (q u).2) (Icc 0 s) :=
        continuous_snd.comp_continuousOn hloc.continuousOn
      have hp_deriv : ∀ u ∈ Ico 0 s,
          HasDerivWithinAt (fun w ↦ (q w).2)
            (unitVec (zPursuer ν xC RC (clampedEvader t₀ xE u) (q u).2)) (Ici u) u := by
        intro u hu
        have hfst := fst_eq_of_isLocalForwardODESol_aug hloc u (Ico_subset_Icc_self hu)
        have hd := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt u
          (hloc.hasDerivWithinAt_Ici hu)
        change HasDerivWithinAt (fun w ↦ (q w).2) ((ContinuousLinearMap.snd ℝ ℝ E) _) (Ici u) u
          at hd
        simpa [v, augField, pursuitFeedbackLaw_def, xC, RC, hfst] using hd
      have hne_u : ∀ u ∈ Ico 0 s, clampedEvader t₀ xE u ≠ (q u).2 := fun u hu ↦ by
        have hmem := hloc.mem_domain (Ico_subset_Icc_self hu)
        have hfst := fst_eq_of_isLocalForwardODESol_aug hloc u (Ico_subset_Icc_self hu)
        have h1 := hmem.1
        rw [hfst] at h1
        exact h1.symm
      have he_lip_s : ∀ a b, a ∈ Icc 0 s → b ∈ Icc 0 s →
          ‖clampedEvader t₀ xE b - clampedEvader t₀ xE a‖ ≤ ν * |b - a| := by
        intro a b _ _
        have := (lipschitzWith_clampedEvader hxE).dist_le_mul b a
        rwa [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
          Real.coe_toNNReal _ hν₀.le] at this
      have hlb := lyapV_exp_lower_bound_of_sol hν₀.le hν₁ hδ hs
        (by rw [clampedEvader_of_nonneg t₀ xE le_rfl, add_zero, hxE.apply_init])
        (by rw [hloc.apply_zero]) he_lip_s hp_cont hp_deriv hne_u
      exact ⟨hlb.1 s ⟨hs, le_rfl⟩, hlb.2 s ⟨hs, le_rfl⟩⟩
    obtain ⟨S, hS⟩ := exists_nat_gt (RC ^ 2 / δ ^ 2 * ((1 + ν) * RC / ν) + 1)
    have hS_res := hV_on S (Nat.cast_nonneg S)
    have hbd : δ ^ 2 * Real.exp (ν * (S : ℝ) / ((1 + ν) * RC)) ≤ RC ^ 2 :=
      hS_res.2.trans (lyapV_le_sq hν₀.le hν₁ hS_res.1.le)
    have hexp_ge : 1 + ν * (S : ℝ) / ((1 + ν) * RC) ≤
        Real.exp (ν * (S : ℝ) / ((1 + ν) * RC)) := by
      linarith [Real.add_one_le_exp (ν * (S : ℝ) / ((1 + ν) * RC))]
    have hcontra : RC ^ 2 / δ ^ 2 < 1 + ν * (S : ℝ) / ((1 + ν) * RC) := by
      have hmul := mul_lt_mul_of_pos_right hS (show 0 < ν / ((1 + ν) * RC) by positivity)
      have hrew : (RC ^ 2 / δ ^ 2 * ((1 + ν) * RC / ν) + 1) * (ν / ((1 + ν) * RC)) =
          RC ^ 2 / δ ^ 2 + ν / ((1 + ν) * RC) := by
        field_simp [hν₀.ne', hRC_pos.ne', (show (1 + ν) ≠ 0 by positivity)]
      rw [hrew] at hmul
      have hrew2 : (S : ℝ) * (ν / ((1 + ν) * RC)) = ν * (S : ℝ) / ((1 + ν) * RC) := by ring
      linarith [show 0 < ν / ((1 + ν) * RC) by positivity]
    have hbd2 : (1 + ν * (S : ℝ) / ((1 + ν) * RC)) * δ ^ 2 ≤ RC ^ 2 := by
      nlinarith [sq_pos_of_pos hδ]
    have hcontra2 : RC ^ 2 < (1 + ν * (S : ℝ) / ((1 + ν) * RC)) * δ ^ 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hδ)] at hcontra
      linarith
    linarith
  rcases ODE.exists_globalForwardODESol_or_compact_exit hΩ_open hv_lip h0_mem with
    ⟨q, hq, _⟩ | ⟨T_max, hT_pos, q, _, hq_sol, _, hexit⟩
  · exact absurd ⟨q, hq⟩ hno_global
  let p : ℝ → E := fun s ↦ (q s).2
  have hp_lip : LipschitzOnWith 1 p (Ico 0 T_max) := by
    refine (convex_Ico 0 T_max).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun s ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ (clampedEvader t₀ xE s) (p s))
      (fun s hs ↦ ?_) (fun s _ ↦ ?_)
    · have hfst := fst_eq_of_isForwardODESolIco_aug hq_sol s hs
      have hd := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s
        (hq_sol.hasDerivWithinAt hs)
      change HasDerivWithinAt p ((ContinuousLinearMap.snd ℝ ℝ E) _) (Ico 0 T_max) s at hd
      simpa [p, v, augField, pursuitFeedbackLaw_def, hfst] using hd
    · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact norm_pursuitFeedbackLaw_le_one _ _ _ _ _ _
  have hp_cauchy : Cauchy (Filter.map p (𝓝[<] T_max)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    refine ⟨p '' Ioo (max 0 (T_max - ε / 2)) T_max, ?_, ?_⟩
    · exact Filter.image_mem_map (Ioo_mem_nhdsLT (max_lt hT_pos (by linarith)))
    · rintro y ⟨s, hs, rfl⟩ z ⟨t, ht, rfl⟩
      have hs_ico : s ∈ Ico 0 T_max := ⟨(le_max_left _ _).trans hs.1.le, hs.2⟩
      have ht_ico : t ∈ Ico 0 T_max := ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
      have hdist := hp_lip.dist_le_mul s hs_ico t ht_ico
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
      have hs_lo : T_max - ε / 2 < s := (le_max_right _ _).trans_lt hs.1
      have ht_lo : T_max - ε / 2 < t := (le_max_right _ _).trans_lt ht.1
      have hs_hi : s < T_max := hs.2
      have ht_hi : t < T_max := ht.2
      have habs : |s - t| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact hdist.trans_lt (habs.trans (by linarith))
  obtain ⟨p_lim, hp_lim⟩ := CompleteSpace.complete hp_cauchy
  let p_ext : ℝ → E := fun s ↦ if s < T_max then p s else p_lim
  have hp_ext_lip : LipschitzOnWith 1 p_ext (Icc 0 T_max) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [NNReal.coe_one, one_mul]
    have h_to_lim : ∀ u ∈ Ico 0 T_max, dist (p u) p_lim ≤ dist u T_max := by
      intro u hu
      have hlim1 : Tendsto (fun w ↦ dist (p u) (p w)) (𝓝[<] T_max) (𝓝 (dist (p u) p_lim)) :=
        tendsto_const_nhds.dist hp_lim
      have hlim2 : Tendsto (fun w : ℝ ↦ dist u w) (𝓝[<] T_max) (𝓝 (dist u T_max)) :=
        (tendsto_const_nhds.dist tendsto_id).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ w in 𝓝[<] T_max, dist (p u) (p w) ≤ dist u w := by
        filter_upwards [Ioo_mem_nhdsLT hT_pos] with w hw
        exact by simpa [NNReal.coe_one, one_mul] using
          hp_lip.dist_le_mul u hu w ⟨hw.1.le, hw.2⟩
      exact le_of_tendsto_of_tendsto hlim1 hlim2 hev
    rcases hs.2.eq_or_lt with hs_eq | hs_lt <;> rcases ht.2.eq_or_lt with ht_eq | ht_lt
    · rw [hs_eq, ht_eq, dist_self, dist_self]
    · rw [hs_eq]
      simp only [p_ext, ite_eq_right (lt_irrefl T_max), ite_eq_left ht_lt]
      rw [dist_comm, Real.dist_eq, abs_sub_comm, ← Real.dist_eq]
      exact h_to_lim t ⟨ht.1, ht_lt⟩
    · rw [ht_eq]
      simp only [p_ext, ite_eq_left hs_lt, ite_eq_right (lt_irrefl T_max)]
      exact h_to_lim s ⟨hs.1, hs_lt⟩
    · simp only [p_ext, ite_eq_left hs_lt, ite_eq_left ht_lt]
      simpa [NNReal.coe_one, one_mul] using hp_lip.dist_le_mul s ⟨hs.1, hs_lt⟩ t ⟨ht.1, ht_lt⟩
  have hp_ext_cont : ContinuousOn p_ext (Icc 0 T_max) := hp_ext_lip.continuousOn
  have hp_ext_bounds :
      (∀ s ∈ Icc 0 T_max, 0 < dMin ν xC RC (clampedEvader t₀ xE s) (p_ext s)) ∧
      (∀ s ∈ Icc 0 T_max,
        δ ^ 2 * Real.exp (ν * s / ((1 + ν) * RC)) ≤
          lyapV ν xC RC (clampedEvader t₀ xE s) (p_ext s)) := by
    refine lyapV_exp_lower_bound_of_sol hν₀.le hν₁ hδ hT_pos.le
      (by rw [clampedEvader_of_nonneg t₀ xE le_rfl, add_zero, hxE.apply_init])
      (by simp [p_ext, p, hT_pos, hq_sol.apply_zero]) ?_ hp_ext_cont ?_ ?_
    · intro s t _ _
      have := (lipschitzWith_clampedEvader hxE).dist_le_mul t s
      rwa [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
        Real.coe_toNNReal _ hν₀.le] at this
    · intro s hs
      have hfst := fst_eq_of_isForwardODESolIco_aug hq_sol s hs
      have hd : HasDerivWithinAt p
          (unitVec (zPursuer ν xC RC (clampedEvader t₀ xE s) (p s))) (Ici s) s := by
        have hcomp := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s
          (hq_sol.hasDerivWithinAt_Ici hs)
        change HasDerivWithinAt p ((ContinuousLinearMap.snd ℝ ℝ E) _) (Ici s) s at hcomp
        simpa [p, v, augField, pursuitFeedbackLaw_def, xC, RC, hfst] using hcomp
      have hp_eq : p_ext s = p s := ite_eq_left hs.2
      have hmem : Ico s T_max ∈ 𝓝[Ici s] s :=
        mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2)) fun _ h ↦ h
      have hd_ext : HasDerivWithinAt p_ext
          (unitVec (zPursuer ν xC RC (clampedEvader t₀ xE s) (p_ext s))) (Ico s T_max) s := by
        have hcongr : ∀ u ∈ Ico s T_max, p_ext u = p u := fun u hu ↦ ite_eq_left hu.2
        have hp_eq' : p_ext s = p s := hp_eq
        rw [hp_eq']
        exact (hd.mono Ico_subset_Ici_self).congr hcongr hp_eq'
      exact hd_ext.mono_of_mem_nhdsWithin hmem
    · intro s hs
      have hmem := hq_sol.mem_domain hs
      have hfst := fst_eq_of_isForwardODESolIco_aug hq_sol s hs
      have hp_eq : p_ext s = p s := ite_eq_left hs.2
      rw [hp_eq]
      have hne_q := hmem.1
      rw [hfst] at hne_q
      exact hne_q.symm
  have hp_lim_eq : p_lim = clampedEvader t₀ xE T_max := by
    by_contra hne_lim
    let K : Set (ℝ × E) := (fun s ↦ (s, p_ext s)) '' Icc 0 T_max
    have hK_comp : IsCompact K :=
      isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hp_ext_cont)
    have hK_sub : K ⊆ Ω := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.2.eq_or_lt with hs_eq | hs_lt
      · rw [hs_eq]
        have hp_at : p_ext T_max = p_lim := ite_eq_right (lt_irrefl T_max)
        have hne_e : clampedEvader t₀ xE T_max ≠ p_lim := Ne.symm hne_lim
        have hd_pos : 0 < dMin ν xC RC (clampedEvader t₀ xE T_max) p_lim := by
          have h := hp_ext_bounds.1 T_max ⟨hT_pos.le, le_rfl⟩
          rwa [hp_at] at h
        refine ⟨?_, ?_⟩
        · simpa [hp_at] using hne_lim
        · simpa [hp_at] using zPursuer_ne_zero_of_dMin_pos hν₀.le hν₁.le hne_e hd_pos
      · have hmem := hq_sol.mem_domain ⟨hs.1, hs_lt⟩
        have hfst := fst_eq_of_isForwardODESolIco_aug hq_sol s ⟨hs.1, hs_lt⟩
        have hp_eq : p_ext s = p s := ite_eq_left hs_lt
        have hpair : (s, p_ext s) = q s := Prod.ext hfst.symm (by simp [p, hp_eq])
        change (s, p_ext s) ∈ Ω
        rw [hpair]
        exact hmem
    obtain ⟨s₀, hs₀, hout⟩ := hexit K hK_comp hK_sub
    have hmem_K : q s₀ ∈ K := by
      refine ⟨s₀, ⟨hs₀.1, hs₀.2.le⟩, ?_⟩
      have hfst := fst_eq_of_isForwardODESolIco_aug hq_sol s₀ ⟨hs₀.1, hs₀.2⟩
      have hp_eq : p_ext s₀ = p s₀ := ite_eq_left hs₀.2
      exact Prod.ext hfst.symm (by simp [p, hp_eq])
    exact hout s₀ ⟨le_rfl, hs₀.2⟩ hmem_K
  let tCapture : ℝ := t₀ + T_max
  let xP : ℝ → E := fun t ↦ p_ext (min (max (t - t₀) 0) T_max)
  have hxP_eq_ext : ∀ s ∈ Icc 0 T_max, xP (t₀ + s) = p_ext s := fun s hs ↦ by
    simp only [xP, add_sub_cancel_left, max_eq_left hs.1, min_eq_left hs.2]
  have hxP_lip : IsSimpleMotionCurve xP₀ t₀ 1 xP := by
    refine (isSimpleMotionCurve_iff_lipschitzOnWith xP₀ t₀ 1 xP).mpr ⟨zero_le_one, ?_, ?_⟩
    · rw [← add_zero t₀, hxP_eq_ext 0 ⟨le_rfl, hT_pos.le⟩]
      simp [p_ext, p, hT_pos, hq_sol.apply_zero]
    · refine LipschitzOnWith.of_dist_le_mul fun t _ s _ ↦ ?_
      rw [Real.toNNReal_one, NNReal.coe_one, one_mul, Real.dist_eq]
      have ht_mem : min (max (t - t₀) 0) T_max ∈ Icc 0 T_max :=
        ⟨le_min (le_max_right _ _) hT_pos.le, min_le_right _ _⟩
      have hs_mem : min (max (s - t₀) 0) T_max ∈ Icc 0 T_max :=
        ⟨le_min (le_max_right _ _) hT_pos.le, min_le_right _ _⟩
      have h1 := hp_ext_lip.dist_le_mul _ ht_mem _ hs_mem
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      have h2 : |min (max (t - t₀) 0) T_max - min (max (s - t₀) 0) T_max| ≤
          |max (t - t₀) 0 - max (s - t₀) 0| := by
        have hmin := (LipschitzWith.id (α := ℝ)).const_min T_max |>.dist_le_mul
          (max (t - t₀) 0) (max (s - t₀) 0)
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq, min_comm _ T_max] using hmin
      have h3 : |max (t - t₀) 0 - max (s - t₀) 0| ≤ |(t - t₀) - (s - t₀)| := by
        have hmax := (LipschitzWith.id (α := ℝ)).const_max 0 |>.dist_le_mul (t - t₀) (s - t₀)
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq, max_comm _ (0 : ℝ)] using hmax
      have h4 : |(t - t₀) - (s - t₀)| = |t - s| := by ring_nf
      exact h1.trans (h2.trans (h3.trans_eq h4))
  have hxP_sol : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture := by
    refine ⟨by dsimp [tCapture]; linarith, hxP_lip, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · let s := t - t₀
      have hs : s ∈ Ico 0 T_max :=
        ⟨sub_nonneg.mpr ht.1, by dsimp [tCapture] at ht; linarith [ht.2]⟩
      have hmaps : MapsTo (fun u : ℝ ↦ u - t₀) (Ico t₀ tCapture) (Ico 0 T_max) := fun u hu ↦
        ⟨sub_nonneg.mpr hu.1, by dsimp [tCapture] at hu; linarith [hu.2]⟩
      have hfst := fst_eq_of_isForwardODESolIco_aug hq_sol s hs
      have hd_p : HasDerivWithinAt p
          (pursuitFeedbackLaw ν xE₀ xP₀ δ (clampedEvader t₀ xE s) (p s)) (Ico 0 T_max) s := by
        have hd := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s
          (hq_sol.hasDerivWithinAt hs)
        change HasDerivWithinAt p ((ContinuousLinearMap.snd ℝ ℝ E) _) (Ico 0 T_max) s at hd
        simpa [p, v, augField, pursuitFeedbackLaw_def, hfst] using hd
      have hd_sub : HasDerivWithinAt (fun u ↦ p (u - t₀))
          (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ico t₀ tCapture) t := by
        have hid : HasDerivWithinAt (fun u : ℝ ↦ u - t₀) 1 (Ico t₀ tCapture) t :=
          ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
        have he_eq : clampedEvader t₀ xE s = xE t := by
          rw [clampedEvader_of_nonneg t₀ xE hs.1]
          simp [s]
        have hxP_eq : p s = xP t := by
          have := hxP_eq_ext s (Ico_subset_Icc_self hs)
          rw [add_sub_cancel] at this
          rw [this]
          exact (ite_eq_left hs.2).symm
        have hd_pt : HasDerivWithinAt p
            (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ico 0 T_max) (t - t₀) := by
          simpa only [s, he_eq, hxP_eq] using hd_p
        have hcomp := hd_pt.scomp t hid hmaps
        simpa [Function.comp_def, smul_eq_mul, one_smul] using hcomp
      refine hd_sub.congr (fun u hu ↦ ?_) ?_
      · have hu_s : u - t₀ ∈ Ico 0 T_max := hmaps hu
        have := hxP_eq_ext (u - t₀) (Ico_subset_Icc_self hu_s)
        rw [add_sub_cancel] at this
        rw [this]
        exact ite_eq_left hu_s.2
      · have := hxP_eq_ext s (Ico_subset_Icc_self hs)
        rw [add_sub_cancel] at this
        rw [this]
        exact ite_eq_left hs.2
    · have hcap : xP tCapture = p_ext T_max := hxP_eq_ext T_max ⟨hT_pos.le, le_rfl⟩
      rw [hcap]
      simp only [p_ext, ite_eq_right (lt_irrefl T_max)]
      rw [hp_lim_eq, clampedEvader_of_nonneg t₀ xE hT_pos.le]
    · let s := t - t₀
      have hs : s ∈ Ico 0 T_max :=
        ⟨sub_nonneg.mpr ht.1, by dsimp [tCapture] at ht; linarith [ht.2]⟩
      have hxP_eq : xP t = p s := by
        have := hxP_eq_ext s (Ico_subset_Icc_self hs)
        rw [add_sub_cancel] at this
        rw [this]
        exact ite_eq_left hs.2
      have hxE_eq : xE t = clampedEvader t₀ xE s := by
        rw [clampedEvader_of_nonneg t₀ xE hs.1]
        simp [s]
      have hmem := hq_sol.mem_domain hs
      have hfst := fst_eq_of_isForwardODESolIco_aug hq_sol s hs
      rw [hxP_eq, hxE_eq]
      have hmem1 := hmem.1
      have hmem2 := hmem.2
      rw [hfst] at hmem1 hmem2
      exact ⟨hmem1, hmem2⟩
  refine ⟨tCapture, xP, hxP_sol, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have ht_ge : T_max ≤ max (t - t₀) 0 := le_max_of_le_left (by dsimp [tCapture] at ht; linarith)
    have hcap_min : min (max (tCapture - t₀) 0) T_max = T_max := by
      rw [show tCapture - t₀ = T_max by dsimp [tCapture]; ring, max_eq_left hT_pos.le, min_self]
    simp [xP, min_eq_right ht_ge, hcap_min]
  · let s := t - t₀
    have hs : s ∈ Icc 0 T_max :=
      ⟨sub_nonneg.mpr ht.1, by dsimp [tCapture] at ht; linarith [ht.2]⟩
    have hxP_eq : xP t = p_ext s := by
      have := hxP_eq_ext s hs; rwa [add_sub_cancel] at this
    have hxE_eq : xE t = clampedEvader t₀ xE s := by
      rw [clampedEvader_of_nonneg t₀ xE hs.1]; simp [s]
    rw [hxP_eq, hxE_eq]
    exact apDisk_subset_interior_captureDisk_of_dMin_pos hν₀.le hν₁ (hp_ext_bounds.1 s hs)
  · let s := t - t₀
    have hs : s ∈ Icc 0 T_max :=
      ⟨sub_nonneg.mpr ht.1, by dsimp [tCapture] at ht; linarith [ht.2]⟩
    have hxP_eq : xP t = p_ext s := by
      have := hxP_eq_ext s hs; rwa [add_sub_cancel] at this
    have hxE_eq : xE t = clampedEvader t₀ xE s := by
      rw [clampedEvader_of_nonneg t₀ xE hs.1]; simp [s]
    rw [hxP_eq, hxE_eq]
    exact hp_ext_bounds.2 s hs
  · have hT_bound := hp_ext_bounds.2 T_max ⟨hT_pos.le, le_rfl⟩
    have hV_top := lyapV_le_sq hν₀.le hν₁ (hp_ext_bounds.1 T_max ⟨hT_pos.le, le_rfl⟩).le
    have hexp_le : Real.exp (ν * T_max / ((1 + ν) * RC)) ≤ (RC / δ) ^ 2 := by
      have hle : δ ^ 2 * Real.exp (ν * T_max / ((1 + ν) * RC)) ≤ RC ^ 2 := hT_bound.trans hV_top
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hδ)]
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
    have hT_le : T_max ≤ 2 * (1 + ν⁻¹) * RC * Real.log (RC / δ) := by
      have hrew : (1 + ν⁻¹) * RC = (1 + ν) * RC / ν := by
        field_simp [hν₀.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (1 + ν) * RC / ν by positivity)
      have hleft : (1 + ν) * RC / ν * (ν * T_max / ((1 + ν) * RC)) = T_max := by
        field_simp [hν₀.ne', hRC_pos.ne', (show (1 + ν) ≠ 0 by positivity)]
      rw [hleft] at hmul
      calc T_max ≤ (1 + ν) * RC / ν * (2 * Real.log (RC / δ)) := hmul
        _ = 2 * ((1 + ν) * RC / ν) * Real.log (RC / δ) := by ring
        _ = 2 * ((1 + ν⁻¹) * RC) * Real.log (RC / δ) := by rw [← hrew]
        _ = 2 * (1 + ν⁻¹) * RC * Real.log (RC / δ) := by ring
    dsimp [tCapture]
    linarith

/-- Control-trajectory version of `theorem_pursuer_strategy`: takes an evader
`IsControlTrajectory xE₀ t₀ vE ν xE` directly and guarantees capture by a closed-loop pursuit
trajectory realizing an `IsControlTrajectory` with velocity `pursuitLawVel`. -/
theorem theorem_pursuer_strategy_of_control {ν t₀ δ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hδ : 0 < δ)
    {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {vE xE : ℝ → E}
    (hxE : IsControlTrajectory xE₀ t₀ vE ν xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      IsControlTrajectory xP₀ t₀ (pursuitLawVel ν t₀ δ xE₀ xP₀ xE xP tCapture) 1 xP ∧
      (∀ t ∈ Icc t₀ tCapture, apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ)) ∧
      tCapture ≤ t₀ + 2 * (1 + ν⁻¹) * captureRadius ν xE₀ xP₀ δ *
        Real.log (captureRadius ν xE₀ xP₀ δ / δ) := by
  obtain ⟨tCapture, xP, hsol, hstay, hinv, _, hbound⟩ :=
    theorem_pursuer_strategy hν₀ hν₁ hδ hne hxE.to_isSimpleMotionCurve
  exact ⟨tCapture, xP, hsol, hsol.isControlTrajectory hxE.continuousOn hstay, hinv, hbound⟩

/-- **Remark 2 (Low-Speed Evader)**: if the evader has true maximum speed `νTrue ≤ ν < 1`
(`0 ≤ νTrue`, `0 < ν`), all guarantees of Theorem 1 computed using speed ratio `ν` hold
verbatim. -/
theorem theorem_pursuer_strategy_of_le_speed {νTrue ν t₀ δ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hle : νTrue ≤ ν) (hδ : 0 < δ) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ νTrue xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t, tCapture ≤ t → xP t = xP tCapture) ∧
      (∀ t ∈ Icc t₀ tCapture, apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ)) ∧
      (∀ t ∈ Icc t₀ tCapture,
        δ ^ 2 * Real.exp (ν * (t - t₀) / ((1 + ν) * captureRadius ν xE₀ xP₀ δ)) ≤
          lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (xE t) (xP t)) ∧
      tCapture ≤ t₀ + 2 * (1 + ν⁻¹) * captureRadius ν xE₀ xP₀ δ *
        Real.log (captureRadius ν xE₀ xP₀ δ / δ) :=
  theorem_pursuer_strategy hν₀ hν₁ hδ hne (hxE.mono_speed hle)

end AugmentedODE

end Papers.arxiv_2111_09205

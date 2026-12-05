module

public import Papers.arxiv_2106_11224.DwellTimeSignals

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Source Erratum for `\eqref{W-dot}` (`ISS-2.tex:355`) Over Concatenation-Closed Signals

Explicit counterexample (`literalWdot_counterexample`) showing that restricting the Chetaev
boundary positivity condition `\eqref{W-dot}` (`ISS-2.tex:355`, `arXiv:2106.11224v1`) to nonzero
disturbances `ξ ≠ 0` (`IsLiteralWdot`) rather than nonzero states `x ≠ 0`
(`IsISSLyapunovFunction`) fails to imply `IsImpulsiveISS`, even over genuine `L^\infty(ℝ)`
concatenation-closed continuous signals `LocStepSignal` (`IsContinuousInputSpace` and
`IsConcatClosedInputSpace`) and bounded discrete signals `ℕ →ᵇ ℝ` (`IsDiscreteInputSpace`).

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`):
  * Definition 6, `\eqref{W-dot}` (`ISS-2.tex:355`): `literalWdot_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Planar Rotating-Sector Counterexample Flow `ceFlow` -/

section RotatingSectorFlow

private def ceR2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 + (x 1) ^ 2
private def ceCos2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ((x 0) ^ 2 - (x 1) ^ 2) / ceR2 x
private def ceSin2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (2 * x 0 * x 1) / ceR2 x

private def ceAng (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (2 * dt) * ceCos2 x - Real.sin (2 * dt) * ceSin2 x

private def ceGain (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp ((1 / 2) * (Real.sin (2 * dt) * ceCos2 x + (Real.cos (2 * dt) - 1) * ceSin2 x))

private def ceFlow (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ceR2 x = 0 then 0 else ceGain dt x •
    !₂[Real.cos dt * x 0 - Real.sin dt * x 1, Real.sin dt * x 0 + Real.cos dt * x 1]

private lemma ceRot_sq (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (Real.cos dt * x 0 - Real.sin dt * x 1) ^ 2 +
      (Real.sin dt * x 0 + Real.cos dt * x 1) ^ 2 = ceR2 x := by
  dsimp [ceR2]; linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * Real.sin_sq_add_cos_sq dt

private lemma ceFlow_zero (x : EuclideanSpace ℝ (Fin 2)) : ceFlow 0 x = x := by
  by_cases hr0 : ceR2 x = 0
  · simp only [ceFlow, hr0, ↓reduceIte]; dsimp only [ceR2] at hr0
    have h0 : x 0 = 0 :=
      sq_eq_zero_iff.mp (by dsimp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have h1 : x 1 = 0 :=
      sq_eq_zero_iff.mp (by dsimp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    ext i; fin_cases i <;> simp [h0, h1]
  · simp only [ceFlow, hr0, ↓reduceIte, show ceGain 0 x = 1 by simp [ceGain], one_smul]
    ext i; fin_cases i <;> simp

private lemma ceFlow_add (dt₁ dt₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ceFlow dt₂ (ceFlow dt₁ x) = ceFlow (dt₁ + dt₂) x := by
  by_cases hr0 : ceR2 x = 0
  · simp only [ceFlow, hr0, ↓reduceIte]; simp [ceR2]
  · simp only [ceFlow, hr0, ↓reduceIte]
    set y := ceGain dt₁ x •
      !₂[Real.cos dt₁ * x 0 - Real.sin dt₁ * x 1, Real.sin dt₁ * x 0 + Real.cos dt₁ * x 1]
    have hy0 : y 0 = ceGain dt₁ x * (Real.cos dt₁ * x 0 - Real.sin dt₁ * x 1) := by simp [y]
    have hy1 : y 1 = ceGain dt₁ x * (Real.sin dt₁ * x 0 + Real.cos dt₁ * x 1) := by simp [y]
    have hrot := ceRot_sq dt₁ x
    have hy_r2 : ceR2 y = (ceGain dt₁ x) ^ 2 * ceR2 x := by
      dsimp [ceR2] at hrot ⊢; rw [hy0, hy1]; linear_combination (ceGain dt₁ x) ^ 2 * hrot
    have hg_ne : ceGain dt₁ x ≠ 0 := (Real.exp_pos _).ne'
    have hy_ne : ceR2 y ≠ 0 := by rw [hy_r2]; exact mul_ne_zero (pow_ne_zero 2 hg_ne) hr0
    have hcos2 : ceCos2 y = ceAng dt₁ x := by
      dsimp [ceCos2, ceSin2, ceAng]; rw [hy_r2, hy0, hy1, Real.cos_two_mul, Real.sin_two_mul]
      field_simp [hg_ne, hr0]
      linear_combination ((x 1) ^ 2 - (x 0) ^ 2) * Real.sin_sq_add_cos_sq dt₁
    have hsin2 : ceSin2 y = Real.sin (2 * dt₁) * ceCos2 x + Real.cos (2 * dt₁) * ceSin2 x := by
      dsimp [ceCos2, ceSin2]; rw [hy_r2, hy0, hy1, Real.cos_two_mul, Real.sin_two_mul]
      field_simp [hg_ne, hr0]; linear_combination -(x 0 * x 1) * Real.sin_sq_add_cos_sq dt₁
    have hgain : ceGain dt₂ y * ceGain dt₁ x = ceGain (dt₁ + dt₂) x := by
      dsimp only [ceGain]; rw [← Real.exp_add, hcos2, hsin2, ceAng,
        show 2 * (dt₁ + dt₂) = 2 * dt₁ + 2 * dt₂ by ring, Real.sin_add, Real.cos_add]
      congr 1; ring
    change (if ceR2 y = 0 then 0 else _) = _; simp only [hy_ne, ↓reduceIte]
    ext i; fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, hy0, hy1, Real.sin_add,
      Real.cos_add] <;> dsimp
    · linear_combination (Real.cos dt₂ * (Real.cos dt₁ * x 0 - Real.sin dt₁ * x 1) -
        Real.sin dt₂ * (Real.sin dt₁ * x 0 + Real.cos dt₁ * x 1)) * hgain
    · linear_combination (Real.sin dt₂ * (Real.cos dt₁ * x 0 - Real.sin dt₁ * x 1) +
        Real.cos dt₂ * (Real.sin dt₁ * x 0 + Real.cos dt₁ * x 1)) * hgain

private lemma ceFlow_continuous (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun dt ↦ ceFlow dt x) := by
  by_cases hr0 : ceR2 x = 0
  · simp only [ceFlow, hr0, ↓reduceIte]; exact continuous_const
  · simp only [ceFlow, hr0, ↓reduceIte]
    refine Continuous.smul (Real.continuous_exp.comp (continuous_const.mul
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const).add
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const).mul
        continuous_const)))) ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi ?_))
    intro i; fin_cases i <;> [exact (Real.continuous_cos.mul continuous_const).sub
      (Real.continuous_sin.mul continuous_const);
      exact (Real.continuous_sin.mul continuous_const).add
        (Real.continuous_cos.mul continuous_const)]

private lemma ceCos2_sq_add_ceSin2_sq {x : EuclideanSpace ℝ (Fin 2)} (hr0 : ceR2 x ≠ 0) :
    (ceCos2 x) ^ 2 + (ceSin2 x) ^ 2 = 1 := by
  dsimp [ceCos2, ceSin2, ceR2] at hr0 ⊢
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr0)]; ring

private lemma ceFlow_norm_le_exp {dt : ℝ} (hdt : 0 ≤ dt) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ceFlow dt x‖ ≤ Real.exp dt * ‖x‖ := by
  by_cases hr0 : ceR2 x = 0
  · simp only [ceFlow, hr0, ↓reduceIte, norm_zero]; positivity
  · simp only [ceFlow, hr0, ↓reduceIte]
    have hab_sq := ceCos2_sq_add_ceSin2_sq hr0
    let arg : ℝ → ℝ := fun s ↦
      (1 / 2) * (Real.sin (2 * s) * ceCos2 x + (Real.cos (2 * s) - 1) * ceSin2 x)
    have harg_deriv : ∀ s : ℝ, HasDerivAt arg (ceAng s x) s := fun s ↦ by
      have hs := ((Real.hasDerivAt_sin (2 * s)).comp s
        ((hasDerivAt_id s).const_mul 2)).mul_const (ceCos2 x)
      have hc := (((Real.hasDerivAt_cos (2 * s)).comp s
        ((hasDerivAt_id s).const_mul 2)).sub_const 1).mul_const (ceSin2 x)
      exact (((hs.add hc).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [ceAng]; ring)
    have hang_le : ∀ s : ℝ, ceAng s x ≤ 1 := fun s ↦ by
      dsimp [ceAng]; nlinarith [sq_nonneg (Real.cos (2 * s) * ceCos2 x -
        Real.sin (2 * s) * ceSin2 x - 1), Real.sin_sq_add_cos_sq (2 * s),
        sq_nonneg (Real.sin (2 * s) * ceCos2 x + Real.cos (2 * s) * ceSin2 x)]
    have harg_le : arg dt ≤ dt := by
      rcases eq_or_lt_of_le hdt with rfl | hdt_pos
      · simp [arg]
      · have hcont : ContinuousOn arg (Icc 0 dt) :=
          fun s _ ↦ (harg_deriv s).continuousAt.continuousWithinAt
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope arg (fun s ↦ ceAng s x) hdt_pos hcont
          (fun s _ ↦ harg_deriv s)
        have harg0 : arg 0 = 0 := by simp [arg]
        have hslope : arg dt / dt = ceAng c x := by simpa [harg0] using hc.symm
        exact (div_le_one hdt_pos).mp (hslope ▸ hang_le c)
    have hgain : ceGain dt x ≤ Real.exp dt := Real.exp_le_exp.mpr harg_le
    let rot : EuclideanSpace ℝ (Fin 2) :=
      !₂[Real.cos dt * x 0 - Real.sin dt * x 1, Real.sin dt * x 0 + Real.cos dt * x 1]
    have hvec : ‖rot‖ = ‖x‖ := by
      have hsq : ‖rot‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [euclid2_norm_sq, euclid2_norm_sq]; exact ceRot_sq dt x
      nlinarith [norm_nonneg rot, norm_nonneg x]
    rw [norm_smul, Real.norm_of_nonneg (by dsimp [ceGain]; exact (Real.exp_pos _).le)]
    change ceGain dt x * ‖rot‖ ≤ Real.exp dt * ‖x‖; rw [hvec]
    exact mul_le_mul_of_nonneg_right hgain (norm_nonneg x)

private lemma ceFlow_derivs (y₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∃ v' w' : ℝ, HasDerivAt (fun s ↦ ‖ceFlow s y₀‖ ^ 2) v' t ∧
      HasDerivAt (fun s ↦ 2 * (ceFlow s y₀ 0) ^ 2 - (ceFlow s y₀ 1) ^ 2) w' t ∧
      (2 * (ceFlow t y₀ 0) ^ 2 - (ceFlow t y₀ 1) ^ 2 ≤ 0 → v' ≤ -(1 / 2) * ‖ceFlow t y₀‖ ^ 2) ∧
      (0 ≤ 2 * (ceFlow t y₀ 0) ^ 2 - (ceFlow t y₀ 1) ^ 2 → v' ≤ 2 * ‖ceFlow t y₀‖ ^ 2) := by
  by_cases hr0 : ceR2 y₀ = 0
  · have hv0 : (fun s ↦ ‖ceFlow s y₀‖ ^ 2) = fun _ ↦ 0 := by ext s; simp [ceFlow, hr0]
    have hw0 : (fun s ↦ 2 * (ceFlow s y₀ 0) ^ 2 - (ceFlow s y₀ 1) ^ 2) = fun _ ↦ 0 := by
      ext s; simp [ceFlow, hr0]
    refine ⟨0, 0, by rw [hv0]; exact hasDerivAt_const t 0, by rw [hw0]; exact hasDerivAt_const t 0,
      fun _ ↦ by rw [congrFun hv0 t]; simp, fun _ ↦ by rw [congrFun hv0 t]; simp⟩
  · let amp2 : ℝ → ℝ := fun s ↦ (ceGain s y₀) ^ 2
    have hamp2_eq : ∀ s : ℝ, amp2 s =
        Real.exp (Real.sin (2 * s) * ceCos2 y₀ + (Real.cos (2 * s) - 1) * ceSin2 y₀) := fun s ↦ by
      dsimp [amp2, ceGain]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hVe : (fun s ↦ ‖ceFlow s y₀‖ ^ 2) = fun s ↦ amp2 s * ceR2 y₀ := by
      ext s; rw [euclid2_norm_sq]
      simp only [ceFlow, hr0, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrot := ceRot_sq s y₀; dsimp [ceR2, amp2] at hrot ⊢
      linear_combination (ceGain s y₀) ^ 2 * hrot
    have hWe : (fun s ↦ 2 * (ceFlow s y₀ 0) ^ 2 - (ceFlow s y₀ 1) ^ 2) =
        fun s ↦ ((1 + 3 * ceAng s y₀) / 2) * (amp2 s * ceR2 y₀) := by
      ext s; simp only [ceFlow, hr0, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, mul_pow, ← show amp2 s = (ceGain s y₀) ^ 2 from rfl]
      dsimp [ceAng, ceCos2, ceSin2, ceR2] at hr0 ⊢; rw [Real.cos_two_mul, Real.sin_two_mul]
      field_simp [hr0]
      linear_combination (-2 * amp2 s * y₀.ofLp 0 ^ 2 + 4 * amp2 s * y₀.ofLp 1 ^ 2) *
        Real.sin_sq_add_cos_sq s
    have hd_arg : HasDerivAt (fun s ↦ Real.sin (2 * s) * ceCos2 y₀ +
        (Real.cos (2 * s) - 1) * ceSin2 y₀) (2 * ceAng t y₀) t := by
      have hs := ((Real.hasDerivAt_sin (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)).mul_const (ceCos2 y₀)
      have hc := (((Real.hasDerivAt_cos (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)).sub_const 1).mul_const (ceSin2 y₀)
      exact ((hs.add hc).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [ceAng]; ring)
    have hd_amp : HasDerivAt (fun s ↦ amp2 s * ceR2 y₀)
        (2 * ceAng t y₀ * (amp2 t * ceR2 y₀)) t := by
      convert ((Real.hasDerivAt_exp _).comp t hd_arg).mul_const (ceR2 y₀) using 1
      · ext s; dsimp [Function.comp]; rw [hamp2_eq]
      · rw [hamp2_eq]; ring
    have hd_ang : HasDerivAt (fun s ↦ (1 + 3 * ceAng s y₀) / 2)
        (-3 * (Real.sin (2 * t) * ceCos2 y₀ + Real.cos (2 * t) * ceSin2 y₀)) t := by
      have hc := ((Real.hasDerivAt_cos (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)).mul_const (ceCos2 y₀)
      have hs := ((Real.hasDerivAt_sin (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)).mul_const (ceSin2 y₀)
      convert (((hc.sub hs).const_mul 3).const_add 1).div_const 2 using 1
      · ext s; dsimp [ceAng, Function.comp]
      · ring
    have hV_val := congrFun hVe t; have hW_val := congrFun hWe t
    have hamp_pos : 0 < amp2 t * ceR2 y₀ := mul_pos (by rw [hamp2_eq]; exact Real.exp_pos _)
      (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hr0))
    refine ⟨_, _, by rw [hVe]; exact hd_amp, by rw [hWe]; exact hd_ang.mul hd_amp, fun hWle ↦ ?_,
      fun _ ↦ ?_⟩
    · rw [hW_val] at hWle; rw [hV_val]; have := nonpos_of_mul_nonpos_left hWle hamp_pos; nlinarith
    · rw [hV_val]; have hab_sq := ceCos2_sq_add_ceSin2_sq hr0
      have hang_le : ceAng t y₀ ≤ 1 := by
        dsimp [ceAng]; nlinarith [sq_nonneg (ceAng t y₀ - 1), Real.sin_sq_add_cos_sq (2 * t),
          sq_nonneg (Real.cos (2 * t) * ceSin2 y₀ + Real.sin (2 * t) * ceCos2 y₀)]
      nlinarith

private lemma ceFlow_step_x0 {c : ℝ} (hc : 0 < c) :
    ceFlow (2 * Real.pi / 3) (c • !₂[1 / 2, -Real.sqrt 3 / 2]) =
      (c * Real.exp (Real.sqrt 3 / 2)) • !₂[1 / 2, Real.sqrt 3 / 2] := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, -Real.sqrt 3 / 2]
  have hx₀_sq : ceR2 x₀ = 1 := by
    simp [ceR2, x₀, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hr2 : ceR2 (c • x₀) = c ^ 2 := by
    simp only [ceR2, PiLp.smul_apply, smul_eq_mul]; dsimp [ceR2] at hx₀_sq
    linear_combination c ^ 2 * hx₀_sq
  have ha : ceCos2 (c • x₀) = -1 / 2 := by
    dsimp [ceCos2]; rw [hr2]; simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, mul_pow, div_pow, div_pow, neg_sq, Real.sq_sqrt (by norm_num)]
    field_simp [hc.ne']; ring
  have hb : ceSin2 (c • x₀) = -Real.sqrt 3 / 2 := by
    dsimp [ceSin2]; rw [hr2]; simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hc.ne']
  have hsin2 : Real.sin (2 * (2 * Real.pi / 3)) = -Real.sqrt 3 / 2 := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring, Real.sin_add]; simp; ring
  have hcos2 : Real.cos (2 * (2 * Real.pi / 3)) = -1 / 2 := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring, Real.cos_add]; simp; ring
  have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hr2_ne : ceR2 (c • x₀) ≠ 0 := by rw [hr2]; positivity
  have hgain : ceGain (2 * Real.pi / 3) (c • x₀) = Real.exp (Real.sqrt 3 / 2) := by
    dsimp [ceGain]; rw [ha, hb, hsin2, hcos2]; congr 1; ring
  dsimp only [ceFlow]; change (if ceR2 (c • x₀) = 0 then 0 else _) = _
  simp only [hr2_ne, ↓reduceIte]; rw [hgain, euclid2_smul, euclid2_smul]
  congr 1; ext i; fin_cases i
  · simp [hsin1, hcos1]; linear_combination (c * Real.exp (Real.sqrt 3 / 2) / 4) *
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  · simp [hsin1, hcos1]; ring

end RotatingSectorFlow

/-! ### 2. Piecewise Switching Semiflow Over `LocStepSignal` -/

section LocStepSwitchingFlow

private abbrev CE2 := EuclideanSpace ℝ (Fin 2)

private def stepInterval (F₀ F₁ : ℝ → CE2 → CE2) (d : LocStepSignal) (u v : ℝ) (x : CE2) :
    CE2 :=
  if locStepEval₁ d ((u + v) / 2) = 0 then F₀ (v - u) x else F₁ (v - u) x

private def foldFlow (F₀ F₁ : ℝ → CE2 → CE2) (d : LocStepSignal) :
    ℝ → List ℝ → ℝ → CE2 → CE2
  | u, [], v, x => stepInterval F₀ F₁ d u v x
  | u, w :: ws, v, x => foldFlow F₀ F₁ d w ws v (stepInterval F₀ F₁ d u w x)

private def IsBadLocStep (d : LocStepSignal) (s : ℝ) : Prop :=
  ¬ ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s

private def AdmissiblePts (d : LocStepSignal) (u v : ℝ) (L : List ℝ) : Prop :=
  L.Pairwise (· < ·) ∧ (∀ w ∈ L, u < w ∧ w < v) ∧
    ∀ s ∈ Ioo u v, IsBadLocStep d s → s ∈ L

private def insertSorted (z : ℝ) : List ℝ → List ℝ
  | [] => [z]
  | w :: ws => if z < w then z :: w :: ws else if z = w then w :: ws else w :: insertSorted z ws

private lemma mem_insertSorted {z x : ℝ} {L : List ℝ} :
    x ∈ insertSorted z L ↔ x = z ∨ x ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons w ws ih =>
    dsimp [insertSorted]; split_ifs with h1 h2
    · simp only [List.mem_cons]
    · subst h2; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

private lemma insertSorted_pairwise {z : ℝ} {L : List ℝ} (hL : L.Pairwise (· < ·)) :
    (insertSorted z L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [insertSorted]
  | cons w ws ih =>
    dsimp [insertSorted]; split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hL⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact h1
      · exact h1.trans ((List.pairwise_cons.mp hL).1 y hmem)
    · exact hL
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih (List.pairwise_cons.mp hL).2⟩
      rw [mem_insertSorted] at hy
      rcases hy with rfl | hmem
      · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      · exact (List.pairwise_cons.mp hL).1 y hmem

private lemma insertSorted_of_mem {z : ℝ} {L : List ℝ} (hL : L.Pairwise (· < ·)) (hz : z ∈ L) :
    insertSorted z L = L := by
  induction L with
  | nil => simp at hz
  | cons w ws ih =>
    dsimp [insertSorted]; rcases List.mem_cons.mp hz with rfl | hmem
    · simp
    · have hwz : w < z := (List.pairwise_cons.mp hL).1 z hmem
      rw [ite_eq_right (not_lt_of_gt hwz), ite_eq_right hwz.ne',
        ih (List.pairwise_cons.mp hL).2 hmem]

private lemma sorted_list_eq_of_mem_iff {A B : List ℝ} (hA : A.Pairwise (· < ·))
    (hB : B.Pairwise (· < ·)) (heq : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs => exact absurd ((heq b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | cons a as ih =>
    cases B with
    | nil => exact absurd ((heq a).mp (List.mem_cons_self ..)) List.not_mem_nil
    | cons b bs =>
      have hab : a = b := by
        by_contra hne
        have ha_bs : a ∈ bs :=
          (List.mem_cons.mp ((heq a).mp (List.mem_cons_self ..))).resolve_left hne
        have hb_as : b ∈ as :=
          (List.mem_cons.mp ((heq b).mpr (List.mem_cons_self ..))).resolve_left (Ne.symm hne)
        have h1 := (List.pairwise_cons.mp hB).1 a ha_bs
        have h2 := (List.pairwise_cons.mp hA).1 b hb_as
        linarith
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp hA).2 (List.pairwise_cons.mp hB).2 fun x ↦ ?_
      have hx := heq x
      have hna : a ∉ as := fun hm ↦ lt_irrefl a ((List.pairwise_cons.mp hA).1 a hm)
      have hnb : a ∉ bs := fun hm ↦ lt_irrefl a ((List.pairwise_cons.mp hB).1 a hm)
      constructor <;> intro hm
      · have hxa : x ≠ a := fun h ↦ hna (h ▸ hm)
        exact (List.mem_cons.mp (hx.mp (List.mem_cons_of_mem a hm))).resolve_left hxa
      · have hxa : x ≠ a := fun h ↦ hnb (h ▸ hm)
        exact (List.mem_cons.mp (hx.mpr (List.mem_cons_of_mem a hm))).resolve_left hxa

private lemma stepInterval_add {F₀ F₁ : ℝ → CE2 → CE2}
    (hadd₀ : ∀ a b x, F₀ b (F₀ a x) = F₀ (a + b) x)
    (hadd₁ : ∀ a b x, F₁ b (F₁ a x) = F₁ (a + b) x)
    (d : LocStepSignal) {u z v : ℝ} (huz : u < z) (hzv : z < v)
    (hno : ∀ s ∈ Ioo u v, ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s) (x : CE2) :
    stepInterval F₀ F₁ d z v (stepInterval F₀ F₁ d u z x) = stepInterval F₀ F₁ d u v x := by
  have hm1 : (u + z) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hm2 : (z + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hm3 : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have h1 : locStepEval₁ d ((u + z) / 2) = locStepEval₁ d ((u + v) / 2) :=
    locStep_const_of_no_bad d hno hm3 hm1
  have h2 : locStepEval₁ d ((z + v) / 2) = locStepEval₁ d ((u + v) / 2) :=
    locStep_const_of_no_bad d hno hm3 hm2
  dsimp only [stepInterval]; rw [h1, h2]
  split_ifs
  · rw [hadd₀]; congr 1; ring
  · rw [hadd₁]; congr 1; ring

private lemma foldFlow_insert {F₀ F₁ : ℝ → CE2 → CE2}
    (hadd₀ : ∀ a b x, F₀ b (F₀ a x) = F₀ (a + b) x)
    (hadd₁ : ∀ a b x, F₁ b (F₁ a x) = F₁ (a + b) x)
    (d : LocStepSignal) {v z : ℝ} (L : List ℝ) (hL : L.Pairwise (· < ·)) :
    ∀ u x, u < v → z ∈ Ioo u v → AdmissiblePts d u v L →
      foldFlow F₀ F₁ d u (insertSorted z L) v x = foldFlow F₀ F₁ d u L v x := by
  induction L with
  | nil =>
    intro u x _ hz hadm
    dsimp [insertSorted, foldFlow]
    have hno : ∀ s ∈ Ioo u v, ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s := fun s hs ↦ by
      by_contra hbad; exact List.not_mem_nil (hadm.2.2 s hs hbad)
    exact stepInterval_add hadd₀ hadd₁ d hz.1 hz.2 hno x
  | cons w ws ih =>
    intro u x _ hz hadm
    by_cases hmem : z ∈ w :: ws
    · rw [insertSorted_of_mem hL hmem]
    · have hw_bounds := hadm.2.1 w (List.mem_cons_self ..)
      have hws_pw := (List.pairwise_cons.mp hL).2
      dsimp [insertSorted]
      rcases lt_trichotomy z w with hzw | rfl | hwz
      · rw [ite_eq_left hzw]
        dsimp [foldFlow]
        have hno : ∀ s ∈ Ioo u w, ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s := fun s hs ↦ by
          by_contra hbad
          have hs_mem := hadm.2.2 s ⟨hs.1, hs.2.trans hw_bounds.2⟩ hbad
          rcases List.mem_cons.mp hs_mem with rfl | hs_ws
          · exact lt_irrefl _ hs.2
          · exact absurd ((List.pairwise_cons.mp hL).1 s hs_ws) (not_lt_of_gt hs.2)
        rw [stepInterval_add hadd₀ hadd₁ d hz.1 hzw hno x]
      · exact absurd (List.mem_cons_self ..) hmem
      · rw [ite_eq_right (not_lt_of_gt hwz), ite_eq_right hwz.ne']
        dsimp [foldFlow]
        refine ih hws_pw w (stepInterval F₀ F₁ d u w x) hw_bounds.2 ⟨hwz, hz.2⟩
          ⟨hws_pw, fun y hy ↦ ⟨(List.pairwise_cons.mp hL).1 y hy,
            (hadm.2.1 y (List.mem_cons_of_mem w hy)).2⟩, fun s hs hbad ↦ ?_⟩
        have hs_mem := hadm.2.2 s ⟨hw_bounds.1.trans hs.1, hs.2⟩ hbad
        exact (List.mem_cons.mp hs_mem).resolve_left hs.1.ne'

private lemma foldFlow_foldr_insert {F₀ F₁ : ℝ → CE2 → CE2}
    (hadd₀ : ∀ a b x, F₀ b (F₀ a x) = F₀ (a + b) x)
    (hadd₁ : ∀ a b x, F₁ b (F₁ a x) = F₁ (a + b) x)
    (d : LocStepSignal) {u v : ℝ} (huv : u < v) (K L : List ℝ)
    (hK : ∀ z ∈ K, z ∈ Ioo u v) (hadm : AdmissiblePts d u v L) (x : CE2) :
    foldFlow F₀ F₁ d u (K.foldr insertSorted L) v x = foldFlow F₀ F₁ d u L v x ∧
      AdmissiblePts d u v (K.foldr insertSorted L) := by
  induction K with
  | nil => exact ⟨rfl, hadm⟩
  | cons k ks ih =>
    obtain ⟨hfold, hadm'⟩ := ih (fun z hz ↦ hK z (List.mem_cons_of_mem k hz))
    have hk : k ∈ Ioo u v := hK k (List.mem_cons_self ..)
    refine ⟨?_, ⟨insertSorted_pairwise hadm'.1, fun w hw ↦ ?_, fun s hs hbad ↦ ?_⟩⟩
    · dsimp only [List.foldr]
      rw [foldFlow_insert hadd₀ hadd₁ d (ks.foldr insertSorted L) hadm'.1 u x huv hk hadm', hfold]
    · dsimp only [List.foldr] at hw; rw [mem_insertSorted] at hw
      rcases hw with rfl | hw'
      · exact hk
      · exact hadm'.2.1 w hw'
    · dsimp only [List.foldr]; exact mem_insertSorted.mpr (Or.inr (hadm'.2.2 s hs hbad))

private lemma foldFlow_eq_of_admissible {F₀ F₁ : ℝ → CE2 → CE2}
    (hadd₀ : ∀ a b x, F₀ b (F₀ a x) = F₀ (a + b) x)
    (hadd₁ : ∀ a b x, F₁ b (F₁ a x) = F₁ (a + b) x)
    (d : LocStepSignal) {u v : ℝ} (huv : u < v) {L₁ L₂ : List ℝ}
    (h₁ : AdmissiblePts d u v L₁) (h₂ : AdmissiblePts d u v L₂) (x : CE2) :
    foldFlow F₀ F₁ d u L₁ v x = foldFlow F₀ F₁ d u L₂ v x := by
  obtain ⟨hf1, ha1⟩ :=
    foldFlow_foldr_insert hadd₀ hadd₁ d huv L₂ L₁ (fun z hz ↦ h₂.2.1 z hz) h₁ x
  obtain ⟨hf2, ha2⟩ :=
    foldFlow_foldr_insert hadd₀ hadd₁ d huv L₁ L₂ (fun z hz ↦ h₁.2.1 z hz) h₂ x
  have hmem_fold : ∀ (A B : List ℝ) (z : ℝ), z ∈ A.foldr insertSorted B ↔ z ∈ A ∨ z ∈ B := by
    intro A B z; induction A with
    | nil => simp
    | cons a as ih => simp [List.foldr, mem_insertSorted, ih, or_assoc]
  have heq : L₂.foldr insertSorted L₁ = L₁.foldr insertSorted L₂ :=
    sorted_list_eq_of_mem_iff ha1.1 ha2.1 fun z ↦ by
      rw [hmem_fold, hmem_fold, or_comm]
  rw [← hf1, heq, hf2]

private lemma foldFlow_append {F₀ F₁ : ℝ → CE2 → CE2} (d : LocStepSignal)
    (u : ℝ) (A : List ℝ) (τ : ℝ) (B : List ℝ) (v : ℝ) (x : CE2) :
    foldFlow F₀ F₁ d u (A ++ τ :: B) v x =
      foldFlow F₀ F₁ d τ B v (foldFlow F₀ F₁ d u A τ x) := by
  induction A generalizing u x with
  | nil => rfl
  | cons w ws ih => exact ih w (stepInterval F₀ F₁ d u w x)

private noncomputable def badPts (d : LocStepSignal) (u v : ℝ) : List ℝ := by
  classical
  exact ((d.bad_finite u v).toFinset.filter (fun s ↦ u < s ∧ s < v)).sort (· ≤ ·)

private lemma badPts_admissible (d : LocStepSignal) (u v : ℝ) :
    AdmissiblePts d u v (badPts d u v) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hpw : (badPts d u v).Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
    have hnd : (badPts d u v).Nodup := Finset.sort_nodup _ (· ≤ ·)
    exact (hpw.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  · intro w hw
    rw [badPts, Finset.mem_sort, Finset.mem_filter] at hw
    exact hw.2
  · intro s hs hbad
    rw [badPts, Finset.mem_sort, Finset.mem_filter]
    exact ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨hs.1.le, hs.2.le⟩, hbad⟩, hs.1, hs.2⟩

private noncomputable def locStepSwitchFlow (F₀ F₁ : ℝ → CE2 → CE2)
    (t t₀ : ℝ) (x : CE2) (d : LocStepSignal) : CE2 :=
  if t₀ < t then foldFlow F₀ F₁ d t₀ (badPts d t₀ t) t x else x

private lemma locStepSwitchFlow_eq_of_no_bad {F₀ F₁ : ℝ → CE2 → CE2}
    (hadd₀ : ∀ a b x, F₀ b (F₀ a x) = F₀ (a + b) x)
    (hadd₁ : ∀ a b x, F₁ b (F₁ a x) = F₁ (a + b) x)
    (d : LocStepSignal) {u v : ℝ} (huv : u < v)
    (hno : ∀ s ∈ Ioo u v, ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s) (x : CE2) :
    locStepSwitchFlow F₀ F₁ v u x d = stepInterval F₀ F₁ d u v x := by
  rw [locStepSwitchFlow, ite_eq_left huv]
  have hadm_nil : AdmissiblePts d u v [] :=
    ⟨List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil, fun s hs hbad ↦ absurd (hno s hs) hbad⟩
  exact foldFlow_eq_of_admissible hadd₀ hadd₁ d huv (badPts_admissible d u v) hadm_nil x

private lemma locStepSwitchFlow_isCtsDynSys {F₀ F₁ : ℝ → CE2 → CE2}
    (h0₀ : ∀ x, F₀ 0 x = x) (h0₁ : ∀ x, F₁ 0 x = x)
    (hadd₀ : ∀ a b x, F₀ b (F₀ a x) = F₀ (a + b) x)
    (hadd₁ : ∀ a b x, F₁ b (F₁ a x) = F₁ (a + b) x)
    (hcont₀ : ∀ x, Continuous (fun dt ↦ F₀ dt x))
    (hcont₁ : ∀ x, Continuous (fun dt ↦ F₁ dt x)) :
    IsContinuousDynSysWithInputs locStepEval₁ locStepShift
      (locStepSwitchFlow F₀ F₁) (fun _ _ _ ↦ ⊤) := by
  have hcocycle : ∀ (t₀ τ t : ℝ) (x : CE2) (d : LocStepSignal), t₀ ≤ τ → τ ≤ t →
      locStepSwitchFlow F₀ F₁ t t₀ x d =
        locStepSwitchFlow F₀ F₁ t τ (locStepSwitchFlow F₀ F₁ τ t₀ x d) d := by
    intro t₀ τ t x d h1 h2
    rcases eq_or_lt_of_le h1 with rfl | ht₀τ
    · have hself : locStepSwitchFlow F₀ F₁ t₀ t₀ x d = x := by simp [locStepSwitchFlow]
      rw [hself]
    · rcases eq_or_lt_of_le h2 with rfl | hτt
      · have hself : ∀ y, locStepSwitchFlow F₀ F₁ τ τ y d = y := fun y ↦ by simp [locStepSwitchFlow]
        rw [hself]
      · have h12 := badPts_admissible d t₀ τ
        have h23 := badPts_admissible d τ t
        let L := badPts d t₀ τ ++ τ :: badPts d τ t
        have hL_adm : AdmissiblePts d t₀ t L := by
          refine ⟨?_, fun w hw ↦ ?_, fun s hs hbad ↦ ?_⟩
          · refine List.pairwise_append.mpr ⟨h12.1, List.pairwise_cons.mpr
              ⟨fun y hy ↦ (h23.2.1 y hy).1, h23.1⟩, fun a ha b hb ↦ ?_⟩
            have ha_lt := (h12.2.1 a ha).2
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ha_lt
            · exact ha_lt.trans (h23.2.1 b hb').1
          · rcases List.mem_append.mp hw with hw1 | hw2
            · exact ⟨(h12.2.1 w hw1).1, (h12.2.1 w hw1).2.trans hτt⟩
            · rcases List.mem_cons.mp hw2 with rfl | hw2'
              · exact ⟨ht₀τ, hτt⟩
              · exact ⟨ht₀τ.trans (h23.2.1 w hw2').1, (h23.2.1 w hw2').2⟩
          · rcases lt_trichotomy s τ with hs1 | rfl | hs2
            · exact List.mem_append.mpr (Or.inl (h12.2.2 s ⟨hs.1, hs1⟩ hbad))
            · exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
            · exact List.mem_append.mpr
                (Or.inr (List.mem_cons_of_mem τ (h23.2.2 s ⟨hs2, hs.2⟩ hbad)))
        rw [locStepSwitchFlow, ite_eq_left (ht₀τ.trans hτt),
          foldFlow_eq_of_admissible hadd₀ hadd₁ d (ht₀τ.trans hτt) (badPts_admissible d t₀ t)
            hL_adm x,
          foldFlow_append]
        simp only [locStepSwitchFlow, ite_eq_left ht₀τ, ite_eq_left hτt]
  refine ⟨fun _ _ _ ↦ WithTop.coe_lt_top 0, ?_, ?_, ?_, fun t₀ τ t x d h1 h2 _ _ ↦
      hcocycle t₀ τ t x d h1 h2, fun _ _ _ _ ↦ rfl, ?_⟩
  · intro t₀ x d
    have hright : ∀ t : ℝ, t₀ ≤ t →
        ContinuousWithinAt (fun r ↦ locStepSwitchFlow F₀ F₁ r t₀ x d) (Ici t) t := by
      intro t ht₀t
      obtain ⟨b, htb, hno⟩ := locStep_exists_no_bad_right d t
      let xt := locStepSwitchFlow F₀ F₁ t t₀ x d
      let j₀ : CE2 → ℝ → CE2 := fun y dt ↦
        if locStepEval₁ d ((t + b) / 2) = 0 then F₀ dt y else F₁ dt y
      have hj₀_cont : Continuous (fun r ↦ j₀ xt (r - t)) := by
        dsimp only [j₀]; split_ifs
        · exact (hcont₀ xt).comp (continuous_id.sub continuous_const)
        · exact (hcont₁ xt).comp (continuous_id.sub continuous_const)
      have heq : ∀ r ∈ Ico t b, locStepSwitchFlow F₀ F₁ r t₀ x d = j₀ xt (r - t) := by
        intro r ⟨htr, hrb⟩
        rcases eq_or_lt_of_le htr with rfl | htr_pos
        · dsimp only [j₀]; split_ifs <;> simp [h0₀, h0₁, xt]
        · rw [hcocycle t₀ t r x d ht₀t htr_pos.le,
            locStepSwitchFlow_eq_of_no_bad hadd₀ hadd₁ d htr_pos
              (fun s hs ↦ hno s ⟨hs.1, hs.2.trans hrb⟩)]
          have hconst : locStepEval₁ d ((t + r) / 2) = locStepEval₁ d ((t + b) / 2) :=
            locStep_const_of_no_bad d hno ⟨by linarith [htb], by linarith [htb]⟩
              ⟨by linarith [htr_pos], by linarith [hrb]⟩
          dsimp only [stepInterval, j₀, xt]; rw [hconst]
      exact (hj₀_cont.continuousAt.continuousWithinAt).congr_of_eventuallyEq
        (mem_nhdsGE_iff_exists_Ico_subset.mpr ⟨b, htb, fun r hr ↦ heq r hr⟩)
        (heq t ⟨le_rfl, htb⟩)
    intro t ⟨ht₀t, _⟩
    rcases eq_or_lt_of_le ht₀t with rfl | ht₀_lt
    · exact (hright t₀ le_rfl).mono fun _ h ↦ h.1
    · have hleft : ContinuousWithinAt (fun r ↦ locStepSwitchFlow F₀ F₁ r t₀ x d) (Iic t) t := by
        obtain ⟨a, hat, hno⟩ := locStep_exists_no_bad_left d ht₀_lt
        let xa := locStepSwitchFlow F₀ F₁ a t₀ x d
        let j₁ : CE2 → ℝ → CE2 := fun y dt ↦
          if locStepEval₁ d ((a + t) / 2) = 0 then F₀ dt y else F₁ dt y
        have hj₁_cont : Continuous (fun r ↦ j₁ xa (r - a)) := by
          dsimp only [j₁]; split_ifs
          · exact (hcont₀ xa).comp (continuous_id.sub continuous_const)
          · exact (hcont₁ xa).comp (continuous_id.sub continuous_const)
        have heq : ∀ r ∈ Ioc a t, locStepSwitchFlow F₀ F₁ r t₀ x d = j₁ xa (r - a) := by
          intro r ⟨har, hrt⟩
          rw [hcocycle t₀ a r x d hat.1 har.le,
            locStepSwitchFlow_eq_of_no_bad hadd₀ hadd₁ d har
              (fun s hs ↦ hno s ⟨hs.1, hs.2.trans_le hrt⟩)]
          have hconst : locStepEval₁ d ((a + r) / 2) = locStepEval₁ d ((a + t) / 2) :=
            locStep_const_of_no_bad d hno ⟨by linarith [hat.2], by linarith [hat.2]⟩
              ⟨by linarith [har], by linarith [hrt]⟩
          dsimp only [stepInterval, j₁, xa]; rw [hconst]
        exact (hj₁_cont.continuousAt.continuousWithinAt).congr_of_eventuallyEq
          (mem_nhdsLE_iff_exists_Ioc_subset.mpr ⟨a, hat.2, fun r hr ↦ heq r hr⟩)
          (heq t ⟨hat.2, le_rfl⟩)
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright t ht₀t⟩).continuousWithinAt
  · intro t x d; simp [locStepSwitchFlow]
  · intro t₀ t x d₁ d₂ ht _ heq
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [locStepSwitchFlow]
    · have hbad_eq : ∀ s ∈ Ioo t₀ t, IsBadLocStep d₁ s ↔ IsBadLocStep d₂ s := fun s hs ↦ by
        simp only [IsBadLocStep, not_iff_not]
        have hnhds : ∀ᶠ r in 𝓝 s, r ∈ Ioo t₀ t := isOpen_Ioo.mem_nhds hs
        have h12 : locStepEval₁ d₁ s = locStepEval₁ d₂ s := heq s (Ioo_subset_Icc_self hs)
        constructor <;> intro h <;> filter_upwards [h, hnhds] with r hr hrI
        · exact (heq r (Ioo_subset_Icc_self hrI)).symm.trans (hr.trans h12)
        · exact (heq r (Ioo_subset_Icc_self hrI)).trans (hr.trans h12.symm)
      have hbadPts_eq : badPts d₁ t₀ t = badPts d₂ t₀ t := by
        refine sorted_list_eq_of_mem_iff (badPts_admissible d₁ t₀ t).1
          (badPts_admissible d₂ t₀ t).1 fun s ↦ ?_
        simp only [badPts, Finset.mem_sort, Finset.mem_filter, Set.Finite.mem_toFinset]
        constructor <;> rintro ⟨⟨hIcc, hbad⟩, hIoo⟩
        · exact ⟨⟨hIcc, (hbad_eq s hIoo).mp hbad⟩, hIoo⟩
        · exact ⟨⟨hIcc, (hbad_eq s hIoo).mpr hbad⟩, hIoo⟩
      have hfold_eq : ∀ u L v y, L.Pairwise (· < ·) → (∀ w ∈ L, u < w ∧ w < v) → u < v →
          (∀ s ∈ Ioo u v, locStepEval₁ d₁ s = locStepEval₁ d₂ s) →
          foldFlow F₀ F₁ d₁ u L v y = foldFlow F₀ F₁ d₂ u L v y := by
        intro u L; induction L generalizing u with
        | nil =>
          intro v y _ _ huv hpt
          simp only [foldFlow, stepInterval]
          rw [hpt ((u + v) / 2) ⟨by linarith, by linarith⟩]
        | cons w ws ih =>
          intro v y hpw hmem huv hpt
          have hw := hmem w (List.mem_cons_self ..)
          simp only [foldFlow, stepInterval]
          rw [hpt ((u + w) / 2) ⟨by linarith [hw.1], by linarith [hw.1]⟩]
          exact ih w v _ (List.pairwise_cons.mp hpw).2
            (fun z hz ↦ ⟨(List.pairwise_cons.mp hpw).1 z hz,
              (hmem z (List.mem_cons_of_mem _ hz)).2⟩) hw.2
            (fun s hs ↦ hpt s ⟨hw.1.trans hs.1, hs.2⟩)
      simp only [locStepSwitchFlow, ite_eq_left ht_pos, hbadPts_eq]
      exact hfold_eq t₀ (badPts d₂ t₀ t) t x (badPts_admissible d₂ t₀ t).1
        (badPts_admissible d₂ t₀ t).2.1 ht_pos fun s hs ↦ heq s (Ioo_subset_Icc_self hs)
  · intro t₀ τ t x d ht _
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [locStepSwitchFlow]
    · have hlt : t₀ + τ < t + τ := by linarith
      have hadm_map :
          AdmissiblePts d (t₀ + τ) (t + τ) ((badPts (locStepShift τ d) t₀ t).map (· + τ)) := by
        have hbad := badPts_admissible (locStepShift τ d) t₀ t
        refine ⟨?_, ?_, ?_⟩
        · exact hbad.1.map _ fun _ _ h ↦ by linarith
        · intro w hw; rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
          exact ⟨by linarith [(hbad.2.1 y hy).1], by linarith [(hbad.2.1 y hy).2]⟩
        · intro s hs hbad_s
          refine List.mem_map.mpr ⟨s - τ, hbad.2.2 (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
            fun hev ↦ hbad_s ?_, sub_add_cancel s τ⟩
          have hshift :=
            ((continuous_id.sub continuous_const).continuousAt (x := s)).tendsto.eventually hev
          exact hshift.mono fun r hr ↦ by simpa [locStepShift_apply, sub_add_cancel] using hr
      have hmap_fold : ∀ u L v y,
          foldFlow F₀ F₁ d (u + τ) (L.map (· + τ)) (v + τ) y =
            foldFlow F₀ F₁ (locStepShift τ d) u L v y := by
        intro u L; induction L generalizing u with
        | nil =>
          intro v y
          simp only [List.map_nil, foldFlow, stepInterval, locStepEval₁_apply, locStepShift_apply]
          have ha : (u + τ + (v + τ)) / 2 = (u + v) / 2 + τ := by ring
          have hd : v + τ - (u + τ) = v - u := by ring
          rw [ha, hd]; rfl
        | cons w ws ih =>
          intro v y
          simp only [List.map_cons, foldFlow, stepInterval, locStepEval₁_apply, locStepShift_apply]
          have ha : (u + τ + (w + τ)) / 2 = (u + w) / 2 + τ := by ring
          have hd : w + τ - (u + τ) = w - u := by ring
          change foldFlow F₀ F₁ d (w + τ) (ws.map (· + τ)) (v + τ) _ = _
          rw [ha, hd]; exact ih w v _
      simp only [locStepSwitchFlow, ite_eq_left hlt, ite_eq_left ht_pos]
      rw [foldFlow_eq_of_admissible hadd₀ hadd₁ d hlt (badPts_admissible d (t₀ + τ) (t + τ))
        hadm_map x, hmap_fold]

private lemma locStepSwitchFlow_norm_le {F₀ F₁ : ℝ → CE2 → CE2}
    (hnorm₀ : ∀ {dt : ℝ}, 0 ≤ dt → ∀ x, ‖F₀ dt x‖ ≤ Real.exp (16 * dt) * ‖x‖)
    (hnorm₁ : ∀ {dt : ℝ}, 0 ≤ dt → ∀ x, ‖F₁ dt x‖ ≤ Real.exp (16 * dt) * ‖x‖)
    {t t₀ : ℝ} (ht : t₀ ≤ t) (x : CE2) (d : LocStepSignal) :
    ‖locStepSwitchFlow F₀ F₁ t t₀ x d‖ ≤ Real.exp (16 * (t - t₀)) * ‖x‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [locStepSwitchFlow]
  · have hstep : ∀ {u v : ℝ}, u < v → ∀ y,
        ‖stepInterval F₀ F₁ d u v y‖ ≤ Real.exp (16 * (v - u)) * ‖y‖ := fun huv y ↦ by
      dsimp only [stepInterval]; split_ifs
      · exact hnorm₀ (sub_nonneg.mpr huv.le) y
      · exact hnorm₁ (sub_nonneg.mpr huv.le) y
    have hfold : ∀ u L v y, u < v → (∀ w ∈ L, u < w ∧ w < v) → L.Pairwise (· < ·) →
        ‖foldFlow F₀ F₁ d u L v y‖ ≤ Real.exp (16 * (v - u)) * ‖y‖ := by
      intro u L; induction L generalizing u with
      | nil => intro v y huv _ _; exact hstep huv y
      | cons w ws ih =>
        intro v y huv hmem hpw
        have hw := hmem w (List.mem_cons_self ..)
        have h1 := ih w v (stepInterval F₀ F₁ d u w y) hw.2
          (fun z hz ↦ ⟨(List.pairwise_cons.mp hpw).1 z hz, (hmem z (List.mem_cons_of_mem _ hz)).2⟩)
          (List.pairwise_cons.mp hpw).2
        have h2 := hstep hw.1 y
        calc ‖foldFlow F₀ F₁ d w ws v (stepInterval F₀ F₁ d u w y)‖
            ≤ Real.exp (16 * (v - w)) * ‖stepInterval F₀ F₁ d u w y‖ := h1
          _ ≤ Real.exp (16 * (v - w)) * (Real.exp (16 * (w - u)) * ‖y‖) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp (16 * (v - u)) * ‖y‖ := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [locStepSwitchFlow, ite_eq_left ht_pos]
    exact hfold t₀ (badPts d t₀ t) t x ht_pos (badPts_admissible d t₀ t).2.1
      (badPts_admissible d t₀ t).1

end LocStepSwitchingFlow

/-! ### 3. Counterexample to `\eqref{W-dot}` (`ISS-2.tex:355`) -/

section WdotCounterexample

/-- Counterexample for the literal `\eqref{W-dot}` guard (`ISS-2.tex:355`): when `0 < Ẇ(x, ξ)` on
`W = 0` is restricted to `ξ ≠ 0` (`IsLiteralWdot`) rather than `x ≠ 0` (`IsISSLyapunovFunction`),
an explicit `EuclideanSpace ℝ (Fin 2)` impulsive system over the bounded concatenation-closed signal
space `LocStepSignal` and `ℕ →ᵇ ℝ` satisfies all hypotheses of Theorem 1 yet exhibits unbounded
trajectories for `d₁ = 0, d₂ = 0` (`¬ IsImpulsiveISS φ`). -/
theorem literalWdot_counterexample :
    ∃ (eval₁ : LocStepSignal → ℝ → ℝ) (shift : ℝ → LocStepSignal → LocStepSignal)
      (constSig : ℝ → LocStepSignal) (eval₂ : (ℕ →ᵇ ℝ) → ℕ → ℝ)
      (φc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → LocStepSignal → EuclideanSpace ℝ (Fin 2))
      (ε : ℝ → EuclideanSpace ℝ (Fin 2) → LocStepSignal → WithTop ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ)
      (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → LocStepSignal → (ℕ →ᵇ ℝ) →
        EuclideanSpace ℝ (Fin 2))
      (V W : EuclideanSpace ℝ (Fin 2) → ℝ) (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) (θ₁ θ₂ δ : ℝ),
      IsContinuousInputSpace eval₁ shift constSig ∧
      IsConcatClosedInputSpace eval₁ ∧
      IsDiscreteInputSpace eval₂ ∧
      IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ ∧ SatisfiesGrowthAssumption φc g ∧
      IsLiteralWdot eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ ∧ 0 < δ ∧
      (∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂) ∧
      (∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ) ∧
      (∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹) ∧ ¬ IsImpulsiveISS φ := by
  let X := EuclideanSpace ℝ (Fin 2)
  let F₀ : ℝ → X → X := fun dt x ↦ ceFlow (16 * dt) x
  let F₁ : ℝ → X → X := fun dt x ↦ diagExpFlow (1 / 2) (-12) dt 0 x
  let φc : ℝ → ℝ → X → LocStepSignal → X := locStepSwitchFlow F₀ F₁
  let ε : ℝ → X → LocStepSignal → WithTop ℝ := fun _ _ _ ↦ ⊤
  let W : X → ℝ := fun x ↦ 2 * (x 0) ^ 2 - (x 1) ^ 2
  let g : X → ℝ → X := fun x _ ↦ if W x < 0 then !₂[x 0, -x 1] else (1 / 16 : ℝ) • x
  let τ : ℕ → ℝ := fun k ↦ (Real.pi / 24) * (k : ℝ)
  let φ := impulsiveTraj bcfNatEval₂ φc g τ
  let V : X → ℝ := fun x ↦ ‖x‖ ^ 2
  let T₀ : ℝ := Real.pi / 24
  have h0₀ : ∀ x, F₀ 0 x = x := fun x ↦ by simp [F₀, ceFlow_zero]
  have h0₁ : ∀ x, F₁ 0 x = x := fun x ↦ by ext i; fin_cases i <;> simp [F₁]
  have hadd₀ : ∀ a b x, F₀ b (F₀ a x) = F₀ (a + b) x := fun a b x ↦ by
    dsimp [F₀]; rw [ceFlow_add]; congr 1; ring
  have hadd₁ : ∀ a b x, F₁ b (F₁ a x) = F₁ (a + b) x := fun a b x ↦ by
    dsimp [F₁]; ext i; fin_cases i
    · change (diagExpFlow (1 / 2) (-12) b 0 (diagExpFlow (1 / 2) (-12) a 0 x)) 0 =
        (diagExpFlow (1 / 2) (-12) (a + b) 0 x) 0
      simp only [diagExpFlow_apply_zero, sub_zero]
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    · change (diagExpFlow (1 / 2) (-12) b 0 (diagExpFlow (1 / 2) (-12) a 0 x)) 1 =
        (diagExpFlow (1 / 2) (-12) (a + b) 0 x) 1
      simp only [diagExpFlow_apply_one, sub_zero]
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcont₀ : ∀ x, Continuous (fun dt ↦ F₀ dt x) := fun x ↦
    (ceFlow_continuous x).comp (continuous_const.mul continuous_id)
  have hcont₁ : ∀ x, Continuous (fun dt ↦ F₁ dt x) := fun x ↦
    diagExpFlow_continuous_sub (1 / 2) (-12) 0 x
  have hc : IsContinuousDynSysWithInputs locStepEval₁ locStepShift φc ε :=
    locStepSwitchFlow_isCtsDynSys h0₀ h0₁ hadd₀ hadd₁ hcont₀ hcont₁
  have hτ : IsImpulsiveSchedule τ :=
    ⟨fun i j hij ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by positivity),
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop⟩
  have hsys : IsImpulsiveSystem locStepEval₁ locStepShift bcfNatEval₂ φc ε g τ φ :=
    isImpulsiveSystem_impulsiveTraj hc hτ (fun _ _ _ ↦ WithTop.coe_lt_top _)
      (fun _ _ _ ↦ WithTop.coe_lt_top _)
  refine ⟨locStepEval₁, locStepShift, locStepConst, bcfNatEval₂, φc, ε, g, τ, φ, V, W,
    fun s ↦ s ^ 2, fun s ↦ s ^ 2, id, fun s ↦ 8 * s, fun s ↦ 32 * s,
    fun s ↦ (3 / 2) * s, fun s ↦ (1 / 256 : ℝ) * s, T₀, T₀, 1 / 64,
    locStepSignal_isContinuousInputSpace, locStepSignal_isConcatClosedInputSpace,
    bcfNat_isDiscreteInputSpace, hsys, ?_, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun s hs ↦ ⟨(Real.exp (16 * s)) • id, id,
        ODE.isClassKInf_mul_left (Real.exp_pos _), ODE.isClassKInf_id, fun t ht x d₁ ↦ ?_⟩,
      ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun x μ ↦ ?_⟩⟩
    · have hnorm₀ : ∀ {dt : ℝ}, 0 ≤ dt → ∀ y, ‖F₀ dt y‖ ≤ Real.exp (16 * dt) * ‖y‖ :=
        fun _ y ↦ ceFlow_norm_le_exp (by positivity) y
      have hnorm₁ : ∀ {dt : ℝ}, 0 ≤ dt → ∀ y, ‖F₁ dt y‖ ≤ Real.exp (16 * dt) * ‖y‖ := by
        intro dt hdt y
        have h1 : Real.exp ((1 / 2) * dt) ≤ Real.exp (16 * dt) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-12 * dt) ≤ Real.exp (16 * dt) :=
          Real.exp_le_exp.mpr (by linarith)
        have hsq : ‖F₁ dt y‖ ^ 2 ≤ (Real.exp (16 * dt) * ‖y‖) ^ 2 := by
          rw [euclid2_norm_sq, mul_pow, euclid2_norm_sq]
          simp only [F₁, sub_zero, diagExpFlow_apply_zero, diagExpFlow_apply_one, mul_pow]
          have hp1 : Real.exp ((1 / 2) * dt) ^ 2 ≤ Real.exp (16 * dt) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h1 2
          have hp2 : Real.exp (-12 * dt) ^ 2 ≤ Real.exp (16 * dt) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h2 2
          nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        exact (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg y))).mp hsq
      have hbd1 : ‖φc t 0 x d₁‖ ≤ Real.exp (16 * (t - 0)) * ‖x‖ :=
        locStepSwitchFlow_norm_le hnorm₀ hnorm₁ ht.1 x d₁
      have hexp : Real.exp (16 * (t - 0)) ≤ Real.exp (16 * s) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      have hbd := hbd1.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg x))
      exact hbd.trans (le_add_of_nonneg_right (norm_nonneg d₁))
    · have hg_le : ‖g x μ‖ ≤ ‖x‖ := by
        dsimp only [g]; split_ifs
        · have hsq : ‖(!₂[x 0, -x 1] : X)‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [euclid2_norm_sq, euclid2_norm_sq]; simp
          nlinarith [norm_nonneg (!₂[x 0, -x 1] : X), norm_nonneg x]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [norm_nonneg x]
      exact hg_le.trans (le_add_of_nonneg_right (norm_nonneg μ))
  · have hVcont : Continuous V := continuous_norm.pow 2
    have hWcont : Continuous W := by
      convert euclid2_quad_continuous 2 (-1) using 1; ext x; dsimp [W]; ring
    refine ⟨hVcont, hWcont, by simp [W], ⟨!₂[1, 0], by simp [W]⟩, ⟨!₂[0, 1], by simp [W]⟩,
      ODE.isClassKInf_pow (by decide), ODE.isClassKInf_pow (by decide), ODE.isClassKInf_id,
      isClassP_mul_left (by positivity), isClassP_mul_left (by positivity),
      isClassP_mul_left (by positivity), isClassP_mul_left (by positivity),
      fun x ↦ ⟨le_rfl, le_rfl⟩, fun y₀ d₁ T hT _ ↦ ?_, fun x _ _ _ ↦ ?_, fun x _ hWge _ ↦ ?_⟩
    · refine ⟨(hVcont.comp_continuousOn (hc.continuousOn_traj 0 y₀ d₁)).mono
          fun t ht ↦ ⟨ht.1, WithTop.coe_lt_top _⟩,
        (hWcont.comp_continuousOn (hc.continuousOn_traj 0 y₀ d₁)).mono
          fun t ht ↦ ⟨ht.1, WithTop.coe_lt_top _⟩, fun t ht ↦ ?_⟩
      obtain ⟨b, htb, hno⟩ := locStep_exists_no_bad_right d₁ t
      let xt := φc t 0 y₀ d₁
      let ξR := locStepEval₁ d₁ ((t + b) / 2)
      have heq_right : ∀ᶠ s in 𝓝[>] t, φc s 0 y₀ d₁ =
          if ξR = 0 then F₀ (s - t) xt else F₁ (s - t) xt := by
        filter_upwards [Ioo_mem_nhdsGT htb] with s hs
        rw [hc.cocycle ht.1.le hs.1.le (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)]
        change locStepSwitchFlow F₀ F₁ s t xt d₁ = _
        rw [locStepSwitchFlow_eq_of_no_bad hadd₀ hadd₁ d₁ hs.1
          (fun r hr ↦ hno r ⟨hr.1, hr.2.trans hs.2⟩)]
        have hconst : locStepEval₁ d₁ ((t + s) / 2) = ξR :=
          locStep_const_of_no_bad d₁ hno ⟨by linarith [htb], by linarith [htb]⟩
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
        dsimp only [stepInterval]; rw [hconst]
      by_cases hξ : ξR = 0
      · obtain ⟨v', w', hdv, hdw, hneg, hpos⟩ := ceFlow_derivs xt 0
        have h0_eq : (0 : ℝ) = 16 * (t - t) := by ring
        have hdv_pt : HasDerivAt (fun s ↦ ‖ceFlow s xt‖ ^ 2) v' (16 * (t - t)) := h0_eq ▸ hdv
        have hdw_pt : HasDerivAt (fun s ↦ 2 * (ceFlow s xt 0) ^ 2 - (ceFlow s xt 1) ^ 2)
            w' (16 * (t - t)) := h0_eq ▸ hdw
        have hd_arg : HasDerivAt (fun s : ℝ ↦ 16 * (s - t)) 16 t := by
          simpa using ((hasDerivAt_id' t).sub_const t).const_mul (16 : ℝ)
        have hdv'_c := hdv_pt.comp t hd_arg
        have hdw'_c := hdw_pt.comp t hd_arg
        have hdv' : HasDerivAt (fun s ↦ V (F₀ (s - t) xt)) (v' * 16) t := hdv'_c
        have hdw' : HasDerivAt (fun s ↦ W (F₀ (s - t) xt)) (w' * 16) t := hdw'_c
        have hVderiv : HasDerivWithinAt (fun s ↦ V (φc s 0 y₀ d₁)) (v' * 16) (Ioi t) t := by
          refine hdv'.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [heq_right] with s hs; simp [hs, hξ]
          · simp [F₀, ceFlow_zero, xt]
        have hWderiv : HasDerivWithinAt (fun s ↦ W (φc s 0 y₀ d₁)) (w' * 16) (Ioi t) t := by
          refine hdw'.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [heq_right] with s hs; simp [hs, hξ]
          · simp [F₀, ceFlow_zero, xt]
        refine ⟨v' * 16, w' * 16, hVderiv, hWderiv, fun hWle _ ↦ ?_, fun hWge _ ↦ ?_,
          fun _ hev ↦ ?_⟩
        · have h1 := hneg (by simpa [W, ceFlow_zero] using hWle)
          rw [ceFlow_zero] at h1
          simpa [V] using show v' * 16 ≤ -(8 * V xt) by dsimp only [V]; linarith
        · have h1 := hpos (by simpa [W, ceFlow_zero] using hWge)
          rw [ceFlow_zero] at h1
          simpa [V] using show v' * 16 ≤ 32 * V xt by dsimp only [V]; linarith
        · exfalso
          have hzero : ∀ᶠ s in 𝓝[>] t, locStepEval₁ d₁ s = 0 := by
            filter_upwards [Ioo_mem_nhdsGT htb] with s hs
            have hconst : locStepEval₁ d₁ s = ξR :=
              locStep_const_of_no_bad d₁ hno ⟨by linarith [htb], by linarith [htb]⟩ hs
            exact hconst.trans hξ
          obtain ⟨s, hs1, hs2⟩ := (hev.and hzero).exists
          exact hs1.1 hs2
      · have hVe : (fun s ↦ V (F₁ (s - t) xt)) =
            fun s ↦ Real.exp (1 * (s - t)) * (xt 0) ^ 2 +
              Real.exp (-24 * (s - t)) * (xt 1) ^ 2 := by
          ext s; dsimp only [V, F₁]; rw [euclid2_norm_sq]
          simp only [sub_zero, diagExpFlow_apply_zero, diagExpFlow_apply_one, mul_pow,
            ← Real.exp_nat_mul,
            show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (s - t)) = 1 * (s - t) by norm_num; ring,
            show ((2 : ℕ) : ℝ) * (-12 * (s - t)) = -24 * (s - t) by norm_num; ring]
        have hWe : (fun s ↦ W (F₁ (s - t) xt)) =
            fun s ↦ 2 * (Real.exp (1 * (s - t)) * (xt 0) ^ 2) -
              Real.exp (-24 * (s - t)) * (xt 1) ^ 2 := by
          ext s; simp only [W, F₁, sub_zero, diagExpFlow_apply_zero, diagExpFlow_apply_one,
            mul_pow, ← Real.exp_nat_mul,
            show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (s - t)) = 1 * (s - t) by norm_num; ring,
            show ((2 : ℕ) : ℝ) * (-12 * (s - t)) = -24 * (s - t) by norm_num; ring]
        have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (1 * (s - t)) * (xt 0) ^ 2)
            (1 * (xt 0) ^ 2) t := by
          have hb := hasDerivAt_exp_mul_const 1 (Real.exp (-1 * t) * (xt 0) ^ 2) t
          have heq : (fun s : ℝ ↦ Real.exp (1 * (s - t)) * (xt 0) ^ 2) =
              fun s : ℝ ↦ Real.exp (1 * s) * (Real.exp (-1 * t) * (xt 0) ^ 2) := by
            ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [heq]; refine hb.congr_deriv ?_
          rw [mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]; simp
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-24 * (s - t)) * (xt 1) ^ 2)
            (-24 * (xt 1) ^ 2) t := by
          have hb := hasDerivAt_exp_mul_const (-24) (Real.exp (24 * t) * (xt 1) ^ 2) t
          have heq : (fun s : ℝ ↦ Real.exp (-24 * (s - t)) * (xt 1) ^ 2) =
              fun s : ℝ ↦ Real.exp (-24 * s) * (Real.exp (24 * t) * (xt 1) ^ 2) := by
            ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [heq]; refine hb.congr_deriv ?_
          rw [mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]; simp
        have hdv : HasDerivAt (fun s ↦ V (F₁ (s - t) xt))
            (1 * (xt 0) ^ 2 + -24 * (xt 1) ^ 2) t := by
          rw [hVe]; exact hd1.add hd2
        have hdw : HasDerivAt (fun s ↦ W (F₁ (s - t) xt))
            (2 * (1 * (xt 0) ^ 2) - -24 * (xt 1) ^ 2) t := by
          rw [hWe]; exact (hd1.const_mul 2).sub hd2
        have hVderiv : HasDerivWithinAt (fun s ↦ V (φc s 0 y₀ d₁))
            (1 * (xt 0) ^ 2 + -24 * (xt 1) ^ 2) (Ioi t) t := by
          refine hdv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [heq_right] with s hs; simp [hs, hξ]
          · simp [F₁, xt]
        have hWderiv : HasDerivWithinAt (fun s ↦ W (φc s 0 y₀ d₁))
            (2 * (1 * (xt 0) ^ 2) - -24 * (xt 1) ^ 2) (Ioi t) t := by
          refine hdw.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [heq_right] with s hs; simp [hs, hξ]
          · simp [F₁, xt]
        refine ⟨_, _, hVderiv, hWderiv, fun hWle _ ↦ ?_, fun _ _ ↦ ?_, fun _ hev ↦ ?_⟩
        · dsimp only [W, V] at hWle ⊢; rw [euclid2_norm_sq]; nlinarith [sq_nonneg (xt 0)]
        · dsimp only [V]; rw [euclid2_norm_sq]
          nlinarith [sq_nonneg (xt 0), sq_nonneg (xt 1)]
        · have hne0 : xt ≠ 0 := by
            have hconst : ∀ᶠ s in 𝓝[>] t, locStepEval₁ d₁ s = ξR := by
              filter_upwards [Ioo_mem_nhdsGT htb] with s hs
              exact locStep_const_of_no_bad d₁ hno ⟨by linarith [htb], by linarith [htb]⟩ hs
            obtain ⟨s, hs1, hs2⟩ := (hev.and hconst).exists
            have hs1_le : ‖locStepEval₁ d₁ s‖ ≤ ‖xt‖ := hs1.2
            intro hxt0; rw [hs2, hxt0, norm_zero] at hs1_le
            have : 0 < ‖ξR‖ := norm_pos_iff.mpr hξ
            linarith
          have hsq_pos : 0 < (xt 0) ^ 2 + (xt 1) ^ 2 := by
            rw [← euclid2_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne0)
          nlinarith [sq_nonneg (xt 0), sq_nonneg (xt 1)]
    · dsimp only [g, V]; split_ifs
      · have hsq : ‖(!₂[x 0, -x 1] : X)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [euclid2_norm_sq, euclid2_norm_sq]; simp
        linarith [sq_nonneg ‖x‖]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring_nf; linarith [sq_nonneg ‖x‖]
    · dsimp only [g, V]; simp only [not_lt_of_ge hWge, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring_nf; exact le_rfl
  · intro k; dsimp only [τ, T₀]; push_cast; constructor <;> linarith
  · intro a ha
    rw [integral_const_mul_inv (by norm_num) ha (by positivity), mul_div_cancel_right₀ _ ha.ne']
    dsimp only [T₀]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 / 2), Real.pi_gt_three]
  · intro a ha
    rw [integral_const_mul_inv (by norm_num) (by positivity) ha, div_mul_eq_div_div,
      div_right_comm, div_self ha.ne', show (1 / (1 / 256 : ℝ)) = (2 : ℝ) ^ 8 by norm_num,
      Real.log_pow]
    dsimp only [T₀]; linarith [Real.log_two_gt_d9, Real.pi_lt_d2]
  · intro hiss; obtain ⟨β, γ, hβ, _, hbnd⟩ := hiss 0
    let x₀ : X := !₂[1 / 2, -Real.sqrt 3 / 2]; let x₁ : X := !₂[1 / 2, Real.sqrt 3 / 2]
    have hx₁_norm : ‖x₁‖ = 1 := by
      have h1 : ‖x₁‖ ^ 2 = 1 := by
        rw [euclid2_norm_sq]; simp only [x₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [norm_nonneg x₁]
    have hp0 : firstImpulseIdx τ 0 = 0 := (firstImpulseIdx_eq_zero_iff hτ 0).mpr (by simp [τ])
    have hφc_zero : ∀ u v y, u ≤ v → φc v u y 0 = ceFlow (16 * (v - u)) y := fun u v y huv ↦ by
      rcases eq_or_lt_of_le huv with rfl | huv_pos
      · simp [φc, locStepSwitchFlow, ceFlow_zero]
      · rw [show φc v u y 0 = locStepSwitchFlow F₀ F₁ v u y 0 from rfl,
          locStepSwitchFlow_eq_of_no_bad hadd₀ hadd₁ 0 huv_pos (fun s _ ↦ Eventually.of_forall
            fun _ ↦ rfl)]
        have h0ev : locStepEval₁ 0 ((u + v) / 2) = 0 := rfl
        simp only [stepInterval, h0ev, ↓reduceIte, F₀]
    have hstep_from : ∀ k : ℕ,
        trajRight bcfNatEval₂ g τ φ k 0 x₁ 0 0 = Real.exp ((k : ℝ) * (Real.sqrt 3 / 2)) • x₀ →
        φ (τ (k + 1)) 0 x₁ 0 0 = Real.exp (((k + 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2)) • x₁ := by
      intro k hk
      have hstep := hsys.eq_flow_step (hp0 ▸ Nat.zero_le k) (hτ.1 (Nat.lt_succ_self k))
        le_rfl x₁ 0 0
      rw [hk, hφc_zero _ _ _ (hτ.1 (Nat.lt_succ_self k)).le] at hstep
      have hdt : 16 * (τ (k + 1) - τ k) = 2 * Real.pi / 3 := by dsimp [τ]; push_cast; ring
      have hrot := ceFlow_step_x0 (Real.exp_pos ((k : ℝ) * (Real.sqrt 3 / 2)))
      rw [hdt] at hstep
      have h1 : φ (τ (k + 1)) 0 x₁ 0 0 =
          (Real.exp ((k : ℝ) * (Real.sqrt 3 / 2)) * Real.exp (Real.sqrt 3 / 2)) • x₁ := by
        simpa [x₀, x₁] using hstep.trans hrot
      rw [h1, ← Real.exp_add]; congr 2; push_cast; ring
    have hind : ∀ k : ℕ,
        trajRight bcfNatEval₂ g τ φ k 0 x₁ 0 0 = Real.exp ((k : ℝ) * (Real.sqrt 3 / 2)) • x₀ := by
      intro k; induction k with
      | zero =>
        have h0 : φ (τ 0) 0 x₁ 0 0 = x₁ := by rw [show τ 0 = 0 by simp [τ], hsys.init]
        have hW1 : W x₁ < 0 := by
          simp only [W, x₁, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [trajRight_def, h0]; dsimp only [g]; simp only [hW1, ↓reduceIte, x₀, x₁]
        rw [euclid2_smul]; congr 1; ext i; fin_cases i <;> simp; ring
      | succ k ih =>
        have hφ_succ := hstep_from k ih
        have hW_succ : W (φ (τ (k + 1)) 0 x₁ 0 0) < 0 := by
          rw [hφ_succ]; dsimp only [x₁]; rw [euclid2_smul]
          simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
          nlinarith [sq_pos_of_ne_zero (Real.exp_pos (((k + 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2))).ne']
        rw [trajRight_def]; dsimp only [g]; simp only [hW_succ, ↓reduceIte]; rw [hφ_succ]
        simp only [x₀, x₁]; rw [euclid2_smul]; congr 1; ext i; fin_cases i <;> simp; ring
    have htend_mul : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)
    obtain ⟨k, hk_gt⟩ := ((Real.tendsto_exp_atTop.comp htend_mul).eventually_gt_atTop
      (β ‖x₁‖ 0 + γ (max ‖(0 : LocStepSignal)‖ ‖(0 : ℕ →ᵇ ℝ)‖))).exists
    dsimp only [Function.comp] at hk_gt
    have hτ_pos : (0 : ℝ) < τ (k + 1) := by
      rw [← show τ 0 = 0 by simp [τ]]; exact hτ.1 (Nat.succ_pos k)
    have hupper := hbnd x₁ 0 0 (τ (k + 1)) hτ_pos.le
    have hβ_le : β ‖x₁‖ (τ (k + 1) - 0) ≤ β ‖x₁‖ 0 := by
      rw [sub_zero]; exact hβ.antitoneOn_right (norm_nonneg x₁) le_rfl hτ_pos.le hτ_pos.le
    have hnorm_succ : ‖φ (τ (k + 1)) 0 x₁ 0 0‖ =
        Real.exp (((k + 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2)) := by
      rw [hstep_from k (hind k), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        hx₁_norm, mul_one]
    linarith

end WdotCounterexample

end Papers.arxiv_2106_11224

end

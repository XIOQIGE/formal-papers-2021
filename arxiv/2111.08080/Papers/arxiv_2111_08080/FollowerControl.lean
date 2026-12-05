module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Behdad Chalaki,
   Andreas A. Malikopoulos, "A Constrained Optimal Control Framework for Vehicle Platoons with
   Delayed Communication", arXiv:2111.08080 (v1), https://arxiv.org/abs/2111.08080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08080.Modeling
public import Papers.arxiv_2111_08080.CubicSpline
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Control and Stability of Platoon Followers

Formalization of Section 3.2 (``) of A M Ishtiaque Mahbub,
Behdad Chalaki, and Andreas A. Malikopoulos, *A Constrained Optimal Control Framework for Vehicle
Platoons with Delayed Communication* (`arXiv:2111.08080v1`), under standard Lean axioms.

## Main declarations

- **Nominal trajectories and stability**: `nominalFollowerPos`, `positionFluctuation`,
  `IsPlatoonStringStable`, `IsPlatoonLocallyStable`, `IsPlatoonStable`.
- **Laplace transfer gain**: `finiteLaplaceTransform`, `platoonHInfTransferGain`,
  `finiteLaplaceTransform_cubicControl_at_zero_ne_zero`, `laplaceTransferRatio_norm_eq_one`,
  `platoonHInfTransferGain_cubicControl_eq_one`.
- **Open-loop follower control**: `openLoopFollowerControl`, `followerOptimalCoeffs`,
  `follower_cubic_trajectory_of_openLoop`, `follower_energy_minimizer`,
  `follower_satisfiesControlBounds`, `follower_satisfiesSpeedBounds`,
  `follower_isIntraPlatoonRearEndSafe`, `lemma_follower_control_1`.
- **Extended leader & counterexamples**: `extendedLeaderCtrl`, `extendedLeaderVel`,
  `extendedLeaderPos`, `openLoopFollower_exact_formation_and_unit_transfer`,
  `openLoopFollower_not_locallyStable_under_pos_perturbation`,
  `openLoopFollower_not_stringStable_under_vel_perturbation`.
- **Closed-loop PD + feedforward stabilization**: `closedLoopFollowerControl`,
  `closedLoopFluctuationPos`, `closedLoopFluctuationVel`, `closedLoop_fluctuation_eq`,
  `closedLoopFollower_isPlatoonStringStable`, `closedLoopFollower_isPlatoonLocallyStable`,
  `closedLoopFollower_isPlatoonStable`, `closedLoopFollower_isPlatoonStable_actualLeader`,
  `closedLoopFollower_reduces_to_optimal_when_unperturbed`.

## Source correspondence

* `main_v1.tex`, Section 3.2 (``):
  - Definition 3.1 (``): `IsPlatoonStringStable`,
    `IsPlatoonLocallyStable`, `IsPlatoonStable`.
  - Problem 2 (``), Proposition 1
    (``), and Lemma 3.2 (``):
    `openLoopFollowerControl`, `followerOptimalCoeffs`, `follower_energy_minimizer`,
    `follower_satisfiesControlBounds`, `follower_satisfiesSpeedBounds`,
    `follower_isIntraPlatoonRearEndSafe`, `lemma_follower_control_1`.
  - Lemma 3.3 (``): `finiteLaplaceTransform`,
    `platoonHInfTransferGain`, `laplaceTransferRatio_norm_eq_one`,
    `platoonHInfTransferGain_cubicControl_eq_one`,
    `openLoopFollower_exact_formation_and_unit_transfer`.

## Formalization Notes

In `arXiv:2111.08080v1`, Section 3.2, Proposition 1 (``) and
Lemma 3.3 (``) claim that the open-loop law
`u_{i,j}(t) = u^*_{i,0}(t)` satisfies Definition 3.1 (``). Because
open-loop acceleration broadcast omits position/speed feedback, two discrepancies arise on genuine
double-integrator trajectories satisfying Section 2 assumptions and Section 4 parameters
(`v_min = 10`, `v_max = 16.67`, `u_min = -3`, `u_max = 3`, `l_c = 4`, `Δ = 2`):
1. Under initial position disturbance `δp₁ = -1, δv₁ = 0`, the open-loop fluctuation stays `-1`
   for all `t ≥ 0` (`openLoopFollower_not_locallyStable_under_pos_perturbation`), violating local
   stability.
2. Under initial velocity disturbance `δp₁ = 0, δv₁ = -1`, the open-loop fluctuation grows as `-t`
   (`openLoopFollower_not_stringStable_under_vel_perturbation`), violating both string and local
   stability.

Critically damped PD feedback (`k_p = α²`, `k_v = 2 α`, `α > 0`) on `memberInfoSet` (`I_{i,j}(t)`)
restores string and local stability while reducing to `u^*_{i,0}(t)` when disturbances vanish.
-/

@[expose] public section

namespace Papers.arxiv_2111_08080

open MeasureTheory Set Filter

/-! ### 1. Nominal Follower Trajectories and Platoon Stability -/

/-- Nominal longitudinal position `p^*_j(t) = p^*_0(t) - j * (Δ + l_c)` of platoon member `j`. -/
def nominalFollowerPos (p₀_star : ℝ → ℝ) (Δ l_c : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  p₀_star t - (j : ℝ) * (Δ + l_c)

theorem nominalFollowerPos_def : nominalFollowerPos =
    fun p₀_star Δ l_c (j : ℕ) t => p₀_star t - (j : ℝ) * (Δ + l_c) := rfl

@[simp, grind =] theorem nominalFollowerPos_apply (p₀_star : ℝ → ℝ) (Δ l_c : ℝ) (j : ℕ) (t : ℝ) :
    nominalFollowerPos p₀_star Δ l_c j t = p₀_star t - (j : ℝ) * (Δ + l_c) := rfl

theorem nominalFollowerPos_zero (p₀_star : ℝ → ℝ) (Δ l_c t : ℝ) :
    nominalFollowerPos p₀_star Δ l_c 0 t = p₀_star t := by simp

theorem nominalFollowerPos_gap (p₀_star : ℝ → ℝ) (Δ l_c : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    nominalFollowerPos p₀_star Δ l_c (j - 1) t - nominalFollowerPos p₀_star Δ l_c j t - l_c =
      Δ := by
  have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
    have : j = j - 1 + 1 := by omega
    exact_mod_cast this
  rw [nominalFollowerPos_apply, nominalFollowerPos_apply, hj_cast]; ring

theorem hasDerivAt_nominalFollowerPos {p₀_star v₀_star : ℝ → ℝ} {Δ l_c : ℝ} {j : ℕ} {t : ℝ}
    (hp : HasDerivAt p₀_star (v₀_star t) t) :
    HasDerivAt (nominalFollowerPos p₀_star Δ l_c j) (v₀_star t) t :=
  (hp.sub_const ((j : ℝ) * (Δ + l_c))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

theorem isDoubleIntegratorOn_nominalFollowerPos {p₀_star v₀_star u₀_star : ℝ → ℝ}
    {Δ l_c : ℝ} {j : ℕ} {s : Set ℝ} (h : IsDoubleIntegratorOn p₀_star v₀_star u₀_star s) :
    IsDoubleIntegratorOn (nominalFollowerPos p₀_star Δ l_c j) v₀_star u₀_star s := by
  rw [isDoubleIntegratorOn_iff] at h ⊢
  exact fun t ht => ⟨hasDerivAt_nominalFollowerPos (h t ht).1, (h t ht).2⟩

/-- Longitudinal position fluctuation `e_j(t) = p_j(t) - (p^*_0(t) - j * (Δ + l_c))`. -/
def positionFluctuation (p p₀_star : ℝ → ℝ) (Δ l_c : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  p t - nominalFollowerPos p₀_star Δ l_c j t

theorem positionFluctuation_def : positionFluctuation =
    fun p p₀_star Δ l_c (j : ℕ) t => p t - nominalFollowerPos p₀_star Δ l_c j t := rfl

@[simp, grind =] theorem positionFluctuation_apply (p p₀_star : ℝ → ℝ) (Δ l_c : ℝ) (j : ℕ)
    (t : ℝ) : positionFluctuation p p₀_star Δ l_c j t =
    p t - nominalFollowerPos p₀_star Δ l_c j t := rfl

/-- Platoon string stability: for every initial disturbance bound `B ≥ 0`, there is a uniform bound
`C ≥ 0` such that bounded initial disturbances on `platoonMembers m` yield `|e δ j t| ≤ C` for
all `j ∈ platoonMembers m` and `t ≥ t₀`. -/
def IsPlatoonStringStable (m : ℕ) (t₀ : ℝ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ δ : ℕ → ℝ × ℝ, (∀ j ∈ platoonMembers m, |(δ j).1| ≤ B ∧ |(δ j).2| ≤ B) →
      ∀ j ∈ platoonMembers m, ∀ t : ℝ, t₀ ≤ t → |e δ j t| ≤ C

theorem isPlatoonStringStable_def (m : ℕ) (t₀ : ℝ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) :
    IsPlatoonStringStable m t₀ e = ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ : ℕ → ℝ × ℝ, (∀ j ∈ platoonMembers m, |(δ j).1| ≤ B ∧ |(δ j).2| ≤ B) →
        ∀ j ∈ platoonMembers m, ∀ t : ℝ, t₀ ≤ t → |e δ j t| ≤ C := rfl

@[simp, grind =] theorem isPlatoonStringStable_iff (m : ℕ) (t₀ : ℝ)
    (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) : IsPlatoonStringStable m t₀ e ↔ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ,
      0 ≤ C ∧ ∀ δ : ℕ → ℝ × ℝ, (∀ j ∈ platoonMembers m, |(δ j).1| ≤ B ∧ |(δ j).2| ≤ B) →
        ∀ j ∈ platoonMembers m, ∀ t : ℝ, t₀ ≤ t → |e δ j t| ≤ C := Iff.rfl

/-- Platoon local stability: for every bounded initial disturbance `δ` on `platoonMembers m`, the
position fluctuation of every member `j ∈ platoonMembers m` converges to `0` as `t → ∞`. -/
def IsPlatoonLocallyStable (m : ℕ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) : Prop := ∀ δ : ℕ → ℝ × ℝ,
  (∃ B : ℝ, 0 ≤ B ∧ ∀ j ∈ platoonMembers m, |(δ j).1| ≤ B ∧ |(δ j).2| ≤ B) →
  ∀ j ∈ platoonMembers m, Tendsto (e δ j) atTop (nhds 0)

theorem isPlatoonLocallyStable_def (m : ℕ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) :
    IsPlatoonLocallyStable m e = (∀ δ : ℕ → ℝ × ℝ,
      (∃ B : ℝ, 0 ≤ B ∧ ∀ j ∈ platoonMembers m, |(δ j).1| ≤ B ∧ |(δ j).2| ≤ B) →
      ∀ j ∈ platoonMembers m, Tendsto (e δ j) atTop (nhds 0)) := rfl

@[simp, grind =] theorem isPlatoonLocallyStable_iff (m : ℕ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) :
    IsPlatoonLocallyStable m e ↔ ∀ δ : ℕ → ℝ × ℝ,
      (∃ B : ℝ, 0 ≤ B ∧ ∀ j ∈ platoonMembers m, |(δ j).1| ≤ B ∧ |(δ j).2| ≤ B) →
      ∀ j ∈ platoonMembers m, Tendsto (e δ j) atTop (nhds 0) := Iff.rfl

theorem isPlatoonLocallyStable_iff_forall (m : ℕ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) :
    IsPlatoonLocallyStable m e ↔ ∀ δ : ℕ → ℝ × ℝ, ∀ j ∈ platoonMembers m,
      Tendsto (e δ j) atTop (nhds 0) := by
  rw [isPlatoonLocallyStable_iff]
  refine ⟨fun h δ j hj => ?_, fun h δ _ j hj => h δ j hj⟩
  let f : ℕ → ℝ := fun k => max |(δ k).1| |(δ k).2|
  let B : ℝ := (platoonMembers m).sup' ⟨0, zero_mem_platoonMembers m⟩ f
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _)
    (le_trans (le_max_left _ _) (Finset.le_sup' f (zero_mem_platoonMembers m)))
  exact h δ ⟨B, hB0, fun k hk => ⟨le_trans (le_max_left _ _) (Finset.le_sup' f hk),
    le_trans (le_max_right _ _) (Finset.le_sup' f hk)⟩⟩ j hj

/-- Combined platoon stability: uniform boundedness of position fluctuations (string stability)
together with asymptotic convergence to zero (local stability). -/
def IsPlatoonStable (m : ℕ) (t₀ : ℝ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) : Prop :=
  IsPlatoonStringStable m t₀ e ∧ IsPlatoonLocallyStable m e

theorem isPlatoonStable_def (m : ℕ) (t₀ : ℝ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) :
    IsPlatoonStable m t₀ e = (IsPlatoonStringStable m t₀ e ∧ IsPlatoonLocallyStable m e) := rfl

@[simp, grind =] theorem isPlatoonStable_iff (m : ℕ) (t₀ : ℝ) (e : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) :
    IsPlatoonStable m t₀ e ↔ IsPlatoonStringStable m t₀ e ∧ IsPlatoonLocallyStable m e := Iff.rfl

/-! ### 2. Finite-Horizon Laplace Transform and Frequency-Domain Transfer Gain -/

/-- Finite-horizon complex Laplace transform `∫ t in t₀..t_f, u(t) * exp (-s * t)`. -/
noncomputable def finiteLaplaceTransform (t₀ t_f : ℝ) (u : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in t₀..t_f, (u t : ℂ) * Complex.exp (-s * (t : ℂ))

theorem finiteLaplaceTransform_def : finiteLaplaceTransform =
    fun t₀ t_f u s => ∫ t in t₀..t_f, (u t : ℂ) * Complex.exp (-s * (t : ℂ)) := rfl

@[simp, grind =] theorem finiteLaplaceTransform_apply (t₀ t_f : ℝ) (u : ℝ → ℝ) (s : ℂ) :
    finiteLaplaceTransform t₀ t_f u s =
      ∫ t in t₀..t_f, (u t : ℂ) * Complex.exp (-s * (t : ℂ)) := rfl

theorem finiteLaplaceTransform_congr {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) {u₁ u₂ : ℝ → ℝ}
    (hu : ∀ t ∈ Icc t₀ t_f, u₁ t = u₂ t) (s : ℂ) :
    finiteLaplaceTransform t₀ t_f u₁ s = finiteLaplaceTransform t₀ t_f u₂ s := by
  rw [finiteLaplaceTransform_apply, finiteLaplaceTransform_apply]
  refine intervalIntegral.integral_congr fun t ht_mem => ?_
  rw [uIcc_of_le ht] at ht_mem; rw [hu t ht_mem]

theorem finiteLaplaceTransform_at_zero (t₀ t_f : ℝ) (u : ℝ → ℝ) :
    finiteLaplaceTransform t₀ t_f u 0 = ((∫ t in t₀..t_f, u t : ℝ) : ℂ) := by
  simp only [finiteLaplaceTransform_apply, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  exact intervalIntegral.integral_ofReal

theorem intervalIntegral_cubicControl_optimalLeaderCoeffs {t₀ t_f : ℝ} (ht : t₀ ≠ t_f)
    (p₀ p_f v₀ : ℝ) :
    ∫ t in t₀..t_f, cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t =
      3 * ((p_f - p₀) - v₀ * (t_f - t₀)) / (2 * (t_f - t₀)) := by
  set φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_cubicSpeed φ t) (intervalIntegrable_cubicControl φ t₀ t_f)
  rw [hftc, cubicSpeed_optimalLeaderCoeffs_entry, cubicSpeed_optimalLeaderCoeffs_at_exit ht]
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [hT]; ring

theorem finiteLaplaceTransform_cubicControl_at_zero_ne_zero {t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) (hnoncruise : p_f - p₀ ≠ v₀ * (t_f - t₀)) :
    finiteLaplaceTransform t₀ t_f (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) 0 ≠ 0 := by
  rw [finiteLaplaceTransform_at_zero, intervalIntegral_cubicControl_optimalLeaderCoeffs ht.ne]
  simp only [ne_eq, Complex.ofReal_eq_zero]
  exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hnoncruise))
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht.ne'))

theorem continuous_finiteLaplaceTransform_of_continuous {t₀ t_f : ℝ} {u : ℝ → ℝ}
    (hu : Continuous u) : Continuous (finiteLaplaceTransform t₀ t_f u) := by
  have h_joint : Continuous (fun q : ℂ × ℝ => (u q.2 : ℂ) * Complex.exp (-q.1 * (q.2 : ℂ))) :=
    (Complex.continuous_ofReal.comp (hu.comp continuous_snd)).mul
      (Complex.continuous_exp.comp
        (continuous_fst.neg.mul (Complex.continuous_ofReal.comp continuous_snd)))
  simpa only [finiteLaplaceTransform_def] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h_joint t₀ t_f

theorem exists_pos_ball_finiteLaplaceTransform_cubicControl_ne_zero {t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) (hnoncruise : p_f - p₀ ≠ v₀ * (t_f - t₀)) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Metric.ball (0 : ℂ) r,
      finiteLaplaceTransform t₀ t_f
        (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) s ≠ 0 := by
  set L : ℂ → ℂ :=
    finiteLaplaceTransform t₀ t_f (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
  have hcont : ContinuousAt L 0 :=
    (continuous_finiteLaplaceTransform_of_continuous (continuous_cubicControl _)).continuousAt
  exact Metric.eventually_nhds_iff_ball.mp
    (hcont.eventually_ne (finiteLaplaceTransform_cubicControl_at_zero_ne_zero ht hnoncruise))

/-- Closed right-half-plane `H∞` Laplace input transfer gain `‖U_curr(s) / U_prev(s)‖_∞`. -/
noncomputable def platoonHInfTransferGain (t₀ t_f : ℝ) (u_prev u_curr : ℝ → ℝ) : ℝ :=
  sSup ((fun s : ℂ =>
    ‖finiteLaplaceTransform t₀ t_f u_curr s / finiteLaplaceTransform t₀ t_f u_prev s‖) ''
      {s : ℂ | 0 ≤ s.re ∧ finiteLaplaceTransform t₀ t_f u_prev s ≠ 0})

theorem platoonHInfTransferGain_def : platoonHInfTransferGain = fun t₀ t_f u_prev u_curr =>
    sSup ((fun s : ℂ =>
      ‖finiteLaplaceTransform t₀ t_f u_curr s / finiteLaplaceTransform t₀ t_f u_prev s‖) ''
        {s : ℂ | 0 ≤ s.re ∧ finiteLaplaceTransform t₀ t_f u_prev s ≠ 0}) := rfl

@[simp, grind =] theorem platoonHInfTransferGain_apply (t₀ t_f : ℝ) (u_prev u_curr : ℝ → ℝ) :
    platoonHInfTransferGain t₀ t_f u_prev u_curr =
      sSup ((fun s : ℂ =>
        ‖finiteLaplaceTransform t₀ t_f u_curr s / finiteLaplaceTransform t₀ t_f u_prev s‖) ''
          {s : ℂ | 0 ≤ s.re ∧ finiteLaplaceTransform t₀ t_f u_prev s ≠ 0}) := rfl

private lemma finiteLaplaceTransform_pred_eq_leader {m : ℕ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {u : ℕ → ℝ → ℝ} (hu : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, u j t = u 0 t)
    {j : ℕ} (hj : j ∈ platoonFollowers m) (s : ℂ) :
    finiteLaplaceTransform t₀ t_f (u (j - 1)) s = finiteLaplaceTransform t₀ t_f (u 0) s := by
  have hj_mem := mem_platoonFollowers.mp hj
  rcases eq_or_lt_of_le hj_mem.1 with hj1 | hj1
  · rw [← hj1, Nat.sub_self]
  · exact finiteLaplaceTransform_congr ht
      (hu (j - 1) (mem_platoonFollowers.mpr ⟨by omega, by omega⟩)) s

theorem finiteLaplaceTransform_follower_eq_pred {m : ℕ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {u : ℕ → ℝ → ℝ} (hu : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, u j t = u 0 t)
    {j : ℕ} (hj : j ∈ platoonFollowers m) (s : ℂ) :
    finiteLaplaceTransform t₀ t_f (u j) s = finiteLaplaceTransform t₀ t_f (u (j - 1)) s :=
  (finiteLaplaceTransform_congr ht (hu j hj) s).trans
    (finiteLaplaceTransform_pred_eq_leader ht hu hj s).symm

theorem laplaceTransferRatio_norm_eq_one {m : ℕ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {u : ℕ → ℝ → ℝ} (hu : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, u j t = u 0 t)
    {j : ℕ} (hj : j ∈ platoonFollowers m) {s : ℂ}
    (hs : finiteLaplaceTransform t₀ t_f (u 0) s ≠ 0) :
    finiteLaplaceTransform t₀ t_f (u (j - 1)) s ≠ 0 ∧
      ‖finiteLaplaceTransform t₀ t_f (u j) s / finiteLaplaceTransform t₀ t_f (u (j - 1)) s‖ =
        1 := by
  have hpred_ne : finiteLaplaceTransform t₀ t_f (u (j - 1)) s ≠ 0 := by
    rw [finiteLaplaceTransform_pred_eq_leader ht hu hj s]; exact hs
  exact ⟨hpred_ne, by
    rw [finiteLaplaceTransform_follower_eq_pred ht hu hj s, div_self hpred_ne, norm_one]⟩

theorem platoonHInfTransferGain_eq_one {m : ℕ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {u : ℕ → ℝ → ℝ} (hu : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, u j t = u 0 t)
    (hne : ({s : ℂ | 0 ≤ s.re ∧ finiteLaplaceTransform t₀ t_f (u 0) s ≠ 0}).Nonempty)
    {j : ℕ} (hj : j ∈ platoonFollowers m) :
    platoonHInfTransferGain t₀ t_f (u (j - 1)) (u j) = 1 := by
  rw [platoonHInfTransferGain_apply]
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀_mem : s₀ ∈ {s : ℂ | 0 ≤ s.re ∧ finiteLaplaceTransform t₀ t_f (u (j - 1)) s ≠ 0} :=
    ⟨hs₀.1, by rw [finiteLaplaceTransform_pred_eq_leader ht hu hj s₀]; exact hs₀.2⟩
  have hS_eq : ((fun s : ℂ =>
      ‖finiteLaplaceTransform t₀ t_f (u j) s / finiteLaplaceTransform t₀ t_f (u (j - 1)) s‖) ''
        {s : ℂ | 0 ≤ s.re ∧ finiteLaplaceTransform t₀ t_f (u (j - 1)) s ≠ 0}) = {1} := by
    refine Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨s₀, hs₀_mem, (laplaceTransferRatio_norm_eq_one ht hu hj hs₀.2).2⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : finiteLaplaceTransform t₀ t_f (u 0) s ≠ 0 := by
      rw [← finiteLaplaceTransform_pred_eq_leader ht hu hj s]; exact hs.2
    exact (laplaceTransferRatio_norm_eq_one ht hu hj hs0).2
  rw [hS_eq, csSup_singleton]

theorem platoonHInfTransferGain_cubicControl_eq_one {m : ℕ} {t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) (hnoncruise : p_f - p₀ ≠ v₀ * (t_f - t₀)) {u : ℕ → ℝ → ℝ}
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, u j t = u 0 t)
    {j : ℕ} (hj : j ∈ platoonFollowers m) :
    platoonHInfTransferGain t₀ t_f (u (j - 1)) (u j) = 1 := by
  have h0_ne : finiteLaplaceTransform t₀ t_f (u 0) 0 ≠ 0 := by
    rw [finiteLaplaceTransform_congr ht.le hu₀ 0]
    exact finiteLaplaceTransform_cubicControl_at_zero_ne_zero ht hnoncruise
  exact platoonHInfTransferGain_eq_one ht.le hu ⟨0, le_rfl, h0_ne⟩ hj

/-! ### 3. Open-Loop Follower Control, Optimality, and Constraint Satisfaction -/

/-- Open-loop follower acceleration input `u_{i,j}(t) = u_{i,0}(t)` from `memberInfoSet`. -/
def openLoopFollowerControl (p₀ v₀ u₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (memberInfoSet p₀ v₀ u₀ t).ctrl

theorem openLoopFollowerControl_def :
    openLoopFollowerControl = fun p₀ v₀ u₀ t => (memberInfoSet p₀ v₀ u₀ t).ctrl := rfl

@[simp, grind =] theorem openLoopFollowerControl_apply (p₀ v₀ u₀ : ℝ → ℝ) (t : ℝ) :
    openLoopFollowerControl p₀ v₀ u₀ t = u₀ t := memberInfoSet_ctrl p₀ v₀ u₀ t

/-- Optimal cubic coefficient vector `φ_j` for platoon member `j` steering from shifted initial
position `p₀ - j * (Δ + l_c)` and speed `v₀` to `p_f - j * (Δ + l_c)` at exit time `t_f`. -/
noncomputable def followerOptimalCoeffs (t₀ t_f p₀ p_f v₀ Δ l_c : ℝ) (j : ℕ) : Fin 4 → ℝ :=
  optimalLeaderCoeffs t₀ t_f (p₀ - (j : ℝ) * (Δ + l_c)) (p_f - (j : ℝ) * (Δ + l_c)) v₀

theorem followerOptimalCoeffs_def : followerOptimalCoeffs = fun t₀ t_f p₀ p_f v₀ Δ l_c (j : ℕ) =>
    optimalLeaderCoeffs t₀ t_f (p₀ - (j : ℝ) * (Δ + l_c)) (p_f - (j : ℝ) * (Δ + l_c)) v₀ := rfl

@[simp, grind =] theorem followerOptimalCoeffs_apply (t₀ t_f p₀ p_f v₀ Δ l_c : ℝ) (j : ℕ) :
    followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j =
      optimalLeaderCoeffs t₀ t_f (p₀ - (j : ℝ) * (Δ + l_c)) (p_f - (j : ℝ) * (Δ + l_c)) v₀ := rfl

theorem followerOptimalCoeffs_eq_add {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ Δ l_c : ℝ)
    (j : ℕ) : followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j =
    optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ + cubicParamVec 0 0 0 (-((j : ℝ) * (Δ + l_c))) := by
  rw [followerOptimalCoeffs_apply]
  simpa [sub_eq_add_neg] using
    optimalLeaderCoeffs_add_pos ht p₀ p_f v₀ (-((j : ℝ) * (Δ + l_c)))

theorem cubicControl_followerOptimalCoeffs {t₀ t_f : ℝ} (ht : t₀ ≠ t_f)
    (p₀ p_f v₀ Δ l_c : ℝ) (j : ℕ) (t : ℝ) :
    cubicControl (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t =
      cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t := by
  rw [followerOptimalCoeffs_eq_add ht, cubicControl_add_const]

theorem cubicSpeed_followerOptimalCoeffs {t₀ t_f : ℝ} (ht : t₀ ≠ t_f)
    (p₀ p_f v₀ Δ l_c : ℝ) (j : ℕ) (t : ℝ) :
    cubicSpeed (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t =
      cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t := by
  rw [followerOptimalCoeffs_eq_add ht, cubicSpeed_add_const]

theorem cubicPosition_followerOptimalCoeffs {t₀ t_f : ℝ} (ht : t₀ ≠ t_f)
    (p₀ p_f v₀ Δ l_c : ℝ) (j : ℕ) (t : ℝ) :
    cubicPosition (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t =
      cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t - (j : ℝ) * (Δ + l_c) := by
  rw [followerOptimalCoeffs_eq_add ht, cubicPosition_add_const]; ring

private lemma follower_openLoop_ctrl_eq {m : ℕ} {t₀ t_f p₀ p_f v₀ : ℝ} {p v u : ℕ → ℝ → ℝ}
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t)
    {j : ℕ} (hj : j ∈ platoonMembers m) {t : ℝ} (ht_mem : t ∈ Icc t₀ t_f) :
    u j t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t := by
  cases j with
  | zero => exact hu₀ t ht_mem
  | succ k =>
    have hk := mem_platoonFollowers.mpr ⟨Nat.succ_pos k, mem_platoonMembers.mp hj⟩
    rw [hu_fol (k + 1) hk t ht_mem, openLoopFollowerControl_apply, hu₀ t ht_mem]

/-- **Exact cubic trajectory characterization for open-loop followers**: when a platoon enters in
formation at `t₀` and followers apply `openLoopFollowerControl`, each member `j` follows the
shifted cubic trajectory `followerOptimalCoeffs ... j`. -/
theorem follower_cubic_trajectory_of_openLoop {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Icc t₀ t_f))
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t) :
    ∀ j ∈ platoonMembers m, ∀ t ∈ Icc t₀ t_f,
      v j t = cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
      v j t = cubicSpeed (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t ∧
      p j t = cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t - (j : ℝ) * (Δ + l_c) ∧
      p j t = cubicPosition (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t := by
  set φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀; intro j hj t ht_mem
  have hj_le := mem_platoonMembers.mp hj; have hdj := hdyn j hj
  have hpj₀ : p j t₀ = cubicPosition φ t₀ + (-((j : ℝ) * (Δ + l_c))) := by
    rw [hform.pos_eq_leader_sub hj_le, hp₀, cubicPosition_optimalLeaderCoeffs_entry]; ring
  have hvj₀ : v j t₀ = cubicSpeed φ t₀ := by
    rw [hform.vel_eq_leader hj_le, hv₀, cubicSpeed_optimalLeaderCoeffs_entry]
  have hderiv : ∀ s ∈ Ioo t₀ t_f \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt (p j) (v j s) s ∧ HasDerivAt (v j) (cubicControl φ s) s := fun s hs =>
    ⟨hdj.hasDerivAt_pos (Ioo_subset_Icc_self hs.1),
     by rw [← follower_openLoop_ctrl_eq hu₀ hu_fol hj (Ioo_subset_Icc_self hs.1)]
        exact hdj.hasDerivAt_vel (Ioo_subset_Icc_self hs.1)⟩
  have hpv := eq_cubic_of_hasDerivAt_cubicControl hpj₀ hvj₀
    hdj.continuousOn_pos hdj.continuousOn_vel hderiv t ht_mem
  exact ⟨hpv.1, by rw [hpv.1, cubicSpeed_followerOptimalCoeffs ht.ne], by linarith [hpv.2],
    by rw [hpv.2, cubicPosition_followerOptimalCoeffs ht.ne]; ring⟩

/-- **Follower individual energy optimality**: under open-loop leader broadcast on `[t₀, t_f]`,
each platoon member `j`'s control `u j` globally minimizes `doubleIntegratorEnergy t₀ t_f` among
all piecewise-differentiable double-integrator controls steering `(p j t₀, v j t₀)` to
`p_f - j * (Δ + l_c)` with free exit speed. -/
theorem follower_energy_minimizer {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t)
    {j : ℕ} (hj : j ∈ platoonMembers m) {p' v' u' : ℝ → ℝ}
    (hp'₀ : p' t₀ = p j t₀) (hv'₀ : v' t₀ = v j t₀) (hp'_f : p' t_f = p_f - (j : ℝ) * (Δ + l_c))
    (hp'_cont : ContinuousOn p' (Icc t₀ t_f)) (hv'_cont : ContinuousOn v' (Icc t₀ t_f))
    (hu'_int : IntervalIntegrable u' volume t₀ t_f)
    (hu'_sq_int : IntervalIntegrable (fun t => (u' t) ^ 2) volume t₀ t_f) {F : Finset ℝ}
    (hderiv' : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p' (v' t) t ∧ HasDerivAt v' (u' t) t) :
    doubleIntegratorEnergy t₀ t_f (u j) ≤ doubleIntegratorEnergy t₀ t_f u' := by
  have hj_le := mem_platoonMembers.mp hj
  set φ_j := followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j
  have hmin := optimalLeaderCoeffs_energy_minimizer (p₀ := p₀ - (j : ℝ) * (Δ + l_c))
    (p_f := p_f - (j : ℝ) * (Δ + l_c)) (v₀ := v₀) ht
    (by rw [hp'₀, hform.pos_eq_leader_sub hj_le, hp₀])
    (by rw [hv'₀, hform.vel_eq_leader hj_le, hv₀]) hp'_f hp'_cont hv'_cont hu'_int hu'_sq_int
    hderiv'
  have henergy_eq : doubleIntegratorEnergy t₀ t_f (u j) =
      doubleIntegratorEnergy t₀ t_f (cubicControl φ_j) := by
    rw [doubleIntegratorEnergy_apply, doubleIntegratorEnergy_apply]
    refine intervalIntegral.integral_congr fun t ht_mem => ?_
    rw [uIcc_of_le ht.le] at ht_mem
    rw [follower_openLoop_ctrl_eq hu₀ hu_fol hj ht_mem, ← cubicControl_followerOptimalCoeffs ht.ne]
  rw [henergy_eq]; exact hmin

/-- Follower control-bound satisfaction under open-loop broadcast. -/
theorem follower_satisfiesControlBounds {m : ℕ} {t₀ t_f p₀ p_f v₀ u_min u_max : ℝ}
    {p v u : ℕ → ℝ → ℝ}
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t)
    (hctrl : SatisfiesControlBounds u_min u_max
      (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f)) :
    ∀ j ∈ platoonFollowers m, SatisfiesControlBounds u_min u_max (u j) (Icc t₀ t_f) := by
  rw [satisfiesControlBounds_iff] at hctrl; intro j hj; rw [satisfiesControlBounds_iff]
  intro t ht; rw [hu_fol j hj t ht, openLoopFollowerControl_apply, hu₀ t ht]; exact hctrl t ht

/-- Follower speed-bound satisfaction under open-loop broadcast. -/
theorem follower_satisfiesSpeedBounds {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ v_min v_max : ℝ}
    (ht : t₀ < t_f) {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Icc t₀ t_f))
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t)
    (hspd : SatisfiesSpeedBounds v_min v_max
      (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f)) :
    ∀ j ∈ platoonFollowers m, SatisfiesSpeedBounds v_min v_max (v j) (Icc t₀ t_f) := by
  rw [satisfiesSpeedBounds_iff] at hspd; intro j hj; rw [satisfiesSpeedBounds_iff]
  refine ⟨hspd.1, fun t ht_mem => ?_⟩
  rw [(follower_cubic_trajectory_of_openLoop ht hform hp₀ hv₀ hdyn hu₀ hu_fol j
    (platoonFollowers_subset_platoonMembers m hj) t ht_mem).1]
  exact hspd.2 t ht_mem

/-- Time-invariance of the intra-platoon gap `p (j - 1) t - p j t - l_c = Δ`. -/
theorem follower_gap_invariant {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Icc t₀ t_f))
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t) :
    ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, p (j - 1) t - p j t - l_c = Δ := by
  intro j hj t ht_mem
  have h1 := follower_cubic_trajectory_of_openLoop ht hform hp₀ hv₀ hdyn hu₀ hu_fol (j - 1)
    (pred_mem_platoonMembers_of_mem_platoonFollowers hj) t ht_mem
  have h2 := follower_cubic_trajectory_of_openLoop ht hform hp₀ hv₀ hdyn hu₀ hu_fol j
    (platoonFollowers_subset_platoonMembers m hj) t ht_mem
  have hj1 : 1 ≤ j := (mem_platoonFollowers.mp hj).1
  have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
    have : j = j - 1 + 1 := by omega
    exact_mod_cast this
  rw [h1.2.2.1, h2.2.2.1, hj_cast]; ring

/-- Intra-platoon rear-end safety under open-loop leader broadcast. -/
theorem follower_isIntraPlatoonRearEndSafe {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Icc t₀ t_f))
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t) :
    IsIntraPlatoonRearEndSafe m Δ l_c p (Icc t₀ t_f) := by
  rw [isIntraPlatoonRearEndSafe_iff]; intro j hj t ht_mem
  linarith [follower_gap_invariant ht hform hp₀ hv₀ hdyn hu₀ hu_fol j hj t ht_mem]

/-- Combined follower optimality, cubic trajectory identity, and full constraint satisfaction on
`[t₀, t_f]` under open-loop leader broadcast. -/
theorem lemma_follower_control_1 {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ u_min u_max v_min v_max : ℝ}
    (ht : t₀ < t_f) {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Icc t₀ t_f))
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t)
    (hctrl : SatisfiesControlBounds u_min u_max
      (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f))
    (hspd : SatisfiesSpeedBounds v_min v_max
      (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f)) :
    (∀ j ∈ platoonMembers m, ∀ t ∈ Icc t₀ t_f,
      v j t = cubicSpeed (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t ∧
      p j t = cubicPosition (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t) ∧
    (∀ j ∈ platoonMembers m, ∀ p' v' u' : ℝ → ℝ,
      p' t₀ = p j t₀ → v' t₀ = v j t₀ → p' t_f = p_f - (j : ℝ) * (Δ + l_c) →
      ContinuousOn p' (Icc t₀ t_f) → ContinuousOn v' (Icc t₀ t_f) →
      IntervalIntegrable u' volume t₀ t_f →
      IntervalIntegrable (fun t => (u' t) ^ 2) volume t₀ t_f →
      ∀ F : Finset ℝ,
      (∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p' (v' t) t ∧ HasDerivAt v' (u' t) t) →
      doubleIntegratorEnergy t₀ t_f (u j) ≤ doubleIntegratorEnergy t₀ t_f u') ∧
    (∀ j ∈ platoonFollowers m, SatisfiesControlBounds u_min u_max (u j) (Icc t₀ t_f)) ∧
    (∀ j ∈ platoonFollowers m, SatisfiesSpeedBounds v_min v_max (v j) (Icc t₀ t_f)) ∧
    (∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, p (j - 1) t - p j t - l_c = Δ) ∧
    IsIntraPlatoonRearEndSafe m Δ l_c p (Icc t₀ t_f) := by
  refine ⟨fun j hj t ht_mem => ?_,
    fun j hj p' v' u' hp'₀ hv'₀ hp'_f hp'_c hv'_c hu'_i hu'_s F hd' =>
      follower_energy_minimizer ht hform hp₀ hv₀ hu₀ hu_fol hj hp'₀ hv'₀ hp'_f hp'_c hv'_c
        hu'_i hu'_s hd',
    follower_satisfiesControlBounds hu₀ hu_fol hctrl,
    follower_satisfiesSpeedBounds ht hform hp₀ hv₀ hdyn hu₀ hu_fol hspd,
    follower_gap_invariant ht hform hp₀ hv₀ hdyn hu₀ hu_fol,
    follower_isIntraPlatoonRearEndSafe ht hform hp₀ hv₀ hdyn hu₀ hu_fol⟩
  have htraj := follower_cubic_trajectory_of_openLoop ht hform hp₀ hv₀ hdyn hu₀ hu_fol j hj t ht_mem
  exact ⟨htraj.2.1, htraj.2.2.2⟩

/-- Follower optimality and constraint satisfaction directly from any exit time `t_f` in the
leader's primary feasible exit-time interval `[minFeasibleExitTime, maxFeasibleExitTimePrimary]`. -/
theorem follower_optimal_and_feasible_of_mem_Icc_primary
    {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ u_min u_max v_min v_max : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
      (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min))
    {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Icc t₀ t_f))
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t) :
    (∀ j ∈ platoonFollowers m, SatisfiesControlBounds u_min u_max (u j) (Icc t₀ t_f)) ∧
    (∀ j ∈ platoonFollowers m, SatisfiesSpeedBounds v_min v_max (v j) (Icc t₀ t_f)) ∧
    IsIntraPlatoonRearEndSafe m Δ l_c p (Icc t₀ t_f) := by
  have ht : t₀ < t_f := by
    have hmin_pos := minFeasibleDuration_pos (u_max := u_max) hL
      (lt_of_lt_of_le hv_min hv₀_min).le
      (lt_of_lt_of_le (lt_of_lt_of_le hv_min hv₀_min) hv₀_max)
    have hlo := ht_mem.1; rw [minFeasibleExitTime_apply] at hlo; linarith
  have hfeas :=
    feasibleControlAndSpeed_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem
  have hctrl : SatisfiesControlBounds u_min u_max
      (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f) := by
    rw [satisfiesControlBounds_iff]; exact fun t ht_i => ⟨(hfeas t ht_i).1, (hfeas t ht_i).2.1⟩
  have hspd : SatisfiesSpeedBounds v_min v_max
      (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f) := by
    rw [satisfiesSpeedBounds_iff]
    exact ⟨hv_min, fun t ht_i => ⟨(hfeas t ht_i).2.2.1, (hfeas t ht_i).2.2.2⟩⟩
  exact ⟨follower_satisfiesControlBounds hu₀ hu_fol hctrl,
    follower_satisfiesSpeedBounds ht hform hp₀ hv₀ hdyn hu₀ hu_fol hspd,
    follower_isIntraPlatoonRearEndSafe ht hform hp₀ hv₀ hdyn hu₀ hu_fol⟩

/-! ### 4. Extended Leader Trajectory, Unperturbed Formation, and Open-Loop Counterexamples -/

/-- Extended leader control equal to `cubicControl φ t` for `t ≤ t_f` and `0` for `t > t_f`. -/
noncomputable def extendedLeaderCtrl (φ : Fin 4 → ℝ) (t_f t : ℝ) : ℝ :=
  if t ≤ t_f then cubicControl φ t else 0

theorem extendedLeaderCtrl_def : extendedLeaderCtrl =
    fun φ t_f t => if t ≤ t_f then cubicControl φ t else 0 := rfl

@[simp, grind =] theorem extendedLeaderCtrl_apply (φ : Fin 4 → ℝ) (t_f t : ℝ) :
    extendedLeaderCtrl φ t_f t = if t ≤ t_f then cubicControl φ t else 0 := rfl

theorem extendedLeaderCtrl_eq_of_le {φ : Fin 4 → ℝ} {t_f t : ℝ} (ht : t ≤ t_f) :
    extendedLeaderCtrl φ t_f t = cubicControl φ t := ite_eq_left_iff.mpr fun h => absurd ht h

theorem extendedLeaderCtrl_eq_of_gt {φ : Fin 4 → ℝ} {t_f t : ℝ} (ht : t_f < t) :
    extendedLeaderCtrl φ t_f t = 0 := ite_eq_right_iff.mpr fun h => absurd h ht.not_ge

/-- Extended leader speed equal to `cubicSpeed φ t` for `t ≤ t_f` and `cubicSpeed φ t_f`
for `t > t_f`. -/
noncomputable def extendedLeaderVel (φ : Fin 4 → ℝ) (t_f t : ℝ) : ℝ :=
  if t ≤ t_f then cubicSpeed φ t else cubicSpeed φ t_f

theorem extendedLeaderVel_def : extendedLeaderVel =
    fun φ t_f t => if t ≤ t_f then cubicSpeed φ t else cubicSpeed φ t_f := rfl

@[simp, grind =] theorem extendedLeaderVel_apply (φ : Fin 4 → ℝ) (t_f t : ℝ) :
    extendedLeaderVel φ t_f t = if t ≤ t_f then cubicSpeed φ t else cubicSpeed φ t_f := rfl

theorem extendedLeaderVel_eq_of_le {φ : Fin 4 → ℝ} {t_f t : ℝ} (ht : t ≤ t_f) :
    extendedLeaderVel φ t_f t = cubicSpeed φ t := ite_eq_left_iff.mpr fun h => absurd ht h

theorem extendedLeaderVel_eq_of_gt {φ : Fin 4 → ℝ} {t_f t : ℝ} (ht : t_f < t) :
    extendedLeaderVel φ t_f t = cubicSpeed φ t_f := ite_eq_right_iff.mpr fun h => absurd h ht.not_ge

/-- Extended leader position equal to `cubicPosition φ t` for `t ≤ t_f` and affine cruising
`cubicPosition φ t_f + cubicSpeed φ t_f * (t - t_f)` for `t > t_f`. -/
noncomputable def extendedLeaderPos (φ : Fin 4 → ℝ) (t_f t : ℝ) : ℝ :=
  if t ≤ t_f then cubicPosition φ t else cubicPosition φ t_f + cubicSpeed φ t_f * (t - t_f)

theorem extendedLeaderPos_def : extendedLeaderPos = fun φ t_f t =>
    if t ≤ t_f then cubicPosition φ t else cubicPosition φ t_f + cubicSpeed φ t_f * (t - t_f) := rfl

@[simp, grind =] theorem extendedLeaderPos_apply (φ : Fin 4 → ℝ) (t_f t : ℝ) :
    extendedLeaderPos φ t_f t =
      if t ≤ t_f then cubicPosition φ t else cubicPosition φ t_f + cubicSpeed φ t_f * (t - t_f) :=
  rfl

theorem extendedLeaderPos_eq_of_le {φ : Fin 4 → ℝ} {t_f t : ℝ} (ht : t ≤ t_f) :
    extendedLeaderPos φ t_f t = cubicPosition φ t := ite_eq_left_iff.mpr fun h => absurd ht h

theorem extendedLeaderPos_eq_of_gt {φ : Fin 4 → ℝ} {t_f t : ℝ} (ht : t_f < t) :
    extendedLeaderPos φ t_f t = cubicPosition φ t_f + cubicSpeed φ t_f * (t - t_f) :=
  ite_eq_right_iff.mpr fun h => absurd h ht.not_ge

theorem hasDerivAt_extendedLeaderVel {φ : Fin 4 → ℝ} {t_f : ℝ}
    (hu_f : cubicControl φ t_f = 0) (t : ℝ) :
    HasDerivAt (extendedLeaderVel φ t_f) (extendedLeaderCtrl φ t_f t) t := by
  rcases lt_trichotomy t t_f with ht | h_eq | ht
  · rw [extendedLeaderCtrl_eq_of_le ht.le]
    exact (hasDerivAt_cubicSpeed φ t).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun _ hs => extendedLeaderVel_eq_of_le hs.le)
  · subst h_eq; rw [extendedLeaderCtrl_eq_of_le le_rfl, hu_f, ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := t)]
    refine HasDerivWithinAt.union ?_ ?_
    · have hd := (hasDerivAt_cubicSpeed φ t).hasDerivWithinAt (s := Iic t); rw [hu_f] at hd
      exact hd.congr (fun _ hs => extendedLeaderVel_eq_of_le hs) (extendedLeaderVel_eq_of_le le_rfl)
    · refine (hasDerivAt_const t (cubicSpeed φ t)).hasDerivWithinAt.congr (fun s hs => ?_)
        (extendedLeaderVel_eq_of_le le_rfl)
      rcases eq_or_lt_of_le hs with rfl | hgt
      · exact extendedLeaderVel_eq_of_le le_rfl
      · exact extendedLeaderVel_eq_of_gt hgt
  · rw [extendedLeaderCtrl_eq_of_gt ht]
    exact (hasDerivAt_const t (cubicSpeed φ t_f)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun _ hs => extendedLeaderVel_eq_of_gt hs)

theorem hasDerivAt_extendedLeaderPos (φ : Fin 4 → ℝ) (t_f t : ℝ) :
    HasDerivAt (extendedLeaderPos φ t_f) (extendedLeaderVel φ t_f t) t := by
  rcases lt_trichotomy t t_f with ht | h_eq | ht
  · rw [extendedLeaderVel_eq_of_le ht.le]
    exact (hasDerivAt_cubicPosition φ t).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun _ hs => extendedLeaderPos_eq_of_le hs.le)
  · subst h_eq; rw [extendedLeaderVel_eq_of_le le_rfl, ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := t)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivAt_cubicPosition φ t).hasDerivWithinAt.congr
        (fun _ hs => extendedLeaderPos_eq_of_le hs) (extendedLeaderPos_eq_of_le le_rfl)
    · have haff : HasDerivAt (fun s : ℝ => cubicPosition φ t + cubicSpeed φ t * (s - t))
          (cubicSpeed φ t) t := by
        simpa using (((hasDerivAt_id t).sub_const t).const_mul (cubicSpeed φ t)).const_add
          (cubicPosition φ t)
      refine haff.hasDerivWithinAt.congr (fun s hs => ?_)
        (by rw [extendedLeaderPos_eq_of_le le_rfl]; ring)
      rcases eq_or_lt_of_le hs with rfl | hgt
      · rw [extendedLeaderPos_eq_of_le le_rfl]; ring
      · exact extendedLeaderPos_eq_of_gt hgt
  · rw [extendedLeaderVel_eq_of_gt ht]
    have haff : HasDerivAt (fun s : ℝ => cubicPosition φ t_f + cubicSpeed φ t_f * (s - t_f))
        (cubicSpeed φ t_f) t := by
      simpa using (((hasDerivAt_id t).sub_const t_f).const_mul (cubicSpeed φ t_f)).const_add
        (cubicPosition φ t_f)
    exact haff.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun _ hs => extendedLeaderPos_eq_of_gt hs)

theorem isDoubleIntegrator_extendedLeader {φ : Fin 4 → ℝ} {t_f : ℝ}
    (hu_f : cubicControl φ t_f = 0) :
    IsDoubleIntegrator (extendedLeaderPos φ t_f) (extendedLeaderVel φ t_f)
      (extendedLeaderCtrl φ t_f) :=
  fun t => ⟨hasDerivAt_extendedLeaderPos φ t_f t, hasDerivAt_extendedLeaderVel hu_f t⟩

/-- **Unperturbed formation theorem**: when initial disturbances vanish (`IsFormedPlatoonAtEntry`),
open-loop follower control yields zero speed error, zero spacing error, zero position fluctuation,
unit Laplace transfer gain `1 ≤ 1`, and full constraint satisfaction. -/
theorem openLoopFollower_exact_formation_and_unit_transfer
    {m : ℕ} {l_c Δ t₀ t_f p₀ p_f v₀ u_min u_max v_min v_max : ℝ}
    (ht : t₀ < t_f) (hnoncruise : p_f - p₀ ≠ v₀ * (t_f - t₀))
    {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Icc t₀ t_f))
    (hu₀ : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t)
    (hu_fol : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t)
    (hctrl : SatisfiesControlBounds u_min u_max
      (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f))
    (hspd : SatisfiesSpeedBounds v_min v_max
      (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f)) :
    (∀ j ∈ platoonMembers m, ∀ t ∈ Icc t₀ t_f,
      v j t - v 0 t = 0 ∧ positionFluctuation (p j) (p 0) Δ l_c j t = 0) ∧
    (∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f, (p (j - 1) t - p j t - l_c) - Δ = 0) ∧
    (∀ j ∈ platoonFollowers m, platoonHInfTransferGain t₀ t_f (u (j - 1)) (u j) = 1) ∧
    (∀ j ∈ platoonFollowers m, SatisfiesControlBounds u_min u_max (u j) (Icc t₀ t_f)) ∧
    (∀ j ∈ platoonFollowers m, SatisfiesSpeedBounds v_min v_max (v j) (Icc t₀ t_f)) ∧
    IsIntraPlatoonRearEndSafe m Δ l_c p (Icc t₀ t_f) := by
  have htraj := follower_cubic_trajectory_of_openLoop ht hform hp₀ hv₀ hdyn hu₀ hu_fol
  have h0_traj := htraj 0 (zero_mem_platoonMembers m)
  refine ⟨fun j hj t ht_mem => ?_,
    fun j hj t ht_mem => by
      linarith [follower_gap_invariant ht hform hp₀ hv₀ hdyn hu₀ hu_fol j hj t ht_mem],
    fun j hj => platoonHInfTransferGain_cubicControl_eq_one ht hnoncruise hu₀
      (fun k hk t ht_mem => by rw [hu_fol k hk t ht_mem, openLoopFollowerControl_apply]) hj,
    follower_satisfiesControlBounds hu₀ hu_fol hctrl,
    follower_satisfiesSpeedBounds ht hform hp₀ hv₀ hdyn hu₀ hu_fol hspd,
    follower_isIntraPlatoonRearEndSafe ht hform hp₀ hv₀ hdyn hu₀ hu_fol⟩
  have hj_traj := htraj j hj t ht_mem; have h0t := h0_traj t ht_mem
  refine ⟨by linarith [hj_traj.1, h0t.1], ?_⟩
  rw [positionFluctuation_apply, nominalFollowerPos_apply, hj_traj.2.2.1, h0t.2.2.1]; ring

/-- General ODE fluctuation law under open-loop control `u j = u₀_star`: any position or velocity
disturbance propagates as `e_j(t) = δp + δv * (t - t₀)`. -/
theorem openLoop_positionFluctuation_eq_affine {p₀_star v₀_star u₀_star p_j v_j u_j : ℝ → ℝ}
    {Δ l_c t₀ : ℝ} {j : ℕ} (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    (hfol : IsDoubleIntegratorOn p_j v_j u_j (Ici t₀))
    (hctrl : ∀ t ∈ Ici t₀, u_j t = openLoopFollowerControl p₀_star v₀_star u₀_star t)
    {t : ℝ} (ht : t₀ ≤ t) :
    positionFluctuation p_j p₀_star Δ l_c j t =
      positionFluctuation p_j p₀_star Δ l_c j t₀ + (v_j t₀ - v₀_star t₀) * (t - t₀) := by
  have hu : ∀ s ∈ Ici t₀, u_j s = u₀_star s := fun s hs => by
    rw [hctrl s hs, openLoopFollowerControl_apply]
  have haff := hfol.pos_sub_eq_affine_of_eq_ctrl (convex_Ici t₀) hlead hu le_rfl ht
  rw [positionFluctuation_apply, positionFluctuation_apply, nominalFollowerPos_apply,
    nominalFollowerPos_apply]; linarith

/-- Universal impossibility of local stability for open-loop follower control when `1 ≤ m`. -/
theorem openLoopFollower_not_locallyStable {m : ℕ} (hm : 1 ≤ m) {Δ l_c t₀ : ℝ}
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    {p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ}
    (hdyn : ∀ δ, ∀ j ∈ platoonFollowers m, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici t₀))
    (hinit : ∀ δ, ∀ j ∈ platoonFollowers m,
      p δ j t₀ = nominalFollowerPos p₀_star Δ l_c j t₀ + (δ j).1 ∧ v δ j t₀ = v₀_star t₀ + (δ j).2)
    (hctrl : ∀ δ, ∀ j ∈ platoonFollowers m, ∀ t ∈ Ici t₀,
      u δ j t = openLoopFollowerControl p₀_star v₀_star u₀_star t) :
    ¬ IsPlatoonLocallyStable m (fun δ j t => positionFluctuation (p δ j) p₀_star Δ l_c j t) := by
  rw [isPlatoonLocallyStable_iff_forall]; intro hloc
  let δ₀ : ℕ → ℝ × ℝ := fun j => if j = 1 then (1, 0) else (0, 0)
  have h1_fol : 1 ∈ platoonFollowers m := mem_platoonFollowers.mpr ⟨le_rfl, hm⟩
  have hconst : ∀ t ∈ Ici t₀, 1 = positionFluctuation (p δ₀ 1) p₀_star Δ l_c 1 t := fun t ht => by
    have haff := openLoop_positionFluctuation_eq_affine (Δ := Δ) (l_c := l_c) (j := 1) hlead
      (hdyn δ₀ 1 h1_fol) (hctrl δ₀ 1 h1_fol) ht
    have hi := hinit δ₀ 1 h1_fol
    have hδ1 : (δ₀ 1).1 = 1 := rfl
    have hδ2 : (δ₀ 1).2 = 0 := rfl
    rw [haff, positionFluctuation_apply, hi.1, hi.2, hδ1, hδ2]; ring
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
    (hloc δ₀ 1 (platoonFollowers_subset_platoonMembers m h1_fol))
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₀, hconst⟩))
  norm_num at h01

/-- Universal impossibility of string stability for open-loop follower control when `1 ≤ m`. -/
theorem openLoopFollower_not_stringStable {m : ℕ} (hm : 1 ≤ m) {Δ l_c t₀ : ℝ}
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    {p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ}
    (hdyn : ∀ δ, ∀ j ∈ platoonFollowers m, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici t₀))
    (hinit : ∀ δ, ∀ j ∈ platoonFollowers m,
      p δ j t₀ = nominalFollowerPos p₀_star Δ l_c j t₀ + (δ j).1 ∧ v δ j t₀ = v₀_star t₀ + (δ j).2)
    (hctrl : ∀ δ, ∀ j ∈ platoonFollowers m, ∀ t ∈ Ici t₀,
      u δ j t = openLoopFollowerControl p₀_star v₀_star u₀_star t) :
    ¬ IsPlatoonStringStable m t₀
      (fun δ j t => positionFluctuation (p δ j) p₀_star Δ l_c j t) := by
  rw [isPlatoonStringStable_iff]; intro hstr; obtain ⟨C, hC0, hC⟩ := hstr 1 zero_le_one
  let δ₀ : ℕ → ℝ × ℝ := fun j => if j = 1 then (0, 1) else (0, 0)
  have hB : ∀ j ∈ platoonMembers m, |(δ₀ j).1| ≤ 1 ∧ |(δ₀ j).2| ≤ 1 := fun j _ => by
    dsimp [δ₀]; split_ifs <;> norm_num
  have h1_fol : 1 ∈ platoonFollowers m := mem_platoonFollowers.mpr ⟨le_rfl, hm⟩
  have ht_ge : t₀ ≤ t₀ + (C + 1) := by linarith
  have hbd := hC δ₀ hB 1 (platoonFollowers_subset_platoonMembers m h1_fol) (t₀ + (C + 1)) ht_ge
  have haff := openLoop_positionFluctuation_eq_affine (Δ := Δ) (l_c := l_c) (j := 1) hlead
    (hdyn δ₀ 1 h1_fol) (hctrl δ₀ 1 h1_fol) ht_ge
  have hi := hinit δ₀ 1 h1_fol
  have hval : positionFluctuation (p δ₀ 1) p₀_star Δ l_c 1 (t₀ + (C + 1)) = C + 1 := by
    have hδ1 : (δ₀ 1).1 = 0 := rfl
    have hδ2 : (δ₀ 1).2 = 1 := rfl
    rw [haff, positionFluctuation_apply, hi.1, hi.2, hδ1, hδ2]; ring
  rw [hval, abs_of_nonneg (by linarith)] at hbd; linarith

private noncomputable def vissimLeaderPhi : Fin 4 → ℝ :=
  optimalLeaderCoeffs 0 (560 / 15) 0 560 15

private lemma vissimLeaderPhi_eq : vissimLeaderPhi = cubicParamVec 0 0 15 0 := by
  simpa [vissimLeaderPhi] using optimalLeaderCoeffs_cruise (t₀ := (0 : ℝ)) (t_f := (560 / 15 : ℝ))
    (p₀ := 0) (p_f := 560) (v₀ := 15) (by norm_num) (by norm_num)

private noncomputable def vissimOpenLoopPos (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then extendedLeaderPos vissimLeaderPhi (560 / 15) t
  else nominalFollowerPos (extendedLeaderPos vissimLeaderPhi (560 / 15)) 2 4 j t +
    (δ j).1 + (δ j).2 * t

private noncomputable def vissimOpenLoopVel (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then extendedLeaderVel vissimLeaderPhi (560 / 15) t
  else extendedLeaderVel vissimLeaderPhi (560 / 15) t + (δ j).2

private noncomputable def vissimOpenLoopCtrl (_δ : ℕ → ℝ × ℝ) (_j : ℕ) (t : ℝ) : ℝ :=
  extendedLeaderCtrl vissimLeaderPhi (560 / 15) t

private lemma vissimOpenLoopPos_eq (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) :
    vissimOpenLoopPos δ j t =
      if j = 0 then 15 * t else 15 * t - (j : ℝ) * 6 + (δ j).1 + (δ j).2 * t := by
  have hlead : extendedLeaderPos vissimLeaderPhi (560 / 15) t = 15 * t := by
    rw [vissimLeaderPhi_eq, extendedLeaderPos_apply]; split_ifs
    · simp [cubicPosition_apply]
    · simp [cubicPosition_apply, cubicSpeed_apply]; ring
  dsimp only [vissimOpenLoopPos]; split_ifs
  · exact hlead
  · rw [nominalFollowerPos_apply, hlead]; ring

private lemma vissimOpenLoopVel_eq (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) :
    vissimOpenLoopVel δ j t = if j = 0 then 15 else 15 + (δ j).2 := by
  have hlead : extendedLeaderVel vissimLeaderPhi (560 / 15) t = 15 := by
    rw [vissimLeaderPhi_eq, extendedLeaderVel_apply]; split_ifs <;> simp [cubicSpeed_apply]
  dsimp only [vissimOpenLoopVel]; split_ifs
  · exact hlead
  · rw [hlead]

private lemma vissimOpenLoopCtrl_eq (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) :
    vissimOpenLoopCtrl δ j t = 0 := by
  dsimp only [vissimOpenLoopCtrl]
  rw [vissimLeaderPhi_eq, extendedLeaderCtrl_apply]; split_ifs <;> simp [cubicControl_apply]

private lemma vissimOpenLoop_isDoubleIntegrator (δ : ℕ → ℝ × ℝ) (j : ℕ) :
    IsDoubleIntegrator (vissimOpenLoopPos δ j) (vissimOpenLoopVel δ j)
      (vissimOpenLoopCtrl δ j) := by
  intro t
  by_cases hj : j = 0
  · subst hj
    have hp : HasDerivAt (fun s : ℝ => 15 * s) 15 t := by
      simpa using (hasDerivAt_id t).const_mul (15 : ℝ)
    refine ⟨(hp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_, ?_⟩
    · simp [vissimOpenLoopPos_eq]
    · simp [vissimOpenLoopVel_eq]
    · refine ((hasDerivAt_const t (15 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)).congr_deriv (by simp [vissimOpenLoopCtrl_eq])
      simp [vissimOpenLoopVel_eq]
  · have hp : HasDerivAt (fun s : ℝ => (15 + (δ j).2) * s + ((δ j).1 - (j : ℝ) * 6))
        (15 + (δ j).2) t := by
      simpa using ((hasDerivAt_id t).const_mul (15 + (δ j).2)).add_const ((δ j).1 - (j : ℝ) * 6)
    refine ⟨(hp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_, ?_⟩
    · rw [vissimOpenLoopPos_eq]; simp only [hj, ↓reduceIte]; ring
    · rw [vissimOpenLoopVel_eq]; simp only [hj, ↓reduceIte]
    · refine ((hasDerivAt_const t (15 + (δ j).2)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)).congr_deriv (by rw [vissimOpenLoopCtrl_eq])
      rw [vissimOpenLoopVel_eq]; simp only [hj, ↓reduceIte]

private lemma vissimOpenLoop_feasible {δ₀ : ℕ → ℝ × ℝ}
    (hp1 : (δ₀ 1).1 ≤ 0) (hv1 : -1 ≤ (δ₀ 1).2 ∧ (δ₀ 1).2 ≤ 0) :
    IsInitialPlatoonStateFeasible 1 4 2 10 (1667 / 100) 2 1 0
      (vissimOpenLoopPos δ₀) (vissimOpenLoopVel δ₀) ∅ ∧
    (∀ j ∈ platoonMembers 1, SatisfiesControlBounds (-3) 3 (vissimOpenLoopCtrl δ₀ j) (Ici 0)) ∧
    (∀ j ∈ platoonMembers 1,
      SatisfiesSpeedBounds 10 (1667 / 100) (vissimOpenLoopVel δ₀ j) (Ici 0)) ∧
    IsIntraPlatoonRearEndSafe 1 2 4 (vissimOpenLoopPos δ₀) (Ici 0) := by
  have hspd : ∀ j ∈ platoonMembers 1,
      SatisfiesSpeedBounds 10 (1667 / 100) (vissimOpenLoopVel δ₀ j) (Ici 0) := by
    intro j hj; rw [mem_platoonMembers] at hj; rw [satisfiesSpeedBounds_iff]
    refine ⟨by norm_num, fun t _ => ?_⟩
    rw [vissimOpenLoopVel_eq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp; norm_num
    · simp only [Nat.one_ne_zero, ↓reduceIte]; constructor <;> linarith
  have hsafe : IsIntraPlatoonRearEndSafe 1 2 4 (vissimOpenLoopPos δ₀) (Ici 0) := by
    rw [isIntraPlatoonRearEndSafe_iff]; intro j hj t ht
    rw [mem_platoonFollowers] at hj; have hj1 : j = 1 := by omega
    subst hj1; have ht0 : 0 ≤ t := ht; rw [vissimOpenLoopPos_eq, vissimOpenLoopPos_eq]
    simp only [Nat.cast_one, one_mul, Nat.one_ne_zero, ↓reduceIte]; nlinarith
  refine ⟨⟨fun j hj => (hspd j hj).mono (singleton_subset_iff.mpr le_rfl),
      hsafe.mono (singleton_subset_iff.mpr le_rfl), fun q hq => absurd hq (Set.notMem_empty q)⟩,
    fun j _ => by rw [satisfiesControlBounds_iff]; intro t _; rw [vissimOpenLoopCtrl_eq]; norm_num,
    hspd, hsafe⟩

private lemma vissimOpenLoop_lead_ref :
    IsDoubleIntegratorOn (extendedLeaderPos vissimLeaderPhi (560 / 15))
      (extendedLeaderVel vissimLeaderPhi (560 / 15))
      (extendedLeaderCtrl vissimLeaderPhi (560 / 15)) (Ici 0) :=
  (isDoubleIntegrator_extendedLeader
    (cubicControl_optimalLeaderCoeffs_exit 0 (560 / 15) 0 560 15)).isDoubleIntegratorOn (Ici 0)

private lemma vissimOpenLoop_init (δ : ℕ → ℝ × ℝ) {j : ℕ} (hj : j ∈ platoonFollowers 1) :
    vissimOpenLoopPos δ j 0 =
      nominalFollowerPos (extendedLeaderPos vissimLeaderPhi (560 / 15)) 2 4 j 0 + (δ j).1 ∧
    vissimOpenLoopVel δ j 0 = extendedLeaderVel vissimLeaderPhi (560 / 15) 0 + (δ j).2 := by
  have hj0 : j ≠ 0 := by rw [mem_platoonFollowers] at hj; omega
  simp [vissimOpenLoopPos, vissimOpenLoopVel, hj0]

private lemma vissim_not_local : ¬ IsPlatoonLocallyStable 1 (fun δ j t =>
    positionFluctuation (vissimOpenLoopPos δ j) (vissimOpenLoopPos δ 0) 2 4 j t) := by
  have hp0 : ∀ δ, vissimOpenLoopPos δ 0 = extendedLeaderPos vissimLeaderPhi (560 / 15) :=
    fun _ => rfl
  simp_rw [hp0]
  exact openLoopFollower_not_locallyStable (le_refl 1) vissimOpenLoop_lead_ref
    (fun δ j _ => (vissimOpenLoop_isDoubleIntegrator δ j).isDoubleIntegratorOn (Ici 0))
    (fun δ _ hj => vissimOpenLoop_init δ hj)
    (fun δ _ _ t _ => by rw [openLoopFollowerControl_apply]; rfl)

private lemma vissim_not_string : ¬ IsPlatoonStringStable 1 0 (fun δ j t =>
    positionFluctuation (vissimOpenLoopPos δ j) (vissimOpenLoopPos δ 0) 2 4 j t) := by
  have hp0 : ∀ δ, vissimOpenLoopPos δ 0 = extendedLeaderPos vissimLeaderPhi (560 / 15) :=
    fun _ => rfl
  simp_rw [hp0]
  exact openLoopFollower_not_stringStable (le_refl 1) vissimOpenLoop_lead_ref
    (fun δ j _ => (vissimOpenLoop_isDoubleIntegrator δ j).isDoubleIntegratorOn (Ici 0))
    (fun δ _ hj => vissimOpenLoop_init δ hj)
    (fun δ _ _ t _ => by rw [openLoopFollowerControl_apply]; rfl)

/-- **Counterexample 1 to open-loop local stability**: on Section 4 simulation parameters
(`v_min = 10`, `v_max = 16.67`, `u_min = -3`, `u_max = 3`, `l_c = 4`, `Δ = 2`, leader cruising at
`15` m/s across `560` m), a bounded nonzero position disturbance `δ₀ 1 = (-1, 0)` satisfies all
standing constraints globally on `[0, ∞)` yet leaves constant error `-1`, refuting local
stability. -/
theorem openLoopFollower_not_locallyStable_under_pos_perturbation :
    ∃ (p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) (δ₀ : ℕ → ℝ × ℝ),
      (∀ δ, ∀ j ∈ platoonMembers 1, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici 0)) ∧
      (∀ δ, ∀ j ∈ platoonFollowers 1, ∀ t ∈ Ici 0,
        u δ j t = openLoopFollowerControl (p δ 0) (v δ 0) (u δ 0) t) ∧
      (∀ j ∈ platoonMembers 1, |(δ₀ j).1| ≤ 1 ∧ |(δ₀ j).2| ≤ 1) ∧
      IsInitialPlatoonStateFeasible 1 4 2 10 (1667 / 100) 2 1 0 (p δ₀) (v δ₀) ∅ ∧
      (∀ j ∈ platoonMembers 1, SatisfiesControlBounds (-3) 3 (u δ₀ j) (Ici 0)) ∧
      (∀ j ∈ platoonMembers 1, SatisfiesSpeedBounds 10 (1667 / 100) (v δ₀ j) (Ici 0)) ∧
      IsIntraPlatoonRearEndSafe 1 2 4 (p δ₀) (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → positionFluctuation (p δ₀ 1) (p δ₀ 0) 2 4 1 t = -1) ∧
      ¬ Tendsto (fun t => positionFluctuation (p δ₀ 1) (p δ₀ 0) 2 4 1 t) atTop (nhds 0) ∧
      ¬ IsPlatoonLocallyStable 1
        (fun δ j t => positionFluctuation (p δ j) (p δ 0) 2 4 j t) := by
  let δ₀ : ℕ → ℝ × ℝ := fun j => if j = 1 then (-1, 0) else (0, 0)
  have hfeas := vissimOpenLoop_feasible (δ₀ := δ₀) (by dsimp [δ₀]; norm_num)
    (by dsimp [δ₀]; norm_num)
  have hconst : ∀ t : ℝ,
      positionFluctuation (vissimOpenLoopPos δ₀ 1) (vissimOpenLoopPos δ₀ 0) 2 4 1 t = -1 := fun t =>
    by rw [positionFluctuation_apply, nominalFollowerPos_apply, vissimOpenLoopPos_eq,
      vissimOpenLoopPos_eq]; simp [δ₀]; ring
  refine ⟨vissimOpenLoopPos, vissimOpenLoopVel, vissimOpenLoopCtrl, δ₀,
    fun δ j _ => (vissimOpenLoop_isDoubleIntegrator δ j).isDoubleIntegratorOn (Ici 0),
    fun δ _ _ t _ => by rw [openLoopFollowerControl_apply]; rfl,
    fun j _ => by dsimp [δ₀]; split_ifs <;> norm_num,
    hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2, fun t _ => hconst t, ?_, vissim_not_local⟩
  intro htend
  have h01 : (0 : ℝ) = -1 :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr fun t => (hconst t).symm)
  norm_num at h01

/-- **Counterexample 2 to open-loop string stability**: on Section 4 simulation parameters, a
bounded nonzero velocity disturbance `δ₀ 1 = (0, -1)` satisfies all standing constraints globally
on `[0, ∞)` yet produces unbounded linear drift `e₁(t) = -t`, refuting both string stability and
local stability. -/
theorem openLoopFollower_not_stringStable_under_vel_perturbation :
    ∃ (p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ) (δ₀ : ℕ → ℝ × ℝ),
      (∀ δ, ∀ j ∈ platoonMembers 1, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici 0)) ∧
      (∀ δ, ∀ j ∈ platoonFollowers 1, ∀ t ∈ Ici 0,
        u δ j t = openLoopFollowerControl (p δ 0) (v δ 0) (u δ 0) t) ∧
      (∀ j ∈ platoonMembers 1, |(δ₀ j).1| ≤ 1 ∧ |(δ₀ j).2| ≤ 1) ∧
      IsInitialPlatoonStateFeasible 1 4 2 10 (1667 / 100) 2 1 0 (p δ₀) (v δ₀) ∅ ∧
      (∀ j ∈ platoonMembers 1, SatisfiesControlBounds (-3) 3 (u δ₀ j) (Ici 0)) ∧
      (∀ j ∈ platoonMembers 1, SatisfiesSpeedBounds 10 (1667 / 100) (v δ₀ j) (Ici 0)) ∧
      IsIntraPlatoonRearEndSafe 1 2 4 (p δ₀) (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → positionFluctuation (p δ₀ 1) (p δ₀ 0) 2 4 1 t = -t) ∧
      Tendsto (fun t => |positionFluctuation (p δ₀ 1) (p δ₀ 0) 2 4 1 t|) atTop atTop ∧
      ¬ IsPlatoonStringStable 1 0
        (fun δ j t => positionFluctuation (p δ j) (p δ 0) 2 4 j t) ∧
      ¬ IsPlatoonLocallyStable 1
        (fun δ j t => positionFluctuation (p δ j) (p δ 0) 2 4 j t) := by
  let δ₀ : ℕ → ℝ × ℝ := fun j => if j = 1 then (0, -1) else (0, 0)
  have hfeas := vissimOpenLoop_feasible (δ₀ := δ₀) (by dsimp [δ₀]; norm_num)
    (by dsimp [δ₀]; norm_num)
  have hlin : ∀ t : ℝ,
      positionFluctuation (vissimOpenLoopPos δ₀ 1) (vissimOpenLoopPos δ₀ 0) 2 4 1 t = -t := fun t =>
    by rw [positionFluctuation_apply, nominalFollowerPos_apply, vissimOpenLoopPos_eq,
      vissimOpenLoopPos_eq]; simp [δ₀]; ring
  refine ⟨vissimOpenLoopPos, vissimOpenLoopVel, vissimOpenLoopCtrl, δ₀,
    fun δ j _ => (vissimOpenLoop_isDoubleIntegrator δ j).isDoubleIntegratorOn (Ici 0),
    fun δ _ _ t _ => by rw [openLoopFollowerControl_apply]; rfl,
    fun j _ => by dsimp [δ₀]; split_ifs <;> norm_num,
    hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2, fun t _ => hlin t, ?_,
    vissim_not_string, vissim_not_local⟩
  refine tendsto_id.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
  dsimp only [id]; rw [hlin t, abs_neg, abs_of_nonneg ht]

/-! ### 5. Closed-Loop Critically Damped PD + Feedforward Stabilization -/

/-- Closed-loop critically damped PD + leader-feedforward control law using all three components
of `memberInfoSet`:
`u(t) = I.ctrl - α² * (p_j - (I.pos - j * (Δ + l_c))) - 2 * α * (v_j - I.vel)`. -/
def closedLoopFollowerControl (Δ l_c α : ℝ) (j : ℕ) (I : LeaderBroadcast) (p_j v_j : ℝ) : ℝ :=
  I.ctrl - α ^ 2 * (p_j - (I.pos - (j : ℝ) * (Δ + l_c))) - 2 * α * (v_j - I.vel)

theorem closedLoopFollowerControl_def : closedLoopFollowerControl = fun Δ l_c α (j : ℕ) I p_j v_j =>
    I.ctrl - α ^ 2 * (p_j - (I.pos - (j : ℝ) * (Δ + l_c))) - 2 * α * (v_j - I.vel) := rfl

@[simp, grind =] theorem closedLoopFollowerControl_apply (Δ l_c α : ℝ) (j : ℕ)
    (I : LeaderBroadcast) (p_j v_j : ℝ) : closedLoopFollowerControl Δ l_c α j I p_j v_j =
    I.ctrl - α ^ 2 * (p_j - (I.pos - (j : ℝ) * (Δ + l_c))) - 2 * α * (v_j - I.vel) := rfl

theorem closedLoopFollowerControl_eq_openLoop_of_nominal (Δ l_c α : ℝ) (j : ℕ)
    (p₀ v₀ u₀ : ℝ → ℝ) (t : ℝ) :
    closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀ v₀ u₀ t)
      (nominalFollowerPos p₀ Δ l_c j t) (v₀ t) = openLoopFollowerControl p₀ v₀ u₀ t := by
  simp [closedLoopFollowerControl_apply, nominalFollowerPos_apply, openLoopFollowerControl_apply,
    memberInfoSet_pos, memberInfoSet_vel, memberInfoSet_ctrl]

/-- Closed-form position fluctuation `(δp + (δv + α δp)(t - t₀)) exp(-α (t - t₀))`. -/
noncomputable def closedLoopFluctuationPos (α t₀ δp δv t : ℝ) : ℝ :=
  (δp + (δv + α * δp) * (t - t₀)) * Real.exp (-α * (t - t₀))

theorem closedLoopFluctuationPos_def : closedLoopFluctuationPos = fun α t₀ δp δv t =>
    (δp + (δv + α * δp) * (t - t₀)) * Real.exp (-α * (t - t₀)) := rfl

@[simp, grind =] theorem closedLoopFluctuationPos_apply (α t₀ δp δv t : ℝ) :
    closedLoopFluctuationPos α t₀ δp δv t =
      (δp + (δv + α * δp) * (t - t₀)) * Real.exp (-α * (t - t₀)) := rfl

theorem closedLoopFluctuationPos_at_entry (α t₀ δp δv : ℝ) :
    closedLoopFluctuationPos α t₀ δp δv t₀ = δp := by simp

theorem closedLoopFluctuationPos_zero (α t₀ t : ℝ) :
    closedLoopFluctuationPos α t₀ 0 0 t = 0 := by simp

/-- Closed-form velocity fluctuation `(δv - α (δv + α δp)(t - t₀)) exp(-α (t - t₀))`. -/
noncomputable def closedLoopFluctuationVel (α t₀ δp δv t : ℝ) : ℝ :=
  (δv - α * (δv + α * δp) * (t - t₀)) * Real.exp (-α * (t - t₀))

theorem closedLoopFluctuationVel_def : closedLoopFluctuationVel = fun α t₀ δp δv t =>
    (δv - α * (δv + α * δp) * (t - t₀)) * Real.exp (-α * (t - t₀)) := rfl

@[simp, grind =] theorem closedLoopFluctuationVel_apply (α t₀ δp δv t : ℝ) :
    closedLoopFluctuationVel α t₀ δp δv t =
      (δv - α * (δv + α * δp) * (t - t₀)) * Real.exp (-α * (t - t₀)) := rfl

theorem closedLoopFluctuationVel_at_entry (α t₀ δp δv : ℝ) :
    closedLoopFluctuationVel α t₀ δp δv t₀ = δv := by simp

theorem closedLoopFluctuationVel_zero (α t₀ t : ℝ) :
    closedLoopFluctuationVel α t₀ 0 0 t = 0 := by simp

private lemma hasDerivAt_exp_scaled (α t₀ s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (α * (x - t₀))) (α * Real.exp (α * (s - t₀))) s := by
  have harg : HasDerivAt (fun x : ℝ => α * (x - t₀)) α s := by
    simpa using ((hasDerivAt_id s).sub_const t₀).const_mul α
  simpa [mul_comm] using harg.exp

theorem hasDerivAt_closedLoopFluctuationPos (α t₀ δp δv t : ℝ) :
    HasDerivAt (closedLoopFluctuationPos α t₀ δp δv)
      (closedLoopFluctuationVel α t₀ δp δv t) t := by
  have hlin : HasDerivAt (fun s : ℝ => δp + (δv + α * δp) * (s - t₀)) (δv + α * δp) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).const_mul (δv + α * δp)).const_add δp
  refine ((hlin.mul (hasDerivAt_exp_scaled (-α) t₀ t)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => by simp [closedLoopFluctuationPos_apply])).congr_deriv ?_
  rw [closedLoopFluctuationVel_apply]; ring

theorem hasDerivAt_closedLoopFluctuationVel (α t₀ δp δv t : ℝ) :
    HasDerivAt (closedLoopFluctuationVel α t₀ δp δv)
      (-(α ^ 2) * closedLoopFluctuationPos α t₀ δp δv t -
        2 * α * closedLoopFluctuationVel α t₀ δp δv t) t := by
  have hlin : HasDerivAt (fun s : ℝ => δv - α * (δv + α * δp) * (s - t₀))
      (-(α * (δv + α * δp))) t := by
    have hmul : HasDerivAt (fun s : ℝ => α * (δv + α * δp) * (s - t₀))
        (α * (δv + α * δp)) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (α * (δv + α * δp))
    exact (((hasDerivAt_const t δv).sub hmul).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  refine ((hlin.mul (hasDerivAt_exp_scaled (-α) t₀ t)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => by simp [closedLoopFluctuationVel_apply])).congr_deriv ?_
  rw [closedLoopFluctuationPos_apply, closedLoopFluctuationVel_apply]; ring

/-- **Uniqueness of the closed-loop error ODE solution**: any double-integrator trajectory `(p_j,
v_j, u_j)` on `[t₀, ∞)` driven by `closedLoopFollowerControl` relative to an `IsDoubleIntegratorOn`
leader `(p₀_ref, v₀_ref, u₀_ref)` agrees identically with `closedLoopFluctuationPos` and
`closedLoopFluctuationVel`. -/
theorem closedLoop_fluctuation_eq {p₀_ref v₀_ref u₀_ref p_j v_j u_j : ℝ → ℝ}
    {Δ l_c α t₀ : ℝ} {j : ℕ} (hlead : IsDoubleIntegratorOn p₀_ref v₀_ref u₀_ref (Ici t₀))
    (hfol : IsDoubleIntegratorOn p_j v_j u_j (Ici t₀))
    (hctrl : ∀ t ∈ Ici t₀, u_j t = closedLoopFollowerControl Δ l_c α j
      (memberInfoSet p₀_ref v₀_ref u₀_ref t) (p_j t) (v_j t))
    {t : ℝ} (ht : t₀ ≤ t) :
    positionFluctuation p_j p₀_ref Δ l_c j t = closedLoopFluctuationPos α t₀
      (positionFluctuation p_j p₀_ref Δ l_c j t₀) (v_j t₀ - v₀_ref t₀) t ∧
    v_j t - v₀_ref t = closedLoopFluctuationVel α t₀
      (positionFluctuation p_j p₀_ref Δ l_c j t₀) (v_j t₀ - v₀_ref t₀) t := by
  let e : ℝ → ℝ := fun s => positionFluctuation p_j p₀_ref Δ l_c j s
  let ev : ℝ → ℝ := fun s => v_j s - v₀_ref s
  have he_d : ∀ s ∈ Ici t₀, HasDerivAt e (ev s) s := fun s hs =>
    ((hfol.hasDerivAt_pos hs).sub (hasDerivAt_nominalFollowerPos
      (hlead.hasDerivAt_pos hs))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hev_d : ∀ s ∈ Ici t₀, HasDerivAt ev (-(α ^ 2) * e s - 2 * α * ev s) s := fun s hs => by
    refine ((hfol.hasDerivAt_vel hs).sub (hlead.hasDerivAt_vel hs)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    rw [hctrl s hs, closedLoopFollowerControl_apply, memberInfoSet_pos, memberInfoSet_vel,
      memberInfoSet_ctrl]
    simp only [e, ev, positionFluctuation_apply, nominalFollowerPos_apply]; ring
  let g₁ : ℝ → ℝ := fun s => Real.exp (α * (s - t₀)) * (ev s + α * e s)
  have hg₁_d : ∀ s ∈ Ici t₀, HasDerivAt g₁ 0 s := fun s hs => by
    have hsum := ((hev_d s hs).add ((he_d s hs).const_mul α)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
    refine ((hasDerivAt_exp_scaled α t₀ s).mul hsum).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    dsimp; ring
  have hg₁_eq : ∀ s ∈ Ici t₀, ev s + α * e s = (ev t₀ + α * e t₀) * Real.exp (-α * (s - t₀)) := by
    intro s hs
    have hc := eq_const_of_hasDerivAt_eq_zero_on_convex (convex_Ici t₀) hg₁_d le_rfl hs
    have ht₀ : g₁ t₀ = ev t₀ + α * e t₀ := by simp [g₁]
    rw [ht₀] at hc
    calc ev s + α * e s = Real.exp (-α * (s - t₀)) * g₁ s := by
          dsimp [g₁]
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      _ = (ev t₀ + α * e t₀) * Real.exp (-α * (s - t₀)) := by rw [hc, mul_comm]
  let g₂ : ℝ → ℝ := fun s => Real.exp (α * (s - t₀)) * e s - (ev t₀ + α * e t₀) * (s - t₀)
  have hg₂_d : ∀ s ∈ Ici t₀, HasDerivAt g₂ 0 s := fun s hs => by
    have hlin : HasDerivAt (fun x : ℝ => (ev t₀ + α * e t₀) * (x - t₀)) (ev t₀ + α * e t₀) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (ev t₀ + α * e t₀)
    refine (((hasDerivAt_exp_scaled α t₀ s).mul (he_d s hs)).sub hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    have hkill : Real.exp (α * (s - t₀)) * Real.exp (-α * (s - t₀)) = 1 := by
      rw [← Real.exp_add, show α * (s - t₀) + -α * (s - t₀) = 0 by ring, Real.exp_zero]
    have hz : Real.exp (α * (s - t₀)) * (ev s + α * e s) - (ev t₀ + α * e t₀) = 0 := by
      rw [hg₁_eq s hs, mul_left_comm, hkill]; ring
    linarith
  have he_eq : e t = closedLoopFluctuationPos α t₀ (e t₀) (ev t₀) t := by
    have hc := eq_const_of_hasDerivAt_eq_zero_on_convex (convex_Ici t₀) hg₂_d le_rfl ht
    have ht₀ : g₂ t₀ = e t₀ := by simp [g₂]
    rw [ht₀] at hc
    have hmul : Real.exp (α * (t - t₀)) * e t = e t₀ + (ev t₀ + α * e t₀) * (t - t₀) := by
      dsimp [g₂] at hc; linarith
    calc e t = Real.exp (-α * (t - t₀)) * (Real.exp (α * (t - t₀)) * e t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      _ = closedLoopFluctuationPos α t₀ (e t₀) (ev t₀) t := by
          rw [hmul, closedLoopFluctuationPos_apply, mul_comm]
  refine ⟨he_eq, ?_⟩
  have hev_t := hg₁_eq t ht
  rw [he_eq, closedLoopFluctuationPos_apply] at hev_t
  rw [closedLoopFluctuationVel_apply]; linarith

/-- Explicit position trajectory realized by the closed-loop PD + feedforward controller. -/
noncomputable def closedLoopFollowerPos (p₀_star : ℝ → ℝ) (Δ l_c α t₀ : ℝ) (δ : ℕ → ℝ × ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  nominalFollowerPos p₀_star Δ l_c j t + closedLoopFluctuationPos α t₀ (δ j).1 (δ j).2 t

theorem closedLoopFollowerPos_def : closedLoopFollowerPos = fun p₀_star Δ l_c α t₀ δ (j : ℕ) t =>
    nominalFollowerPos p₀_star Δ l_c j t + closedLoopFluctuationPos α t₀ (δ j).1 (δ j).2 t := rfl

@[simp, grind =] theorem closedLoopFollowerPos_apply (p₀_star : ℝ → ℝ) (Δ l_c α t₀ : ℝ)
    (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) : closedLoopFollowerPos p₀_star Δ l_c α t₀ δ j t =
    nominalFollowerPos p₀_star Δ l_c j t + closedLoopFluctuationPos α t₀ (δ j).1 (δ j).2 t := rfl

/-- Explicit velocity trajectory realized by the closed-loop PD + feedforward controller. -/
noncomputable def closedLoopFollowerVel (v₀_star : ℝ → ℝ) (α t₀ : ℝ) (δ : ℕ → ℝ × ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  v₀_star t + closedLoopFluctuationVel α t₀ (δ j).1 (δ j).2 t

theorem closedLoopFollowerVel_def : closedLoopFollowerVel = fun v₀_star α t₀ δ (j : ℕ) t =>
    v₀_star t + closedLoopFluctuationVel α t₀ (δ j).1 (δ j).2 t := rfl

@[simp, grind =] theorem closedLoopFollowerVel_apply (v₀_star : ℝ → ℝ) (α t₀ : ℝ)
    (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) : closedLoopFollowerVel v₀_star α t₀ δ j t =
    v₀_star t + closedLoopFluctuationVel α t₀ (δ j).1 (δ j).2 t := rfl

/-- Explicit control input realized along `closedLoopFollowerPos` and `closedLoopFollowerVel`. -/
noncomputable def closedLoopFollowerCtrl (p₀_star v₀_star u₀_star : ℝ → ℝ)
    (Δ l_c α t₀ : ℝ) (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀_star v₀_star u₀_star t)
    (closedLoopFollowerPos p₀_star Δ l_c α t₀ δ j t)
    (closedLoopFollowerVel v₀_star α t₀ δ j t)

theorem closedLoopFollowerCtrl_def : closedLoopFollowerCtrl =
    fun p₀_star v₀_star u₀_star Δ l_c α t₀ δ (j : ℕ) t =>
      closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀_star v₀_star u₀_star t)
        (closedLoopFollowerPos p₀_star Δ l_c α t₀ δ j t)
        (closedLoopFollowerVel v₀_star α t₀ δ j t) := rfl

@[simp, grind =] theorem closedLoopFollowerCtrl_apply (p₀_star v₀_star u₀_star : ℝ → ℝ)
    (Δ l_c α t₀ : ℝ) (δ : ℕ → ℝ × ℝ) (j : ℕ) (t : ℝ) :
    closedLoopFollowerCtrl p₀_star v₀_star u₀_star Δ l_c α t₀ δ j t =
      closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀_star v₀_star u₀_star t)
        (closedLoopFollowerPos p₀_star Δ l_c α t₀ δ j t)
        (closedLoopFollowerVel v₀_star α t₀ δ j t) := rfl

theorem closedLoopFollower_isDoubleIntegratorOn {p₀_star v₀_star u₀_star : ℝ → ℝ}
    {Δ l_c α t₀ : ℝ} {s : Set ℝ} (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star s)
    (δ : ℕ → ℝ × ℝ) (j : ℕ) :
    IsDoubleIntegratorOn (closedLoopFollowerPos p₀_star Δ l_c α t₀ δ j)
      (closedLoopFollowerVel v₀_star α t₀ δ j)
      (closedLoopFollowerCtrl p₀_star v₀_star u₀_star Δ l_c α t₀ δ j) s := by
  rw [isDoubleIntegratorOn_iff]; intro t ht
  refine ⟨((hasDerivAt_nominalFollowerPos (hlead.hasDerivAt_pos ht)).add
      (hasDerivAt_closedLoopFluctuationPos α t₀ (δ j).1 (δ j).2 t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl), ?_⟩
  refine ((hlead.hasDerivAt_vel ht).add
      (hasDerivAt_closedLoopFluctuationVel α t₀ (δ j).1 (δ j).2 t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
  simp only [closedLoopFollowerCtrl_apply, closedLoopFollowerControl_apply, memberInfoSet_pos,
    memberInfoSet_vel, memberInfoSet_ctrl, closedLoopFollowerPos_apply,
    closedLoopFollowerVel_apply, nominalFollowerPos_apply]; ring

theorem abs_closedLoopFluctuationPos_le {α t₀ δp δv B t : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hp : |δp| ≤ B) (hv : |δv| ≤ B) (ht : t₀ ≤ t) :
    |closedLoopFluctuationPos α t₀ δp δv t| ≤ (1 + 1 / α) * B := by
  set x : ℝ := α * (t - t₀)
  have hx : 0 ≤ x := mul_nonneg hα.le (sub_nonneg.mpr ht)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hf1_nn : 0 ≤ (1 + x) * Real.exp (-x) := mul_nonneg (by linarith) (Real.exp_nonneg _)
  have hf1_le : (1 + x) * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hexp_pos]; linarith [Real.add_one_le_exp x]
  have hf2_nn : 0 ≤ x * Real.exp (-x) := mul_nonneg hx (Real.exp_nonneg _)
  have hf2_le : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hexp_pos]; linarith [Real.add_one_le_exp x]
  have hdecomp : closedLoopFluctuationPos α t₀ δp δv t =
      δp * ((1 + x) * Real.exp (-x)) + (δv / α) * (x * Real.exp (-x)) := by
    rw [closedLoopFluctuationPos_apply, show -α * (t - t₀) = -x by dsimp [x]; ring]
    dsimp [x]; field_simp [hα.ne']; ring
  rw [hdecomp]
  have htri : |δp * ((1 + x) * Real.exp (-x)) + (δv / α) * (x * Real.exp (-x))| ≤
      |δp| * ((1 + x) * Real.exp (-x)) + (|δv| / α) * (x * Real.exp (-x)) := by
    calc |δp * ((1 + x) * Real.exp (-x)) + (δv / α) * (x * Real.exp (-x))|
        ≤ |δp * ((1 + x) * Real.exp (-x))| + |(δv / α) * (x * Real.exp (-x))| := abs_add_le _ _
      _ = |δp| * ((1 + x) * Real.exp (-x)) + (|δv| / α) * (x * Real.exp (-x)) := by
        rw [abs_mul δp, abs_mul (δv / α), abs_of_nonneg hf1_nn, abs_of_nonneg hf2_nn, abs_div,
          abs_of_pos hα]
  have hbound := add_le_add (mul_le_mul hp hf1_le hf1_nn hB)
    (mul_le_mul (div_le_div_of_nonneg_right hv hα.le) hf2_le hf2_nn (div_nonneg hB hα.le))
  linarith [show B * 1 + B / α * 1 = (1 + 1 / α) * B by ring]

theorem tendsto_closedLoopFluctuationPos_atTop {α t₀ δp δv : ℝ} (hα : 0 < α) :
    Tendsto (closedLoopFluctuationPos α t₀ δp δv) atTop (nhds 0) := by
  have hsub : Tendsto (fun t : ℝ => t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hx_atTop : Tendsto (fun t : ℝ => α * (t - t₀)) atTop atTop := hsub.const_mul_atTop hα
  have h0 : Tendsto (fun t : ℝ => Real.exp (-(α * (t - t₀)))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hx_atTop
  have h1 : Tendsto (fun t : ℝ => (α * (t - t₀)) * Real.exp (-(α * (t - t₀)))) atTop (nhds 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at hpow; exact hpow.comp hx_atTop
  have hsum := (h0.const_mul δp).add (h1.const_mul ((δv + α * δp) / α))
  rw [mul_zero, mul_zero, add_zero] at hsum; refine hsum.congr fun t => ?_
  rw [closedLoopFluctuationPos_apply, show -α * (t - t₀) = -(α * (t - t₀)) by ring]
  field_simp [hα.ne']

private lemma closedLoop_fluctuation_from_init {p₀_ref v₀_ref u₀_ref p_j v_j u_j : ℝ → ℝ}
    {Δ l_c α t₀ δp δv : ℝ} {j : ℕ}
    (hlead : IsDoubleIntegratorOn p₀_ref v₀_ref u₀_ref (Ici t₀))
    (hfol : IsDoubleIntegratorOn p_j v_j u_j (Ici t₀))
    (hp₀ : p_j t₀ = nominalFollowerPos p₀_ref Δ l_c j t₀ + δp) (hv₀ : v_j t₀ = v₀_ref t₀ + δv)
    (hctrl : ∀ t ∈ Ici t₀, u_j t = closedLoopFollowerControl Δ l_c α j
      (memberInfoSet p₀_ref v₀_ref u₀_ref t) (p_j t) (v_j t)) {t : ℝ} (ht : t₀ ≤ t) :
    positionFluctuation p_j p₀_ref Δ l_c j t = closedLoopFluctuationPos α t₀ δp δv t := by
  have heq := (closedLoop_fluctuation_eq hlead hfol hctrl ht).1
  have hft₀ : positionFluctuation p_j p₀_ref Δ l_c j t₀ = δp := by
    rw [positionFluctuation_apply, hp₀]; ring
  have hvt₀ : v_j t₀ - v₀_ref t₀ = δv := by linarith
  rwa [hft₀, hvt₀] at heq

/-- **Scalable `m`-independent string-stability bound** for closed-loop PD + feedforward control:
for any `m`, `j ∈ platoonMembers m`, and `t ≥ t₀`, `|e_j(t)| ≤ (1 + 1 / α) * B`. -/
theorem closedLoopFollower_uniform_bound_scalable {Δ l_c α t₀ : ℝ} (hα : 0 < α)
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    {p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ}
    (hdyn : ∀ δ m, ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici t₀))
    (hinit : ∀ δ m, ∀ j ∈ platoonMembers m,
      p δ j t₀ = nominalFollowerPos p₀_star Δ l_c j t₀ + (δ j).1 ∧ v δ j t₀ = v₀_star t₀ + (δ j).2)
    (hctrl : ∀ δ m, ∀ j ∈ platoonMembers m, ∀ t ∈ Ici t₀, u δ j t =
      closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀_star v₀_star u₀_star t) (p δ j t)
        (v δ j t))
    {B : ℝ} (hB_nonneg : 0 ≤ B) {m : ℕ} {δ : ℕ → ℝ × ℝ}
    (hB : ∀ j ∈ platoonMembers m, |(δ j).1| ≤ B ∧ |(δ j).2| ≤ B)
    {j : ℕ} (hj : j ∈ platoonMembers m) {t : ℝ} (ht : t₀ ≤ t) :
    |positionFluctuation (p δ j) p₀_star Δ l_c j t| ≤ (1 + 1 / α) * B := by
  rw [closedLoop_fluctuation_from_init hlead (hdyn δ m j hj) (hinit δ m j hj).1
    (hinit δ m j hj).2 (hctrl δ m j hj) ht]
  exact abs_closedLoopFluctuationPos_le hα hB_nonneg (hB j hj).1 (hB j hj).2 ht

/-- **Closed-loop string stability** (`IsPlatoonStringStable`). -/
theorem closedLoopFollower_isPlatoonStringStable (m : ℕ) {Δ l_c α t₀ : ℝ} (hα : 0 < α)
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    {p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ}
    (hdyn : ∀ δ, ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici t₀))
    (hinit : ∀ δ, ∀ j ∈ platoonMembers m,
      p δ j t₀ = nominalFollowerPos p₀_star Δ l_c j t₀ + (δ j).1 ∧ v δ j t₀ = v₀_star t₀ + (δ j).2)
    (hctrl : ∀ δ, ∀ j ∈ platoonMembers m, ∀ t ∈ Ici t₀, u δ j t =
      closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀_star v₀_star u₀_star t) (p δ j t)
        (v δ j t)) :
    IsPlatoonStringStable m t₀ (fun δ j t => positionFluctuation (p δ j) p₀_star Δ l_c j t) := by
  rw [isPlatoonStringStable_iff]
  refine fun B hB0 => ⟨(1 + 1 / α) * B, mul_nonneg (by positivity) hB0, fun δ hB j hj t ht => ?_⟩
  rw [closedLoop_fluctuation_from_init hlead (hdyn δ j hj) (hinit δ j hj).1
    (hinit δ j hj).2 (hctrl δ j hj) ht]
  exact abs_closedLoopFluctuationPos_le hα hB0 (hB j hj).1 (hB j hj).2 ht

/-- **Closed-loop local stability** (`IsPlatoonLocallyStable`). -/
theorem closedLoopFollower_isPlatoonLocallyStable (m : ℕ) {Δ l_c α t₀ : ℝ} (hα : 0 < α)
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    {p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ}
    (hdyn : ∀ δ, ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici t₀))
    (hinit : ∀ δ, ∀ j ∈ platoonMembers m,
      p δ j t₀ = nominalFollowerPos p₀_star Δ l_c j t₀ + (δ j).1 ∧ v δ j t₀ = v₀_star t₀ + (δ j).2)
    (hctrl : ∀ δ, ∀ j ∈ platoonMembers m, ∀ t ∈ Ici t₀, u δ j t =
      closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀_star v₀_star u₀_star t) (p δ j t)
        (v δ j t)) :
    IsPlatoonLocallyStable m (fun δ j t => positionFluctuation (p δ j) p₀_star Δ l_c j t) := by
  rw [isPlatoonLocallyStable_iff_forall]; intro δ j hj
  refine (tendsto_closedLoopFluctuationPos_atTop (α := α) (t₀ := t₀) (δp := (δ j).1)
    (δv := (δ j).2) hα).congr' (eventually_atTop.mpr ⟨t₀, fun t ht => ?_⟩)
  exact (closedLoop_fluctuation_from_init hlead (hdyn δ j hj) (hinit δ j hj).1
    (hinit δ j hj).2 (hctrl δ j hj) ht).symm

/-- **Full platoon stability for closed-loop PD + feedforward control** (`IsPlatoonStable`). -/
theorem closedLoopFollower_isPlatoonStable (m : ℕ) {Δ l_c α t₀ : ℝ} (hα : 0 < α)
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    {p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ}
    (hdyn : ∀ δ, ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici t₀))
    (hinit : ∀ δ, ∀ j ∈ platoonMembers m,
      p δ j t₀ = nominalFollowerPos p₀_star Δ l_c j t₀ + (δ j).1 ∧ v δ j t₀ = v₀_star t₀ + (δ j).2)
    (hctrl : ∀ δ, ∀ j ∈ platoonMembers m, ∀ t ∈ Ici t₀, u δ j t =
      closedLoopFollowerControl Δ l_c α j (memberInfoSet p₀_star v₀_star u₀_star t) (p δ j t)
        (v δ j t)) :
    IsPlatoonStable m t₀ (fun δ j t => positionFluctuation (p δ j) p₀_star Δ l_c j t) :=
  (isPlatoonStable_iff _ _ _).mpr
    ⟨closedLoopFollower_isPlatoonStringStable m hα hlead hdyn hinit hctrl,
     closedLoopFollower_isPlatoonLocallyStable m hα hlead hdyn hinit hctrl⟩

/-- **Full platoon stability when followers track the actual perturbed leader broadcast**:
leader `j = 0` tracks `(p₀_star, v₀_star, u₀_star)` while each follower `j ∈ platoonFollowers m`
tracks `memberInfoSet (p δ 0) (v δ 0) (u δ 0) t`, yielding `IsPlatoonStable` with uniform bound
`3 * (1 + 1 / α) * B` independent of `m` and `j`. -/
theorem closedLoopFollower_isPlatoonStable_actualLeader (m : ℕ) {Δ l_c α t₀ : ℝ} (hα : 0 < α)
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀))
    {p v u : (ℕ → ℝ × ℝ) → ℕ → ℝ → ℝ}
    (hdyn : ∀ δ, ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p δ j) (v δ j) (u δ j) (Ici t₀))
    (hinit : ∀ δ, ∀ j ∈ platoonMembers m,
      p δ j t₀ = nominalFollowerPos p₀_star Δ l_c j t₀ + (δ j).1 ∧ v δ j t₀ = v₀_star t₀ + (δ j).2)
    (hctrl₀ : ∀ δ, ∀ t ∈ Ici t₀, u δ 0 t =
      closedLoopFollowerControl Δ l_c α 0 (memberInfoSet p₀_star v₀_star u₀_star t) (p δ 0 t)
        (v δ 0 t))
    (hctrl_fol : ∀ δ, ∀ j ∈ platoonFollowers m, ∀ t ∈ Ici t₀, u δ j t =
      closedLoopFollowerControl Δ l_c α j (memberInfoSet (p δ 0) (v δ 0) (u δ 0) t) (p δ j t)
        (v δ j t)) :
    IsPlatoonStable m t₀ (fun δ j t => positionFluctuation (p δ j) p₀_star Δ l_c j t) := by
  have h0_mem := zero_mem_platoonMembers m
  have h0_eq : ∀ δ t, t₀ ≤ t → positionFluctuation (p δ 0) p₀_star Δ l_c 0 t =
      closedLoopFluctuationPos α t₀ (δ 0).1 (δ 0).2 t := fun δ t ht =>
    closedLoop_fluctuation_from_init hlead (hdyn δ 0 h0_mem) (hinit δ 0 h0_mem).1
      (hinit δ 0 h0_mem).2 (hctrl₀ δ) ht
  have hfol_eq : ∀ δ j, j ∈ platoonFollowers m → ∀ t, t₀ ≤ t →
      positionFluctuation (p δ j) (p δ 0) Δ l_c j t =
        closedLoopFluctuationPos α t₀ ((δ j).1 - (δ 0).1) ((δ j).2 - (δ 0).2) t := by
    intro δ j hj t ht; have hj_mem := platoonFollowers_subset_platoonMembers m hj
    refine closedLoop_fluctuation_from_init (hdyn δ 0 h0_mem) (hdyn δ j hj_mem) ?_ ?_
      (hctrl_fol δ j hj) ht
    · rw [(hinit δ j hj_mem).1, nominalFollowerPos_apply, nominalFollowerPos_apply,
        (hinit δ 0 h0_mem).1, nominalFollowerPos_zero]; ring
    · linarith [(hinit δ j hj_mem).2, (hinit δ 0 h0_mem).2]
  have hdecomp : ∀ δ j t, positionFluctuation (p δ j) p₀_star Δ l_c j t =
      positionFluctuation (p δ j) (p δ 0) Δ l_c j t +
        positionFluctuation (p δ 0) p₀_star Δ l_c 0 t := fun δ j t => by
    simp only [positionFluctuation_apply, nominalFollowerPos_apply]; ring
  rw [isPlatoonStable_iff, isPlatoonStringStable_iff, isPlatoonLocallyStable_iff_forall]
  refine ⟨fun B hB0 => ⟨3 * (1 + 1 / α) * B,
    mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hB0, fun δ hB j hj t ht => ?_⟩,
    fun δ j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [h0_eq δ t ht]
      have hbd := abs_closedLoopFluctuationPos_le hα hB0 (hB 0 h0_mem).1 (hB 0 h0_mem).2 ht
      have hnn : 0 ≤ (1 + 1 / α) * B := mul_nonneg (by positivity) hB0; linarith
    · have hj_fol := mem_platoonFollowers.mpr ⟨hj_pos, mem_platoonMembers.mp hj⟩
      rw [hdecomp δ j t, hfol_eq δ j hj_fol t ht, h0_eq δ t ht]
      have hbd_rel := abs_closedLoopFluctuationPos_le (α := α) (t₀ := t₀)
        (δp := (δ j).1 - (δ 0).1) (δv := (δ j).2 - (δ 0).2) (B := 2 * B) hα (by linarith)
        (le_trans (abs_sub _ _) (by linarith [(hB j hj).1, (hB 0 h0_mem).1]))
        (le_trans (abs_sub _ _) (by linarith [(hB j hj).2, (hB 0 h0_mem).2])) ht
      have hbd0 := abs_closedLoopFluctuationPos_le hα hB0 (hB 0 h0_mem).1 (hB 0 h0_mem).2 ht
      linarith [abs_add_le
        (closedLoopFluctuationPos α t₀ ((δ j).1 - (δ 0).1) ((δ j).2 - (δ 0).2) t)
        (closedLoopFluctuationPos α t₀ (δ 0).1 (δ 0).2 t)]
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact (tendsto_closedLoopFluctuationPos_atTop (α := α) (t₀ := t₀) (δp := (δ 0).1)
        (δv := (δ 0).2) hα).congr' (eventually_atTop.mpr ⟨t₀, fun t ht => (h0_eq δ t ht).symm⟩)
    · have hj_fol := mem_platoonFollowers.mpr ⟨hj_pos, mem_platoonMembers.mp hj⟩
      have hsum := (tendsto_closedLoopFluctuationPos_atTop (α := α) (t₀ := t₀)
        (δp := (δ j).1 - (δ 0).1) (δv := (δ j).2 - (δ 0).2) hα).add
        (tendsto_closedLoopFluctuationPos_atTop (α := α) (t₀ := t₀)
          (δp := (δ 0).1) (δv := (δ 0).2) hα)
      rw [add_zero] at hsum; refine hsum.congr' (eventually_atTop.mpr ⟨t₀, fun t ht => ?_⟩)
      dsimp only; rw [hdecomp δ j t, hfol_eq δ j hj_fol t ht, h0_eq δ t ht]

/-- **Canonical existence witness for closed-loop platoon stability**: `closedLoopFollowerPos`,
`closedLoopFollowerVel`, and `closedLoopFollowerCtrl` realize `IsPlatoonStable` on `[t₀, ∞)`. -/
theorem closedLoopFollower_canonical_isPlatoonStable (m : ℕ) {Δ l_c α t₀ : ℝ} (hα : 0 < α)
    {p₀_star v₀_star u₀_star : ℝ → ℝ}
    (hlead : IsDoubleIntegratorOn p₀_star v₀_star u₀_star (Ici t₀)) :
    IsPlatoonStable m t₀ (fun δ j t =>
      positionFluctuation (closedLoopFollowerPos p₀_star Δ l_c α t₀ δ j) p₀_star Δ l_c j t) :=
  closedLoopFollower_isPlatoonStable m hα hlead
    (fun δ j _ => closedLoopFollower_isDoubleIntegratorOn hlead δ j)
    (fun δ j _ => by simp [closedLoopFollowerPos_apply, closedLoopFollowerVel_apply])
    (fun _ _ _ _ _ => rfl)

/-- **Zero-disturbance reduction to open-loop optimality**: when entering in exact formation
(`IsFormedPlatoonAtEntry`), closed-loop PD + feedforward tracking reduces identically to
`u j t = cubicControl φ t`, minimizing `doubleIntegratorEnergy` and satisfying all constraints. -/
theorem closedLoopFollower_reduces_to_optimal_when_unperturbed
    {m : ℕ} {l_c Δ α t₀ t_f p₀ p_f v₀ u_min u_max v_min v_max : ℝ}
    (ht : t₀ < t_f) {p v u : ℕ → ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) (Ici t₀))
    (hctrl₀ : ∀ t ∈ Ici t₀, u 0 t =
      extendedLeaderCtrl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f t)
    (hctrl_cl : ∀ j ∈ platoonFollowers m, ∀ t ∈ Ici t₀, u j t =
      closedLoopFollowerControl Δ l_c α j (memberInfoSet (p 0) (v 0) (u 0) t) (p j t) (v j t))
    (hctrl : SatisfiesControlBounds u_min u_max
      (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f))
    (hspd : SatisfiesSpeedBounds v_min v_max
      (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f)) :
    (∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) ∧
    (∀ j ∈ platoonMembers m, ∀ t ∈ Icc t₀ t_f,
      v j t = cubicSpeed (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t ∧
      p j t = cubicPosition (followerOptimalCoeffs t₀ t_f p₀ p_f v₀ Δ l_c j) t) ∧
    (∀ j ∈ platoonMembers m, ∀ p' v' u' : ℝ → ℝ,
      p' t₀ = p j t₀ → v' t₀ = v j t₀ → p' t_f = p_f - (j : ℝ) * (Δ + l_c) →
      ContinuousOn p' (Icc t₀ t_f) → ContinuousOn v' (Icc t₀ t_f) →
      IntervalIntegrable u' volume t₀ t_f →
      IntervalIntegrable (fun t => (u' t) ^ 2) volume t₀ t_f → ∀ F : Finset ℝ,
      (∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p' (v' t) t ∧ HasDerivAt v' (u' t) t) →
      doubleIntegratorEnergy t₀ t_f (u j) ≤ doubleIntegratorEnergy t₀ t_f u') ∧
    (∀ j ∈ platoonFollowers m, SatisfiesControlBounds u_min u_max (u j) (Icc t₀ t_f)) ∧
    (∀ j ∈ platoonFollowers m, SatisfiesSpeedBounds v_min v_max (v j) (Icc t₀ t_f)) ∧
    IsIntraPlatoonRearEndSafe m Δ l_c p (Icc t₀ t_f) := by
  have h0_mem := zero_mem_platoonMembers m
  have hu₀_icc : ∀ t ∈ Icc t₀ t_f, u 0 t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t :=
    fun t ht_i => by rw [hctrl₀ t ht_i.1, extendedLeaderCtrl_eq_of_le ht_i.2]
  have hu_fol_icc : ∀ j ∈ platoonFollowers m, ∀ t ∈ Icc t₀ t_f,
      u j t = openLoopFollowerControl (p 0) (v 0) (u 0) t := by
    intro j hj t ht_i; have hj_mem := platoonFollowers_subset_platoonMembers m hj
    have hcl := closedLoop_fluctuation_eq (hdyn 0 h0_mem) (hdyn j hj_mem) (hctrl_cl j hj) ht_i.1
    have hf₀ : positionFluctuation (p j) (p 0) Δ l_c j t₀ = 0 := by
      rw [positionFluctuation_apply, nominalFollowerPos_apply,
        hform.pos_eq_leader_sub (mem_platoonMembers.mp hj_mem)]; ring
    have hv₀_eq : v j t₀ - v 0 t₀ = 0 := by
      rw [hform.vel_eq_leader (mem_platoonMembers.mp hj_mem), sub_self]
    rw [hf₀, hv₀_eq, closedLoopFluctuationPos_zero, closedLoopFluctuationVel_zero] at hcl
    have hp_nom : p j t = nominalFollowerPos (p 0) Δ l_c j t := by
      linarith [hcl.1, positionFluctuation_apply (p j) (p 0) Δ l_c j t]
    have hv_nom : v j t = v 0 t := by linarith [hcl.2]
    rw [hctrl_cl j hj t ht_i.1, hp_nom, hv_nom, closedLoopFollowerControl_eq_openLoop_of_nominal]
  have hlem := lemma_follower_control_1 ht hform hp₀ hv₀
    (fun j hj => (hdyn j hj).mono Icc_subset_Ici_self) hu₀_icc hu_fol_icc hctrl hspd
  refine ⟨fun j hj t ht_i => ?_, hlem.1, hlem.2.1, hlem.2.2.1, hlem.2.2.2.1, hlem.2.2.2.2.2⟩
  rw [hu_fol_icc j hj t ht_i, openLoopFollowerControl_apply, hu₀_icc t ht_i]

end Papers.arxiv_2111_08080

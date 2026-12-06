module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829v2, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2103_05829.Algorithm

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Time-Step Bounds and Residual-Iterate Convergence

Trajectory predicted-reduction specializations, positive lower bounds on the adaptive
continuation time step `Δt_k`, global convergence of `‖F(x_k)‖` to zero, bounded `liminf`
characterization, finite-step `ℓ_∞` tolerance satisfaction, Ostrowski step-length summability
and iterate convergence to a zero of `F`, convex sublevel-ball invariance and convergence, and
a concrete underdetermined nonlinear system (`m = 1 < n = 2`) for Xin-long Luo and Hang Xiao,
*Generalized Continuation Newton Methods and the Trust-Region Updating Strategy for the
Underdetermined System* (`arXiv:2103.05829v2`), under standard Lean axioms.

## Main declarations

* Predicted reduction along trajectories:
  `Papers.arxiv_2103_05829.updjk1Iter_predicted_reduction_eq`,
  `Papers.arxiv_2103_05829.exactJacIter_predicted_reduction_eq`.
* Adaptive time-step lower bounds: `Papers.arxiv_2103_05829.dtBoundThreshold`,
  `Papers.arxiv_2103_05829.dtBoundThreshold_pos`,
  `Papers.arxiv_2103_05829.exactJacIter_dt_ge_gamma2_mul_dtBoundThreshold`,
  `Papers.arxiv_2103_05829.updjk1Iter_dt_ge_gamma2_mul_dtBoundThreshold`,
  `Papers.arxiv_2103_05829.updjk1Iter_exists_dt_lower_bound`,
  `Papers.arxiv_2103_05829.updjk1Iter_exists_dt_lower_bound_of_contDiff`.
* Global residual convergence, `liminf = 0`, `ℓ_∞` termination, and iterate convergence:
  `Papers.arxiv_2103_05829.updjk1Iter_tendsto_norm_zero`,
  `Papers.arxiv_2103_05829.exactJacIter_tendsto_norm_zero`,
  `Papers.arxiv_2103_05829.updjk1Iter_liminf_norm_eq_zero`,
  `Papers.arxiv_2103_05829.updjk1Iter_liminf_norm_eq_zero_of_contDiff`,
  `Papers.arxiv_2103_05829.exactJacIter_liminf_norm_eq_zero`,
  `Papers.arxiv_2103_05829.exactJacIter_liminf_norm_eq_zero_of_contDiff`,
  `Papers.arxiv_2103_05829.updjk1Iter_exists_infNorm_lt`,
  `Papers.arxiv_2103_05829.exactJacIter_exists_infNorm_lt`,
  `Papers.arxiv_2103_05829.updjk1Iter_summable_step_norm`,
  `Papers.arxiv_2103_05829.exactJacIter_summable_step_norm`,
  `Papers.arxiv_2103_05829.updjk1Iter_exists_tendsto_zero`,
  `Papers.arxiv_2103_05829.exactJacIter_exists_tendsto_zero`.
* Convex sublevel-ball trapping and convergence, and underdetermined witness:
  `Papers.arxiv_2103_05829.updjk1Iter_mem_closedBall`,
  `Papers.arxiv_2103_05829.exactJacIter_mem_closedBall`,
  `Papers.arxiv_2103_05829.updjk1Iter_closedBall_exists_tendsto_zero`,
  `Papers.arxiv_2103_05829.exactJacIter_closedBall_exists_tendsto_zero`,
  `Papers.arxiv_2103_05829.exists_underdetermined_global_convergence_witness`.

## Source correspondence

`ptctrunle_R1.tex` (Section 3, lines 748--928; Section 4, line 1317):
* Lemma 1, Eq. (32) (`ptctrunle_R1.tex:748--761`): `updjk1Iter_predicted_reduction_eq`,
  `exactJacIter_predicted_reduction_eq`.
* Lemma 2, Eqs. (35), (36), (41) (`ptctrunle_R1.tex:787--803,852`): `dtBoundThreshold`,
  `exactJacIter_dt_ge_gamma2_mul_dtBoundThreshold`,
  `updjk1Iter_dt_ge_gamma2_mul_dtBoundThreshold`, `updjk1Iter_exists_dt_lower_bound`,
  `updjk1Iter_exists_dt_lower_bound_of_contDiff`.
* Theorem 3.1, Eqs. (42), (65) (`ptctrunle_R1.tex:884--893,1317`):
  `updjk1Iter_tendsto_norm_zero`, `exactJacIter_tendsto_norm_zero`,
  `updjk1Iter_liminf_norm_eq_zero`, `updjk1Iter_liminf_norm_eq_zero_of_contDiff`,
  `exactJacIter_liminf_norm_eq_zero`, `exactJacIter_liminf_norm_eq_zero_of_contDiff`,
  `updjk1Iter_exists_infNorm_lt`, `exactJacIter_exists_infNorm_lt`,
  `updjk1Iter_summable_step_norm`, `updjk1Iter_exists_tendsto_zero`.

## Formalization notes

Case (ii) in the proof of Lemma 2 (`ptctrunle_R1.tex:861--864`) deduces `|1 - ρ_{k-1}| ≤ η_1`
whenever `J_k = J_{k-1}` by invoking the unconditional Jacobian refresh rule Eq. (28)
(`ptctrunle_R1.tex:620--624`, `updjk1Iter`) rather than the `flag_success_trialstep`-gated check
in Algorithm 1 (`alg1LiteralIter`). Under `alg1LiteralIter`, a rejected step on a frozen Jacobian
can leave the stale Jacobian active indefinitely while `Δt_k → 0`; see `Counterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05829

open Filter InnerProductSpace Module
open scoped InnerProductSpace Topology

/-! ### Trajectory Specializations of Predicted Reduction -/

/-- Predicted residual reduction along an `updjk1Iter` trajectory under `0 < cσ ≤ σ_min(J_k)`. -/
theorem updjk1Iter_predicted_reduction_eq {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue (updjk1Iter F Jac th x0 k).jac) :
    ‖F (updjk1Iter F Jac th x0 k).x‖ -
        ‖F (updjk1Iter F Jac th x0 k).x + (updjk1Iter F Jac th x0 k).jac
          (gcnmStep (updjk1Iter F Jac th x0 k).dt
            (updjk1Iter F Jac th x0 k).jac (F (updjk1Iter F Jac th x0 k).x))‖ =
      ((updjk1Iter F Jac th x0 k).dt / (1 + (updjk1Iter F Jac th x0 k).dt)) *
        ‖F (updjk1Iter F Jac th x0 k).x‖ :=
  predicted_reduction_eq (updjk1Iter_dt_pos F Jac hth x0 k).le hc hσ _

/-- Predicted residual reduction along an `exactJacIter` trajectory under
`0 < cσ ≤ σ_min(Jac x_k)`. -/
theorem exactJacIter_predicted_reduction_eq {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue (Jac (exactJacIter F Jac th x0 k).x)) :
    ‖F (exactJacIter F Jac th x0 k).x‖ -
        ‖F (exactJacIter F Jac th x0 k).x + Jac (exactJacIter F Jac th x0 k).x
          (gcnmStep (exactJacIter F Jac th x0 k).dt
            (Jac (exactJacIter F Jac th x0 k).x) (F (exactJacIter F Jac th x0 k).x))‖ =
      ((exactJacIter F Jac th x0 k).dt / (1 + (exactJacIter F Jac th x0 k).dt)) *
        ‖F (exactJacIter F Jac th x0 k).x‖ :=
  predicted_reduction_eq (exactJacIter_dt_pos F Jac hth x0 k).le hc hσ _

/-! ### Positive Lower Bounds on Continuation Time Steps -/

/-- Explicit continuation time-step threshold `min ((2 * cσ ^ 2 / (normFx0 * L)) * th.eta1) th.dt0`
when `normFx0 ≠ 0` and `L ≠ 0`, and `th.dt0` in the degenerate case `normFx0 = 0 ∨ L = 0`. -/
noncomputable def dtBoundThreshold (th : TrustRegionThresholds) (cσ L normFx0 : ℝ) : ℝ :=
  if normFx0 = 0 ∨ L = 0 then th.dt0
  else min ((2 * cσ ^ 2 / (normFx0 * L)) * th.eta1) th.dt0

/-- Definitional unfolding of `dtBoundThreshold`. -/
theorem dtBoundThreshold_def (th : TrustRegionThresholds) (cσ L normFx0 : ℝ) :
    dtBoundThreshold th cσ L normFx0 =
      if normFx0 = 0 ∨ L = 0 then th.dt0
      else min ((2 * cσ ^ 2 / (normFx0 * L)) * th.eta1) th.dt0 := by rfl

/-- Explicit `min` formula for `dtBoundThreshold` when `0 < normFx0` and `0 < L`. -/
theorem dtBoundThreshold_of_pos (th : TrustRegionThresholds) (cσ : ℝ)
    {L normFx0 : ℝ} (hL : 0 < L) (hF0 : 0 < normFx0) :
    dtBoundThreshold th cσ L normFx0 =
      min ((2 * cσ ^ 2 / (normFx0 * L)) * th.eta1) th.dt0 := by
  rw [dtBoundThreshold_def th cσ L normFx0, ite_eq_right]; rintro (h0 | h0) <;> linarith

/-- `dtBoundThreshold` never exceeds the initial time step `th.dt0`. -/
theorem dtBoundThreshold_le_dt0 (th : TrustRegionThresholds) (cσ L normFx0 : ℝ) :
    dtBoundThreshold th cσ L normFx0 ≤ th.dt0 := by
  rw [dtBoundThreshold_def th cσ L normFx0]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- Strict positivity of `dtBoundThreshold` for positive `th.dt0`, `th.eta1`, `cσ` and
nonnegative `L`, `normFx0`. -/
theorem dtBoundThreshold_pos {th : TrustRegionThresholds} (hdt0 : 0 < th.dt0)
    (heta1 : 0 < th.eta1) {cσ L normFx0 : ℝ} (hc : 0 < cσ) (hL : 0 ≤ L) (hF0 : 0 ≤ normFx0) :
    0 < dtBoundThreshold th cσ L normFx0 := by
  rw [dtBoundThreshold_def]
  split_ifs with hdeg
  · exact hdt0
  · push Not at hdeg
    have hF_pos : 0 < normFx0 := lt_of_le_of_ne hF0 hdeg.1.symm
    have hL_pos : 0 < L := lt_of_le_of_ne hL hdeg.2.symm
    exact lt_min (by positivity) hdt0

private lemma abs_one_sub_effectiveTrustRatio_self_le_eta1 {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {th : TrustRegionThresholds} (heta1 : 0 < th.eta1) {cσ normFx0 dt : ℝ}
    (hc : 0 < cσ) (hF0 : 0 ≤ normFx0) {x : EuclideanSpace ℝ (Fin n)}
    (hσ : cσ ≤ rowMinSingularValue (fderiv ℝ F x)) (hdt : 0 < dt)
    (hdt_le : dt ≤ dtBoundThreshold th cσ L normFx0) (h0 : F x ≠ 0)
    (hFx_le : ‖F x‖ ≤ normFx0) (hx : x ∈ U)
    (hxs : x + gcnmStep dt (fderiv ℝ F x) (F x) ∈ U) :
    |1 - effectiveTrustRatio F x dt (fderiv ℝ F x)| ≤ th.eta1 := by
  have herr := abs_one_sub_effectiveTrustRatio_self_le hU hF hL hLip hc hσ hdt h0 hx hxs
  have hfrac : dt / (1 + dt) ≤ dt := div_le_self hdt.le (by linarith)
  have h1 : (L / (2 * cσ ^ 2)) * (dt / (1 + dt)) * ‖F x‖ ≤ (L / (2 * cσ ^ 2)) * dt * normFx0 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hFx_le (norm_nonneg _)
      (by positivity)
  refine (herr.trans h1).trans ?_
  rw [dtBoundThreshold_def] at hdt_le
  split_ifs at hdt_le with hdeg
  · rcases hdeg with rfl | rfl <;> simp [heta1.le]
  · push Not at hdeg
    have hF_pos : 0 < normFx0 := lt_of_le_of_ne hF0 hdeg.1.symm
    have hL_pos : 0 < L := lt_of_le_of_ne hL hdeg.2.symm
    calc
      (L / (2 * cσ ^ 2)) * dt * normFx0 = ((L * normFx0) / (2 * cσ ^ 2)) * dt := by ring
      _ ≤ ((L * normFx0) / (2 * cσ ^ 2)) * ((2 * cσ ^ 2 / (normFx0 * L)) * th.eta1) :=
        mul_le_mul_of_nonneg_left (hdt_le.trans (min_le_left _ _)) (by positivity)
      _ = th.eta1 := by field_simp [hc.ne', hF_pos.ne', hL_pos.ne']

private lemma updjk1Step_dt_jac_of_ne_zero {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) {st : Updjk1Iterate m n} (h0 : F st.x ≠ 0) :
    (updjk1Step F Jac th st).dt =
        updateDt th st.dt (effectiveTrustRatio F st.x st.dt st.jac) ∧
      (updjk1Step F Jac th st).jac =
        updjk1NextJac Jac th st.jac (updjk1Step F Jac th st).x
          (effectiveTrustRatio F st.x st.dt st.jac) := by
  rw [updjk1Step_def, ite_eq_right h0]; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

private lemma exactJacIter_dt_ge_on_convex {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ) (hx : ∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ U)
    (htrial : ∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x +
      gcnmStep (exactJacIter F (fderiv ℝ F) th x0 k).dt
        (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)
        (F (exactJacIter F (fderiv ℝ F) th x0 k).x) ∈ U)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x))
    (k : ℕ) :
    th.gamma2 * dtBoundThreshold th cσ L ‖F x0‖ ≤ (exactJacIter F (fderiv ℝ F) th x0 k).dt := by
  set δ := dtBoundThreshold th cσ L ‖F x0‖
  have hδ_pos : 0 < δ := dtBoundThreshold_pos hth.dt0_pos hth.eta1_pos hc hL (norm_nonneg _)
  induction k with
  | zero =>
    rw [exactJacIter_zero, exactJacInit_dt]
    exact (mul_le_of_le_one_left hδ_pos.le hth.gamma2_lt_one.le).trans
      (dtBoundThreshold_le_dt0 th cσ L ‖F x0‖)
  | succ k ih =>
    let st := exactJacIter F (fderiv ℝ F) th x0 k
    have hdt_pos : 0 < st.dt := exactJacIter_dt_pos F (fderiv ℝ F) hth x0 k
    rw [exactJacIter_succ, exactJacStep_def]
    by_cases h0 : F st.x = 0
    · rw [ite_eq_left h0, updateDt_of_le th st.dt 1 (by simp [hth.eta1_pos.le])]
      exact ih.trans (le_mul_of_one_le_left hdt_pos.le hth.gamma1_gt_one.le)
    · rw [ite_eq_right h0]
      have hdt_next :
          th.gamma2 * δ ≤ updateDt th st.dt (effectiveTrustRatio F st.x st.dt (fderiv ℝ F st.x)) :=
        by
        by_cases hle : st.dt ≤ δ
        · rw [updateDt_of_le _ _ _ (abs_one_sub_effectiveTrustRatio_self_le_eta1 hU hF hL hLip
            hth.eta1_pos hc (norm_nonneg _) (hσ k) hdt_pos hle h0
            (norm_exactJacIter_x_le_init F (fderiv ℝ F) hth x0 k) (hx k) (htrial k))]
          exact ih.trans (le_mul_of_one_le_left hdt_pos.le hth.gamma1_gt_one.le)
        · exact (mul_le_mul_of_nonneg_left (le_of_not_ge hle) hth.gamma2_pos.le).trans
            (gamma2_mul_le_updateDt hth hdt_pos.le _)
      dsimp only; split_ifs <;> exact hdt_next

/-- Global lower bound `th.gamma2 * dtBoundThreshold th cσ L ‖F x0‖ ≤ dt_k` for `exactJacIter`
under admissible thresholds, Lipschitz `fderiv ℝ F`, and uniform row singular-value bound. -/
theorem exactJacIter_dt_ge_gamma2_mul_dtBoundThreshold {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x))
    (k : ℕ) :
    th.gamma2 * dtBoundThreshold th cσ L ‖F x0‖ ≤ (exactJacIter F (fderiv ℝ F) th x0 k).dt :=
  exactJacIter_dt_ge_on_convex convex_univ (fun u _ ↦ hF u) hL (fun u _ v _ ↦ hLip u v) hth x0 hc
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) hσ k

/-- Explicit lower bound `th.gamma2 * dtBoundThreshold th cσ L ‖F x0‖ ≤ dt_k` for `updjk1Iter`
under balanced multipliers (`1 ≤ th.gamma1 * th.gamma2`), Lipschitz `fderiv ℝ F`, and uniform
row singular-value bound along `J_k`. -/
theorem updjk1Iter_dt_ge_gamma2_mul_dtBoundThreshold {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Balanced) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) (k : ℕ) :
    th.gamma2 * dtBoundThreshold th cσ L ‖F x0‖ ≤ (updjk1Iter F (fderiv ℝ F) th x0 k).dt := by
  have hadm := hth.admissible
  set δ := dtBoundThreshold th cσ L ‖F x0‖
  have hδ_pos : 0 < δ := dtBoundThreshold_pos hadm.dt0_pos hadm.eta1_pos hc hL (norm_nonneg _)
  have hinv : ∀ j : ℕ, δ ≤ (updjk1Iter F (fderiv ℝ F) th x0 j).dt ∨
      (th.gamma2 * δ ≤ (updjk1Iter F (fderiv ℝ F) th x0 j).dt ∧
        (F (updjk1Iter F (fderiv ℝ F) th x0 j).x = 0 ∨
          (updjk1Iter F (fderiv ℝ F) th x0 j).jac =
            fderiv ℝ F (updjk1Iter F (fderiv ℝ F) th x0 j).x)) := fun j ↦ by
    induction j with
    | zero =>
      rw [updjk1Iter_zero, updjk1Init_dt]; exact Or.inl (dtBoundThreshold_le_dt0 th cσ L ‖F x0‖)
    | succ j ih =>
      let st := updjk1Iter F (fderiv ℝ F) th x0 j
      have hdt_pos : 0 < st.dt := updjk1Iter_dt_pos F (fderiv ℝ F) hadm x0 j
      by_cases h0 : F st.x = 0
      · have hst0 : updjk1Iter F (fderiv ℝ F) th x0 (j + 1) =
            { x := st.x, jac := st.jac, dt := updateDt th st.dt 1, rho := 1, accepted := true } :=
          by rw [updjk1Iter_succ, updjk1Step_def, ite_eq_left h0]
        have hgrow : st.dt ≤ updateDt th st.dt 1 := by
          rw [updateDt_of_le th st.dt 1 (by simp [hadm.eta1_pos.le])]
          exact le_mul_of_one_le_left hdt_pos.le hadm.gamma1_gt_one.le
        rcases ih with hhi | ⟨hlo, _⟩
        · exact Or.inl (by rw [hst0]; exact hhi.trans hgrow)
        · exact Or.inr ⟨by rw [hst0]; exact hlo.trans hgrow, Or.inl (by rw [hst0]; exact h0)⟩
      · obtain ⟨hdt_eq, hjac_eq⟩ := updjk1Step_dt_jac_of_ne_zero F (fderiv ℝ F) th h0
        set rhoNew := effectiveTrustRatio F st.x st.dt st.jac
        by_cases hge_δ : δ ≤ st.dt
        · by_cases hlt : |1 - rhoNew| < th.eta2
          · rw [updjk1Iter_succ, hdt_eq]
            exact Or.inl (hge_δ.trans (dt_le_updateDt_of_lt hadm hdt_pos.le hlt))
          · refine Or.inr ⟨by
                rw [updjk1Iter_succ, hdt_eq]
                exact (mul_le_mul_of_nonneg_left hge_δ hadm.gamma2_pos.le).trans
                  (gamma2_mul_le_updateDt hadm hdt_pos.le rhoNew), Or.inr ?_⟩
            rw [updjk1Iter_succ, hjac_eq, updjk1NextJac_def,
              ite_eq_right (not_le.mpr (hadm.eta1_lt_eta2.trans_le (not_lt.mp hlt)))]
        · rcases ih with hhi | ⟨hlo, h0' | hjac⟩
          · exact absurd hhi hge_δ
          · exact absurd h0' h0
          · have hrho_le : |1 - rhoNew| ≤ th.eta1 := by
              dsimp only [rhoNew]; rw [hjac]
              exact abs_one_sub_effectiveTrustRatio_self_le_eta1 convex_univ (fun u _ ↦ hF u) hL
                (fun u _ v _ ↦ hLip u v) hadm.eta1_pos hc (norm_nonneg _) (hjac ▸ hσ j) hdt_pos
                (le_of_not_ge hge_δ) h0 (norm_updjk1Iter_x_le_init F (fderiv ℝ F) hadm x0 j)
                (Set.mem_univ _) (Set.mem_univ _)
            refine Or.inl ?_
            rw [updjk1Iter_succ, hdt_eq, updateDt_of_le th st.dt rhoNew hrho_le]
            calc
              δ = 1 * δ := (one_mul δ).symm
              _ ≤ (th.gamma1 * th.gamma2) * δ :=
                mul_le_mul_of_nonneg_right hth.one_le_gamma1_mul_gamma2 hδ_pos.le
              _ = th.gamma1 * (th.gamma2 * δ) := mul_assoc _ _ _
              _ ≤ th.gamma1 * st.dt :=
                mul_le_mul_of_nonneg_left hlo (zero_lt_one.trans hadm.gamma1_gt_one).le
  rcases hinv k with hhi | ⟨hlo, _⟩
  · exact (mul_le_of_le_one_left hδ_pos.le hadm.gamma2_lt_one.le).trans hhi
  · exact hlo

private noncomputable def lastRefreshIdx {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let st := updjk1Iter F Jac th x0 k
    if F st.x ≠ 0 ∧ th.eta1 < |1 - effectiveTrustRatio F st.x st.dt st.jac| then k + 1
    else lastRefreshIdx F Jac th x0 k

private lemma lastRefreshIdx_invariant {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ) (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F Jac th x0 k).jac)
    (k : ℕ) :
    lastRefreshIdx F Jac th x0 k ≤ k ∧
      (updjk1Iter F Jac th x0 k).jac = Jac (updjk1Iter F Jac th x0 (lastRefreshIdx F Jac th x0 k)).x
      ∧ ‖(updjk1Iter F Jac th x0 k).x -
          (updjk1Iter F Jac th x0 (lastRefreshIdx F Jac th x0 k)).x‖ ≤
        (‖F x0‖ / (cσ * (th.gamma1 - 1))) * (updjk1Iter F Jac th x0 k).dt := by
  have hg1_sub : 0 < th.gamma1 - 1 := sub_pos.mpr hth.gamma1_gt_one
  induction k with
  | zero =>
    dsimp only [lastRefreshIdx]; refine ⟨le_rfl, by simp, ?_⟩
    rw [sub_self, norm_zero, updjk1Iter_zero, updjk1Init_dt]
    exact mul_nonneg (by positivity) hth.dt0_pos.le
  | succ k ih =>
    obtain ⟨hr_le, hjac_r, hdrift⟩ := ih
    let st := updjk1Iter F Jac th x0 k
    have hdt_pos : 0 < st.dt := updjk1Iter_dt_pos F Jac hth x0 k
    by_cases href : F st.x ≠ 0 ∧ th.eta1 < |1 - effectiveTrustRatio F st.x st.dt st.jac|
    · have hr_succ : lastRefreshIdx F Jac th x0 (k + 1) = k + 1 := by
        dsimp only [lastRefreshIdx]; exact ite_eq_left href
      rw [hr_succ]
      obtain ⟨_, hjac_eq⟩ := updjk1Step_dt_jac_of_ne_zero F Jac th href.1
      refine ⟨le_rfl,
        by rw [updjk1Iter_succ, hjac_eq, updjk1NextJac_def, ite_eq_right (not_le.mpr href.2)], ?_⟩
      rw [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (updjk1Iter_dt_pos F Jac hth x0 (k + 1)).le
    · have hr_succ : lastRefreshIdx F Jac th x0 (k + 1) = lastRefreshIdx F Jac th x0 k := by
        dsimp only [lastRefreshIdx]; exact ite_eq_right href
      rw [hr_succ]
      have hprops : (updjk1Iter F Jac th x0 (k + 1)).jac = st.jac ∧
          (updjk1Iter F Jac th x0 (k + 1)).dt = th.gamma1 * st.dt ∧
          ‖(updjk1Iter F Jac th x0 (k + 1)).x - st.x‖ ≤ (‖F x0‖ / cσ) * st.dt := by
        by_cases h0 : F st.x = 0
        · rw [updjk1Iter_succ, updjk1Step_def, ite_eq_left h0]
          refine ⟨rfl, updateDt_of_le th st.dt 1 (by simp [hth.eta1_pos.le]), ?_⟩
          dsimp only; rw [sub_self, norm_zero]; exact mul_nonneg (by positivity) hdt_pos.le
        · have hle : |1 - effectiveTrustRatio F st.x st.dt st.jac| ≤ th.eta1 := by
            by_contra hgt; exact href ⟨h0, lt_of_not_ge hgt⟩
          obtain ⟨hdt_eq, hjac_eq⟩ := updjk1Step_dt_jac_of_ne_zero F Jac th h0
          refine ⟨by rw [updjk1Iter_succ, hjac_eq, updjk1NextJac_def, ite_eq_left hle],
            by rw [updjk1Iter_succ, hdt_eq, updateDt_of_le th st.dt _ hle], ?_⟩
          rw [updjk1Iter_succ, updjk1Step_def, ite_eq_right h0]; dsimp only
          split_ifs
          · dsimp only; rw [add_sub_cancel_left]
            have hdiv : st.dt / (cσ * (1 + st.dt)) ≤ st.dt / cσ :=
              div_le_div_of_nonneg_left hdt_pos.le hc (le_mul_of_one_le_right hc.le (by linarith))
            exact (norm_gcnmStep_le hdt_pos.le hc (hσ k) (F st.x)).trans
              ((mul_le_mul hdiv (norm_updjk1Iter_x_le_init F Jac hth x0 k) (norm_nonneg _)
                (by positivity)).trans_eq (by ring))
          · dsimp only; rw [sub_self, norm_zero]; exact mul_nonneg (by positivity) hdt_pos.le
      obtain ⟨hjac1, hdt1, hstep_le⟩ := hprops
      refine ⟨hr_le.trans (Nat.le_succ k), hjac1.trans hjac_r, ?_⟩
      rw [hdt1]
      exact (norm_sub_le_norm_sub_add_norm_sub _ st.x _).trans
        ((add_le_add hstep_le hdrift).trans_eq (by field_simp [hc.ne', hg1_sub.ne']; ring))

private lemma updjk1Iter_exists_dt_lower_bound_on_convex {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ) (hx : ∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ U)
    (htrial : ∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x +
      gcnmStep (updjk1Iter F (fderiv ℝ F) th x0 k).dt
        (updjk1Iter F (fderiv ℝ F) th x0 k).jac
        (F (updjk1Iter F (fderiv ℝ F) th x0 k).x) ∈ U)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    ∃ δ > 0, ∀ k : ℕ, th.gamma2 * δ ≤ (updjk1Iter F (fderiv ℝ F) th x0 k).dt := by
  have hg1_sub : 0 < th.gamma1 - 1 := sub_pos.mpr hth.gamma1_gt_one
  let C : ℝ := 1 / (th.gamma1 - 1) + 1 / 2
  let D : ℝ := (L * ‖F x0‖ / cσ ^ 2) * C + 1
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := min (th.eta1 / D) th.dt0
  have hδ_pos : 0 < δ := lt_min (div_pos hth.eta1_pos hD_pos) hth.dt0_pos
  refine ⟨δ, hδ_pos, fun k ↦ ?_⟩
  induction k with
  | zero =>
    rw [updjk1Iter_zero, updjk1Init_dt]
    exact (mul_le_of_le_one_left hδ_pos.le hth.gamma2_lt_one.le).trans (min_le_right _ _)
  | succ k ih =>
    let st := updjk1Iter F (fderiv ℝ F) th x0 k
    have hdt_pos : 0 < st.dt := updjk1Iter_dt_pos F (fderiv ℝ F) hth x0 k
    by_cases h0 : F st.x = 0
    · rw [updjk1Iter_succ, updjk1Step_def, ite_eq_left h0]
      dsimp only; rw [updateDt_of_le th st.dt 1 (by simp [hth.eta1_pos.le])]
      exact ih.trans (le_mul_of_one_le_left hdt_pos.le hth.gamma1_gt_one.le)
    · obtain ⟨hdt_eq, _⟩ := updjk1Step_dt_jac_of_ne_zero F (fderiv ℝ F) th h0
      rw [updjk1Iter_succ, hdt_eq]
      by_cases hle : st.dt ≤ δ
      · obtain ⟨_, hjac_r, hdrift⟩ := lastRefreshIdx_invariant F (fderiv ℝ F) hth x0 hc hσ k
        have herr := abs_one_sub_effectiveTrustRatio_le hU hF hL hLip hc (hσ k) hdt_pos h0
          (hx k) (htrial k) (hx (lastRefreshIdx F (fderiv ℝ F) th x0 k)) hjac_r
        have hterm2 :
            (1 / (2 * cσ)) * (st.dt / (1 + st.dt)) * ‖F st.x‖ ≤ (‖F x0‖ / (2 * cσ)) * st.dt :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_self hdt_pos.le (by linarith))
            (by positivity)) (norm_updjk1Iter_x_le_init F (fderiv ℝ F) hth x0 k) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)
        have hrho_le : |1 - effectiveTrustRatio F st.x st.dt st.jac| ≤ th.eta1 := by
          have hmul_L := mul_le_mul_of_nonneg_left (add_le_add hdrift hterm2) (div_nonneg hL hc.le)
          have hcomb : (L / cσ) * ((‖F x0‖ / (cσ * (th.gamma1 - 1))) * st.dt +
              (‖F x0‖ / (2 * cσ)) * st.dt) = ((L * ‖F x0‖ / cσ ^ 2) * C) * st.dt := by
            dsimp only [C]; field_simp [hc.ne', hg1_sub.ne']
          calc
            |1 - effectiveTrustRatio F st.x st.dt st.jac|
                ≤ ((L * ‖F x0‖ / cσ ^ 2) * C) * st.dt := (herr.trans hmul_L).trans_eq hcomb
            _ ≤ D * st.dt := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hdt_pos.le
            _ ≤ D * (th.eta1 / D) :=
                mul_le_mul_of_nonneg_left (hle.trans (min_le_left _ _)) hD_pos.le
            _ = th.eta1 := mul_div_cancel₀ th.eta1 hD_pos.ne'
        rw [updateDt_of_le th st.dt _ hrho_le]
        exact ih.trans (le_mul_of_one_le_left hdt_pos.le hth.gamma1_gt_one.le)
      · exact (mul_le_mul_of_nonneg_left (le_of_not_ge hle) hth.gamma2_pos.le).trans
          (gamma2_mul_le_updateDt hth hdt_pos.le _)

/-- Existence of a positive threshold `δ > 0` with `th.gamma2 * δ ≤ dt_k` for all `k : ℕ` along
`updjk1Iter`, valid for arbitrary admissible thresholds `th.Admissible`. -/
theorem updjk1Iter_exists_dt_lower_bound {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    ∃ δ > 0, ∀ k : ℕ, th.gamma2 * δ ≤ (updjk1Iter F (fderiv ℝ F) th x0 k).dt :=
  updjk1Iter_exists_dt_lower_bound_on_convex convex_univ (fun u _ ↦ hF u) hL
    (fun u _ v _ ↦ hLip u v) hth x0 hc (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) hσ

/-- Continuously-differentiable specialization of `updjk1Iter_exists_dt_lower_bound` with `0 < L`
and strict positivity `0 < th.gamma2 * δ ≤ dt_k`. -/
theorem updjk1Iter_exists_dt_lower_bound_of_contDiff {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    ∃ δ > 0, ∀ k : ℕ,
      0 < th.gamma2 * δ ∧ th.gamma2 * δ ≤ (updjk1Iter F (fderiv ℝ F) th x0 k).dt := by
  obtain ⟨δ, hδ, hge⟩ :=
    updjk1Iter_exists_dt_lower_bound hF.differentiable_one hL.le hLip hth x0 hc hσ
  exact ⟨δ, hδ, fun k ↦ ⟨mul_pos hth.gamma2_pos hδ, hge k⟩⟩

/-! ### Global Residual Convergence, `liminf = 0`, Finite Termination, and Iterate Convergence -/

private lemma tendsto_norm_zero_of_step_dynamics {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {th : TrustRegionThresholds} (hth : th.Admissible)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {dt : ℕ → ℝ}
    {J : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : ∀ k, cσ ≤ rowMinSingularValue (J k))
    (hanti : Antitone (fun k ↦ ‖F (x k)‖)) (hdt_lo : ∃ dtMin > 0, ∀ k, dtMin ≤ dt k)
    (hstep : ∀ k, F (x k) ≠ 0 →
      let rho := effectiveTrustRatio F (x k) (dt k) (J k)
      dt (k + 1) = updateDt th (dt k) rho ∧
        (th.etaA ≤ rho → x (k + 1) = x k + gcnmStep (dt k) (J k) (F (x k)))) :
    Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun k ↦ ‖F (x k)‖
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  have ha_lim : Tendsto a atTop (𝓝 (⨅ k, a k)) := tendsto_atTop_ciInf hanti hbdd
  set limVal := ⨅ k, a k
  have hlim_nonneg : 0 ≤ limVal := le_ciInf fun k ↦ norm_nonneg _
  suffices hlim_zero : limVal = 0 by rwa [hlim_zero] at ha_lim
  by_contra hne0
  have hlim_pos : 0 < limVal := lt_of_le_of_ne hlim_nonneg (Ne.symm hne0)
  have hFx_ne : ∀ k, F (x k) ≠ 0 := fun k hz ↦ by
    have hle : limVal ≤ a k := ciInf_le hbdd k; simp only [a, hz, norm_zero] at hle; linarith
  obtain ⟨dtMin, hdtMin_pos, hdt_ge⟩ := hdt_lo
  have hdt_pos : ∀ k, 0 < dt k := fun k ↦ lt_of_lt_of_le hdtMin_pos (hdt_ge k)
  have hdiff_lim : Tendsto (fun k ↦ a k - a (k + 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using ha_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr ha_lim)
  have h1_eta2 : 0 < 1 - th.eta2 := sub_pos.mpr hth.eta2_lt_one
  let c : ℝ := (1 - th.eta2) * (dtMin / (1 + dtMin)) * limVal
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdiff_lim c (by positivity)
  have hge_eta2 : ∀ k ≥ K, th.eta2 ≤ |1 - effectiveTrustRatio F (x k) (dt k) (J k)| := by
    intro k hk; by_contra hnot
    have hrho_gt : 1 - th.eta2 < effectiveTrustRatio F (x k) (dt k) (J k) := by
      linarith [lt_of_not_ge hnot, le_abs_self (1 - effectiveTrustRatio F (x k) (dt k) (J k))]
    have hx_next := (hstep k (hFx_ne k)).2 (hth.etaA_le_one_sub_eta2.trans hrho_gt.le)
    rw [effectiveTrustRatio_eq_trustRatio F (x k) (hdt_pos k).le hc (hσ k), trustRatio_def,
      ← hx_next] at hrho_gt
    have hden_pos : 0 < (dt k / (1 + dt k)) * a k :=
      mul_pos (div_pos (hdt_pos k) (by linarith [hdt_pos k])) (norm_pos_iff.mpr (hFx_ne k))
    have hred_gt := (lt_div_iff₀ hden_pos).mp hrho_gt
    have hmon_dt : dtMin / (1 + dtMin) ≤ dt k / (1 + dt k) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [hdt_pos k])]; linarith [hdt_ge k]
    have hc_le : c ≤ (1 - th.eta2) * ((dt k / (1 + dt k)) * a k) := by
      dsimp only [c]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hmon_dt (ciInf_le hbdd k) hlim_nonneg
          (div_nonneg (hdt_pos k).le (by linarith [hdt_pos k]))) h1_eta2.le
    have hsmall := hK k hk; rw [Real.dist_0_eq_abs] at hsmall
    linarith [le_abs_self (a k - a (k + 1)), hc_le, hred_gt, hsmall]
  have hgeom : ∀ m : ℕ, dt (K + m) = th.gamma2 ^ m * dt K := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, (hstep (K + m) (hFx_ne (K + m))).1,
        updateDt_of_ge th (dt (K + m)) _ hth.eta1_lt_eta2 (hge_eta2 (K + m) (Nat.le_add_right K m)),
        ih, pow_succ', mul_assoc]
  have hpow_zero : Tendsto (fun m ↦ th.gamma2 ^ m * dt K) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hth.gamma2_pos.le hth.gamma2_lt_one).mul_const (dt K)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hpow_zero dtMin hdtMin_pos
  have hd := hm m le_rfl; rw [Real.dist_0_eq_abs] at hd
  linarith [hdt_ge (K + m), hgeom m, (le_abs_self _).trans_lt hd]

private lemma updjk1Iter_tendsto_norm_zero_of_dt_lower {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ) (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F Jac th x0 k).jac)
    (hdt_lo : ∃ dtMin > 0, ∀ k, dtMin ≤ (updjk1Iter F Jac th x0 k).dt) :
    Tendsto (fun k ↦ ‖F (updjk1Iter F Jac th x0 k).x‖) atTop (𝓝 0) := by
  refine tendsto_norm_zero_of_step_dynamics hth hc hσ
    (norm_updjk1Iter_x_antitone F Jac hth x0) hdt_lo fun k h0 ↦ ?_
  rw [updjk1Iter_succ]
  refine ⟨(updjk1Step_dt_jac_of_ne_zero F Jac th h0).1, fun hacc ↦ ?_⟩
  rw [updjk1Step_def, ite_eq_right h0]; dsimp only; rw [ite_eq_left hacc]

private lemma exactJacIter_tendsto_norm_zero_of_dt_lower {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (Jac (exactJacIter F Jac th x0 k).x))
    (hdt_lo : ∃ dtMin > 0, ∀ k, dtMin ≤ (exactJacIter F Jac th x0 k).dt) :
    Tendsto (fun k ↦ ‖F (exactJacIter F Jac th x0 k).x‖) atTop (𝓝 0) := by
  refine tendsto_norm_zero_of_step_dynamics hth hc hσ
    (norm_exactJacIter_x_antitone F Jac hth x0) hdt_lo fun k h0 ↦ ?_
  rw [exactJacIter_succ, exactJacStep_def, ite_eq_right h0]; dsimp only
  exact ⟨by split_ifs <;> rfl, fun hacc ↦ by rw [ite_eq_left hacc]⟩

/-- Global residual-norm convergence `‖F(x_k)‖ → 0` for `updjk1Iter` under admissible thresholds,
Lipschitz `fderiv ℝ F`, and uniform row singular-value bound along `J_k`. -/
theorem updjk1Iter_tendsto_norm_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    Tendsto (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hge⟩ := updjk1Iter_exists_dt_lower_bound hF hL hLip hth x0 hc hσ
  exact updjk1Iter_tendsto_norm_zero_of_dt_lower hth x0 hc hσ
    ⟨th.gamma2 * δ, mul_pos hth.gamma2_pos hδ, hge⟩

/-- Global residual convergence `F(x_k) → 0` for `updjk1Iter`. -/
theorem updjk1Iter_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    Tendsto (fun k ↦ F (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (updjk1Iter_tendsto_norm_zero hF hL hLip hth x0 hc hσ)

/-- Global residual-norm convergence `‖F(x_k)‖ → 0` for `exactJacIter`. -/
theorem exactJacIter_tendsto_norm_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)) :
    Tendsto (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0) :=
  exactJacIter_tendsto_norm_zero_of_dt_lower hth x0 hc hσ
    ⟨th.gamma2 * dtBoundThreshold th cσ L ‖F x0‖,
      mul_pos hth.gamma2_pos (dtBoundThreshold_pos hth.dt0_pos hth.eta1_pos hc hL (norm_nonneg _)),
      exactJacIter_dt_ge_gamma2_mul_dtBoundThreshold hF hL hLip hth x0 hc hσ⟩

/-- Global residual convergence `F(x_k) → 0` for `exactJacIter`. -/
theorem exactJacIter_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)) :
    Tendsto (fun k ↦ F (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (exactJacIter_tendsto_norm_zero hF hL hLip hth x0 hc hσ)

/-- Boundedness, coboundedness, and `liminf ‖F(x_k)‖ = 0` for `updjk1Iter`. -/
theorem updjk1Iter_liminf_norm_eq_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) ∧
      Filter.liminf (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) atTop = 0 := by
  have ht := updjk1Iter_tendsto_norm_zero hF hL hLip hth x0 hc hσ
  exact ⟨ht.isBoundedUnder_ge, ht.isCoboundedUnder_ge, ht.liminf_eq⟩

/-- Continuously-differentiable `liminf ‖F(x_k)‖ = 0` theorem for `updjk1Iter` with `0 < L`. -/
theorem updjk1Iter_liminf_norm_eq_zero_of_contDiff {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) ∧
      Filter.liminf (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) atTop = 0 :=
  updjk1Iter_liminf_norm_eq_zero hF.differentiable_one hL.le hLip hth x0 hc hσ

/-- Boundedness, coboundedness, and `liminf ‖F(x_k)‖ = 0` for `exactJacIter`. -/
theorem exactJacIter_liminf_norm_eq_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) ∧
      Filter.liminf (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) atTop = 0 := by
  have ht := exactJacIter_tendsto_norm_zero hF hL hLip hth x0 hc hσ
  exact ⟨ht.isBoundedUnder_ge, ht.isCoboundedUnder_ge, ht.liminf_eq⟩

/-- Continuously-differentiable `liminf ‖F(x_k)‖ = 0` theorem for `exactJacIter` with `0 < L`. -/
theorem exactJacIter_liminf_norm_eq_zero_of_contDiff {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) ∧
      Filter.liminf (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) atTop = 0 :=
  exactJacIter_liminf_norm_eq_zero hF.differentiable_one hL.le hLip hth x0 hc hσ

/-- Finite-step satisfaction of `infNorm (F x_k) < ε` for any `ε > 0` along `updjk1Iter`. -/
theorem updjk1Iter_exists_infNorm_lt {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, infNorm (F (updjk1Iter F (fderiv ℝ F) th x0 k).x) < ε := by
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp (updjk1Iter_tendsto_norm_zero hF hL hLip hth x0 hc hσ) ε hε
  exact ⟨K, (infNorm_le_norm _).trans_lt (by simpa [Real.dist_0_eq_abs] using hK K le_rfl)⟩

/-- Finite-step satisfaction of `infNorm (F x_k) < ε` for any `ε > 0` along `exactJacIter`. -/
theorem exactJacIter_exists_infNorm_lt {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, infNorm (F (exactJacIter F (fderiv ℝ F) th x0 k).x) < ε := by
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp (exactJacIter_tendsto_norm_zero hF hL hLip hth x0 hc hσ) ε hε
  exact ⟨K, (infNorm_le_norm _).trans_lt (by simpa [Real.dist_0_eq_abs] using hK K le_rfl)⟩

private lemma norm_sub_origin_step_telescoping {E : Type*} [SeminormedAddCommGroup E]
    {x0 x x' : E} {M a0 a a' : ℝ}
    (h1 : ‖x - x0‖ ≤ M * (a0 - a)) (h2 : ‖x' - x‖ ≤ M * (a - a')) :
    ‖x' - x0‖ ≤ M * (a0 - a') := by
  have htri : ‖x' - x0‖ ≤ ‖x - x0‖ + ‖x' - x‖ := by
    simpa only [sub_add_sub_cancel'] using norm_add_le (x - x0) (x' - x)
  exact htri.trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma partial_sum_and_tendsto_of_step_majorant {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hmaj : ∀ k, ‖x (k + 1) - x k‖ ≤ M * (‖F (x k)‖ - ‖F (x (k + 1))‖)) (hM : 0 ≤ M) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ xHat : EuclideanSpace ℝ (Fin n),
        Tendsto x atTop (𝓝 xHat) ∧ ‖xHat - x 0‖ ≤ M * ‖F (x 0)‖ := by
  have htel : ∀ N, ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ≤ M * ‖F (x 0)‖ := fun N ↦ by
    refine (?_ : ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ≤ M * (‖F (x 0)‖ - ‖F (x N)‖)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hM)
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ]; exact (add_le_add ih (hmaj N)).trans_eq (by ring)
  have hnorm_le : ∀ N, ‖x N - x 0‖ ≤ M * ‖F (x 0)‖ := fun N ↦ by
    refine (?_ : ‖x N - x 0‖ ≤ M * (‖F (x 0)‖ - ‖F (x N)‖)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hM)
    induction N with
    | zero => simp
    | succ N ih => exact norm_sub_origin_step_telescoping ih (hmaj N)
  have hsumm : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) htel
  have hdist_summ : Summable (fun k ↦ dist (x k) (x (k + 1))) :=
    hsumm.congr fun k ↦ by rw [dist_comm, dist_eq_norm]
  obtain ⟨xHat, hxHat⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_summ)
  exact ⟨hsumm, ⟨xHat, hxHat,
    le_of_tendsto ((hxHat.sub_const (x 0)).norm) (Filter.Eventually.of_forall hnorm_le)⟩⟩

private lemma updjk1Iter_summable_and_tendsto {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ) (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F Jac th x0 k).jac) :
    Summable (fun k ↦ ‖(updjk1Iter F Jac th x0 (k + 1)).x - (updjk1Iter F Jac th x0 k).x‖) ∧
      ∃ xHat : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k ↦ (updjk1Iter F Jac th x0 k).x) atTop (𝓝 xHat) ∧
          ‖xHat - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖ := by
  simpa using partial_sum_and_tendsto_of_step_majorant (F := F)
    (x := fun k ↦ (updjk1Iter F Jac th x0 k).x) (M := (th.etaA * cσ)⁻¹)
    (fun k ↦ by
      simpa only [updjk1Iter_succ] using
        norm_updjk1Step_sub_le F Jac hth (updjk1Iter_dt_pos F Jac hth x0 k) hc (hσ k))
    (inv_nonneg.mpr (mul_pos hth.etaA_pos hc).le)

private lemma exactJacIter_summable_and_tendsto {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (Jac (exactJacIter F Jac th x0 k).x)) :
    Summable (fun k ↦ ‖(exactJacIter F Jac th x0 (k + 1)).x - (exactJacIter F Jac th x0 k).x‖) ∧
      ∃ xHat : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k ↦ (exactJacIter F Jac th x0 k).x) atTop (𝓝 xHat) ∧
          ‖xHat - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖ := by
  simpa using partial_sum_and_tendsto_of_step_majorant (F := F)
    (x := fun k ↦ (exactJacIter F Jac th x0 k).x) (M := (th.etaA * cσ)⁻¹)
    (fun k ↦ by
      simpa only [exactJacIter_succ] using
        norm_exactJacStep_sub_le F Jac hth (exactJacIter_dt_pos F Jac hth x0 k) hc (hσ k))
    (inv_nonneg.mpr (mul_pos hth.etaA_pos hc).le)

/-- Ostrowski step-length summability `∑ ‖x_{k+1} - x_k‖ < ∞` along `updjk1Iter`. -/
theorem updjk1Iter_summable_step_norm {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ) (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F Jac th x0 k).jac) :
    Summable (fun k ↦ ‖(updjk1Iter F Jac th x0 (k + 1)).x - (updjk1Iter F Jac th x0 k).x‖) :=
  (updjk1Iter_summable_and_tendsto F Jac hth x0 hc hσ).1

/-- Ostrowski step-length summability `∑ ‖x_{k+1} - x_k‖ < ∞` along `exactJacIter`. -/
theorem exactJacIter_summable_step_norm {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (Jac (exactJacIter F Jac th x0 k).x)) :
    Summable (fun k ↦ ‖(exactJacIter F Jac th x0 (k + 1)).x - (exactJacIter F Jac th x0 k).x‖) :=
  (exactJacIter_summable_and_tendsto F Jac hth x0 hc hσ).1

/-- Global iterate convergence of `updjk1Iter` to a zero `xHat` of `F` within distance
`(th.etaA * cσ)⁻¹ * ‖F x0‖` of `x0`. -/
theorem updjk1Iter_exists_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (updjk1Iter F (fderiv ℝ F) th x0 k).jac) :
    ∃ xHat : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) ∧
        F xHat = 0 ∧ ‖xHat - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖ := by
  obtain ⟨_, ⟨xHat, hxHat, hdist⟩⟩ := updjk1Iter_summable_and_tendsto F (fderiv ℝ F) hth x0 hc hσ
  exact ⟨xHat, hxHat, tendsto_nhds_unique ((hF xHat).continuousAt.tendsto.comp hxHat)
    (updjk1Iter_tendsto_zero hF hL hLip hth x0 hc hσ), hdist⟩

/-- Global iterate convergence of `exactJacIter` to a zero `xHat` of `F` within distance
`(th.etaA * cσ)⁻¹ * ‖F x0‖` of `x0`. -/
theorem exactJacIter_exists_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Differentiable ℝ F)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)) :
    ∃ xHat : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) ∧
        F xHat = 0 ∧ ‖xHat - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖ := by
  obtain ⟨_, ⟨xHat, hxHat, hdist⟩⟩ := exactJacIter_summable_and_tendsto F (fderiv ℝ F) hth x0 hc hσ
  exact ⟨xHat, hxHat, tendsto_nhds_unique ((hF xHat).continuousAt.tendsto.comp hxHat)
    (exactJacIter_tendsto_zero hF hL hLip hth x0 hc hσ), hdist⟩

/-! ### Convex Sublevel-Ball Trapping and Convergence -/

private lemma trial_mem_closedBall_of_iter_mem {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x x0 : EuclideanSpace ℝ (Fin n)} {r cσ dt : ℝ}
    (hdt : 0 ≤ dt) (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    (hx : x ∈ Metric.closedBall x0 r) (hFx : ‖F x‖ ≤ ‖F x0‖) :
    x + gcnmStep dt J (F x) ∈ Metric.closedBall x0 (r + cσ⁻¹ * ‖F x0‖) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have hdiv : dt / (cσ * (1 + dt)) ≤ cσ⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    exact (by linarith : dt ≤ 1 + dt).trans_eq (by field_simp [hc.ne'])
  have hstep : ‖gcnmStep dt J (F x)‖ ≤ cσ⁻¹ * ‖F x0‖ :=
    (norm_gcnmStep_le hdt hc hσ (F x)).trans
      (mul_le_mul hdiv hFx (norm_nonneg _) (inv_nonneg.mpr hc.le))
  simpa only [add_sub_right_comm] using (norm_add_le (x - x0) (gcnmStep dt J (F x))).trans
    (add_le_add hx hstep)

/-- Closed-ball trapping for `updjk1Iter` when `cσ ≤ rowMinSingularValue (Jac u)` holds on
`Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖)`. -/
theorem updjk1Iter_mem_closedBall {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖),
      cσ ≤ rowMinSingularValue (Jac u)) (k : ℕ) :
    let r := (th.etaA * cσ)⁻¹ * ‖F x0‖
    let st := updjk1Iter F Jac th x0 k
    st.x ∈ Metric.closedBall x0 r ∧
      st.x + gcnmStep st.dt st.jac (F st.x) ∈ Metric.closedBall x0 (r + cσ⁻¹ * ‖F x0‖) ∧
      cσ ≤ rowMinSingularValue st.jac := by
  let M := (th.etaA * cσ)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (mul_pos hth.etaA_pos hc).le
  have hstrong : ∀ j : ℕ,
      ‖(updjk1Iter F Jac th x0 j).x - x0‖ ≤ M * (‖F x0‖ - ‖F (updjk1Iter F Jac th x0 j).x‖) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · simp
      · obtain ⟨l, hlj, hjac_l⟩ := updjk1Iter_exists_jac_eq F Jac th x0 j
        have hl_mem : (updjk1Iter F Jac th x0 l).x ∈ Metric.closedBall x0 (M * ‖F x0‖) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (ih l (Nat.lt_succ_of_le hlj)).trans
            (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hM)
        rw [updjk1Iter_succ]
        exact norm_sub_origin_step_telescoping (ih j (Nat.lt_succ_self j))
          (norm_updjk1Step_sub_le F Jac hth (updjk1Iter_dt_pos F Jac hth x0 j) hc
            (hjac_l ▸ hσ _ hl_mem))
  have hmem : ∀ j, (updjk1Iter F Jac th x0 j).x ∈ Metric.closedBall x0 (M * ‖F x0‖) := fun j ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hstrong j).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hM)
  obtain ⟨l, _, hjac_l⟩ := updjk1Iter_exists_jac_eq F Jac th x0 k
  have hσ_k : cσ ≤ rowMinSingularValue (updjk1Iter F Jac th x0 k).jac := hjac_l ▸ hσ _ (hmem l)
  exact ⟨hmem k, trial_mem_closedBall_of_iter_mem (updjk1Iter_dt_pos F Jac hth x0 k).le hc hσ_k
    (hmem k) (norm_updjk1Iter_x_le_init F Jac hth x0 k), hσ_k⟩

/-- Closed-ball trapping for `exactJacIter` when `cσ ≤ rowMinSingularValue (Jac u)` holds on
`Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖)`. -/
theorem exactJacIter_mem_closedBall {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ : ℝ} (hc : 0 < cσ)
    (hσ : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖),
      cσ ≤ rowMinSingularValue (Jac u)) (k : ℕ) :
    let r := (th.etaA * cσ)⁻¹ * ‖F x0‖
    let st := exactJacIter F Jac th x0 k
    st.x ∈ Metric.closedBall x0 r ∧
      st.x + gcnmStep st.dt (Jac st.x) (F st.x) ∈ Metric.closedBall x0 (r + cσ⁻¹ * ‖F x0‖) ∧
      cσ ≤ rowMinSingularValue (Jac st.x) := by
  let M := (th.etaA * cσ)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (mul_pos hth.etaA_pos hc).le
  have hbound : ∀ j : ℕ,
      ‖(exactJacIter F Jac th x0 j).x - x0‖ ≤ M * (‖F x0‖ - ‖F (exactJacIter F Jac th x0 j).x‖) :=
    fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_mem : (exactJacIter F Jac th x0 j).x ∈ Metric.closedBall x0 (M * ‖F x0‖) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact ih.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hM)
        rw [exactJacIter_succ]
        exact norm_sub_origin_step_telescoping ih
          (norm_exactJacStep_sub_le F Jac hth (exactJacIter_dt_pos F Jac hth x0 j) hc (hσ _ hj_mem))
  have hk_mem : (exactJacIter F Jac th x0 k).x ∈ Metric.closedBall x0 (M * ‖F x0‖) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hbound k).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hM)
  exact ⟨hk_mem, trial_mem_closedBall_of_iter_mem (exactJacIter_dt_pos F Jac hth x0 k).le hc
    (hσ _ hk_mem) hk_mem (norm_exactJacIter_x_le_init F Jac hth x0 k), hσ _ hk_mem⟩

/-- Convex sublevel-ball convergence for `updjk1Iter` when `F` is differentiable with
`L`-Lipschitz `fderiv ℝ F` and `cσ ≤ rowMinSingularValue (fderiv ℝ F u)` on
`Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖)`. -/
theorem updjk1Iter_closedBall_exists_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ L : ℝ} (hc : 0 < cσ) (hL : 0 ≤ L)
    (hF : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
      DifferentiableAt ℝ F u)
    (hLip : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
      ∀ v ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
        ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    (hσ : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
      cσ ≤ rowMinSingularValue (fderiv ℝ F u)) :
    let r := (th.etaA * cσ)⁻¹ * ‖F x0‖
    let R := r + cσ⁻¹ * ‖F x0‖
    (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall x0 r) ∧
      (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (updjk1Iter F (fderiv ℝ F) th x0 k).dt (updjk1Iter F (fderiv ℝ F) th x0 k).jac
          (F (updjk1Iter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall x0 R) ∧
      ∃ xHat ∈ Metric.closedBall x0 r,
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) ∧ F xHat = 0 := by
  let r := (th.etaA * cσ)⁻¹ * ‖F x0‖
  let R := r + cσ⁻¹ * ‖F x0‖
  have hr_sub : Metric.closedBall x0 r ⊆ Metric.closedBall x0 R :=
    Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (by positivity))
  have htrap := updjk1Iter_mem_closedBall F (fderiv ℝ F) hth x0 hc (fun u hu ↦ hσ u (hr_sub hu))
  obtain ⟨δ, hδ, hdt_ge⟩ := updjk1Iter_exists_dt_lower_bound_on_convex (convex_closedBall x0 R)
    hF hL hLip hth x0 hc (fun k ↦ hr_sub (htrap k).1) (fun k ↦ (htrap k).2.1)
    (fun k ↦ (htrap k).2.2)
  have hF_zero : Tendsto (fun k ↦ F (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (updjk1Iter_tendsto_norm_zero_of_dt_lower hth x0 hc
      (fun k ↦ (htrap k).2.2) ⟨th.gamma2 * δ, mul_pos hth.gamma2_pos hδ, hdt_ge⟩)
  obtain ⟨_, ⟨xHat, hxHat, hdist⟩⟩ :=
    updjk1Iter_summable_and_tendsto F (fderiv ℝ F) hth x0 hc (fun k ↦ (htrap k).2.2)
  have hxHat_r : xHat ∈ Metric.closedBall x0 r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist
  exact ⟨fun k ↦ (htrap k).1, fun k ↦ (htrap k).2.1, ⟨xHat, hxHat_r, hxHat,
    tendsto_nhds_unique ((hF xHat (hr_sub hxHat_r)).continuousAt.tendsto.comp hxHat) hF_zero⟩⟩

/-- Convex sublevel-ball convergence for `exactJacIter` on
`Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖)`. -/
theorem exactJacIter_closedBall_exists_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    {cσ L : ℝ} (hc : 0 < cσ) (hL : 0 ≤ L)
    (hF : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
      DifferentiableAt ℝ F u)
    (hLip : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
      ∀ v ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
        ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    (hσ : ∀ u ∈ Metric.closedBall x0 ((th.etaA * cσ)⁻¹ * ‖F x0‖ + cσ⁻¹ * ‖F x0‖),
      cσ ≤ rowMinSingularValue (fderiv ℝ F u)) :
    let r := (th.etaA * cσ)⁻¹ * ‖F x0‖
    let R := r + cσ⁻¹ * ‖F x0‖
    (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall x0 r) ∧
      (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (exactJacIter F (fderiv ℝ F) th x0 k).dt
          (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)
          (F (exactJacIter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall x0 R) ∧
      ∃ xHat ∈ Metric.closedBall x0 r,
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) ∧ F xHat = 0 := by
  let r := (th.etaA * cσ)⁻¹ * ‖F x0‖
  let R := r + cσ⁻¹ * ‖F x0‖
  have hr_sub : Metric.closedBall x0 r ⊆ Metric.closedBall x0 R :=
    Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (by positivity))
  have htrap := exactJacIter_mem_closedBall F (fderiv ℝ F) hth x0 hc (fun u hu ↦ hσ u (hr_sub hu))
  have hδ_pos := dtBoundThreshold_pos hth.dt0_pos hth.eta1_pos hc hL (norm_nonneg (F x0))
  have hdt_ge := exactJacIter_dt_ge_on_convex (convex_closedBall x0 R) hF hL hLip hth x0 hc
    (fun k ↦ hr_sub (htrap k).1) (fun k ↦ (htrap k).2.1) (fun k ↦ (htrap k).2.2)
  have hF_zero : Tendsto (fun k ↦ F (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (exactJacIter_tendsto_norm_zero_of_dt_lower hth x0 hc
      (fun k ↦ (htrap k).2.2)
      ⟨th.gamma2 * dtBoundThreshold th cσ L ‖F x0‖, mul_pos hth.gamma2_pos hδ_pos, hdt_ge⟩)
  obtain ⟨_, ⟨xHat, hxHat, hdist⟩⟩ :=
    exactJacIter_summable_and_tendsto F (fderiv ℝ F) hth x0 hc (fun k ↦ (htrap k).2.2)
  have hxHat_r : xHat ∈ Metric.closedBall x0 r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist
  exact ⟨fun k ↦ (htrap k).1, fun k ↦ (htrap k).2.1, ⟨xHat, hxHat_r, hxHat,
    tendsto_nhds_unique ((hF xHat (hr_sub hxHat_r)).continuousAt.tendsto.comp hxHat) hF_zero⟩⟩

/-! ### Underdetermined Global Convergence Witness (`m = 1 < n = 2`) -/

private lemma fin_one_eq_smul_single (y : EuclideanSpace ℝ (Fin 1)) :
    y = y 0 • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

private lemma one_le_rowMinSingularValue_fin_one {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1)
    (hAw : A w = EuclideanSpace.single 0 (1 : ℝ)) :
    1 ≤ rowMinSingularValue A := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hinner : ⟪A.adjoint e0, w⟫_ℝ = 1 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hAw]
    change ⟪e0, e0⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hA_adj_ne : A.adjoint ≠ 0 := fun h0 ↦ by
    have h1 := hinner; rw [h0, zero_apply, inner_zero_left] at h1; norm_num at h1
  have hrange_top : LinearMap.range A.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦
      ⟨y 0 • w, by rw [ContinuousLinearMap.coe_coe, map_smul, hAw, ← fin_one_eq_smul_single y]⟩
  have hrank : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 1 := by
    rw [hrange_top, finrank_top, finrank_euclideanSpace_fin]
  have hsmv : rowMinSingularValue A = A.adjoint.smallestNonzeroSingularValue := by
    rw [ContinuousLinearMap.smallestNonzeroSingularValue_adjoint,
      ContinuousLinearMap.smallestNonzeroSingularValue_def, hrank, ite_eq_right one_ne_zero,
      rowMinSingularValue_def]
  obtain ⟨u, _, hu_norm, hu_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA_adj_ne
  have hu0_abs : |u 0| = 1 := by
    have h1 := hu_norm
    rw [fin_one_eq_smul_single u, norm_smul, Real.norm_eq_abs, he0_norm, mul_one] at h1; exact h1
  have hadj_norm : ‖A.adjoint u‖ = ‖A.adjoint e0‖ := by
    conv_lhs => rw [fin_one_eq_smul_single u]
    rw [map_smul, norm_smul, Real.norm_eq_abs, hu0_abs, one_mul]
  have hle := real_inner_le_norm (A.adjoint e0) w
  rw [hinner, hw, mul_one] at hle
  rwa [hsmv, ← hu_eq, hadj_norm]

/-- Concrete underdetermined nonlinear system
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)` (`m = 1 < n = 2`) with nonzero initial
residual `F x0 ≠ 0`, satisfying `ContDiff ℝ 1 F`, nonempty zero locus, global Lipschitz continuity
of `fderiv ℝ F` with `L = 1 / 4 > 0`, and global singular-value bound
`1 ≤ rowMinSingularValue (fderiv ℝ F x)`, for which `updjk1Iter` and `exactJacIter` enjoy
positive `Δt_k` lower bounds, `liminf ‖F(x_k)‖ = 0`, and iterate convergence to zeros of `F`. -/
theorem exists_underdetermined_global_convergence_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (x0 : EuclideanSpace ℝ (Fin 2)) (L cσ : ℝ),
      ContDiff ℝ 1 F ∧ (∃ xStar, F xStar = 0) ∧ F x0 ≠ 0 ∧
        0 < L ∧ (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧
        0 < cσ ∧ (∀ x, cσ ≤ rowMinSingularValue (fderiv ℝ F x)) ∧
        (∃ δ > 0, ∀ k, defaultThresholds.gamma2 * δ ≤
          (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).dt) ∧
        Filter.liminf (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x‖)
          atTop = 0 ∧
        (∃ xHat, Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xHat) ∧ F xHat = 0) ∧
        (∃ xHat, Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xHat) ∧ F xHat = 0) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let b0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let b1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let π0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ b0
  let π1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ b1
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (π0 x + (1 / 4 : ℝ) * Real.sin (π1 x)) • e0
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (π0 + ((1 / 4 : ℝ) * Real.cos (π1 x)) • π1).smulRight e0
  let x0 : EuclideanSpace ℝ (Fin 2) := b0 + b1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hb0_norm : ‖b0‖ = 1 := by simp [b0]
  have hb1_norm : ‖b1‖ = 1 := by simp [b1]
  have hhas : ∀ x, HasFDerivAt F (J x) x := fun x ↦ by
    have hsin := (Real.hasDerivAt_sin (π1 x)).comp_hasFDerivAt x π1.hasFDerivAt
    have hsc : HasFDerivAt (fun u ↦ π0 u + (1 / 4 : ℝ) * Real.sin (π1 u))
        (π0 + ((1 / 4 : ℝ) * Real.cos (π1 x)) • π1) x := by
      have hsc0 := π0.hasFDerivAt.add (hsin.const_mul (1 / 4 : ℝ))
      rwa [smul_smul] at hsc0
    exact hsc.smul_const e0
  have hF_diff : Differentiable ℝ F := fun x ↦ (hhas x).differentiableAt
  have hfderiv : ∀ x, fderiv ℝ F x = J x := fun x ↦ (hhas x).fderiv
  have hπ1_le : ∀ v, |π1 v| ≤ ‖v‖ := fun v ↦ by
    simpa only [π1, innerSL_apply_apply, hb1_norm, one_mul] using abs_real_inner_le_norm b1 v
  have hLip : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := fun x y ↦ by
    rw [hfderiv x, hfderiv y]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have happ : (J x - J y) v =
        (((1 / 4 : ℝ) * (Real.cos (π1 x) - Real.cos (π1 y))) * π1 v) • e0 := by
      simp only [J, sub_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
        smul_eq_mul]
      rw [← sub_smul]; congr 1; ring
    have hcos : |Real.cos (π1 x) - Real.cos (π1 y)| ≤ ‖x - y‖ := by
      have hp : π1 x - π1 y = π1 (x - y) := (map_sub π1 x y).symm
      exact (Real.abs_cos_sub_cos_le (π1 x) (π1 y)).trans (hp ▸ hπ1_le (x - y))
    rw [happ, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcos (by norm_num)) (hπ1_le v) (abs_nonneg _)
      (by positivity)
  have hC1 : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr
    ⟨hF_diff, Metric.continuous_iff.mpr fun x ε hε ↦ ⟨4 * ε, by positivity, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢; exact (hLip y x).trans_lt (by linarith)⟩⟩
  have hπ0_b0 : π0 b0 = 1 := by simp [π0, b0]
  have hπ0_b1 : π0 b1 = 0 := by simp [π0, b0, b1, PiLp.inner_apply, EuclideanSpace.single]
  have hπ1_b0 : π1 b0 = 0 := by simp [π1, b0, b1, PiLp.inner_apply, EuclideanSpace.single]
  have hπ1_b1 : π1 b1 = 1 := by simp [π1, b1]
  have hFx0_ne : F x0 ≠ 0 := fun h0 ↦ by
    have hc0 : (F x0) 0 = 0 := by simp [h0]
    have hval : (F x0) 0 = 1 + 4⁻¹ * Real.sin 1 := by
      simp [F, x0, map_add, hπ0_b0, hπ0_b1, hπ1_b0, hπ1_b1, e0, EuclideanSpace.single]
    linarith [Real.neg_one_le_sin 1]
  have hσ_all : ∀ x, (1 : ℝ) ≤ rowMinSingularValue (fderiv ℝ F x) := fun x ↦ by
    rw [hfderiv x]
    have hJb0 : J x b0 = e0 := by simp [J, hπ0_b0, hπ1_b0, e0]
    exact one_le_rowMinSingularValue_fin_one hb0_norm hJb0
  have hσ_upd : ∀ k, (1 : ℝ) ≤
      rowMinSingularValue (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).jac := fun k ↦ by
    obtain ⟨l, _, hl⟩ := updjk1Iter_exists_jac_eq F (fderiv ℝ F) defaultThresholds x0 k
    rw [hl]; exact hσ_all _
  have hadm := admissible_defaultThresholds
  have hc_pos : (0 : ℝ) < 1 := zero_lt_one
  have hL_pos : (0 : ℝ) < 1 / 4 := by norm_num
  rcases updjk1Iter_exists_tendsto_zero hF_diff hL_pos.le hLip hadm x0 hc_pos hσ_upd with
    ⟨xHatU, hxHatU, hFxHatU, _⟩
  rcases exactJacIter_exists_tendsto_zero hF_diff hL_pos.le hLip hadm x0 hc_pos
    (fun _ ↦ hσ_all _) with ⟨xHatE, hxHatE, hFxHatE, _⟩
  exact ⟨F, x0, 1 / 4, 1, hC1, ⟨0, by simp [F]⟩, hFx0_ne, hL_pos, hLip, hc_pos, hσ_all,
    updjk1Iter_exists_dt_lower_bound hF_diff hL_pos.le hLip hadm x0 hc_pos hσ_upd,
    (updjk1Iter_liminf_norm_eq_zero hF_diff hL_pos.le hLip hadm x0 hc_pos hσ_upd).2.2,
    ⟨xHatU, hxHatU, hFxHatU⟩, ⟨xHatE, hxHatE, hFxHatE⟩⟩

end Papers.arxiv_2103_05829

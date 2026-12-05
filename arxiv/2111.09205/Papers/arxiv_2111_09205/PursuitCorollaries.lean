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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2111_09205.PursuitDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Corollaries, Boundary Cases, and Corollary 1 Erratum Witness

This module builds on `Papers.arxiv_2111_09205.PursuitDynamics` to formalize the degenerate
base cases, Section 2 corollaries and remarks, and the repaired Corollary 1 with its planar
counterexample witness from `arXiv:2111.09205`:

1. **Degenerate base cases**:
   `pursuit_strategy_zero_speed` (`ν = 0`, stationary evader) and `pursuit_strategy_init_capture`
   (`xE₀ = xP₀`, immediate capture at `t₀`).
2. **Lemma 1, Remark 1, and Corollary 2**:
   `lemma_distance_strictly_decreasing` (strict separation contraction `‖xE t - xP t‖ <
   ‖xE₀ - xP₀‖`), `continuousAt_pursuitFeedbackLaw`,
   `remark_one_state_well_defined_and_continuous`, `pursuitFeedbackLaw_continuousOn_time`,
   `remark_one_of_pursuit`, and `corollary_mobile_sensing_game`.
3. **Repaired Corollary 1 and Erratum Witness**:
   `deltaOne`, `deltaOne_pos_lt`, `corollary_capture_clearance`,
   `corollary_capture_neighborhood_repaired` (proving capture in the `(δ - δ₁)`-neighborhood of
   `A(t₀)`), and `erratum_corollary_one_counterexample` (explicit 2D counterexample disproving the
   `δ₁`-neighborhood claim for *every* closed-loop solution `(tCapture, xP)`).

## Main declarations

* `Papers.arxiv_2111_09205.pursuit_strategy_zero_speed`
* `Papers.arxiv_2111_09205.pursuit_strategy_init_capture`
* `Papers.arxiv_2111_09205.lemma_distance_strictly_decreasing`
* `Papers.arxiv_2111_09205.continuousAt_pursuitFeedbackLaw`,
  `Papers.arxiv_2111_09205.remark_one_state_well_defined_and_continuous`,
  `Papers.arxiv_2111_09205.pursuitFeedbackLaw_continuousOn_time`,
  `Papers.arxiv_2111_09205.remark_one_of_pursuit`
* `Papers.arxiv_2111_09205.corollary_mobile_sensing_game`
* `Papers.arxiv_2111_09205.deltaOne`, `Papers.arxiv_2111_09205.deltaOne_pos_lt`
* `Papers.arxiv_2111_09205.corollary_capture_clearance`,
  `Papers.arxiv_2111_09205.corollary_capture_neighborhood_repaired`
* `Papers.arxiv_2111_09205.ceEvader`,
  `Papers.arxiv_2111_09205.erratum_corollary_one_counterexample`

## Source correspondence

* `Sections/Main_result.tex`: Corollary 1, Lemma 1
  (``), Remark 1, and Corollary 2 (Mobile Sensing Game).

## Formalization Notes

* `Sections/Main_result.tex` (Corollary 1): the claim that capture
  occurs within a `δ₁`-neighborhood of the initial Apollonius disk `A(t₀)` where
  `δ₁ = R_C - √(R_C² - δ²)` is disproved by `erratum_corollary_one_counterexample`. The proof
  establishes `d_min(t_f) ≥ δ₁`, which places capture inside the `(δ - δ₁)`-neighborhood of
  `A(t₀)` (`corollary_capture_neighborhood_repaired`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09205

section DegenerateBaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Degenerate base case `ν = 0`** (stationary evader): `xE t = xE₀` for `t ≥ t₀`, and
`pursuitFeedbackLaw 0 xE₀ xP₀ δ` drives straight-line pursuit to `xE₀` at exact capture time
`tCapture = t₀ + ‖xE₀ - xP₀‖`. -/
theorem pursuit_strategy_zero_speed {t₀ δ : ℝ} (hδ : 0 < δ) {xE₀ xP₀ : E}
    {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ 0 xE) :
    let xP := straightLineWait xP₀ xE₀ t₀ 1
    let tCapture := t₀ + ‖xE₀ - xP₀‖
    IsClosedLoopPursuitSol 0 t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t ∈ Icc t₀ tCapture, apDisk 0 (xE t) (xP t) ⊆ interior (captureDisk 0 xE₀ xP₀ δ)) := by
  intro xP tCapture
  have hxE_const : ∀ t, t₀ ≤ t → xE t = xE₀ := fun t ht ↦ by
    have hnorm := hxE.norm_sub_le le_rfl ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hxE.apply_init] at hnorm
    exact hnorm
  have hxP_sm : IsSimpleMotionCurve xP₀ t₀ 1 xP :=
    isSimpleMotionCurve_straightLineWait xP₀ xE₀ t₀ zero_le_one
  have hlaw0 : ∀ u v : E, pursuitFeedbackLaw 0 xE₀ xP₀ δ u v = unitVec (u - v) := fun u v ↦
    pursuitFeedbackLaw_zero hδ u v
  have hne_of_ht : ∀ {t : ℝ}, t ∈ Ico t₀ tCapture → xE₀ ≠ xP₀ := fun {t} ht heq ↦ by
    have hlt : t < tCapture := ht.2
    rw [show tCapture = t₀ + ‖xE₀ - xP₀‖ from rfl, heq, sub_self, norm_zero, add_zero] at hlt
    linarith [ht.1, hlt]
  have hxP_diff_vec : ∀ t ∈ Ico t₀ tCapture,
      xE₀ - xP t = ((tCapture - t) / ‖xE₀ - xP₀‖) • (xE₀ - xP₀) := fun t ht ↦ by
    have hne : xE₀ ≠ xP₀ := hne_of_ht ht
    have hdist_pos : 0 < ‖xE₀ - xP₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have ht_icc : t ∈ Icc t₀ (t₀ + ‖xE₀ - xP₀‖ / 1) := by
      simpa [tCapture, div_one] using Ico_subset_Icc_self ht
    rw [show xP t = straightLineWait xP₀ xE₀ t₀ 1 t from rfl,
      straightLineWait_of_mem_Icc zero_lt_one hne ht_icc,
      div_one]
    have hcoef : 1 - (t - t₀) / ‖xE₀ - xP₀‖ = (tCapture - t) / ‖xE₀ - xP₀‖ := by
      dsimp [tCapture]
      field_simp [hdist_pos.ne']
      ring
    calc xE₀ - (xP₀ + ((t - t₀) / ‖xE₀ - xP₀‖) • (xE₀ - xP₀))
        = (1 - (t - t₀) / ‖xE₀ - xP₀‖) • (xE₀ - xP₀) := by module
      _ = ((tCapture - t) / ‖xE₀ - xP₀‖) • (xE₀ - xP₀) := by rw [hcoef]
  refine ⟨⟨by dsimp [tCapture]; linarith [norm_nonneg (xE₀ - xP₀)], hxP_sm, fun t ht ↦ ?_, ?_,
      fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hne : xE₀ ≠ xP₀ := hne_of_ht ht
    have hdist_pos : 0 < ‖xE₀ - xP₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdir : xE t - xP t = ((tCapture - t) / ‖xE₀ - xP₀‖) • (xE₀ - xP₀) := by
      rw [hxE_const t ht.1]
      exact hxP_diff_vec t ht
    have hc_pos : 0 < (tCapture - t) / ‖xE₀ - xP₀‖ := div_pos (sub_pos.mpr ht.2) hdist_pos
    have hu : unitVec (xE t - xP t) = (1 / ‖xE₀ - xP₀‖) • (xE₀ - xP₀) := by
      rw [hdir, unitVec_def, norm_smul_of_nonneg hc_pos.le, smul_smul, one_div]
      congr 1
      have hne_c : tCapture - t ≠ 0 := (sub_pos.mpr ht.2).ne'
      field_simp [hne_c, hdist_pos.ne']
    rw [hlaw0, hu]
    let g : ℝ → E := fun u ↦ xP₀ + ((u - t₀) / ‖xE₀ - xP₀‖) • (xE₀ - xP₀)
    have hg_deriv : HasDerivWithinAt g ((1 / ‖xE₀ - xP₀‖) • (xE₀ - xP₀)) (Ico t₀ tCapture) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (u - t₀) / ‖xE₀ - xP₀‖) (1 / ‖xE₀ - xP₀‖) t := by
        simpa [one_div] using ((hasDerivAt_id t).sub_const t₀).div_const ‖xE₀ - xP₀‖
      simpa [g] using ((hlin.smul_const (xE₀ - xP₀)).const_add xP₀).hasDerivWithinAt
    refine hg_deriv.congr (fun u hu ↦ ?_) ?_
    · have hu_icc : u ∈ Icc t₀ (t₀ + ‖xE₀ - xP₀‖ / 1) := by
        simpa [tCapture, div_one] using Ico_subset_Icc_self hu
      exact (straightLineWait_of_mem_Icc zero_lt_one hne hu_icc).trans (by simp [g, div_one])
    · have ht_icc : t ∈ Icc t₀ (t₀ + ‖xE₀ - xP₀‖ / 1) := by
        simpa [tCapture, div_one] using Ico_subset_Icc_self ht
      exact (straightLineWait_of_mem_Icc zero_lt_one hne ht_icc).trans (by simp [g, div_one])
  · rw [hxE_const tCapture (by dsimp [tCapture]; linarith [norm_nonneg (xE₀ - xP₀)])]
    exact straightLineWait_of_ge xP₀ zero_lt_one (by dsimp [tCapture]; rw [div_one])
  · have hne : xE₀ ≠ xP₀ := hne_of_ht ht
    have hdist_pos : 0 < ‖xE₀ - xP₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdir : xE t - xP t = ((tCapture - t) / ‖xE₀ - xP₀‖) • (xE₀ - xP₀) := by
      rw [hxE_const t ht.1]
      exact hxP_diff_vec t ht
    have hc_pos : 0 < (tCapture - t) / ‖xE₀ - xP₀‖ := div_pos (sub_pos.mpr ht.2) hdist_pos
    have hne_ep : xE t ≠ xP t := by
      intro heq
      have h0 : xE t - xP t = 0 := sub_eq_zero.mpr heq
      rw [hdir, smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hc_pos.ne' h0
      · exact sub_ne_zero.mpr hne h0
    refine ⟨hne_ep.symm, ?_⟩
    rw [zPursuer_eq, zero_smul, add_zero, captureRadius_def, apRadius_zero, zero_add,
      apRadius_zero, sub_zero]
    have hunit_ne : unitVec (xE t - xP t) ≠ 0 := by
      intro hz
      have h1 : ‖unitVec (xE t - xP t)‖ = 1 := norm_unitVec (sub_ne_zero.mpr hne_ep)
      rw [hz, norm_zero] at h1
      norm_num at h1
    exact smul_ne_zero (by positivity) hunit_ne
  · have h0 : apDisk 0 (xE t) (xP t) = {xE₀} := by
      ext z
      simp only [hxE_const t ht.1, mem_apDisk_iff, apCenter_zero, apRadius_zero,
        norm_le_zero_iff, sub_eq_zero, mem_singleton_iff]
    have hball_sub : Metric.ball xE₀ δ ⊆ captureDisk 0 xE₀ xP₀ δ := by
      rw [captureDisk_def, captureCenter_def, apCenter_zero, captureRadius_def, apRadius_zero,
        zero_add]
      exact Metric.ball_subset_closedBall
    have hx_int : xE₀ ∈ interior (captureDisk 0 xE₀ xP₀ δ) :=
      (interior_maximal hball_sub Metric.isOpen_ball) (Metric.mem_ball_self hδ)
    rw [h0, singleton_subset_iff]
    exact hx_int

/-- **Degenerate base case `xE₀ = xP₀`** (immediate capture at `t₀`). -/
theorem pursuit_strategy_init_capture {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hδ : 0 < δ) {x₀ : E} {xE : ℝ → E} (hxE : IsSimpleMotionCurve x₀ t₀ ν xE) :
    let xP := fun _ : ℝ ↦ x₀
    IsClosedLoopPursuitSol ν t₀ δ x₀ x₀ xE xP t₀ ∧
      (∀ t ∈ Icc t₀ t₀, apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν x₀ x₀ δ)) := by
  intro xP
  have hxP_sm : IsSimpleMotionCurve x₀ t₀ 1 xP := by
    refine ⟨rfl, fun _ _ _ _ ↦ ?_⟩
    simp [xP]
  refine ⟨⟨le_rfl, hxP_sm, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1), ?_,
      fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1)⟩, fun t ht ↦ ?_⟩
  · exact hxE.apply_init.symm
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    rw [hxE.apply_init]
    have h0 : apDisk ν x₀ x₀ = {x₀} := by
      ext z
      simp only [mem_apDisk_iff, apCenter_self hν₀ hν₁, apRadius_self,
        norm_le_zero_iff, sub_eq_zero, mem_singleton_iff]
    have hball_sub : Metric.ball x₀ δ ⊆ captureDisk ν x₀ x₀ δ := by
      rw [captureDisk_def, captureCenter_def, apCenter_self hν₀ hν₁, captureRadius_def,
        apRadius_self, zero_add]
      exact Metric.ball_subset_closedBall
    have hx_int : x₀ ∈ interior (captureDisk ν x₀ x₀ δ) :=
      (interior_maximal hball_sub Metric.isOpen_ball) (Metric.mem_ball_self hδ)
    rw [h0, singleton_subset_iff]
    exact hx_int

end DegenerateBaseCases

/-! ### 4. Lemma 1, Remark 1, Corollary 2, and Repaired Corollary 1 with Erratum Witness -/

section MainCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 1 (Strict Distance Contraction)**:
Along any closed-loop pursuit solution satisfying the exponential Lyapunov lower bound, the
pursuer-evader separation `‖xE t - xP t‖` is strictly smaller than the initial separation
`‖xE₀ - xP₀‖` for all `t ∈ (t₀, tCapture]`. -/
theorem lemma_distance_strictly_decreasing {ν t₀ δ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hδ : 0 < δ)
    {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {xE xP : ℝ → E} {tCapture : ℝ}
    (hlyap : ∀ t ∈ Icc t₀ tCapture,
      δ ^ 2 * Real.exp (ν * (t - t₀) / ((1 + ν) * captureRadius ν xE₀ xP₀ δ)) ≤
        lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (xE t) (xP t))
    (hinv : ∀ t ∈ Icc t₀ tCapture,
      apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ))
    {t : ℝ} (ht : t ∈ Ioc t₀ tCapture) :
    ‖xE t - xP t‖ < ‖xE₀ - xP₀‖ := by
  let _ : Nontrivial E := ⟨⟨xE₀, xP₀, hne⟩⟩
  let xC := captureCenter ν xE₀ xP₀
  let RC := captureRadius ν xE₀ xP₀ δ
  have hRC_pos : 0 < RC := captureRadius_pos hν₀.le hν₁ xE₀ xP₀ hδ
  have hmem : t ∈ Icc t₀ tCapture := Ioc_subset_Icc_self ht
  have hd_pos : 0 < dMin ν xC RC (xE t) (xP t) :=
    (dMin_pos_iff_apDisk_subset_interior_captureDisk hν₀.le hν₁).mpr (hinv t hmem)
  have hR_lt : apRadius ν (xE t) (xP t) < RC := by
    have hd_max_nonneg : 0 ≤ ‖centerShift ν xC (xE t) (xP t)‖ := norm_nonneg _
    have h1 := dMin_def ν xC RC (xE t) (xP t)
    linarith
  have hV_gt : δ ^ 2 < lyapV ν xC RC (xE t) (xP t) := by
    have hexp_gt : 1 < Real.exp (ν * (t - t₀) / ((1 + ν) * RC)) := by
      rw [Real.one_lt_exp_iff]
      have hdiff : 0 < t - t₀ := sub_pos.mpr ht.1
      positivity
    have hmul : δ ^ 2 * 1 < δ ^ 2 * Real.exp (ν * (t - t₀) / ((1 + ν) * RC)) :=
      mul_lt_mul_of_pos_left hexp_gt (sq_pos_of_pos hδ)
    linarith [hlyap t hmem]
  rw [lyapV_eq_sub_sq] at hV_gt
  have hsq : (RC - apRadius ν (xE t) (xP t)) ^ 2 > δ ^ 2 := by
    linarith [sq_nonneg ‖centerShift ν xC (xE t) (xP t)‖]
  have hpos1 : 0 ≤ RC - apRadius ν (xE t) (xP t) := by linarith
  have hdiff_gt : δ < RC - apRadius ν (xE t) (xP t) := by
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg δ) hsq
    rwa [Real.sqrt_sq hδ.le, Real.sqrt_sq hpos1] at hsqrt
  have hR_lt_init : apRadius ν (xE t) (xP t) < apRadius ν xE₀ xP₀ := by
    dsimp [RC] at hdiff_gt
    rw [captureRadius_def] at hdiff_gt
    linarith
  have hγ : 0 < apGamma ν := apGamma_pos hν₀ hν₁
  simp only [apRadius_def] at hR_lt_init
  exact lt_of_mul_lt_mul_left hR_lt_init hγ.le

/-- **Remark 1 (State Continuity of Feedback Policy)**:
`pursuitFeedbackLaw` is continuous at every state `(xE, xP)` with `xE ≠ xP` and `z_P ≠ 0`. -/
theorem continuousAt_pursuitFeedbackLaw (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) {xE xP : E}
    (hne : xE ≠ xP)
    (hz : zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP ≠ 0) :
    ContinuousAt (fun q : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2) (xE, xP) :=
  continuousAt_pursuitLaw ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) hne hz

/-- **Remark 1 (Invariant-Domain Well-Definedness and State Continuity)**:
On the open invariant pre-capture region `{q : E × E | q.1 ≠ q.2 ∧ 0 < d_min(q)}`, `z_P` is
never zero (at `(xE₀, xP₀)` with `xE₀ ≠ xP₀`, `δ > 0`, we have `‖z_P(t₀)‖ = δ > 0`), the
feedback law `pursuitFeedbackLaw` always has unit norm, and it is continuous as a function of the
state without any external nonvanishing hypothesis. -/
theorem remark_one_state_well_defined_and_continuous {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (xE₀ xP₀ : E) (δ : ℝ) :
    let Ω : Set (E × E) :=
      {q : E × E | q.1 ≠ q.2 ∧
        0 < dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) q.1 q.2}
    IsOpen Ω ∧
    (xE₀ ≠ xP₀ → 0 < δ → (xE₀, xP₀) ∈ Ω ∧
      ‖zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE₀ xP₀‖ = δ) ∧
    (∀ q ∈ Ω, zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) q.1 q.2 ≠ 0 ∧
      ‖pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2‖ = 1 ∧
      ContinuousAt (fun p : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ p.1 p.2) q) ∧
    ContinuousOn (fun p : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ p.1 p.2) Ω := by
  intro Ω
  have hΩ_open : IsOpen Ω :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.inter
      (isOpen_lt continuous_const (continuous_dMin ν _ _))
  have hmem : ∀ q ∈ Ω,
      zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) q.1 q.2 ≠ 0 ∧
      ‖pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2‖ = 1 ∧
      ContinuousAt (fun p : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ p.1 p.2) q := by
    intro q hq
    have hz := zPursuer_ne_zero_of_dMin_pos hν₀ hν₁.le hq.1 hq.2
    exact ⟨hz, norm_pursuitFeedbackLaw hz, continuousAt_pursuitFeedbackLaw ν xE₀ xP₀ δ hq.1 hz⟩
  refine ⟨hΩ_open, fun hne hδ ↦ ?_, hmem, fun q hq ↦ (hmem q hq).2.2.continuousWithinAt⟩
  refine ⟨⟨hne, by simpa [dMin_init] using hδ⟩, norm_zPursuer_init ν hne hδ.le⟩

/-- **Remark 1 (Time Continuity of Closed-Loop Control)**:
Along any closed-loop pursuit solution `hsol` against a continuous evader trajectory `xE`,
the realized control `t ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)` is continuous in time on
`[t₀, tCapture)`. -/
theorem pursuitFeedbackLaw_continuousOn_time {ν t₀ δ : ℝ} {xE₀ xP₀ : E} {xE xP : ℝ → E}
    {tCapture : ℝ} (hsol : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture)
    (hxE_cont : ContinuousOn xE (Ici t₀)) :
    ContinuousOn (fun t ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ico t₀ tCapture) := by
  intro t ht
  have hpair : ContinuousWithinAt (fun s ↦ (xE s, xP s)) (Ico t₀ tCapture) t :=
    (hxE_cont.mono Ico_subset_Ici_self t ht).prodMk
      (hsol.continuousOn.mono Ico_subset_Ici_self t ht)
  have hlaw : ContinuousAt
      (fun q : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2) (xE t, xP t) :=
    continuousAt_pursuitFeedbackLaw ν xE₀ xP₀ δ (hsol.ne_of_mem_Ico ht).symm
      (hsol.zPursuer_ne_zero ht)
  exact ContinuousWithinAt.comp (g := fun q : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2)
    (f := fun s ↦ (xE s, xP s)) hlaw.continuousWithinAt hpair (mapsTo_univ _ _)

/-- **Remark 1 (End-to-end closed-loop form)**:
Along Theorem 1 pursuit against any `ν`-simple-motion evader (`ν ∈ (0, 1)`, `δ > 0`, `xE₀ ≠ xP₀`),
`z_P(t)` never vanishes on `[t₀, tCapture)`, `‖v_P(t)‖ = 1`, the policy is state-continuous at
every `(xE t, xP t)`, and `t ↦ pursuitFeedbackLaw ... (xE t) (xP t)` is time-continuous on
`[t₀, tCapture)`. -/
theorem remark_one_of_pursuit [CompleteSpace E] {ν t₀ δ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hδ : 0 < δ) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t ∈ Ico t₀ tCapture,
        zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (xE t) (xP t) ≠ 0 ∧
        ‖pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)‖ = 1 ∧
        ContinuousAt (fun q : E × E ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ q.1 q.2) (xE t, xP t)) ∧
      ContinuousOn (fun t ↦ pursuitFeedbackLaw ν xE₀ xP₀ δ (xE t) (xP t)) (Ico t₀ tCapture) := by
  obtain ⟨tCapture, xP, hsol, _, _, _, _⟩ := theorem_pursuer_strategy hν₀ hν₁ hδ hne hxE
  refine ⟨tCapture, xP, hsol, fun t ht ↦ ?_,
    pursuitFeedbackLaw_continuousOn_time hsol hxE.continuousOn⟩
  have hz := hsol.zPursuer_ne_zero ht
  exact ⟨hz, norm_pursuitFeedbackLaw hz,
    continuousAt_pursuitFeedbackLaw ν xE₀ xP₀ δ (hsol.ne_of_mem_Ico ht).symm hz⟩

/-- **Corollary 2 (Mobile Sensing Game)**:
If a pursuer has circular sensing range `ρ ≥ ‖xE₀ - xP₀‖` (with `ν ∈ (0, 1)`, `δ > 0`, `xE₀ ≠ xP₀`),
then the closed-loop pursuit strategy guarantees capture within finite time while keeping
`‖xE t - xP t‖ ≤ ρ` for all `t ∈ [t₀, tCapture]` (strictly `< ρ` for `t > t₀`). -/
theorem corollary_mobile_sensing_game [CompleteSpace E] {ν t₀ δ ρ : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hδ : 0 < δ) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀)
    (hρ : ‖xE₀ - xP₀‖ ≤ ρ) {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t ∈ Icc t₀ tCapture, ‖xE t - xP t‖ ≤ ρ) ∧
      (∀ t ∈ Ioc t₀ tCapture, ‖xE t - xP t‖ < ρ) := by
  obtain ⟨tCapture, xP, hsol, _, hinv, hlyap, _⟩ :=
    theorem_pursuer_strategy hν₀ hν₁ hδ hne hxE
  refine ⟨tCapture, xP, hsol, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht.1.eq_or_lt with rfl | hgt
    · rw [hxE.apply_init, hsol.apply_init]; exact hρ
    · exact ((lemma_distance_strictly_decreasing hν₀ hν₁ hδ hne hlyap hinv
        ⟨hgt, ht.2⟩).trans_le hρ).le
  · exact (lemma_distance_strictly_decreasing hν₀ hν₁ hδ hne hlyap hinv ht).trans_le hρ

/-- **Tightened clearance quantity `δ₁`** from Corollary 1:
`δ₁ = R_C - √(R_C ^ 2 - δ ^ 2)`. Note that `0 < δ₁ < δ` when `0 < δ ≤ R_C`, so
`d_min(t_f) ≥ δ₁` places capture inside the closed ball of radius `R_C - δ₁ = √(R_C² - δ²)`,
which is the `(δ - δ₁)`-neighborhood of `A(t₀)` rather than the `δ₁`-neighborhood. -/
def deltaOne (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) : ℝ :=
  captureRadius ν xE₀ xP₀ δ - Real.sqrt (captureRadius ν xE₀ xP₀ δ ^ 2 - δ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem deltaOne_def (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    deltaOne ν xE₀ xP₀ δ =
      captureRadius ν xE₀ xP₀ δ - Real.sqrt (captureRadius ν xE₀ xP₀ δ ^ 2 - δ ^ 2) :=
  rfl

omit [InnerProductSpace ℝ E] in
theorem deltaOne_pos_lt {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < deltaOne ν xE₀ xP₀ δ ∧ deltaOne ν xE₀ xP₀ δ < δ := by
  let RC := captureRadius ν xE₀ xP₀ δ
  have hR0_pos : 0 < apRadius ν xE₀ xP₀ := apRadius_pos hν₀ hν₁ hne
  have hδ_lt_RC : δ < RC := by dsimp [RC]; rw [captureRadius_def]; linarith
  have hRC_pos : 0 < RC := hδ.trans hδ_lt_RC
  have hsq_pos : 0 < RC ^ 2 - δ ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (RC ^ 2 - δ ^ 2) < RC := by
    rw [Real.sqrt_lt' hRC_pos]
    nlinarith [sq_pos_of_pos hδ]
  have h1 : 0 < RC - Real.sqrt (RC ^ 2 - δ ^ 2) := sub_pos.mpr hsqrt_lt
  have hsub_gt : RC - δ < Real.sqrt (RC ^ 2 - δ ^ 2) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith [sq_pos_of_pos hδ, hδ_lt_RC]
  have h2 : RC - Real.sqrt (RC ^ 2 - δ ^ 2) < δ := by linarith
  exact ⟨h1, h2⟩

/-- **Repaired Corollary 1 (Boundary Clearance & Capture Neighborhood)**:
At capture time `t_f` (where `x_E(t_f) = x_P(t_f)` and `R_A(t_f) = 0`), the Lyapunov lower
bound `δ ^ 2 ≤ V(t_f) = d_min(t_f) * (2 R_C - d_min(t_f))` implies:
1. **Boundary clearance**: `deltaOne ν xE₀ xP₀ δ ≤ dMin ν xC RC (xE t_f) (xP t_f)`, i.e., capture
   occurs at distance at least `δ₁` inside `∂C` (`‖x_E(t_f) - x_C‖ ≤ √(R_C² - δ²)`).
2. **Repaired neighborhood of `A(t₀)`**: consequently capture occurs in the closed
   `(δ - δ₁)`-thickening `Metric.cthickening (δ - deltaOne ν xE₀ xP₀ δ) (apDisk ν xE₀ xP₀)`
   of the initial Apollonius disk `A(t₀)` (and when `xE₀ ≠ xP₀`, `0 < δ₁` so `δ - δ₁ < δ`). -/
theorem corollary_capture_clearance {ν δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ : E} {xE xP : ℝ → E} {tCapture : ℝ}
    (hcap : xP tCapture = xE tCapture)
    (hV : δ ^ 2 ≤ lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
      (xE tCapture) (xP tCapture))
    (hd_le : dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
      (xE tCapture) (xP tCapture) ≤ captureRadius ν xE₀ xP₀ δ) :
    deltaOne ν xE₀ xP₀ δ ≤
      dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) (xE tCapture) (xP tCapture) := by
  let xC := captureCenter ν xE₀ xP₀
  let RC := captureRadius ν xE₀ xP₀ δ
  let d := dMin ν xC RC (xE tCapture) (xP tCapture)
  have hRC_nonneg : δ ≤ RC := by
    dsimp [RC]; rw [captureRadius_def]
    linarith [apRadius_nonneg hν₀ hν₁ xE₀ xP₀]
  have hsum : d + dMax ν xC RC (xE tCapture) (xP tCapture) = 2 * RC := by
    have hRa : apRadius ν (xE tCapture) (xP tCapture) = 0 := by
      rw [hcap, apRadius_self]
    dsimp [d]
    rw [dMin_def, dMax_def, hRa, zero_add, zero_sub]
    ring
  have hd_prod : d * (2 * RC - d) ≥ δ ^ 2 := by
    have hVd : lyapV ν xC RC (xE tCapture) (xP tCapture) = d * (2 * RC - d) := by
      rw [lyapV_def]
      have hmax : dMax ν xC RC (xE tCapture) (xP tCapture) = 2 * RC - d := by linarith
      rw [hmax]
      change (2 * RC - d) * d = d * (2 * RC - d)
      ring
    linarith
  have hdiff_sq : (RC - d) ^ 2 ≤ RC ^ 2 - δ ^ 2 := by nlinarith
  have hsqrt : RC - d ≤ Real.sqrt (RC ^ 2 - δ ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hdiff_sq
    rwa [Real.sqrt_sq (sub_nonneg.mpr hd_le)] at h1
  dsimp [deltaOne, d, xC, RC]
  linarith

/-- **Repaired Corollary 1 (Neighborhood form)**:
At capture time `tCapture`, `xE tCapture ∈ Metric.cthickening (δ - deltaOne ν xE₀ xP₀ δ)
(apDisk ν xE₀ xP₀)`. -/
theorem corollary_capture_neighborhood_repaired {ν δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hδ : 0 < δ) {xE₀ xP₀ : E} {xE xP : ℝ → E} {tCapture : ℝ}
    (hcap : xP tCapture = xE tCapture)
    (hV : δ ^ 2 ≤ lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
      (xE tCapture) (xP tCapture)) :
    xE tCapture ∈
      Metric.cthickening (δ - deltaOne ν xE₀ xP₀ δ) (apDisk ν xE₀ xP₀) := by
  let xC := captureCenter ν xE₀ xP₀
  let RC := captureRadius ν xE₀ xP₀ δ
  have hRa : apRadius ν (xE tCapture) (xP tCapture) = 0 := by rw [hcap, apRadius_self]
  have hd_eq : dMin ν xC RC (xE tCapture) (xP tCapture) = RC - dist (xE tCapture) xC := by
    rw [dMin_def, hRa, zero_add, centerShift_def, apCenter_def, hcap]
    have hsum : apAlpha ν - apBeta ν = 1 := apAlpha_sub_apBeta hν₀ hν₁
    have hmod : apAlpha ν • xE tCapture - apBeta ν • xE tCapture = xE tCapture := by
      rw [← sub_smul, hsum, one_smul]
    rw [hmod, dist_eq_norm]
  have hd_le : dMin ν xC RC (xE tCapture) (xP tCapture) ≤ RC := by
    rw [hd_eq]; linarith [dist_nonneg (x := xE tCapture) (y := xC)]
  have hclear := corollary_capture_clearance hν₀ hν₁ hcap hV hd_le
  have hdist_le : dist (xE tCapture) xC ≤ RC - deltaOne ν xE₀ xP₀ δ := by
    rw [hd_eq] at hclear
    linarith
  have hR0_nn : 0 ≤ apRadius ν xE₀ xP₀ := apRadius_nonneg hν₀ hν₁ xE₀ xP₀
  have hδ1_le : deltaOne ν xE₀ xP₀ δ ≤ δ := by
    have hR_ge : δ ≤ RC := by dsimp [RC]; rw [captureRadius_def]; linarith
    have hsq : (RC - δ) ^ 2 ≤ RC ^ 2 - δ ^ 2 := by nlinarith
    have hsq2 : RC - δ ≤ Real.sqrt (RC ^ 2 - δ ^ 2) := by
      rw [← Real.sqrt_sq (sub_nonneg.mpr hR_ge)]
      exact Real.sqrt_le_sqrt hsq
    dsimp [deltaOne, RC]; linarith
  have hthick_rad : 0 ≤ δ - deltaOne ν xE₀ xP₀ δ := sub_nonneg.mpr hδ1_le
  by_cases hinside : dist (xE tCapture) xC ≤ apRadius ν xE₀ xP₀
  · have hmem : xE tCapture ∈ apDisk ν xE₀ xP₀ := by
      rw [mem_apDisk_iff]
      simpa only [xC, captureCenter_def, dist_eq_norm] using hinside
    exact Metric.mem_cthickening_of_dist_le (xE tCapture) (xE tCapture) _ _ hmem
      (by simpa [dist_self] using hthick_rad)
  · push Not at hinside
    have hpos_dist : 0 < dist (xE tCapture) xC := lt_of_le_of_lt hR0_nn hinside
    let w : E := xC + (apRadius ν xE₀ xP₀ / dist (xE tCapture) xC) • (xE tCapture - xC)
    have hw_mem : w ∈ apDisk ν xE₀ xP₀ := by
      rw [mem_apDisk_iff, ← dist_eq_norm]
      change dist w xC ≤ apRadius ν xE₀ xP₀
      rw [dist_eq_norm, show w - xC =
        (apRadius ν xE₀ xP₀ / dist (xE tCapture) xC) • (xE tCapture - xC) by dsimp [w]; module,
        norm_smul_of_nonneg (div_nonneg hR0_nn hpos_dist.le), ← dist_eq_norm,
        div_mul_cancel₀ _ hpos_dist.ne']
    have hxw_dist : dist (xE tCapture) w = dist (xE tCapture) xC - apRadius ν xE₀ xP₀ := by
      rw [dist_eq_norm, show xE tCapture - w =
        (1 - apRadius ν xE₀ xP₀ / dist (xE tCapture) xC) • (xE tCapture - xC) by dsimp [w]; module]
      have hcoef : 0 ≤ 1 - apRadius ν xE₀ xP₀ / dist (xE tCapture) xC := by
        rw [sub_nonneg, div_le_one hpos_dist]; exact hinside.le
      rw [norm_smul_of_nonneg hcoef, ← dist_eq_norm, sub_mul, one_mul,
        div_mul_cancel₀ _ hpos_dist.ne']
    have hle_rad : dist (xE tCapture) w ≤ δ - deltaOne ν xE₀ xP₀ δ := by
      rw [hxw_dist]
      dsimp [RC] at hdist_le
      rw [captureRadius_def] at hdist_le
      linarith
    exact Metric.mem_cthickening_of_dist_le (xE tCapture) w _ _ hw_mem hle_rad

/-- **Lemma 1 (End-to-end closed-loop form)**:
For any `ν`-simple-motion evader curve (`ν ∈ (0, 1)`, `xE₀ ≠ xP₀`, `δ > 0`), the closed-loop
pursuit strategy captures at `tCapture` with strictly smaller agent distance `‖xE t - xP t‖ <
‖xE₀ - xP₀‖` for all `t ∈ (t₀, tCapture]`. -/
theorem lemma_distance_strictly_decreasing_of_pursuit [CompleteSpace E] {ν t₀ δ : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hδ : 0 < δ) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀)
    {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      ∀ t ∈ Ioc t₀ tCapture, ‖xE t - xP t‖ < ‖xE₀ - xP₀‖ := by
  obtain ⟨tCapture, xP, hsol, _, hinv, hlyap, _⟩ :=
    theorem_pursuer_strategy hν₀ hν₁ hδ hne hxE
  exact ⟨tCapture, xP, hsol, fun _ ht ↦
    lemma_distance_strictly_decreasing hν₀ hν₁ hδ hne hlyap hinv ht⟩

/-- **Repaired Corollary 1 (End-to-end closed-loop form)**:
For any `ν`-simple-motion evader curve (`ν ∈ (0, 1)`, `xE₀ ≠ xP₀`, `δ > 0`), the closed-loop
pursuit strategy captures at `xE tCapture` inside `Metric.cthickening (δ - deltaOne ν xE₀ xP₀ δ)
(apDisk ν xE₀ xP₀)`. -/
theorem corollary_capture_neighborhood_of_pursuit [CompleteSpace E] {ν t₀ δ : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hδ : 0 < δ) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀)
    {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      xE tCapture ∈ Metric.cthickening (δ - deltaOne ν xE₀ xP₀ δ) (apDisk ν xE₀ xP₀) := by
  obtain ⟨tCapture, xP, hsol, _, _, hlyap, _⟩ :=
    theorem_pursuer_strategy hν₀ hν₁ hδ hne hxE
  have hV_cap := hlyap tCapture ⟨hsol.le_capture, le_rfl⟩
  have hexp_ge : 1 ≤ Real.exp (ν * (tCapture - t₀) /
      ((1 + ν) * captureRadius ν xE₀ xP₀ δ)) := by
    rw [Real.one_le_exp_iff]
    have hRC_pos := captureRadius_pos hν₀.le hν₁ xE₀ xP₀ hδ
    have ht0 := hsol.le_capture
    positivity
  have hδ_V : δ ^ 2 ≤ lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
      (xE tCapture) (xP tCapture) := by
    calc δ ^ 2 = δ ^ 2 * 1 := (mul_one _).symm
      _ ≤ δ ^ 2 * Real.exp (ν * (tCapture - t₀) /
            ((1 + ν) * captureRadius ν xE₀ xP₀ δ)) :=
          mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg δ)
      _ ≤ _ := hV_cap
  exact ⟨tCapture, xP, hsol,
    corollary_capture_neighborhood_repaired hν₀.le hν₁ hδ hsol.capture hδ_V⟩

/-! ### 5. Explicit Planar Counterexample for Corollary 1 (Erratum Witness) -/

section CorollaryOneCounterexample

/-- Explicit 2D planar evader trajectory moving straight north at speed `ν = 1 / 2`
from `(1, 0)`. -/
def ceEvader (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, t / 2]

theorem ceEvader_apply_0 (t : ℝ) : ceEvader t 0 = 1 := rfl
theorem ceEvader_apply_1 (t : ℝ) : ceEvader t 1 = t / 2 := rfl

theorem ceEvader_sub_norm (s t : ℝ) :
    ‖ceEvader t - ceEvader s‖ = (1 / 2 : ℝ) * |t - s| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 2, ‖(ceEvader t - ceEvader s) i‖ ^ 2) =
      ((t - s) / 2) ^ 2 := by
    rw [Fin.sum_univ_two]
    simp [ceEvader]
    ring
  rw [hsum, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

theorem ceEvader_isSimpleMotion :
    IsSimpleMotionCurve (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 (1 / 2) ceEvader := by
  refine ⟨by ext i; fin_cases i <;> simp [ceEvader], fun s _ t _ ↦ ?_⟩
  rw [ceEvader_sub_norm]

/-- **Erratum Witness for Corollary 1** (`Sections/Main_result.tex`):
For the explicit planar instance `ν = 1/2`, `t₀ = 0`, `xE₀ = (1, 0)`, `xP₀ = (0, 0)`, `δ = 1/1000`,
and constant-velocity evader `xE(t) = (1, t/2)` (which satisfies every standing assumption of
Theorem 1), any closed-loop pursuit trajectory `(xP, tCapture)` solving Theorem 1 captures at a
point `xE tCapture` that lies strictly *outside* the closed `δ₁`-neighborhood of the initial
Apollonius disk `A(t₀)` (`xE tCapture ∉ Metric.cthickening (deltaOne (1/2) xE₀ xP₀ (1/1000))
(apDisk (1/2) xE₀ xP₀)`), whereas it *does* lie inside the repaired `(δ - δ₁)`-neighborhood. -/
theorem erratum_corollary_one_counterexample :
    let ν : ℝ := 1 / 2
    let δ : ℝ := 1 / 1000
    let xE₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let xP₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    xE₀ ≠ xP₀ ∧ 0 < ν ∧ ν < 1 ∧ 0 < δ ∧
    IsSimpleMotionCurve xE₀ 0 ν ceEvader ∧
    (∃ tCapture : ℝ, ∃ xP : ℝ → EuclideanSpace ℝ (Fin 2),
      IsClosedLoopPursuitSol ν 0 δ xE₀ xP₀ ceEvader xP tCapture) ∧
    ∀ tCapture : ℝ, ∀ xP : ℝ → EuclideanSpace ℝ (Fin 2),
      IsClosedLoopPursuitSol ν 0 δ xE₀ xP₀ ceEvader xP tCapture →
      ceEvader tCapture ∉ Metric.cthickening (deltaOne ν xE₀ xP₀ δ) (apDisk ν xE₀ xP₀) ∧
      ceEvader tCapture ∈ Metric.cthickening (δ - deltaOne ν xE₀ xP₀ δ) (apDisk ν xE₀ xP₀) := by
  intro ν δ xE₀ xP₀
  have hν₀ : 0 < ν := by norm_num [ν]
  have hν₁ : ν < 1 := by norm_num [ν]
  have hδ : 0 < δ := by norm_num [δ]
  have hne : xE₀ ≠ xP₀ := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [xE₀, xP₀] at this
  have hxE := ceEvader_isSimpleMotion
  obtain ⟨tCap₀, xP₀_sol, hsol₀, _, _, _, _⟩ :=
    theorem_pursuer_strategy hν₀ hν₁ hδ hne hxE
  refine ⟨hne, hν₀, hν₁, hδ, hxE, ⟨tCap₀, xP₀_sol, hsol₀⟩, fun tCapture xP hsol ↦ ?_⟩
  constructor
  · have hnorm0 : ‖xE₀ - xP₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [xE₀, xP₀]
    have hα_val : apAlpha ν = 4 / 3 := by
      rw [apAlpha_def]
      norm_num [ν]
    have hγ_val : apGamma ν = 2 / 3 := by
      rw [apGamma_def, hα_val]
      norm_num [ν]
    have hRC_eq : captureRadius ν xE₀ xP₀ δ = 2003 / 3000 := by
      rw [captureRadius_def, apRadius_def, hnorm0, hγ_val]
      norm_num [ν, δ]
    have hδ1_lt : deltaOne ν xE₀ xP₀ δ < 1 / 1000000 := by
      rw [deltaOne_def, hRC_eq]
      have hsq : (2003 / 3000 - 1 / 1000000 : ℝ) ^ 2 < (2003 / 3000 : ℝ) ^ 2 - δ ^ 2 := by
        dsimp [δ]; norm_num
      have hlt_sqrt : (2003 / 3000 - 1 / 1000000 : ℝ) <
          Real.sqrt ((2003 / 3000 : ℝ) ^ 2 - δ ^ 2) :=
        Real.lt_sqrt_of_sq_lt hsq
      linarith
    have hxC_eq : captureCenter ν xE₀ xP₀ = !₂[4 / 3, 0] := by
      ext i
      rw [captureCenter_def, apCenter_def, hα_val, show apBeta ν = 1 / 3 by
        rw [apBeta_def, hα_val]; norm_num [ν]]
      fin_cases i <;> simp [xE₀, xP₀]
    have hR0_eq : apRadius ν xE₀ xP₀ = 2 / 3 := by
      rw [apRadius_def, hnorm0, hγ_val]
      norm_num
    have ht_ge_t1 : (1 / 10000 : ℝ) ≤ tCapture := by
      have hcoord : |(xP tCapture - xP₀) 0| ≤ ‖xP tCapture - xP₀‖ :=
        PiLp.norm_apply_le (xP tCapture - xP₀) 0
      have h1 : 1 ≤ ‖xP tCapture - xP₀‖ := by
        have h0eq : (xP tCapture - xP₀) 0 = 1 := by
          rw [PiLp.sub_apply, hsol.capture]
          simp [ceEvader, xP₀]
        rwa [h0eq, abs_one] at hcoord
      have h2 : ‖xP tCapture - xP 0‖ ≤ 1 * |tCapture - 0| :=
        hsol.simpleMotion.norm_sub_le le_rfl hsol.le_capture
      rw [hsol.apply_init, sub_zero, abs_of_nonneg hsol.le_capture, one_mul] at h2
      linarith
    let t1 : ℝ := 1 / 10000
    have ht1_pos : 0 < t1 := by norm_num [t1]
    have ht1_le : t1 ≤ tCapture := ht_ge_t1
    have h_vP_ub : ∀ t ∈ Ico 0 t1,
        pursuitFeedbackLaw ν xE₀ xP₀ δ (ceEvader t) (xP t) 1 ≤ 1 / 16 := by
      intro t ht
      have h_xP_norm : ‖xP t‖ ≤ t1 := by
        have h1 := hsol.simpleMotion.norm_sub_le le_rfl ht.1
        rw [hsol.apply_init, sub_zero, abs_of_nonneg ht.1, one_mul,
          show xP₀ = 0 from by ext i; fin_cases i <;> rfl, sub_zero] at h1
        exact h1.trans ht.2.le
      have he_n : ‖ceEvader t - xE₀‖ ≤ (1 / 2 : ℝ) * t1 := by
        have hsub := ceEvader_sub_norm 0 t
        rw [show ceEvader 0 = xE₀ by ext i; fin_cases i <;> simp [ceEvader, xE₀],
          sub_zero, abs_of_nonneg ht.1] at hsub
        have htt1 : t ≤ t1 := ht.2.le
        rw [hsub]
        dsimp [t1] at htt1 ⊢
        linarith
      have hr_dist : ‖(ceEvader t - xP t) - !₂[1, 0]‖ ≤ (3 / 2 : ℝ) * t1 := by
        have hsplit : (ceEvader t - xP t) - !₂[1, 0] = (ceEvader t - xE₀) - xP t := by
          ext i; fin_cases i <;> simp [ceEvader, xE₀]
        have hsum_le : ‖ceEvader t - xE₀‖ + ‖xP t‖ ≤ (3 / 2 : ℝ) * t1 := by
          calc ‖ceEvader t - xE₀‖ + ‖xP t‖
              ≤ (1 / 2 : ℝ) * t1 + t1 := add_le_add he_n h_xP_norm
            _ = (3 / 2 : ℝ) * t1 := by ring
        rw [hsplit]
        exact (norm_sub_le _ _).trans hsum_le
      have hn1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        have hxE0_eq : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = xE₀ - xP₀ := by
          ext i; fin_cases i <;> simp [xE₀, xP₀]
        rw [hxE0_eq, hnorm0]
      have hr_lb : 19997 / 20000 ≤ ‖ceEvader t - xP t‖ := by
        have hrev := norm_sub_norm_le !₂[1, 0] (ceEvader t - xP t)
        rw [norm_sub_rev] at hr_dist
        dsimp [t1] at hr_dist
        linarith
      have hr_ub : ‖ceEvader t - xP t‖ ≤ 20003 / 20000 := by
        have hrev := norm_sub_norm_le (ceEvader t - xP t) !₂[1, 0]
        dsimp [t1] at hr_dist
        linarith
      have hr_0_lb : 1 - t1 ≤ (ceEvader t - xP t) 0 := by
        have h0 : |(xP t) 0| ≤ ‖xP t‖ := PiLp.norm_apply_le (xP t) 0
        have habs := (abs_le.mp (h0.trans h_xP_norm)).2
        have hsub0 : (ceEvader t - xP t) 0 = 1 - (xP t) 0 := rfl
        linarith
      have hr_1_abs : |(ceEvader t - xP t) 1| ≤ (3 / 2 : ℝ) * t1 := by
        have h0 : |(xP t) 1| ≤ ‖xP t‖ := PiLp.norm_apply_le (xP t) 1
        have habs := abs_le.mp (h0.trans h_xP_norm)
        have hsub1 : (ceEvader t - xP t) 1 = t / 2 - (xP t) 1 := rfl
        have ht0 : 0 ≤ t := ht.1
        have htt1 : t ≤ t1 := ht.2.le
        rw [hsub1, abs_le]
        dsimp [t1] at habs htt1 ⊢
        constructor <;> linarith [habs.1, habs.2]
      have hy_ub : ‖centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t)‖ ≤ t1 := by
        have hsplit : centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) =
            apAlpha ν • (ceEvader t - xE₀) - apBeta ν • (xP t - xP₀) := by
          rw [centerShift_def, apCenter_def, captureCenter_def, apCenter_def]
          module
        have hβ : apBeta ν = 1 / 3 := by rw [apBeta_def, hα_val]; norm_num [ν]
        rw [hsplit, hα_val, hβ, show xP₀ = 0 by ext i; fin_cases i <;> rfl, sub_zero]
        calc ‖(4 / 3 : ℝ) • (ceEvader t - xE₀) - (1 / 3 : ℝ) • xP t‖
            ≤ ‖(4 / 3 : ℝ) • (ceEvader t - xE₀)‖ + ‖(1 / 3 : ℝ) • xP t‖ := norm_sub_le _ _
          _ = (4 / 3) * ‖ceEvader t - xE₀‖ + (1 / 3) * ‖xP t‖ := by
              rw [norm_smul_of_nonneg (by norm_num), norm_smul_of_nonneg (by norm_num)]
          _ ≤ (4 / 3) * ((1 / 2) * t1) + (1 / 3) * t1 := by gcongr
          _ = t1 := by ring
      have hy0_abs : |centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 0| ≤ t1 :=
        (PiLp.norm_apply_le _ 0).trans hy_ub
      have hy1_abs : |centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 1| ≤ t1 :=
        (PiLp.norm_apply_le _ 1).trans hy_ub
      have hRC_diff_lb : 9 / 10000 ≤
          captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t) := by
        rw [hRC_eq, apRadius_def, hγ_val]
        linarith
      have hRC_diff_ub :
          captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t) ≤ 11 / 10000 := by
        rw [hRC_eq, apRadius_def, hγ_val]
        linarith
      let z := zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
        (ceEvader t) (xP t)
      have hz0_lb : 1 / 1200 ≤ z 0 := by
        have hz0_eq : z 0 =
            (captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
              (‖ceEvader t - xP t‖⁻¹ * (ceEvader t - xP t) 0) +
            ν * centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 0 := rfl
        have hrh0 : (1 - t1) / (20003 / 20000) ≤
            ‖ceEvader t - xP t‖⁻¹ * (ceEvader t - xP t) 0 := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have h1 : (1 - t1) / (20003 / 20000) * ‖ceEvader t - xP t‖ ≤ 1 - t1 := by
            have hmul : (1 - t1) / (20003 / 20000) * ‖ceEvader t - xP t‖ ≤
                (1 - t1) / (20003 / 20000) * (20003 / 20000) := by
              gcongr
            have hcancel : (1 - t1) / (20003 / 20000) * (20003 / 20000) = 1 - t1 := by field_simp
            linarith
          exact h1.trans hr_0_lb
        have hy0_ge : -(t1) ≤ centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 0 :=
          (abs_le.mp hy0_abs).1
        have hterm1 : (9 / 10000) * ((1 - 1 / 10000) / (20003 / 20000)) ≤
            (captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
              (‖ceEvader t - xP t‖⁻¹ * ((ceEvader t) 0 - (xP t) 0)) := by
          change (9 / 10000) * ((1 - t1) / (20003 / 20000)) ≤
            (captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
              (‖ceEvader t - xP t‖⁻¹ * (ceEvader t - xP t) 0)
          exact mul_le_mul hRC_diff_lb hrh0 (by dsimp [t1]; norm_num) (by linarith)
        have hy0_scaled : -(1 / 20000 : ℝ) ≤
            ν * centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 0 := by
          dsimp [ν, t1] at hy0_ge ⊢; linarith
        rw [hz0_eq]
        change 1 / 1200 ≤ (captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
            (‖ceEvader t - xP t‖⁻¹ * ((ceEvader t) 0 - (xP t) 0)) +
            ν * centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 0
        linarith
      have hz1_ub : z 1 ≤ 1 / 19200 := by
        have hz1_eq : z 1 =
            (captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
              (‖ceEvader t - xP t‖⁻¹ * (ceEvader t - xP t) 1) +
            ν * centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 1 := rfl
        have hrh1 : |‖ceEvader t - xP t‖⁻¹ * (ceEvader t - xP t) 1| ≤
            ((3 / 2 : ℝ) * (1 / 10000)) / (19997 / 20000) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), inv_mul_eq_div]
          exact div_le_div₀ (by positivity) hr_1_abs (by positivity) hr_lb
        have hy1_le : centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 1 ≤ t1 :=
          (abs_le.mp hy1_abs).2
        have hRC_diff_pos : 0 ≤ captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t) := by
          linarith
        have h_abs_term1 :
            |(captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
              (‖ceEvader t - xP t‖⁻¹ * ((ceEvader t) 1 - (xP t) 1))| ≤
              (11 / 10000) * (((3 / 2 : ℝ) * (1 / 10000)) / (19997 / 20000)) := by
          rw [abs_mul, abs_of_nonneg hRC_diff_pos]
          exact mul_le_mul hRC_diff_ub hrh1 (abs_nonneg _) (by norm_num)
        have hterm1 : (captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
            (‖ceEvader t - xP t‖⁻¹ * ((ceEvader t) 1 - (xP t) 1)) ≤
            (11 / 10000) * (((3 / 2 : ℝ) * (1 / 10000)) / (19997 / 20000)) :=
          (le_abs_self _).trans h_abs_term1
        have hy1_scaled : ν * centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 1 ≤
            1 / 20000 := by
          dsimp [ν, t1] at hy1_le ⊢; linarith
        rw [hz1_eq]
        change (captureRadius ν xE₀ xP₀ δ - apRadius ν (ceEvader t) (xP t)) *
            (‖ceEvader t - xP t‖⁻¹ * ((ceEvader t) 1 - (xP t) 1)) +
            ν * centerShift ν (captureCenter ν xE₀ xP₀) (ceEvader t) (xP t) 1 ≤ 1 / 19200
        linarith
      have hz_norm_lb : 1 / 1200 ≤ ‖z‖ :=
        hz0_lb.trans ((le_abs_self (z 0)).trans (PiLp.norm_apply_le z 0))
      rw [pursuitFeedbackLaw_def, unitVec_def, PiLp.smul_apply, smul_eq_mul]
      have hz_inv : ‖z‖⁻¹ ≤ 1200 := by
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
        linarith
      calc ‖z‖⁻¹ * z 1 ≤ ‖z‖⁻¹ * (1 / 19200) := mul_le_mul_of_nonneg_left hz1_ub (by positivity)
        _ ≤ 1200 * (1 / 19200) := by gcongr
        _ = 1 / 16 := by norm_num
    let u : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 3 / 2, 1 / 2]
    have hu_norm : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : ‖u 0‖ ^ 2 = 3 / 4 := by
        change ‖Real.sqrt 3 / 2‖ ^ 2 = 3 / 4
        rw [Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h1 : ‖u 1‖ ^ 2 = 1 / 4 := by
        change ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4
        norm_num
      rw [h0, h1]
      norm_num
    have hu0_ub : u 0 < 7 / 8 := by
      have h3 : Real.sqrt 3 < 7 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      change Real.sqrt 3 / 2 < 7 / 8
      linarith
    have h_inner_seg1 : ⟪xP t1, u⟫ ≤ (29 / 32 : ℝ) * t1 := by
      have hcont : ContinuousOn (fun t ↦ ⟪xP t, u⟫) (Icc 0 t1) := by
        have hxP_cont : ContinuousOn xP (Icc 0 t1) :=
          hsol.continuousOn.mono fun s hs ↦ hs.1
        exact hxP_cont.inner continuousOn_const
      have hderiv : ∀ t ∈ Ico 0 t1,
          HasDerivWithinAt (fun s ↦ ⟪xP s, u⟫)
            ⟪pursuitFeedbackLaw ν xE₀ xP₀ δ (ceEvader t) (xP t), u⟫ (Ici t) t := fun t ht ↦ by
        have ht_ico : t ∈ Ico 0 tCapture := ⟨ht.1, ht.2.trans_le ht1_le⟩
        have hx := hsol.hasDerivWithinAt_Ici ht_ico
        have hdot := ((innerSL ℝ u).hasFDerivAt.comp_hasDerivWithinAt t hx)
        rw [real_inner_comm]
        exact hdot.congr (fun s _ ↦ by
          change ⟪xP s, u⟫ = (innerSL ℝ u) (xP s)
          rw [innerSL_apply_apply, real_inner_comm]) (by
          change ⟪xP t, u⟫ = (innerSL ℝ u) (xP t)
          rw [innerSL_apply_apply, real_inner_comm])
      have hbound : ∀ t ∈ Ico 0 t1,
          ⟪pursuitFeedbackLaw ν xE₀ xP₀ δ (ceEvader t) (xP t), u⟫ ≤ 29 / 32 := fun t ht ↦ by
        set vP := pursuitFeedbackLaw ν xE₀ xP₀ δ (ceEvader t) (xP t)
        have hv0 : vP 0 ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le vP 0).trans
          (norm_pursuitFeedbackLaw_le_one _ _ _ _ _ _))
        have hv1 : vP 1 ≤ 1 / 16 := h_vP_ub t ht
        have hexp : ⟪vP, u⟫ = vP 0 * u 0 + vP 1 * u 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          simp [mul_comm]
        rw [hexp]
        have hu0_nn : 0 ≤ u 0 := by change 0 ≤ Real.sqrt 3 / 2; positivity
        have hu1_eq : u 1 = 1 / 2 := rfl
        rw [hu1_eq]
        nlinarith [hu0_ub]
      have hB : ∀ t, HasDerivAt (fun s : ℝ ↦ (29 / 32 : ℝ) * s) (29 / 32) t := fun t ↦ by
        simpa using (hasDerivAt_id t).const_mul (29 / 32 : ℝ)
      have h0 : ⟪xP 0, u⟫ ≤ (29 / 32 : ℝ) * 0 := by
        rw [hsol.apply_init]
        have hzero : (xP₀ : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
        simp [hzero]
      have hmv := image_le_of_deriv_right_le_deriv_boundary hcont hderiv h0
        (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hB t).hasDerivWithinAt) hbound ⟨ht1_pos.le, le_rfl⟩
      exact hmv
    have h_inner_seg2 : ⟪xP tCapture - xP t1, u⟫ ≤ tCapture - t1 := by
      have hcs : ⟪xP tCapture - xP t1, u⟫ ≤ ‖xP tCapture - xP t1‖ * ‖u‖ :=
        real_inner_le_norm _ _
      have hnorm := hsol.simpleMotion.norm_sub_le ht1_pos.le hsol.le_capture
      rw [hu_norm, mul_one] at hcs
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht1_le)] at hnorm
      linarith
    have h_inner_cap : ⟪xP tCapture, u⟫ ≤ tCapture - (3 / 32 : ℝ) * t1 := by
      have hsum : ⟪xP tCapture, u⟫ = ⟪xP t1, u⟫ + ⟪xP tCapture - xP t1, u⟫ := by
        rw [← inner_add_left, add_sub_cancel]
      have hadd := add_le_add h_inner_seg1 h_inner_seg2
      rw [← hsum] at hadd
      calc ⟪xP tCapture, u⟫ ≤ 29 / 32 * t1 + (tCapture - t1) := hadd
        _ = tCapture - (3 / 32 : ℝ) * t1 := by ring
    have h_inner_eq : ⟪xP tCapture, u⟫ = Real.sqrt 3 / 2 + tCapture / 4 := by
      rw [hsol.capture, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [ceEvader, u]
      ring
    have ht_lb : (2 / 3 : ℝ) * Real.sqrt 3 + 1 / 80000 ≤ tCapture := by
      have h34 : (3 / 4 : ℝ) * tCapture ≥ Real.sqrt 3 / 2 + (3 / 32 : ℝ) * t1 := by linarith
      dsimp [t1] at h34
      linarith
    have hsq_dist :
        (2 / 3 + 1 / 1000000 : ℝ) ^ 2 < dist (ceEvader tCapture) (apCenter ν xE₀ xP₀) ^ 2 := by
      have hapC : apCenter ν xE₀ xP₀ = !₂[4 / 3, 0] := by
        rw [← captureCenter_def]; exact hxC_eq
      have hdist_sq :
          dist (ceEvader tCapture) (apCenter ν xE₀ xP₀) ^ 2 = 1 / 9 + tCapture ^ 2 / 4 := by
        rw [hapC, dist_eq_norm, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
        simp only [PiLp.sub_apply, ceEvader_apply_0, ceEvader_apply_1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, Real.norm_eq_abs, sq_abs]
        ring
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h_sqrt3_gt1 : 1 < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsq_t : ((2 / 3 : ℝ) * Real.sqrt 3 + 1 / 80000) ^ 2 ≤ tCapture ^ 2 := by
        nlinarith [ht_lb]
      have h_expand : ((2 / 3 : ℝ) * Real.sqrt 3 + 1 / 80000) ^ 2 / 4 =
          1 / 3 + (1 / 240000 : ℝ) * Real.sqrt 3 + (1 / 4) * (1 / 80000) ^ 2 := by
        calc ((2 / 3 : ℝ) * Real.sqrt 3 + 1 / 80000) ^ 2 / 4
            = (4 / 9 * (Real.sqrt 3 ^ 2) + 1 / 60000 * Real.sqrt 3 + (1 / 80000) ^ 2) / 4 := by
              ring
          _ = (4 / 9 * 3 + 1 / 60000 * Real.sqrt 3 + (1 / 80000) ^ 2) / 4 := by rw [hs3_sq]
          _ = 1 / 3 + (1 / 240000 : ℝ) * Real.sqrt 3 + (1 / 4) * (1 / 80000) ^ 2 := by ring
      have h_rhs : (2 / 3 + 1 / 1000000 : ℝ) ^ 2 <
          1 / 9 + ((2 / 3 : ℝ) * Real.sqrt 3 + 1 / 80000) ^ 2 / 4 := by
        rw [h_expand]
        linarith [h_sqrt3_gt1]
      rw [hdist_sq]
      linarith
    have hdist_gt : apRadius ν xE₀ xP₀ + deltaOne ν xE₀ xP₀ δ <
        dist (ceEvader tCapture) (apCenter ν xE₀ xP₀) := by
      have hlt : 2 / 3 + 1 / 1000000 < dist (ceEvader tCapture) (apCenter ν xE₀ xP₀) := by
        have hsqrt := Real.sqrt_lt_sqrt (by norm_num) hsq_dist
        rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq dist_nonneg] at hsqrt
      rw [hR0_eq]
      linarith
    intro hmem
    have hdist_le : dist (ceEvader tCapture) (apCenter ν xE₀ xP₀) ≤
        apRadius ν xE₀ xP₀ + deltaOne ν xE₀ xP₀ δ := by
      rw [Metric.mem_cthickening_iff] at hmem
      have hne_ap : (apDisk ν xE₀ xP₀).Nonempty := ⟨apCenter ν xE₀ xP₀, by
        rw [mem_apDisk_iff, sub_self, norm_zero]
        exact apRadius_nonneg hν₀.le hν₁ xE₀ xP₀⟩
      have h1 : Metric.infDist (ceEvader tCapture) (apDisk ν xE₀ xP₀) ≤
          deltaOne ν xE₀ xP₀ δ := by
        rw [Metric.infDist]
        have h_top : Metric.infEDist (ceEvader tCapture) (apDisk ν xE₀ xP₀) ≠ ⊤ :=
          Metric.infEDist_ne_top hne_ap
        exact ENNReal.toReal_le_of_le_ofReal (by
          have h0_pos := (deltaOne_pos_lt hν₀ hν₁ hne hδ).1
          exact h0_pos.le) hmem
      have h2 : dist (ceEvader tCapture) (apCenter ν xE₀ xP₀) ≤
          Metric.infDist (ceEvader tCapture) (apDisk ν xE₀ xP₀) + apRadius ν xE₀ xP₀ := by
        rw [Metric.infDist_eq_iInf]
        have hle_i : ∀ y : apDisk ν xE₀ xP₀,
            dist (ceEvader tCapture) (apCenter ν xE₀ xP₀) - apRadius ν xE₀ xP₀ ≤
              dist (ceEvader tCapture) y.1 := fun y ↦ by
          have hy_mem : dist y.1 (apCenter ν xE₀ xP₀) ≤ apRadius ν xE₀ xP₀ := by
            simpa [dist_eq_norm] using mem_apDisk_iff.mp y.2
          have htri := dist_triangle (ceEvader tCapture) y.1 (apCenter ν xE₀ xP₀)
          linarith
        let _ : Nonempty (apDisk ν xE₀ xP₀) := hne_ap.to_subtype
        have h_inf := le_ciInf hle_i
        linarith
      linarith
    linarith
  · have hlb := lyapV_exp_lower_bound_of_sol hν₀.le hν₁ hδ hsol.le_capture hxE.apply_init
      hsol.apply_init (fun _ _ hs ht ↦ hxE.norm_sub_le hs.1 ht.1)
      (hsol.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ by simpa only [pursuitFeedbackLaw_def] using hsol.hasDerivWithinAt_Ici hs)
      (fun s hs ↦ (hsol.ne_of_mem_Ico hs).symm)
    have hV_cap := hlb.2 tCapture ⟨hsol.le_capture, le_rfl⟩
    have hexp_ge : 1 ≤ Real.exp (ν * tCapture / ((1 + ν) * captureRadius ν xE₀ xP₀ δ)) := by
      rw [Real.one_le_exp_iff]
      have hRC_pos := captureRadius_pos hν₀.le hν₁ xE₀ xP₀ hδ
      have ht0 := hsol.le_capture
      positivity
    have hδ_V : δ ^ 2 ≤ lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)
        (ceEvader tCapture) (xP tCapture) := by
      calc δ ^ 2 = δ ^ 2 * 1 := (mul_one _).symm
        _ ≤ δ ^ 2 * Real.exp (ν * tCapture / ((1 + ν) * captureRadius ν xE₀ xP₀ δ)) :=
            mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg δ)
        _ ≤ _ := hV_cap
    exact corollary_capture_neighborhood_repaired hν₀.le hν₁ hδ hsol.capture hδ_V

end CorollaryOneCounterexample

end MainCorollaries

end Papers.arxiv_2111_09205

end

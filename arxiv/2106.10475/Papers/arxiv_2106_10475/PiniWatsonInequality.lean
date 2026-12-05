module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10475.PiniWatsonGreen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Unit-Ball Pini–Watson Mean-Value Inequalities for $H u \le 0$ and $H u < 0$

This module integrates the Pini–Watson Green derivative identity on $(0, 1)$ to deduce the
unit-ball supercaloric mean-value inequality $M_1(u)(0) \le u(0)$ for $C^2$ functions with
$H u \le 0$, together with its strict counterpart $M_1(u)(0) < u(0)$ when $H u < 0$ on
$\overline{\Omega_1(0)}$ (`arXiv:2106.10475v1`, Appendix B, lines 374–376).

## Main declarations

* `Papers.arxiv_2106_10475.piniWatsonAverage_one_zero_le_of_heatOp_nonpos`: if $1 \le N$, $\Omega$
  is open with $\overline{\Omega_1(0)} \subseteq \Omega$, $u \in C^2(\Omega)$, and $H u \le 0$ on
  $\overline{\Omega_1(0)}$, then $M_1(u)(0) \le u(0)$.
* `Papers.arxiv_2106_10475.piniWatsonAverage_one_zero_lt_of_heatOp_neg`: under the strict
  hypothesis $H u < 0$ on $\overline{\Omega_1(0)}$, $M_1(u)(0) < u(0)$.

## Source correspondence

* Appendix B (`dirichlet.tex`, lines 374–376): supercaloric mean-value inequality for $C^2$
  functions with $H u \le 0$ and its strict version for $H u < 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Interval

private def piniWatsonGreenErr {N : ℕ} (w : SpaceTime N → ℝ) (t : ℝ) : ℝ :=
  ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
    (TauCeti.heatKernel t η - (4 * Real.pi) ^ (-(N : ℝ) / 2) +
      (4 * Real.pi) ^ (-(N : ℝ) / 2) * piniWatsonLogKernel N t η) *
      heatOp w (η, -t)

private lemma continuousOn_piniWatsonGreenErr {N : ℕ} {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) :
    ContinuousOn (piniWatsonGreenErr w) (Ioo 0 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have h0 : piniWatsonGreenErr w = fun _ ↦ 0 := funext fun t ↦ by simp [piniWatsonGreenErr]
    rw [h0]
    exact continuousOn_const
  have hN : 1 ≤ N := hN_pos
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let R : ℝ → ℝ := piniWatsonRadius N
  let Rmax : ℝ := Real.sqrt (2 * (N : ℝ)) + 1
  have hHw_cont : Continuous (heatOp w) := continuous_heatOp_of_contDiff hw_cd
  obtain ⟨MH_raw, hMH_raw⟩ := hw_supp.isCompact.exists_bound_of_continuousOn hHw_cont.continuousOn
  let MH : ℝ := max MH_raw 0
  have hMH0 : 0 ≤ MH := le_max_right _ _
  have hHw_bound : ∀ z : SpaceTime N, |heatOp w z| ≤ MH := fun z ↦ by
    by_cases hz : z ∈ tsupport w
    · rw [← Real.norm_eq_abs]; exact (hMH_raw z hz).trans (le_max_left _ _)
    · rw [heatOp_eq_zero_of_notMem_tsupport hz, abs_zero]; exact hMH0
  let G : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t η ↦
    (TauCeti.heatKernel t η - c₀ + c₀ * piniWatsonLogKernel N t η) * heatOp w (η, -t)
  have heq_fn : piniWatsonGreenErr w = fun t : ℝ ↦ ∫ η : EuclideanSpace ℝ (Fin N),
      {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t}.indicator (G t) η := by
    ext t
    have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t) =
        {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t} := by
      ext y; simp [mem_ball, dist_zero_right]
    dsimp [piniWatsonGreenErr, G, c₀, R]
    rw [hball_eq, integral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]
  rw [heq_fn]
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  have ht₀_pos : 0 < t₀ := ht₀.1
  let a : ℝ := t₀ / 2
  let b : ℝ := (t₀ + 1) / 2
  have ha0 : 0 < a := half_pos ht₀_pos
  have ha1 : a < 1 := by dsimp [a]; linarith [ht₀.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [ht₀.2]
  have hab : t₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith [ht₀_pos], by dsimp [b]; linarith [ht₀.2]⟩
  have hR_contAt : ContinuousAt R t₀ := by
    rw [show R = fun s ↦ Real.sqrt (2 * (N : ℝ) * s * Real.log (1 / s))
      from funext (piniWatsonRadius_apply N)]
    exact Real.continuous_sqrt.continuousAt.comp
      ((continuous_const.mul continuous_id).continuousAt.mul
        ((continuousAt_const.div continuousAt_id ht₀_pos.ne').log
          (one_div_pos.mpr ht₀_pos).ne'))
  let B : ℝ :=
    ((4 * π * a) ^ (-(N : ℝ) / 2) + c₀ +
      c₀ * (Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a|)) * MH
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine continuousAt_of_dominated (μ := volume)
    (bound := (closedBall (0 : EuclideanSpace ℝ (Fin N)) Rmax).indicator (fun _ ↦ B)) ?_ ?_
    ((integrableOn_const (hs := measure_closedBall_lt_top.ne)
      (hC := ENNReal.coe_ne_top)).integrable_indicator measurableSet_closedBall) ?_
  · refine .of_forall fun t ↦ ?_
    have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t} :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have hcφ : Continuous (piniWatsonLogKernel N t) := by
      rw [show piniWatsonLogKernel N t = fun η : EuclideanSpace ℝ (Fin N) ↦
        ‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log t
        from funext (piniWatsonLogKernel_apply N t)]
      exact ((continuous_norm.pow 2).div_const (4 * t)).add continuous_const
    have hcG : Continuous (G t) :=
      ((((TauCeti.contDiff_heatKernel (k := 2) t).continuous.sub continuous_const).add
        (continuous_const.mul hcφ)).mul
        (hHw_cont.comp (continuous_id.prodMk continuous_const)))
    exact hcG.aestronglyMeasurable.indicator hmeas
  · filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
    have ht0 : 0 < t := ha0.trans ht.1
    have ht1 : t < 1 := ht.2.trans hb1
    refine .of_forall fun η ↦ ?_
    by_cases hη : ‖η‖ < R t
    · have hη_le : ‖η‖ ≤ Rmax :=
        hη.le.trans ((piniWatsonRadius_le ht0 ht1).trans (by dsimp [Rmax]; linarith))
      have hη_max : η ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) Rmax := by
        rwa [mem_closedBall, dist_zero_right]
      rw [indicator_of_mem hη, indicator_of_mem hη_max, Real.norm_eq_abs, abs_mul]
      have hK_le : |TauCeti.heatKernel t η| ≤ (4 * π * a) ^ (-(N : ℝ) / 2) := by
        rw [abs_of_pos (TauCeti.heatKernel_pos ht0 η)]
        calc TauCeti.heatKernel t η ≤ (4 * π * t) ^ (-(N : ℝ) / 2) := by
              simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le ht0 η
          _ ≤ (4 * π * a) ^ (-(N : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact ht.1.le)
                (div_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (Nat.cast_nonneg N)) (by positivity))
      have hφ_le : |piniWatsonLogKernel N t η| ≤
          Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a| := by
        rw [piniWatsonLogKernel_apply]
        have hlog_le : |Real.log t| ≤ |Real.log a| := by
          rw [abs_of_neg (Real.log_neg ht0 ht1), abs_of_neg (Real.log_neg ha0 ha1)]
          exact neg_le_neg (Real.log_le_log ha0 ht.1.le)
        calc |‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log t|
            ≤ |‖η‖ ^ 2 / (4 * t)| + |((N : ℝ) / 2) * Real.log t| := abs_add_le _ _
          _ = ‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * |Real.log t| := by
              rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity)]
          _ ≤ Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a| := by
              gcongr; exact ht.1.le
      have hker_le : |TauCeti.heatKernel t η - c₀ + c₀ * piniWatsonLogKernel N t η| ≤
          (4 * π * a) ^ (-(N : ℝ) / 2) + c₀ +
            c₀ * (Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a|) := by
        calc |TauCeti.heatKernel t η - c₀ + c₀ * piniWatsonLogKernel N t η|
            ≤ |TauCeti.heatKernel t η - c₀| + |c₀ * piniWatsonLogKernel N t η| := abs_add_le _ _
          _ ≤ (|TauCeti.heatKernel t η| + |c₀|) + c₀ * |piniWatsonLogKernel N t η| := by
              gcongr
              · exact abs_sub _ _
              · rw [abs_mul, abs_of_pos hc₀_pos]
          _ = |TauCeti.heatKernel t η| + c₀ + c₀ * |piniWatsonLogKernel N t η| := by
              rw [abs_of_pos hc₀_pos]
          _ ≤ _ := by gcongr
      exact mul_le_mul hker_le (hHw_bound _) (abs_nonneg _) (by positivity)
    · simp [hη, indicator_nonneg (fun _ _ ↦ hB0) η]
  · have hae_ne : ∀ᵐ η : EuclideanSpace ℝ (Fin N) ∂volume, ‖η‖ ≠ R t₀ := by
      rw [ae_iff]
      have hset : {η : EuclideanSpace ℝ (Fin N) | ¬‖η‖ ≠ R t₀} =
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (R t₀) := by
        ext η; simp
      rw [hset]
      exact Measure.addHaar_sphere volume 0 (R t₀)
    filter_upwards [hae_ne] with η hη_ne
    rcases lt_or_gt_of_ne hη_ne with hlt | hgt
    · have hev : (fun t : ℝ ↦ {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t}.indicator (G t) η)
          =ᶠ[𝓝 t₀] fun t ↦ G t η := by
        filter_upwards [hR_contAt.preimage_mem_nhds (Ioi_mem_nhds hlt)] with t ht
        simp [show ‖η‖ < R t from ht]
      have h4πt₀ : 4 * π * t₀ ≠ 0 := by positivity
      have h4t₀ : 4 * t₀ ≠ 0 := by positivity
      have hc1 : ContinuousAt (fun t : ℝ ↦ 4 * π * t) t₀ := continuousAt_const.mul continuousAt_id
      have hc2 : ContinuousAt (fun t : ℝ ↦ 4 * t) t₀ := continuousAt_const.mul continuousAt_id
      have hcK : ContinuousAt (fun t : ℝ ↦ TauCeti.heatKernel t η) t₀ := by
        rw [show (fun t : ℝ ↦ TauCeti.heatKernel t η) = fun t ↦
          (4 * π * t) ^ (-(N : ℝ) / 2) * Real.exp (-‖η‖ ^ 2 / (4 * t)) from
            (by ext t; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin])]
        exact (hc1.rpow continuousAt_const (Or.inl h4πt₀)).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div hc2 h4t₀))
      have hcφ : ContinuousAt (fun t : ℝ ↦ piniWatsonLogKernel N t η) t₀ := by
        rw [show (fun t : ℝ ↦ piniWatsonLogKernel N t η) = fun t ↦
          ‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log t from
            (by ext t; rw [piniWatsonLogKernel_apply])]
        exact (continuousAt_const.div hc2 h4t₀).add
          (continuousAt_const.mul (Real.continuousAt_log ht₀_pos.ne'))
      have hcHw : ContinuousAt (fun t : ℝ ↦ heatOp w (η, -t)) t₀ :=
        (hHw_cont.comp (continuous_const.prodMk continuous_neg)).continuousAt
      have hcG : ContinuousAt (fun t : ℝ ↦ G t η) t₀ :=
        (((hcK.sub continuousAt_const).add (continuousAt_const.mul hcφ)).mul hcHw)
      exact hcG.congr_of_eventuallyEq hev
    · have hev : (fun t : ℝ ↦ {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t}.indicator (G t) η)
          =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hR_contAt.preimage_mem_nhds (Iio_mem_nhds hgt)] with t ht
        simp [not_lt.mpr (le_of_lt ht)]
      exact continuousAt_const.congr_of_eventuallyEq hev

private lemma piniWatsonGreenErr_nonpos {N : ℕ} {w : SpaceTime N → ℝ}
    (hw_nonpos : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z ≤ 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    piniWatsonGreenErr w t ≤ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [piniWatsonGreenErr]
  have hN : 1 ≤ N := hN_pos
  refine setIntegral_nonpos measurableSet_ball fun η hη ↦ ?_
  have hker := kernel_combination_nonneg (N := N) ht.1 η
  have hmem : (η, -t) ∈ closure (piniWatsonBall 0 1) :=
    subset_closure ((mem_ball_piniWatsonRadius_iff hN ht.1 ht.2 η).mp hη)
  exact mul_nonpos_of_nonneg_of_nonpos hker (hw_nonpos _ hmem)

private lemma piniWatsonGreenErr_half_neg {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w)
    (hw_neg : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z < 0) :
    piniWatsonGreenErr w (1 / 2) < 0 := by
  let t₀ : ℝ := 1 / 2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [t₀], by norm_num [t₀]⟩
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let R₀ : ℝ := piniWatsonRadius N t₀
  have hR₀_pos : 0 < R₀ := piniWatsonRadius_pos hN ht₀.1 ht₀.2
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦
    -((TauCeti.heatKernel t₀ η - c₀ + c₀ * piniWatsonLogKernel N t₀ η) * heatOp w (η, -t₀))
  have hg_pos : ∀ η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀, 0 < g η := by
    intro η hη
    rw [mem_ball, dist_zero_right] at hη
    have hη_sq : ‖η‖ ^ 2 < 2 * (N : ℝ) * t₀ * Real.log (1 / t₀) := by
      calc ‖η‖ ^ 2 < R₀ ^ 2 := pow_lt_pow_left₀ hη (norm_nonneg η) two_ne_zero
        _ = 2 * (N : ℝ) * t₀ * Real.log (1 / t₀) := piniWatsonRadius_sq ht₀.1 ht₀.2
    let φ : ℝ := piniWatsonLogKernel N t₀ η
    have hφ_neg : φ < 0 := by
      rw [one_div, Real.log_inv] at hη_sq
      dsimp [φ]
      rw [piniWatsonLogKernel_apply]
      have ht₀_ne : t₀ ≠ 0 := ht₀.1.ne'
      have hdiv : ‖η‖ ^ 2 / (4 * t₀) < (2 * (N : ℝ) * t₀ * -Real.log t₀) / (4 * t₀) :=
        div_lt_div_of_pos_right hη_sq (by positivity)
      have heq : (2 * (N : ℝ) * t₀ * -Real.log t₀) / (4 * t₀) = -(((N : ℝ) / 2) * Real.log t₀) := by
        field_simp; ring
      linarith
    have hK_eq : TauCeti.heatKernel t₀ η = c₀ * Real.exp (-φ) := by
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      dsimp [c₀, φ]
      rw [piniWatsonLogKernel_apply, mul_rpow (by positivity) ht₀.1.le,
        show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring, Real.rpow_neg ht₀.1.le,
        Real.rpow_def_of_pos ht₀.1, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hker_pos : 0 < TauCeti.heatKernel t₀ η - c₀ + c₀ * φ := by
      rw [hK_eq, show c₀ * Real.exp (-φ) - c₀ + c₀ * φ = c₀ * (Real.exp (-φ) - (-φ + 1)) by ring]
      exact mul_pos hc₀_pos (sub_pos.mpr (Real.add_one_lt_exp (neg_pos.mpr hφ_neg).ne'))
    have hη_ball : η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t₀) := by
      rw [mem_ball, dist_zero_right]
      exact hη
    have hmem : (η, -t₀) ∈ closure (piniWatsonBall 0 1) :=
      subset_closure ((mem_ball_piniWatsonRadius_iff hN ht₀.1 ht₀.2 η).mp hη_ball)
    have hH_neg : heatOp w (η, -t₀) < 0 := hw_neg _ hmem
    dsimp [g, φ]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hker_pos hH_neg)
  have hg_cont : Continuous g := by
    have hcφ : Continuous (piniWatsonLogKernel N t₀) := by
      rw [show piniWatsonLogKernel N t₀ = fun η : EuclideanSpace ℝ (Fin N) ↦
        ‖η‖ ^ 2 / (4 * t₀) + ((N : ℝ) / 2) * Real.log t₀
        from funext (piniWatsonLogKernel_apply N t₀)]
      exact ((continuous_norm.pow 2).div_const (4 * t₀)).add continuous_const
    exact ((((TauCeti.contDiff_heatKernel (k := 2) t₀).continuous.sub continuous_const).add
      (continuous_const.mul hcφ)).mul
      ((continuous_heatOp_of_contDiff hw_cd).comp (continuous_id.prodMk continuous_const))).neg
  have hg_int : IntegrableOn g (Metric.ball 0 R₀) volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set
      ball_subset_closedBall
  have hsupp_pos : 0 < volume (Function.support g ∩ Metric.ball 0 R₀) := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀ ⊆
        Function.support g ∩ Metric.ball 0 R₀ := fun η hη ↦
      ⟨Function.mem_support.mpr (hg_pos η hη).ne', hη⟩
    exact lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hR₀_pos⟩)
      (measure_mono hsub)
  have hneg_pos : 0 < ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀, g η :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦
        (hg_pos η hη).le)
      hg_int).mpr hsupp_pos
  have heq_neg : -piniWatsonGreenErr w (1 / 2) =
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀, g η := by
    dsimp [piniWatsonGreenErr, g, t₀, c₀, R₀]
    rw [integral_neg]
  linarith

private lemma exists_piniWatsonBall_cutoff {N : ℕ} (hN : 1 ≤ N) {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hsub : closure (piniWatsonBall 0 1) ⊆ Ω) :
    ∃ w : SpaceTime N → ℝ, ContDiff ℝ 2 w ∧ HasCompactSupport w ∧
      (∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z = heatOp u z) ∧
      w 0 = u 0 ∧ piniWatsonAverage 1 w 0 = piniWatsonAverage 1 u 0 := by
  classical
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_supp, hψ_tsupp⟩ :=
    (isCompact_closure_piniWatsonBall hN 0 zero_lt_one).exists_contDiff_cutoff hΩ hsub
  refine ⟨fun z ↦ ψ z * u z, ?_, hψ_supp.mul_right, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact ((hψ_cd.of_le (by simp)).contDiffOn.mul hu_cd).contDiffAt (hΩ.mem_nhds hz)
    · have hnot_tsupp : z ∈ (tsupport ψ)ᶜ := fun h ↦ hz (hψ_tsupp h)
      have hev : (fun y ↦ ψ y * u y) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot_tsupp] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro z hz
    have hev : (fun y ↦ ψ y * u y) =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_interior.mem_nhds (hψ_one hz)] with y hy
      have h1 : ψ y = 1 := interior_subset hy
      rw [h1, one_mul]
    exact heatOp_congr_nhds hev
  · have h1 : ψ 0 = 1 := interior_subset (hψ_one (zero_mem_closure_piniWatsonBall_one hN))
    dsimp only
    rw [h1, one_mul]
  · simp only [piniWatsonAverage_apply]
    congr 1
    refine setIntegral_congr_fun (isOpen_piniWatsonBall 0 1).measurableSet fun z hz ↦ ?_
    have h1 : ψ z = 1 := interior_subset (hψ_one (subset_closure hz))
    rw [h1, one_mul]

private lemma tendsto_integral_piniWatsonAuxDeriv {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) :
    Tendsto (fun n : ℕ ↦
      ∫ t in (1 / ((n : ℝ) + 3))..(1 - 1 / ((n : ℝ) + 3)), piniWatsonAuxDeriv N w t)
      atTop (𝓝 (-piniWatsonAverage 1 w 0)) := by
  classical
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let R : ℝ → ℝ := piniWatsonRadius N
  obtain ⟨Mw, _, hw_bound⟩ := bound_of_continuous_hasCompactSupport hw_cd.continuous hw_supp
  have hF'_cont : ContinuousOn (piniWatsonAuxDeriv N w) (Ioo 0 1) :=
    continuousOn_piniWatsonAuxDeriv hN hw_cd hw_supp
  have hint_F'_Ioo : IntegrableOn (piniWatsonAuxDeriv N w) (Ioo (0 : ℝ) 1) volume := by
    have hmeas : AEStronglyMeasurable (piniWatsonAuxDeriv N w) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hF'_cont.aestronglyMeasurable measurableSet_Ioo
    have hint_W := integrableOn_watsonKernel_sub hN (0 : SpaceTime N) zero_lt_one
    simp only [zero_sub] at hint_W
    have h_abs_int : IntegrableOn (fun t : ℝ ↦
        c₀ * Mw * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t),
          (1 / 4) * (‖η‖ / t) ^ 2) (Ioo (0 : ℝ) 1) volume := by
      have hball_eq : IntegrableOn (fun t : ℝ ↦
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), (1 / 4) * (‖η‖ / t) ^ 2)
          (Ioo (0 : ℝ) 1) volume := by
        refine (integrableOn_ball_piniWatsonRadius hN hint_W).congr_fun ?_ measurableSet_Ioo
        intro t _
        refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
        rw [watsonKernel_apply]; simp
      exact hball_eq.const_mul (c₀ * Mw)
    refine h_abs_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    rw [piniWatsonAuxDeriv_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc₀_pos]
    dsimp [R]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc₀_pos.le
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    have hint1 : IntegrableOn (fun η : EuclideanSpace ℝ (Fin N) ↦
        w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2))
        (Metric.ball 0 (piniWatsonRadius N t)) volume :=
      ((hw_cd.continuous.comp (continuous_id.prodMk continuous_const)).mul
        (continuous_const.mul
          ((continuous_norm.div_const t).pow 2))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (piniWatsonRadius N t)) |>.mono_set ball_subset_closedBall
    have hint2 : IntegrableOn (fun η : EuclideanSpace ℝ (Fin N) ↦
        Mw * ((1 / 4) * (‖η‖ / t) ^ 2)) (Metric.ball 0 (piniWatsonRadius N t)) volume :=
      (continuous_const.mul (continuous_const.mul
        ((continuous_norm.div_const t).pow 2))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (piniWatsonRadius N t)) |>.mono_set ball_subset_closedBall
    calc ‖∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
            w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2)‖
        ≤ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
            ‖w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
            Mw * ((1 / 4) * (‖η‖ / t) ^ 2) := by
          refine setIntegral_mono_on hint1.norm hint2 measurableSet_ball fun η _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ (1 / 4) * (‖η‖ / t) ^ 2)]
          exact mul_le_mul_of_nonneg_right (hw_bound _) (by positivity)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt_half : ∀ n, ε n < 1 / 2 := fun n ↦ by
    dsimp [ε]
    exact one_div_lt_one_div_of_lt two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1mε_tendsto : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε_tendsto
  have heq : ∀ n : ℕ, (∫ t in ε n..(1 - ε n), piniWatsonAuxDeriv N w t) =
      ∫ t in Ioo (0 : ℝ) 1, (Ioo (ε n) (1 - ε n)).indicator (piniWatsonAuxDeriv N w) t := by
    intro n
    have hle : ε n ≤ 1 - ε n := by linarith [hε_lt_half n]
    have hsub_Ioo : Ioo (ε n) (1 - ε n) ⊆ Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨by linarith [ht.1, hε_pos n], by linarith [ht.2, hε_pos n]⟩
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_Ioo]
  rw [← integral_Ioo_piniWatsonAuxDeriv hN hw_cd hw_supp]
  change Tendsto (fun n : ℕ ↦ ∫ t in ε n..(1 - ε n), piniWatsonAuxDeriv N w t) atTop _
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖piniWatsonAuxDeriv N w t‖)
    (fun n ↦ (hint_F'_Ioo.aestronglyMeasurable.indicator measurableSet_Ioo))
    hint_F'_Ioo.norm
    (fun n ↦ Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t _ ↦ by
      rw [norm_indicator_eq_indicator_norm]
      by_cases ht_mem : t ∈ Ioo (ε n) (1 - ε n) <;> simp [ht_mem])
    (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t ht ↦ ?_)
  have h1 : ∀ᶠ n in atTop, ε n < t := hε_tendsto (Iio_mem_nhds ht.1)
  have h2 : ∀ᶠ n in atTop, t < 1 - ε n := h1mε_tendsto (Ioi_mem_nhds ht.2)
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.find (eventually_atTop.mp (h1.and h2))) ?_
  intro n hn
  have hboth : t ∈ Ioo (ε n) (1 - ε n) := Nat.find_spec (eventually_atTop.mp (h1.and h2)) n hn
  rw [indicator_of_mem hboth]

private lemma tendsto_piniWatsonAuxFunctional_diff {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) :
    Tendsto (fun n : ℕ ↦
      piniWatsonAuxFunctional N w (1 - 1 / ((n : ℝ) + 3)) -
        piniWatsonAuxFunctional N w (1 / ((n : ℝ) + 3)))
      atTop (𝓝 (-w 0)) := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1mε_tendsto : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε_tendsto
  have hε_gt0 : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto, .of_forall hε_pos⟩
  have h1mε_lt1 : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (nhdsWithin 1 (Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1mε_tendsto, .of_forall fun n ↦ sub_lt_self 1 (hε_pos n)⟩
  have hlim := ((tendsto_piniWatsonAuxFunctional_one hN hw_cd hw_supp).comp h1mε_lt1).sub
    ((tendsto_piniWatsonAuxFunctional_zero hN hw_cd hw_supp).comp hε_gt0)
  rw [zero_sub] at hlim
  exact hlim

private lemma integral_add_piniWatsonGreenErr {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) {c d : ℝ}
    (hc0 : 0 < c) (hcd : c ≤ d) (hd1 : d < 1) :
    ∫ t in c..d, (piniWatsonAuxDeriv N w t + piniWatsonGreenErr w t) =
      piniWatsonAuxFunctional N w d - piniWatsonAuxFunctional N w c := by
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (piniWatsonAuxFunctional N w)
      (piniWatsonAuxDeriv N w t + piniWatsonGreenErr w t) t :=
    fun _ ht ↦ hasDerivAt_piniWatsonAuxFunctional_general hN hw_cd hw_supp ht
  have hsub : Icc c d ⊆ Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨hc0.trans_le ht.1, ht.2.trans_lt hd1⟩
  have hcont : ContinuousOn (fun t ↦ piniWatsonAuxDeriv N w t + piniWatsonGreenErr w t) (Icc c d) :=
    ((continuousOn_piniWatsonAuxDeriv hN hw_cd hw_supp).add
      (continuousOn_piniWatsonGreenErr hw_cd hw_supp)).mono hsub
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
    (fun t ht ↦ (hF_deriv t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hF_deriv t (hsub (Ioo_subset_Icc_self ht)))
    (hcont.intervalIntegrable_of_Icc hcd)

/-- **Unit-ball Pini–Watson supercaloric mean-value inequality.** If $1 \le N$, $\Omega$ is open
with $\overline{\Omega_1(0)} \subseteq \Omega$, $u \in C^2(\Omega)$, and $H u \le 0$ on
$\overline{\Omega_1(0)}$, then $M_1(u)(0) \le u(0)$. -/
theorem piniWatsonAverage_one_zero_le_of_heatOp_nonpos {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hsub : closure (piniWatsonBall 0 1) ⊆ Ω)
    (hu_H : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp u z ≤ 0) :
    piniWatsonAverage 1 u 0 ≤ u 0 := by
  obtain ⟨w, hw_cd, hw_supp, hw_eq_H, hw0, havg_eq⟩ :=
    exists_piniWatsonBall_cutoff hN hΩ hu_cd hsub
  have hw_nonpos : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z ≤ 0 := fun z hz ↦
    (hw_eq_H z hz).le.trans (hu_H z hz)
  rw [← hw0, ← havg_eq]
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hle_seq : ∀ n : ℕ, piniWatsonAuxFunctional N w (1 - ε n) - piniWatsonAuxFunctional N w (ε n)
      ≤ ∫ t in ε n..(1 - ε n), piniWatsonAuxDeriv N w t := by
    intro n
    have hε_pos : 0 < ε n := by dsimp [ε]; positivity
    have hε_lt_half : ε n < 1 / 2 :=
      one_div_lt_one_div_of_lt two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hle : ε n ≤ 1 - ε n := by linarith
    have h1mε_lt1 : 1 - ε n < 1 := sub_lt_self 1 hε_pos
    have hIcc_sub : Icc (ε n) (1 - ε n) ⊆ Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨hε_pos.trans_le ht.1, ht.2.trans_lt h1mε_lt1⟩
    rw [← integral_add_piniWatsonGreenErr hN hw_cd hw_supp hε_pos hle h1mε_lt1]
    refine intervalIntegral.integral_mono_on hle ?_ ?_ fun t ht ↦ ?_
    · exact (((continuousOn_piniWatsonAuxDeriv hN hw_cd hw_supp).add
        (continuousOn_piniWatsonGreenErr hw_cd hw_supp)).mono hIcc_sub).intervalIntegrable_of_Icc
        hle
    · exact ((continuousOn_piniWatsonAuxDeriv hN hw_cd hw_supp).mono
        hIcc_sub).intervalIntegrable_of_Icc hle
    · linarith [piniWatsonGreenErr_nonpos hw_nonpos (hIcc_sub ht)]
  have hlim := le_of_tendsto_of_tendsto'
    (tendsto_piniWatsonAuxFunctional_diff hN hw_cd hw_supp)
    (tendsto_integral_piniWatsonAuxDeriv hN hw_cd hw_supp)
    hle_seq
  linarith

/-- **Strict unit-ball Pini–Watson supercaloric mean-value inequality.** If $1 \le N$, $\Omega$ is
open with $\overline{\Omega_1(0)} \subseteq \Omega$, $u \in C^2(\Omega)$, and $H u < 0$ on
$\overline{\Omega_1(0)}$, then $M_1(u)(0) < u(0)$. -/
theorem piniWatsonAverage_one_zero_lt_of_heatOp_neg {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hsub : closure (piniWatsonBall 0 1) ⊆ Ω)
    (hu_H : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp u z < 0) :
    piniWatsonAverage 1 u 0 < u 0 := by
  obtain ⟨w, hw_cd, hw_supp, hw_eq_H, hw0, havg_eq⟩ :=
    exists_piniWatsonBall_cutoff hN hΩ hu_cd hsub
  have hw_neg : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z < 0 := fun z hz ↦
    (hw_eq_H z hz).trans_lt (hu_H z hz)
  have hw_nonpos : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z ≤ 0 := fun z hz ↦
    (hw_neg z hz).le
  rw [← hw0, ← havg_eq]
  have hhalf : piniWatsonGreenErr w (1 / 2) < 0 := piniWatsonGreenErr_half_neg hN hw_cd hw_neg
  let m : ℝ := -piniWatsonGreenErr w (1 / 2) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hcont_half : ContinuousAt (piniWatsonGreenErr w) (1 / 2) :=
    (continuousOn_piniWatsonGreenErr hw_cd hw_supp).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have hnhds : {t : ℝ | piniWatsonGreenErr w t < -m} ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) :=
    inter_mem (hcont_half.preimage_mem_nhds (Iio_mem_nhds (by dsimp [m]; linarith)))
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let a : ℝ := 1 / 2 - δ / 2
  let b : ℝ := 1 / 2 + δ / 2
  have hab_lt : a < b := by dsimp [a, b]; linarith
  have hIcc_ab : Icc a b ⊆ Metric.ball (1 / 2 : ℝ) δ := fun t ht ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_ab_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ (hδ_ball (hIcc_ab ht)).2
  have ha0 : 0 < a := (hIcc_ab_Ioo ⟨le_rfl, hab_lt.le⟩).1
  have hb1 : b < 1 := (hIcc_ab_Ioo ⟨hab_lt.le, le_rfl⟩).2
  have hG_neg_ab : ∀ t ∈ Icc a b, piniWatsonGreenErr w t ≤ -m := fun t ht ↦
    (hδ_ball (hIcc_ab ht)).1.le
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1mε_tendsto : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε_tendsto
  have hε_le_a : ∀ᶠ n in atTop, ε n ≤ a :=
    Eventually.mono (hε_tendsto (Iio_mem_nhds ha0)) fun _ h ↦ h.le
  have hb_le_1mε : ∀ᶠ n in atTop, b ≤ 1 - ε n :=
    Eventually.mono (h1mε_tendsto (Ioi_mem_nhds hb1)) fun _ h ↦ h.le
  let D : ℝ → ℝ := piniWatsonAuxDeriv N w
  let F' : ℝ → ℝ := fun t ↦ piniWatsonAuxDeriv N w t + piniWatsonGreenErr w t
  have hD_cont : ContinuousOn D (Ioo 0 1) := continuousOn_piniWatsonAuxDeriv hN hw_cd hw_supp
  have hF'_cont : ContinuousOn F' (Ioo 0 1) :=
    hD_cont.add (continuousOn_piniWatsonGreenErr hw_cd hw_supp)
  have hle_ev : ∀ᶠ n in atTop,
      piniWatsonAuxFunctional N w (1 - ε n) - piniWatsonAuxFunctional N w (ε n) ≤
        (∫ t in ε n..(1 - ε n), D t) - m * (b - a) := by
    filter_upwards [hε_le_a, hb_le_1mε] with n hεa hb1mε
    have hε_pos : 0 < ε n := by dsimp [ε]; positivity
    have h1mε_lt1 : 1 - ε n < 1 := sub_lt_self 1 hε_pos
    have hεb : ε n ≤ b := hεa.trans hab_lt.le
    have hle : ε n ≤ 1 - ε n := hεb.trans hb1mε
    have hIcc_1 : Icc (ε n) a ⊆ Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨hε_pos.trans_le ht.1, ht.2.trans_lt (hab_lt.trans hb1)⟩
    have hIcc_3 : Icc b (1 - ε n) ⊆ Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨ha0.trans_le (hab_lt.le.trans ht.1), ht.2.trans_lt h1mε_lt1⟩
    have hF'_1 : IntervalIntegrable F' volume (ε n) a :=
      (hF'_cont.mono hIcc_1).intervalIntegrable_of_Icc hεa
    have hF'_2 : IntervalIntegrable F' volume a b :=
      (hF'_cont.mono hIcc_ab_Ioo).intervalIntegrable_of_Icc hab_lt.le
    have hF'_3 : IntervalIntegrable F' volume b (1 - ε n) :=
      (hF'_cont.mono hIcc_3).intervalIntegrable_of_Icc hb1mε
    have hD_1 : IntervalIntegrable D volume (ε n) a :=
      (hD_cont.mono hIcc_1).intervalIntegrable_of_Icc hεa
    have hD_2 : IntervalIntegrable D volume a b :=
      (hD_cont.mono hIcc_ab_Ioo).intervalIntegrable_of_Icc hab_lt.le
    have hD_3 : IntervalIntegrable D volume b (1 - ε n) :=
      (hD_cont.mono hIcc_3).intervalIntegrable_of_Icc hb1mε
    have hpiece1 : ∫ t in ε n..a, F' t ≤ ∫ t in ε n..a, D t :=
      intervalIntegral.integral_mono_on hεa hF'_1 hD_1 fun t ht ↦
        by dsimp [F', D]; linarith [piniWatsonGreenErr_nonpos hw_nonpos (hIcc_1 ht)]
    have hpiece3 : ∫ t in b..(1 - ε n), F' t ≤ ∫ t in b..(1 - ε n), D t :=
      intervalIntegral.integral_mono_on hb1mε hF'_3 hD_3 fun t ht ↦
        by dsimp [F', D]; linarith [piniWatsonGreenErr_nonpos hw_nonpos (hIcc_3 ht)]
    have hpiece2 : ∫ t in a..b, F' t ≤ (∫ t in a..b, D t) - m * (b - a) := by
      have hm_int : IntervalIntegrable (fun _ : ℝ ↦ m) volume a b := intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on hab_lt.le hF'_2 (hD_2.sub hm_int)
        fun t ht ↦ by dsimp [F', D]; linarith [hG_neg_ab t ht]
      rwa [intervalIntegral.integral_sub hD_2 hm_int, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm (b - a) m] at hmono
    have hsplit_F' : ∫ t in ε n..(1 - ε n), F' t =
        (∫ t in ε n..a, F' t) + (∫ t in a..b, F' t) + (∫ t in b..(1 - ε n), F' t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hF'_1 hF'_2,
        intervalIntegral.integral_add_adjacent_intervals (hF'_1.trans hF'_2) hF'_3]
    have hsplit_D : ∫ t in ε n..(1 - ε n), D t =
        (∫ t in ε n..a, D t) + (∫ t in a..b, D t) + (∫ t in b..(1 - ε n), D t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hD_1 hD_2,
        intervalIntegral.integral_add_adjacent_intervals (hD_1.trans hD_2) hD_3]
    rw [← integral_add_piniWatsonGreenErr hN hw_cd hw_supp hε_pos hle h1mε_lt1]
    change ∫ t in ε n..(1 - ε n), F' t ≤ (∫ t in ε n..(1 - ε n), D t) - m * (b - a)
    linarith
  have hlim := le_of_tendsto_of_tendsto
    (tendsto_piniWatsonAuxFunctional_diff hN hw_cd hw_supp)
    ((tendsto_integral_piniWatsonAuxDeriv hN hw_cd hw_supp).sub_const (m * (b - a)))
    hle_ev
  have hm_gap : 0 < m * (b - a) := mul_pos hm_pos (sub_pos.mpr hab_lt)
  linarith

end Papers.arxiv_2106_10475

end

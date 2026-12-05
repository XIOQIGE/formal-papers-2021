module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPMeanAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_06958.NearestNeighborDensities
import Papers.arxiv_2109_06958.TSPLowerBoundBase
import Papers.arxiv_2109_06958.TSPLowerBoundCluster
import Papers.arxiv_2109_06958.TSPLowerBoundIntegral

/-!
# Strict Lower Bound `betaLower < tspBeta` (`0.62866 < β`)

This module finishes the proof of `betaLower_lt_tspBeta` (`0.62866 < tspBeta`) by:
1. Truncating `lintegral_clusterKernel_ge` to bounded balls `Metric.ball 0 S` (`M = 4 * S`) via
   monotone convergence (`exists_trunc_cluster_gt`).
2. Lower-bounding the expected finite-sample 3-cluster excess `(∫ ∑ i, pointBonus x i) / √n`
   by the truncated integral via Fubini, translation/scaling invariance, and dominated convergence
   (`liminf_pointBonus_ge`).
3. Combining `liminf_nn12Sum_ge` (`5 / 8`) and `liminf_pointBonus_ge` (`53 / (4608 * π)`) via
   `nn12_add_bonus_le_tspCostFin` and `tendsto_tspMean_div_sqrt` to conclude
   `betaLower = 0.62866 < 5 / 8 + 53 / (4608 * π) ≤ tspBeta`.

## Main results

- `betaLower_lt_tspBeta`: strict lower bound `betaLower < tspBeta` (`0.62866 < β`).
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Pointwise

public section

namespace Papers.arxiv_2109_06958

section TruncatedClusterConvergence

/-- Truncated kernel on `Plane × Plane` corresponding to `clusterKernelTrunc`. -/
private noncomputable def clusterKernelPlane (M : ℝ) (y z : Plane) : ℝ :=
  clusterKernelTrunc M (planeToComplex y) (planeToComplex z)

private theorem clusterKernelTrunc_nonneg (M : ℝ) (y z : ℂ) : 0 ≤ clusterKernelTrunc M y z := by
  rw [clusterKernelTrunc_eq]
  split_ifs with h
  · have h1 : 0 ≤ (‖z‖ - ‖y‖) / 2 * Real.exp (-Real.pi * (‖z‖ + ‖y - z‖) ^ 2) := by
      have : 0 < ‖z‖ - ‖y‖ := by linarith [h.1]
      positivity
    have h2 : 0 ≤ ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M, Real.exp (-Real.pi * t ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_of_lt (Real.exp_pos _)
    linarith
  · exact le_rfl

private theorem clusterKernelTrunc_le {M : ℝ} (hM : 0 ≤ M) (y z : ℂ) :
    clusterKernelTrunc M y z ≤ 2 * M := by
  rw [clusterKernelTrunc_eq]
  split_ifs with h
  · have h1 : (‖z‖ - ‖y‖) / 2 * Real.exp (-Real.pi * (‖z‖ + ‖y - z‖) ^ 2) ≤ M := by
      have hexp : Real.exp (-Real.pi * (‖z‖ + ‖y - z‖) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg (‖z‖ + ‖y - z‖)]
      have hdiff : (‖z‖ - ‖y‖) / 2 ≤ M := by linarith [norm_nonneg y, norm_nonneg (y - z), h.2.2]
      have hnn : 0 ≤ (‖z‖ - ‖y‖) / 2 := by linarith [h.1]
      nlinarith
    have h2 : ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M, Real.exp (-Real.pi * t ^ 2) ≤ M := by
      have hle : ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M, Real.exp (-Real.pi * t ^ 2) ≤
          ∫ _t in Set.Ioo (‖z‖ + ‖y - z‖) M, (1 : ℝ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo fun t _ ↦ ?_
        · exact (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self
        · rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg t]
      rw [setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (le_of_lt h.2.2)] at hle
      linarith [norm_nonneg z, norm_nonneg (y - z)]
    linarith
  · linarith

private theorem measurable_clusterKernelTrunc (M : ℝ) :
    Measurable (Function.uncurry (clusterKernelTrunc M)) := by
  have hfun : Function.uncurry (clusterKernelTrunc M) = fun p : ℂ × ℂ ↦
      if ‖p.1‖ < ‖p.2‖ ∧ ‖p.2‖ < ‖p.1 - p.2‖ ∧ ‖p.2‖ + ‖p.1 - p.2‖ < M then
        (‖p.2‖ - ‖p.1‖) / 2 * Real.exp (-Real.pi * (‖p.2‖ + ‖p.1 - p.2‖) ^ 2) +
          ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) M, Real.exp (-Real.pi * t ^ 2)
      else 0 := by
    ext p; exact clusterKernelTrunc_eq M p.1 p.2
  rw [hfun]
  have hs : MeasurableSet { p : ℂ × ℂ |
      ‖p.1‖ < ‖p.2‖ ∧ ‖p.2‖ < ‖p.1 - p.2‖ ∧ ‖p.2‖ + ‖p.1 - p.2‖ < M } :=
    (measurableSet_lt measurable_fst.norm measurable_snd.norm).inter
      ((measurableSet_lt measurable_snd.norm (measurable_fst.sub measurable_snd).norm).inter
        (measurableSet_lt (measurable_snd.norm.add (measurable_fst.sub measurable_snd).norm)
          measurable_const))
  refine Measurable.ite hs ?_ measurable_const
  have hint_cont : Continuous (fun a : ℝ ↦ ∫ t in a..M, Real.exp (-Real.pi * t ^ 2)) := by
    have h1 := intervalIntegral.continuous_primitive
      (fun a b ↦ (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-Real.pi * t ^ 2)).intervalIntegrable (μ := volume) a b) M
    have hEq : (fun a : ℝ ↦ ∫ t in a..M, Real.exp (-Real.pi * t ^ 2)) =
        fun a ↦ -(∫ t in M..a, Real.exp (-Real.pi * t ^ 2)) := by
      ext a; rw [intervalIntegral.integral_symm]
    rw [hEq]; exact h1.neg
  have hIoo_meas : Measurable (fun a : ℝ ↦ ∫ t in Set.Ioo a M, Real.exp (-Real.pi * t ^ 2)) := by
    have hEq : (fun a : ℝ ↦ ∫ t in Set.Ioo a M, Real.exp (-Real.pi * t ^ 2)) =
        fun a ↦ if a ≤ M then ∫ t in a..M, Real.exp (-Real.pi * t ^ 2) else 0 := by
      ext a
      split_ifs with h
      · rw [intervalIntegral.integral_of_le h, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      · rw [Set.Ioo_eq_empty (by linarith), setIntegral_empty]
    rw [hEq]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) hint_cont.measurable
      measurable_const
  have hm1 : Measurable (fun p : ℂ × ℂ ↦
      (‖p.2‖ - ‖p.1‖) / 2 * Real.exp (-Real.pi * (‖p.2‖ + ‖p.1 - p.2‖) ^ 2)) := by fun_prop
  exact hm1.add (hIoo_meas.comp (measurable_snd.norm.add (measurable_fst.sub measurable_snd).norm))

/-- By monotone convergence, truncating `clusterKernel` to `ball 0 S × ball 0 S` with `M = 4 * S`
recovers strictly more than `53 / (4608 * π) - ε`. -/
private theorem exists_trunc_cluster_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      53 / (4608 * Real.pi) - ε <
        ∫ y in Metric.ball (0 : Plane) (k : ℝ), ∫ z in Metric.ball (0 : Plane) (k : ℝ),
          clusterKernelPlane (4 * (k : ℝ)) y z := by
  let F : ℕ → ℂ × ℂ → ℝ≥0∞ := fun k p ↦
    if ‖p.1‖ < (k : ℝ) ∧ ‖p.2‖ < (k : ℝ) then
      ENNReal.ofReal (clusterKernelTrunc (4 * (k : ℝ)) p.1 p.2)
    else 0
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦ by
    have hs : MeasurableSet { p : ℂ × ℂ | ‖p.1‖ < (k : ℝ) ∧ ‖p.2‖ < (k : ℝ) } :=
      (measurableSet_lt measurable_fst.norm measurable_const).inter
        (measurableSet_lt measurable_snd.norm measurable_const)
    exact Measurable.ite hs (ENNReal.measurable_ofReal.comp (measurable_clusterKernelTrunc _))
      measurable_const
  have hF_mono : Monotone F := by
    intro k₁ k₂ hk p
    dsimp only [F]
    have hkr : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
    by_cases h1 : ‖p.1‖ < (k₁ : ℝ) ∧ ‖p.2‖ < (k₁ : ℝ)
    · have h2 : ‖p.1‖ < (k₂ : ℝ) ∧ ‖p.2‖ < (k₂ : ℝ) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [clusterKernelTrunc_eq, clusterKernelTrunc_eq]
      by_cases hc1 : ‖p.1‖ < ‖p.2‖ ∧ ‖p.2‖ < ‖p.1 - p.2‖ ∧ ‖p.2‖ + ‖p.1 - p.2‖ < 4 * (k₁ : ℝ)
      · have hc2 : ‖p.1‖ < ‖p.2‖ ∧ ‖p.2‖ < ‖p.1 - p.2‖ ∧ ‖p.2‖ + ‖p.1 - p.2‖ < 4 * (k₂ : ℝ) :=
          ⟨hc1.1, hc1.2.1, by linarith [hc1.2.2]⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim, ite_eq_left_iff.mpr fun h ↦ (h hc2).elim]
        have hmono_int : ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) (4 * (k₁ : ℝ)),
              Real.exp (-Real.pi * t ^ 2) ≤
            ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) (4 * (k₂ : ℝ)),
              Real.exp (-Real.pi * t ^ 2) := by
          refine setIntegral_mono_set ?_
            (Filter.Eventually.of_forall fun t ↦ le_of_lt (Real.exp_pos _))
            (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_right (by linarith)))
          exact (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim]
        rw [← clusterKernelTrunc_eq]
        exact clusterKernelTrunc_nonneg _ _ _
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      exact bot_le
  have hF_sup : ∀ p : ℂ × ℂ, ⨆ k : ℕ, F k p = clusterKernel p.1 p.2 := by
    intro p
    apply le_antisymm
    · refine iSup_le fun k ↦ ?_
      dsimp only [F]
      split_ifs with hball
      · rw [clusterKernelTrunc_eq, clusterKernel_eq]
        split_ifs with hc1 hc2
        · rw [ENNReal.ofReal_add (mul_nonneg (div_nonneg (by linarith [hc1.1]) (by norm_num))
              (le_of_lt (Real.exp_pos _)))
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_of_lt (Real.exp_pos _))]
          refine add_le_add le_rfl ?_
          have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2))
              (Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) (4 * (k : ℝ))) volume :=
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
          rw [ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ le_of_lt (Real.exp_pos _))]
          exact lintegral_mono_set Set.Ioo_subset_Ioi_self
        · exact (hc2 ⟨hc1.1, hc1.2.1⟩).elim
        · simp
        · simp
      · exact bot_le
    · rw [clusterKernel_eq]
      split_ifs with hc
      · -- For all large `k`, `p.1, p.2 ∈ ball 0 k` and `‖p.2‖ + ‖p.1 - p.2‖ < 4 * k`.
        have htri : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
        have hint_tail : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2))
            (Set.Ioi (‖p.2‖ + ‖p.1 - p.2‖)) volume :=
          (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
        have htend_tail : Tendsto (fun k : ℕ ↦
            ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) (4 * (k : ℝ)), Real.exp (-Real.pi * t ^ 2))
            atTop (𝓝 (∫ t in Set.Ioi (‖p.2‖ + ‖p.1 - p.2‖), Real.exp (-Real.pi * t ^ 2))) := by
          have h4 : Tendsto (fun k : ℕ ↦ 4 * (k : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi
            (‖p.2‖ + ‖p.1 - p.2‖) hint_tail h4
          refine h1.congr' ?_
          obtain ⟨K, hK⟩ := exists_nat_gt (‖p.2‖ + ‖p.1 - p.2‖)
          filter_upwards [Filter.eventually_ge_atTop K] with k hk
          have hle : ‖p.2‖ + ‖p.1 - p.2‖ ≤ 4 * (k : ℝ) := by
            have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith [norm_nonneg p.2, norm_nonneg (p.1 - p.2)]
          rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hlim : Tendsto (fun k : ℕ ↦ F k p) atTop
            (𝓝 (ENNReal.ofReal ((‖p.2‖ - ‖p.1‖) / 2 * Real.exp (-Real.pi * (‖p.2‖ +
              ‖p.1 - p.2‖) ^ 2)) +
              ∫⁻ t in Set.Ioi (‖p.2‖ +
                ‖p.1 - p.2‖), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
            (Filter.Eventually.of_forall fun _ ↦ le_of_lt (Real.exp_pos _)),
            ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (by linarith [hc.1]) (by norm_num))
                (le_of_lt (Real.exp_pos _)))
              (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ le_of_lt (Real.exp_pos _))]
          have h2 : Tendsto (fun k : ℕ ↦
              ENNReal.ofReal ((‖p.2‖ - ‖p.1‖) / 2 * Real.exp (-Real.pi * (‖p.2‖ +
                ‖p.1 - p.2‖) ^ 2) +
                ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) (4 * (k : ℝ)), Real.exp (-Real.pi * t ^ 2)))
              atTop (𝓝 (ENNReal.ofReal ((‖p.2‖ - ‖p.1‖) / 2 *
                Real.exp (-Real.pi * (‖p.2‖ + ‖p.1 - p.2‖) ^ 2) +
                ∫ t in Set.Ioi (‖p.2‖ + ‖p.1 - p.2‖), Real.exp (-Real.pi * t ^ 2)))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add htend_tail)
          refine h2.congr' ?_
          obtain ⟨K, hK⟩ := exists_nat_gt (‖p.2‖ + 1)
          filter_upwards [Filter.eventually_ge_atTop K] with k hk
          have hk' : ‖p.2‖ + 1 < (k : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr hk)
          have hb1 : ‖p.1‖ < (k : ℝ) := by linarith [hc.1]
          have hb2 : ‖p.2‖ < (k : ℝ) := by linarith
          have hb3 : ‖p.2‖ + ‖p.1 - p.2‖ < 4 * (k : ℝ) := by linarith [hc.1, htri]
          dsimp only [F]
          rw [clusterKernelTrunc_eq]
          simp only [hb1, hb2, hc.1, hc.2, hb3, and_self, ↓reduceIte]
        exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ le_iSup (fun k ↦ F k p) k)
      · exact bot_le
  have hck_meas : Measurable (fun p : ℂ × ℂ ↦ clusterKernel p.1 p.2) := by
    have hEq : (fun p : ℂ × ℂ ↦ clusterKernel p.1 p.2) = fun p ↦ ⨆ k : ℕ, F k p :=
      funext fun p ↦ (hF_sup p).symm
    rw [hEq]; exact Measurable.iSup hF_meas
  have hsup_eq : ⨆ k : ℕ, ∫⁻ p : ℂ × ℂ, F k p = ∫⁻ z : ℂ, ∫⁻ y : ℂ, clusterKernel y z := by
    rw [← MeasureTheory.lintegral_iSup hF_meas hF_mono]
    have hEq : (fun p : ℂ × ℂ ↦ ⨆ k : ℕ, F k p) = fun p ↦ clusterKernel p.1 p.2 := funext hF_sup
    rw [hEq, Measure.volume_eq_prod, lintegral_prod_symm _ hck_meas.aemeasurable]
  have hlt_sup : ENNReal.ofReal (53 / (4608 * Real.pi) - ε) < ⨆ k : ℕ, ∫⁻ p : ℂ × ℂ, F k p := by
    rw [hsup_eq]
    refine lt_of_lt_of_le ?_ lintegral_clusterKernel_ge
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  obtain ⟨k, hk_lt⟩ := lt_iSup_iff.mp hlt_sup
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have hF0 : ∀ p : ℂ × ℂ, F 0 p = 0 := fun p ↦ by
      dsimp only [F]; simp [not_lt.mpr (norm_nonneg p.1)]
    simp [hF0] at hk_lt
  refine ⟨k, hk1, ?_⟩
  -- Transfer `∫⁻ p : ℂ × ℂ, F k p` to `∫ y in ball 0 k, ∫ z in ball 0 k, clusterKernelPlane (4k) y
  -- z`.
  have hFk_eq : ∫⁻ p : ℂ × ℂ, F k p =
      ENNReal.ofReal (∫ y in Metric.ball (0 : ℂ) (k : ℝ), ∫ z in Metric.ball (0 : ℂ) (k : ℝ),
        clusterKernelTrunc (4 * (k : ℝ)) y z) := by
    have hint_prod : Integrable (Function.uncurry (clusterKernelTrunc (4 * (k : ℝ))))
        ((volume.restrict (Metric.ball (0 : ℂ) (k : ℝ))).prod
          (volume.restrict (Metric.ball (0 : ℂ) (k : ℝ)))) := by
      have _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (k : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      refine Integrable.of_bound (measurable_clusterKernelTrunc _).aestronglyMeasurable
        (2 * (4 * (k : ℝ))) (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (clusterKernelTrunc_nonneg _ _ _)]
      exact clusterKernelTrunc_le (by positivity) _ _
    have hprod_eq : ∫⁻ p : ℂ × ℂ, F k p =
        ∫⁻ p in Metric.ball (0 : ℂ) (k : ℝ) ×ˢ Metric.ball (0 : ℂ) (k : ℝ),
          ENNReal.ofReal (Function.uncurry (clusterKernelTrunc (4 * (k : ℝ))) p) := by
      rw [← lintegral_indicator
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)]
      congr 1; ext p
      dsimp only [F]
      by_cases hp : p ∈ Metric.ball (0 : ℂ) (k : ℝ) ×ˢ Metric.ball (0 : ℂ) (k : ℝ)
      · have h1 : ‖p.1‖ < (k : ℝ) ∧ ‖p.2‖ < (k : ℝ) := by
          simpa [Metric.mem_ball, dist_zero_right] using hp
        simp [Set.indicator_of_mem, hp, h1, Function.uncurry]
      · have h1 : ¬ (‖p.1‖ < (k : ℝ) ∧ ‖p.2‖ < (k : ℝ)) := by
          simpa [Metric.mem_ball, dist_zero_right] using hp
        simp [Set.indicator_of_notMem, hp, h1]
    rw [hprod_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← ofReal_integral_eq_lintegral_ofReal hint_prod
        (Filter.Eventually.of_forall fun p ↦ clusterKernelTrunc_nonneg _ _ _),
      MeasureTheory.integral_prod _ hint_prod]
    rfl
  rw [hFk_eq] at hk_lt
  have hreal_lt : 53 / (4608 * Real.pi) - ε <
      ∫ y in Metric.ball (0 : ℂ) (k : ℝ), ∫ z in Metric.ball (0 : ℂ) (k : ℝ),
        clusterKernelTrunc (4 * (k : ℝ)) y z := by
    by_contra hle
    push Not at hle
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) hk_lt
  -- Pull back along `planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ`.
  have hpre_ball : planeToComplex ⁻¹' Metric.ball (0 : ℂ) (k : ℝ) =
    Metric.ball (0 : Plane) (k : ℝ) := by
    ext p; simp [Metric.mem_ball, dist_zero_right]
  have hmp_res : MeasurePreserving planeToComplex
      (volume.restrict (Metric.ball (0 : Plane) (k : ℝ)))
      (volume.restrict (Metric.ball (0 : ℂ) (k : ℝ))) := by
    refine ⟨planeToComplex.continuous.measurable, ?_⟩
    nth_rw 1 [← hpre_ball]
    rw [← Measure.restrict_map planeToComplex.continuous.measurable
        Metric.isOpen_ball.measurableSet,
      planeToComplex_measurePreserving.map_eq]
  have hpull : ∫ y in Metric.ball (0 : Plane) (k : ℝ), ∫ z in Metric.ball (0 : Plane) (k : ℝ),
        clusterKernelPlane (4 * (k : ℝ)) y z =
      ∫ y in Metric.ball (0 : ℂ) (k : ℝ), ∫ z in Metric.ball (0 : ℂ) (k : ℝ),
        clusterKernelTrunc (4 * (k : ℝ)) y z := by
    have h1 : ∀ y : Plane,
        ∫ z in Metric.ball (0 : Plane) (k : ℝ), clusterKernelPlane (4 * (k : ℝ)) y z =
          ∫ z in Metric.ball (0 : ℂ) (k : ℝ),
            clusterKernelTrunc (4 * (k : ℝ)) (planeToComplex y) z := fun y ↦ by
      dsimp only [clusterKernelPlane]
      have hg_m : Measurable (fun z : ℂ ↦ clusterKernelTrunc (4 * (k : ℝ)) (planeToComplex y) z) :=
        (measurable_clusterKernelTrunc _).comp (measurable_const.prodMk measurable_id)
      calc ∫ z in Metric.ball (0 : Plane) (k : ℝ),
              clusterKernelTrunc (4 * (k : ℝ)) (planeToComplex y) (planeToComplex z)
          = ∫ z : ℂ, clusterKernelTrunc (4 * (k : ℝ)) (planeToComplex y) z
              ∂Measure.map planeToComplex (volume.restrict (Metric.ball (0 : Plane) (k : ℝ))) :=
            (integral_map planeToComplex.continuous.measurable.aemeasurable
              hg_m.aestronglyMeasurable).symm
        _ = ∫ z in Metric.ball (0 : ℂ) (k : ℝ),
              clusterKernelTrunc (4 * (k : ℝ)) (planeToComplex y) z := by rw [hmp_res.map_eq]
    simp_rw [h1]
    have houter_sm : StronglyMeasurable (fun y : ℂ ↦
        ∫ z in Metric.ball (0 : ℂ) (k : ℝ), clusterKernelTrunc (4 * (k : ℝ)) y z) :=
      (measurable_clusterKernelTrunc _).stronglyMeasurable.integral_prod_right'
    calc ∫ y in Metric.ball (0 : Plane) (k : ℝ),
            ∫ z in Metric.ball (0 : ℂ) (k : ℝ),
              clusterKernelTrunc (4 * (k : ℝ)) (planeToComplex y) z
        = ∫ y : ℂ, (∫ z in Metric.ball (0 : ℂ) (k : ℝ), clusterKernelTrunc (4 * (k : ℝ)) y z)
            ∂Measure.map planeToComplex (volume.restrict (Metric.ball (0 : Plane) (k : ℝ))) :=
          (integral_map planeToComplex.continuous.measurable.aemeasurable
            houter_sm.aestronglyMeasurable).symm
      _ = ∫ y in Metric.ball (0 : ℂ) (k : ℝ),
            ∫ z in Metric.ball (0 : ℂ) (k : ℝ), clusterKernelTrunc (4 * (k : ℝ)) y z := by
          rw [hmp_res.map_eq]
  linarith

/-- Shifted truncated layer-cake lower bound for `tripleBonus`: for `a < M` and `0 ≤ r₃`,
`(a - c) * 1_{a < r₃} + ∫ r in Ioo a M, 1_{r < r₃} ≤ if a < r₃ then r₃ - c else 0`. -/
private theorem shifted_layer_cake_le {a c M r₃ : ℝ} (haM : a < M) :
    (if a < r₃ then a - c else 0) +
      ∫ r in Set.Ioo a M, (if r < r₃ then (1 : ℝ) else 0) ≤
      if a < r₃ then r₃ - c else 0 := by
  by_cases h : a < r₃
  · simp only [h, ↓reduceIte]
    have hEq : Set.Ioo a M ∩ Set.Iio r₃ = Set.Ioo a (min M r₃) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio, lt_min_iff]; tauto
    have hind : (fun r : ℝ ↦ if r < r₃ then (1 : ℝ) else 0) =
        Set.indicator (Set.Iio r₃) (fun _ ↦ (1 : ℝ)) := by
      ext r; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iio, hEq, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Ioo_of_le (le_min (le_of_lt haM) (le_of_lt h))]
    linarith [min_le_right M r₃]
  · simp only [h, ↓reduceIte, zero_add]
    have hzero : ∀ r ∈ Set.Ioo a M, (if r < r₃ then (1 : ℝ) else 0) = 0 := fun r hr ↦ by
      have : ¬ r < r₃ := by linarith [hr.1]
      simp [this]
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]

/-- Finite-`n` scaled 3-cluster kernel on `ℝ² × ℝ²`. -/
private noncomputable def clusterKernelFin (M : ℝ) (n : ℕ) (y z : Plane) : ℝ :=
  if ‖y‖ < ‖z‖ ∧ ‖z‖ < ‖y - z‖ ∧ ‖z‖ + ‖y - z‖ < M then
    (‖z‖ - ‖y‖) / 2 * (1 - Real.pi * (‖z‖ + ‖y - z‖) ^ 2 / (n : ℝ)) ^ (n - 3) +
      ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)
  else 0

private theorem measurable_clusterKernelFin (M : ℝ) (n : ℕ) :
    Measurable (fun p : Plane × Plane ↦ clusterKernelFin M n p.1 p.2) := by
  unfold clusterKernelFin
  have hs : MeasurableSet { p : Plane × Plane |
      ‖p.1‖ < ‖p.2‖ ∧ ‖p.2‖ < ‖p.1 - p.2‖ ∧ ‖p.2‖ + ‖p.1 - p.2‖ < M } :=
    (measurableSet_lt measurable_fst.norm measurable_snd.norm).inter
      ((measurableSet_lt measurable_snd.norm (measurable_fst.sub measurable_snd).norm).inter
        (measurableSet_lt (measurable_snd.norm.add (measurable_fst.sub measurable_snd).norm)
          measurable_const))
  refine Measurable.ite hs ?_ measurable_const
  have hc_int : Continuous (fun a : ℝ ↦
      ∫ t in a..M, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)) := by
    have h1 := intervalIntegral.continuous_primitive
      (fun a b ↦ (by fun_prop : Continuous fun t : ℝ ↦
        (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)).intervalIntegrable (μ := volume) a b) M
    have hEq : (fun a : ℝ ↦ ∫ t in a..M, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)) =
        fun a ↦ -(∫ t in M..a, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)) := by
      ext a; rw [intervalIntegral.integral_symm]
    rw [hEq]; exact h1.neg
  have hIoo_m : Measurable (fun a : ℝ ↦
      ∫ t in Set.Ioo a M, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)) := by
    have hEq : (fun a : ℝ ↦ ∫ t in Set.Ioo a M, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)) =
        fun a ↦ if a ≤ M then ∫ t in a..M, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) else 0 := by
      ext a
      split_ifs with h
      · rw [intervalIntegral.integral_of_le h, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      · rw [Set.Ioo_eq_empty (by linarith), setIntegral_empty]
    rw [hEq]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) hc_int.measurable
      measurable_const
  have hm1 : Measurable (fun p : Plane × Plane ↦ (‖p.2‖ - ‖p.1‖) / 2 *
      (1 - Real.pi * (‖p.2‖ + ‖p.1 - p.2‖) ^ 2 / (n : ℝ)) ^ (n - 3)) := by fun_prop
  exact hm1.add (hIoo_m.comp (measurable_snd.norm.add (measurable_fst.sub measurable_snd).norm))

private theorem norm_clusterKernelFin_le {M : ℝ} (hM_pos : 0 < M) {n : ℕ}
    (hpi : Real.pi * M ^ 2 < (n : ℝ)) (p : Plane × Plane) :
    ‖clusterKernelFin M n p.1 p.2‖ ≤ 2 * M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hpi
  have hpow_bd : ∀ t : ℝ, 0 ≤ t → t ≤ M →
      0 ≤ (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) ∧
      (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) ≤ 1 := fun t ht0 htM ↦ by
    have hu_nn : 0 ≤ Real.pi * t ^ 2 / (n : ℝ) := by positivity
    have hu_le1 : Real.pi * t ^ 2 / (n : ℝ) ≤ 1 := by
      have hsq : t ^ 2 ≤ M ^ 2 := by nlinarith
      rw [div_le_one hn_pos]; nlinarith [Real.pi_pos, hsq, hpi]
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  dsimp only [clusterKernelFin]; split_ifs with hc
  · have ha_nn : 0 ≤ ‖p.2‖ + ‖p.1 - p.2‖ := by positivity
    have hp1 := hpow_bd (‖p.2‖ + ‖p.1 - p.2‖) ha_nn (le_of_lt hc.2.2)
    have hterm1_nn : 0 ≤ (‖p.2‖ - ‖p.1‖) / 2 *
        (1 - Real.pi * (‖p.2‖ + ‖p.1 - p.2‖) ^ 2 / (n : ℝ)) ^ (n - 3) :=
      mul_nonneg (by linarith [hc.1]) hp1.1
    have hterm1_le : (‖p.2‖ - ‖p.1‖) / 2 *
        (1 - Real.pi * (‖p.2‖ + ‖p.1 - p.2‖) ^ 2 / (n : ℝ)) ^ (n - 3) ≤ M := by
      have hd : (‖p.2‖ - ‖p.1‖) / 2 ≤ M := by
        linarith [norm_nonneg p.1, norm_nonneg (p.1 - p.2), hc.2.2]
      nlinarith [hc.1, hp1.2]
    have hterm2_nn : 0 ≤ ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) M,
        (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        (hpow_bd t (by linarith [ht.1]) (le_of_lt ht.2)).1
    have hterm2_le : ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) M,
        (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) ≤ M := by
      have hle : ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) M,
          (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) ≤
          ∫ _t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) M, (1 : ℝ) := by
        refine setIntegral_mono_on
          ((by fun_prop : Continuous fun t : ℝ ↦
            (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3)).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
          fun t ht ↦ (hpow_bd t (by linarith [ht.1]) (le_of_lt ht.2)).2
      rw [setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (le_of_lt hc.2.2)] at hle
      linarith
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  · rw [norm_zero]; positivity

private theorem ae_mem_unitSquare_pi_gen {ι : Type*} [Fintype ι] :
    ∀ᵐ x : ι → Plane ∂Measure.pi (fun _ : ι ↦ uniformMeasure unitSquare),
      ∀ m : ι, x m ∈ unitSquare := by
  have _ : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  refine ae_all_iff.mpr fun m ↦ ?_
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ uniformMeasure unitSquare) m
  have hu : ∀ᵐ p : Plane ∂uniformMeasure unitSquare, p ∈ unitSquare := by
    rw [ae_iff]; change uniformMeasure unitSquare unitSquareᶜ = 0
    rw [uniformMeasure_unitSquare, Measure.restrict_apply measurableSet_unitSquare.compl]; simp
  exact hmp.quasiMeasurePreserving.ae hu

private theorem dist_le_two_of_mem_unitSquare {p q : Plane}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) : dist p q ≤ 2 := by
  have hl1 := dist_plane_le_l1 p q
  have hp' := mem_unitSquare_iff.mp hp
  have hq' := mem_unitSquare_iff.mp hq
  have h0 : |p 0 - q 0| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp'.1.1, hq'.1.2], by linarith [hp'.1.2, hq'.1.1]⟩
  have h1 : |p 1 - q 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp'.2.1, hq'.2.2], by linarith [hp'.2.2, hq'.2.1]⟩
  linarith

private theorem integrable_tripleBonus {n : ℕ} (hn4 : 4 ≤ n) (i j k : Fin n) :
    Integrable (fun x : Fin n → Plane ↦ tripleBonus x i j k)
      (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) := by
  have _ : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  refine Integrable.of_bound (measurable_tripleBonus i j k).aestronglyMeasurable 2 ?_
  filter_upwards [ae_mem_unitSquare_pi_gen (ι := Fin n)] with x hx
  rw [Real.norm_of_nonneg (tripleBonus_nonneg x i j k), tripleBonus_eq]
  split_ifs with hc
  · have hcard_le : ({i, j, k} : Finset (Fin n)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hlt : ({i, j, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_fin]; omega
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hm_le := minDistExcl_le x i (E := {i, j, k}) hm
    have hdm := dist_le_two_of_mem_unitSquare (hx i) (hx m)
    linarith [dist_nonneg (x := x i) (y := x j), dist_nonneg (x := x i) (y := x k),
      dist_nonneg (x := x j) (y := x k)]
  · norm_num

/-- Dominated convergence for the finite-`n` scaled 3-cluster kernel integral. -/
private theorem liminf_pointBonus_kernel_lim {S M : ℝ} (hS_pos : 0 < S) (hM_pos : 0 < M)
    {N0 : ℕ} (hN0_pi : Real.pi * M ^ 2 < (N0 : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 *
        ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
          clusterKernelFin M n y z)
      atTop (𝓝 (∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
        clusterKernelPlane M y z)) := by
  have hpre_lim : Tendsto (fun n : ℕ ↦
      (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2) atTop (𝓝 1) := by
    have hrat1 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ n : ℕ in atTop, ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hne]
      have hd : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [one_div]
      have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
      exact hsub.congr' (by filter_upwards [h1] with n hn; exact hn.symm)
    have hrat2 : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ n : ℕ in atTop, ((n - 2 : ℕ) : ℝ) / (n : ℝ) = 1 - 2 / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hne : (n : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_div, div_self hne]
      have hd : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
      have hsub : Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
      exact hsub.congr' (by filter_upwards [h1] with n hn; exact hn.symm)
    have hsq : Tendsto (fun n : ℕ ↦ (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2) atTop (𝓝 1) := by
      have hd : Tendsto (fun n : ℕ ↦ 2 * M / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        have hs := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (2 * M)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd).pow 2
    have hprod := (hrat1.mul hrat2).mul hsq
    simp only [mul_one] at hprod
    refine hprod.congr fun n ↦ by ring
  have hint_lim : Tendsto (fun n : ℕ ↦
      ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
        clusterKernelFin M n y z)
      atTop (𝓝 (∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
        clusterKernelPlane M y z)) := by
    let μB := (volume.restrict (Metric.ball (0 : Plane) S)).prod
      (volume.restrict (Metric.ball (0 : Plane) S))
    have _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) S)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hKn_bd : ∀ (k : ℕ) (p : Plane × Plane), ‖clusterKernelFin M (k + N0) p.1 p.2‖ ≤ 2 * M :=
      fun k p ↦ norm_clusterKernelFin_le hM_pos
        (lt_of_lt_of_le hN0_pi (by exact_mod_cast Nat.le_add_left N0 k)) p
    have hKn_pt : ∀ p : Plane × Plane,
        Tendsto (fun k : ℕ ↦ clusterKernelFin M (k + N0) p.1 p.2)
          atTop (𝓝 (clusterKernelPlane M p.1 p.2)) := by
      intro p
      have hnorm1 : ‖planeToComplex p.1‖ = ‖p.1‖ := planeToComplex.norm_map p.1
      have hnorm2 : ‖planeToComplex p.2‖ = ‖p.2‖ := planeToComplex.norm_map p.2
      have hnorm12 : ‖planeToComplex p.1 - planeToComplex p.2‖ = ‖p.1 - p.2‖ := by
        rw [← map_sub, planeToComplex.norm_map]
      have hexp_lim : ∀ t : ℝ, 0 ≤ t → t ≤ M →
          Tendsto (fun k : ℕ ↦ (1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ)) ^ (k + N0 - 3))
            atTop (𝓝 (Real.exp (-Real.pi * t ^ 2))) := fun t _ _ ↦ by
        simpa [Function.comp_def, neg_mul] using
          (tendsto_one_sub_div_pow_sub (Real.pi * t ^ 2) 3).comp (tendsto_add_atTop_nat N0)
      dsimp only [clusterKernelFin, clusterKernelPlane]
      rw [clusterKernelTrunc_eq, hnorm1, hnorm2, hnorm12]
      split_ifs with hc
      · have ht1 := (hexp_lim (‖p.2‖ + ‖p.1 - p.2‖) (by positivity) (le_of_lt hc.2.2)).const_mul
          ((‖p.2‖ - ‖p.1‖) / 2)
        have ht2 : Tendsto (fun k : ℕ ↦
            ∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) M,
              (1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ)) ^ (k + N0 - 3))
            atTop (𝓝 (∫ t in Set.Ioo (‖p.2‖ + ‖p.1 - p.2‖) M, Real.exp (-Real.pi * t ^ 2))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
            (fun k ↦ (by fun_prop : Continuous fun t : ℝ ↦
              (1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ)) ^ (k + N0 - 3)).aestronglyMeasurable)
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_ ?_
          · intro k
            refine (ae_restrict_iff' measurableSet_Ioo).mpr
              (Filter.Eventually.of_forall fun t ht ↦ ?_)
            have hN0_pos : (0 : ℝ) < (N0 : ℝ) := lt_trans (by positivity) hN0_pi
            have hn_ge : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
            have hn_pos : (0 : ℝ) < ((k + N0 : ℕ) : ℝ) := by linarith
            have ht0 : 0 ≤ t := by linarith [ht.1, norm_nonneg p.2, norm_nonneg (p.1 - p.2)]
            have hu_le1 : Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ) ≤ 1 := by
              have hsq : t ^ 2 ≤ M ^ 2 := by nlinarith [ht.2]
              rw [div_le_one hn_pos]; nlinarith [Real.pi_pos, hsq, hN0_pi, hn_ge]
            rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
            exact pow_le_one₀ (by linarith) (by linarith [show 0 ≤
              Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ) by positivity])
          · refine (ae_restrict_iff' measurableSet_Ioo).mpr
              (Filter.Eventually.of_forall fun t ht ↦ ?_)
            exact hexp_lim t (by linarith [ht.1, norm_nonneg p.2, norm_nonneg (p.1 -
              p.2)]) (le_of_lt ht.2)
        exact ht1.add ht2
      · exact tendsto_const_nhds
    rw [← tendsto_add_atTop_iff_nat N0]
    have hdct := tendsto_integral_of_dominated_convergence
      (μ := μB) (bound := fun _ : Plane × Plane ↦ 2 * M)
      (F := fun k p ↦ clusterKernelFin M (k + N0) p.1 p.2)
      (f := fun p ↦ clusterKernelPlane M p.1 p.2)
      (fun k ↦ (measurable_clusterKernelFin M (k + N0)).aestronglyMeasurable)
      (integrable_const (2 * M))
      (fun k ↦ Filter.Eventually.of_forall (hKn_bd k))
      (Filter.Eventually.of_forall hKn_pt)
    have hprod_f : ∫ p, clusterKernelPlane M p.1 p.2 ∂μB =
        ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
          clusterKernelPlane M y z := by
      refine MeasureTheory.integral_prod _ ?_
      refine Integrable.of_bound
        ((measurable_clusterKernelTrunc M).comp
          (planeToComplex.continuous.measurable.prodMap
            planeToComplex.continuous.measurable)).aestronglyMeasurable
        (2 * M) (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [clusterKernelPlane]
      rw [Real.norm_of_nonneg (clusterKernelTrunc_nonneg _ _ _)]
      exact clusterKernelTrunc_le (le_of_lt hM_pos) _ _
    rw [hprod_f] at hdct
    refine hdct.congr fun k ↦ ?_
    exact MeasureTheory.integral_prod _
      (Integrable.of_bound (measurable_clusterKernelFin M (k + N0)).aestronglyMeasurable (2 * M)
        (Filter.Eventually.of_forall (hKn_bd k)))
  have _ := hS_pos
  simpa [one_mul] using hpre_lim.mul hint_lim

/-- Permutation symmetry reduces the total expected 3-cluster bonus to a single triple `(0, 1, 2)`.
-/
private theorem sum_pointBonus_eq_triple {n : ℕ} (hn4 : 4 ≤ n) :
    (∫ x : Fin n → Plane, (∑ i : Fin n, pointBonus x i)
      ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) =
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
      ∫ x : Fin n → Plane, tripleBonus x ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
  let ν := uniformMeasure unitSquare
  have hprobν : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  let μ := Measure.pi (fun _ : Fin n ↦ ν)
  let h0 : Fin n := ⟨0, by omega⟩
  let h1 : Fin n := ⟨1, by omega⟩
  let h2 : Fin n := ⟨2, by omega⟩
  have h01 : h0 ≠ h1 := by simp [h0, h1, Fin.ext_iff]
  have h02 : h0 ≠ h2 := by simp [h0, h2, Fin.ext_iff]
  have h12 : h1 ≠ h2 := by simp [h1, h2, Fin.ext_iff]
  have htb_symm : ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k →
      ∫ x, tripleBonus x i j k ∂μ = ∫ x, tripleBonus x h0 h1 h2 ∂μ := by
    intro i j k hij hik hjk
    let e0 : Equiv.Perm (Fin n) := Equiv.swap h0 i
    let j' : Fin n := e0.symm j
    have hj'0 : j' ≠ h0 := fun h ↦ hij (by
      have := congrArg e0 h; simp [j', e0] at this; exact this.symm)
    let e1 : Equiv.Perm (Fin n) := Equiv.swap h1 j'
    let e01 : Equiv.Perm (Fin n) := e1.trans e0
    have he01_0 : e01 h0 = i := by
      simp only [e01, Equiv.trans_apply, e1, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm,
        e0, Equiv.swap_apply_left]
    have he01_1 : e01 h1 = j := by
      simp only [e01, Equiv.trans_apply, e1, Equiv.swap_apply_left, j', Equiv.apply_symm_apply]
    let k' : Fin n := e01.symm k
    have hk'0 : k' ≠ h0 := fun h ↦ hik (by
      have := congrArg e01 h; rw [he01_0] at this; simpa [k'] using this.symm)
    have hk'1 : k' ≠ h1 := fun h ↦ hjk (by
      have := congrArg e01 h; rw [he01_1] at this; simpa [k'] using this.symm)
    let e2 : Equiv.Perm (Fin n) := Equiv.swap h2 k'
    let e : Equiv.Perm (Fin n) := e2.trans e01
    have he0 : e h0 = i := by
      simp only [e, Equiv.trans_apply, e2, Equiv.swap_apply_of_ne_of_ne h02 hk'0.symm, he01_0]
    have he1 : e h1 = j := by
      simp only [e, Equiv.trans_apply, e2, Equiv.swap_apply_of_ne_of_ne h12 hk'1.symm, he01_1]
    have he2 : e h2 = k := by
      simp only [e, Equiv.trans_apply, e2, Equiv.swap_apply_left, k', Equiv.apply_symm_apply]
    let φe : (Fin n → Plane) ≃ᵐ (Fin n → Plane) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Plane) e.symm
    have hmp : MeasurePreserving φe μ μ :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) e.symm
    have hφe_apply : ∀ (x : Fin n → Plane) (m : Fin n), φe x m = x (e m) := fun x m ↦ by
      simp [φe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [← hmp.integral_comp' (g := fun x ↦ tripleBonus x h0 h1 h2)]
    congr 1; ext x
    have hmin_eq : minDistExcl (φe x) h0 {h0, h1, h2} = minDistExcl x i {i, j, k} := by
      have hne1 : (Finset.univ \ ({h0, h1, h2} : Finset (Fin n))).Nonempty :=
        ⟨⟨3, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h0, h1, h2, Fin.ext_iff]⟩⟩
      have hne2 : (Finset.univ \ ({i, j, k} : Finset (Fin n))).Nonempty := by
        obtain ⟨m, hm⟩ := hne1
        refine ⟨e m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hm ⊢
        rintro (h | h | h)
        · exact hm (Or.inl (e.injective (h.trans he0.symm)))
        · exact hm (Or.inr (Or.inl (e.injective (h.trans he1.symm))))
        · exact hm (Or.inr (Or.inr (e.injective (h.trans he2.symm))))
      have hset : (Finset.univ \ ({h0, h1, h2} : Finset (Fin n))).image
            (fun m ↦ dist (φe x h0) (φe x m)) =
          (Finset.univ \ ({i, j, k} : Finset (Fin n))).image (fun m ↦ dist (x i) (x m)) := by
        ext d
        simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hφe_apply, he0]
        constructor
        · rintro ⟨m, hm, rfl⟩
          refine ⟨e m, ?_, rfl⟩
          rintro (h | h | h)
          · exact hm (Or.inl (e.injective (h.trans he0.symm)))
          · exact hm (Or.inr (Or.inl (e.injective (h.trans he1.symm))))
          · exact hm (Or.inr (Or.inr (e.injective (h.trans he2.symm))))
        · rintro ⟨m, hm, rfl⟩
          refine ⟨e.symm m, ?_, by simp⟩
          rintro (h | h | h)
          · exact hm (Or.inl (by rw [← he0, ← h]; simp))
          · exact hm (Or.inr (Or.inl (by rw [← he1, ← h]; simp)))
          · exact hm (Or.inr (Or.inr (by rw [← he2, ← h]; simp)))
      rw [minDistExcl_eq, minDistExcl_eq]
      simp only [hne1, hne2, ↓reduceDIte]
      simp_rw [hset]
    rw [tripleBonus_eq, tripleBonus_eq]
    simp only [hφe_apply, he0, he1, he2, hmin_eq]
    exact if_congr
      ⟨fun ⟨_, _, _, h⟩ ↦ ⟨h01, h02, h12, h⟩, fun ⟨_, _, _, h⟩ ↦ ⟨hij, hik, hjk, h⟩⟩ rfl rfl
  have hpb_int : ∀ i : Fin n, Integrable (fun x ↦ pointBonus x i) μ := fun i ↦ by
    have hEq : (fun x : Fin n → Plane ↦ pointBonus x i) =
        fun x ↦ ∑ j : Fin n, ∑ k : Fin n, tripleBonus x i j k := by
      ext x; exact pointBonus_eq x i
    rw [hEq]
    exact integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_tripleBonus hn4 i j k
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hpb_int i]
  have hper_i : ∀ i : Fin n,
      ∫ x, pointBonus x i ∂μ =
        ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ∫ x, tripleBonus x h0 h1 h2 ∂μ := fun i ↦ by
    simp_rw [pointBonus_eq]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_tripleBonus hn4 i j k]
    have hper_j : ∀ j : Fin n,
        (∫ x, (∑ k : Fin n, tripleBonus x i j k) ∂μ) =
          if j = i then 0 else ((n - 2 : ℕ) : ℝ) * ∫ x, tripleBonus x h0 h1 h2 ∂μ := fun j ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ integrable_tripleBonus hn4 i j k]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have h0' : ∀ x, tripleBonus x j j k = 0 := fun x ↦ by rw [tripleBonus_eq]; simp
        simp [h0']
      · simp only [hji, ↓reduceIte]
        have hsub_sum : ∑ k : Fin n, ∫ x, tripleBonus x i j k ∂μ =
            ∑ k ∈ (Finset.univ.erase i).erase j, ∫ x, tripleBonus x i j k ∂μ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hk
          have h0' : ∀ x, tripleBonus x i j k = 0 := fun x ↦ by
            rw [tripleBonus_eq]
            rcases hk with rfl | rfl <;> simp
          simp [h0']
        rw [hsub_sum]
        have hconst : ∀ k ∈ (Finset.univ.erase i).erase j,
            ∫ x, tripleBonus x i j k ∂μ = ∫ x, tripleBonus x h0 h1 h2 ∂μ := fun k hk ↦ by
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          exact htb_symm (Ne.symm hji) hki.symm hkj.symm
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.sub_sub, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hper_j j, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ ¬ j = i) = Finset.univ.erase i := by
      ext j; simp
    rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, nsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun i _ ↦ hper_i i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  dsimp only [μ, ν, h0, h1, h2]
  ring

/-- Finite-`n` lower bound on the single-triple expected bonus via the scaled kernel
`clusterKernelFin`. -/
private theorem tripleBonus_integral_ge {S M : ℝ} (hM_pos : 0 < M)
    (hSM : S ≤ M) {n : ℕ} (hn4 : 4 ≤ n) (hpi : Real.pi * M ^ 2 < (n : ℝ))
    (hMsq : 2 * M < Real.sqrt (n : ℝ)) :
    (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 *
      ((1 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) *
        ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
          clusterKernelFin M n y z) ≤
      ∫ x : Fin n → Plane, tripleBonus x ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
  let ν := uniformMeasure unitSquare
  have hprobν : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h2d : 2 * (M / Real.sqrt (n : ℝ)) ≤ 1 := by
    rw [show 2 * (M / Real.sqrt (n : ℝ)) = 2 * M / Real.sqrt (n : ℝ) by ring,
      div_le_one hsq_pos]; exact le_of_lt hMsq
  let K_n : ℕ → Plane → Plane → ℝ := clusterKernelFin M
  let μ := Measure.pi (fun _ : Fin n ↦ ν)
  let h0 : Fin n := ⟨0, by omega⟩
  let h1 : Fin n := ⟨1, by omega⟩
  let h2 : Fin n := ⟨2, by omega⟩
  have h01 : h0 ≠ h1 := by simp [h0, h1, Fin.ext_iff]
  have h02 : h0 ≠ h2 := by simp [h0, h2, Fin.ext_iff]
  have h12 : h1 ≠ h2 := by simp [h1, h2, Fin.ext_iff]
  -- Lower-bound `∫ x, tripleBonus x h0 h1 h2 ∂μ` by splitting off `(x h0, x h1, x h2)`.
  let E3 : Finset (Fin n) := {h0, h1, h2}
  let ιR := {m : Fin n // m ∉ E3}
  have hcard_R : Fintype.card ιR = n - 3 := by
    have hE3_card : E3.card = 3 := by
      dsimp only [E3]; rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hE3_card, Fintype.card_fin]
  have hR_ne : Nonempty ιR := ⟨⟨⟨3, by omega⟩, by simp [E3, h0, h1, h2, Fin.ext_iff]⟩⟩
  let μR : Measure (ιR → Plane) := Measure.pi (fun _ : ιR ↦ ν)
  let e3 : (Fin n → Plane) ≃ᵐ (Plane × Plane × Plane) × (ιR → Plane) :=
    { toFun := fun x ↦ ((x h0, x h1, x h2), fun m ↦ x m.val)
      invFun := fun q m ↦
        if hm0 : m = h0 then q.1.1
        else if hm1 : m = h1 then q.1.2.1
        else if hm2 : m = h2 then q.1.2.2
        else q.2 ⟨m, by simp [E3, hm0, hm1, hm2]⟩
      left_inv := fun x ↦ by
        ext m; dsimp only; split_ifs with hm0 hm1 hm2
        · rw [hm0]
        · rw [hm1]
        · rw [hm2]
        · rfl
      right_inv := fun ⟨⟨p0, p1, p2⟩, r⟩ ↦
        Prod.ext (Prod.ext (by simp) (Prod.ext (by simp [h01.symm]) (by simp [h02.symm, h12.symm])))
          (funext fun m ↦ by
            have hm := m.2
            simp only [E3, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            simp [hm.1, hm.2.1, hm.2.2])
      measurable_toFun :=
        ((measurable_pi_apply h0).prodMk
          ((measurable_pi_apply h1).prodMk (measurable_pi_apply h2))).prodMk
          (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.val)
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun m ↦ ?_
        simp only [Equiv.coe_fn_symm_mk]
        split_ifs
        · exact measurable_fst.comp measurable_fst
        · exact measurable_fst.comp (measurable_snd.comp measurable_fst)
        · exact measurable_snd.comp (measurable_snd.comp measurable_fst)
        · exact (measurable_pi_apply _).comp measurable_snd }
  have hmp_e3_symm : MeasurePreserving e3.symm ((ν.prod (ν.prod ν)).prod μR) μ := by
    refine ⟨e3.symm.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e3.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e3.symm ⁻¹' (Set.univ.pi s) =
        (s h0 ×ˢ (s h1 ×ˢ s h2)) ×ˢ (Set.univ.pi fun m : ιR ↦ s m.val) := by
      ext ⟨⟨p0, p1, p2⟩, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, e3,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
      constructor
      · intro h
        refine ⟨⟨by simpa using h h0, by simpa [h01.symm] using h h1,
          by simpa [h02.symm, h12.symm] using h h2⟩, fun m ↦ ?_⟩
        have hm := m.2
        simp only [E3, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simpa [hm.1, hm.2.1, hm.2.2] using h m.val
      · rintro ⟨⟨hp0, hp1, hp2⟩, hr⟩ m
        split_ifs with hm0 hm1 hm2
        · rwa [hm0]
        · rwa [hm1]
        · rwa [hm2]
        · exact hr ⟨m, by simp [E3, hm0, hm1, hm2]⟩
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
    have hprod_R : ∏ m : ιR, ν (s m.val) = ∏ m ∈ Finset.univ \ E3, ν (s m) :=
      (Finset.prod_subtype (Finset.univ \ E3) (fun m ↦ by simp) (fun m ↦ ν (s m))).symm
    rw [hprod_R]
    have hE3_prod : ∏ m ∈ E3, ν (s m) = ν (s h0) * (ν (s h1) * ν (s h2)) := by
      dsimp only [E3]
      rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12]
    rw [← hE3_prod, mul_comm, Finset.prod_sdiff (Finset.subset_univ E3)]
  -- Rewrite `∫ x, tripleBonus x h0 h1 h2 ∂μ` via `e3.symm` and Fubini.
  let D := innerSquare (M / Real.sqrt (n : ℝ))
  have hD_meas : MeasurableSet D := measurableSet_innerSquare _
  have hD_vol : ν D = ENNReal.ofReal ((1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2) := by
    have hsub : D ⊆ unitSquare := fun p hp ↦
      closedBall_subset_unitSquare_of_mem_innerSquare hp (by positivity)
        (Metric.mem_closedBall_self (by positivity))
    dsimp only [ν]
    rw [uniformMeasure_unitSquare, Measure.restrict_apply hD_meas, Set.inter_eq_left.mpr hsub,
      volume_innerSquare h2d]
    congr 2; ring
  have hD_real : ν.real D = (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [measureReal_def, hD_vol, ENNReal.toReal_ofReal (sq_nonneg _)]
  have htb_pull_int : Integrable (fun q ↦ tripleBonus (e3.symm q) h0 h1 h2)
      ((ν.prod (ν.prod ν)).prod μR) :=
    hmp_e3_symm.integrable_comp_of_integrable (integrable_tripleBonus hn4 h0 h1 h2)
  have htb_fub : ∫ x, tripleBonus x h0 h1 h2 ∂μ =
      ∫ p : Plane × Plane × Plane,
        (∫ r : ιR → Plane, tripleBonus (e3.symm (p, r)) h0 h1 h2 ∂μR) ∂(ν.prod (ν.prod ν)) := by
    rw [← hmp_e3_symm.integral_comp' (g := fun x ↦ tripleBonus x h0 h1 h2)]
    exact MeasureTheory.integral_prod _ htb_pull_int
  -- Step C: For `p0 ∈ D` and `p1, p2 ∈ ball p0 (S / √n)`, bound the inner `μR` integral by `(1/√n)
  -- K_n`.
  have hinner_ge : ∀ (p0 p1 p2 : Plane), p0 ∈ D →
      p1 ∈ Metric.ball p0 (S / Real.sqrt (n : ℝ)) →
      p2 ∈ Metric.ball p0 (S / Real.sqrt (n : ℝ)) →
      (1 / Real.sqrt (n : ℝ)) * K_n n (Real.sqrt (n : ℝ) • (p1 - p0))
          (Real.sqrt (n : ℝ) • (p2 - p0)) ≤
        ∫ r : ιR → Plane, tripleBonus (e3.symm ((p0, p1, p2), r)) h0 h1 h2 ∂μR := by
    intro p0 p1 p2 hp0 hp1 hp2
    set y : Plane := Real.sqrt (n : ℝ) • (p1 - p0)
    set z : Plane := Real.sqrt (n : ℝ) • (p2 - p0)
    have hny : ‖y‖ = Real.sqrt (n : ℝ) * dist p0 p1 := by
      dsimp only [y]; rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsq_pos), dist_comm,
        dist_eq_norm]
    have hnz : ‖z‖ = Real.sqrt (n : ℝ) * dist p0 p2 := by
      dsimp only [z]; rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsq_pos), dist_comm,
        dist_eq_norm]
    have hnyz : ‖y - z‖ = Real.sqrt (n : ℝ) * dist p1 p2 := by
      have hsub : y - z = Real.sqrt (n : ℝ) • (p1 - p2) := by
        dsimp only [y, z]; rw [← smul_sub]; abel_nf
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hsq_pos), dist_eq_norm]
    dsimp only [K_n, clusterKernelFin]
    split_ifs with hc
    · have hd12 : dist p0 p1 < dist p0 p2 := by
        have h1' := hc.1; rw [hny, hnz] at h1'; nlinarith
      have hd23 : dist p0 p2 < dist p1 p2 := by
        have h2' := hc.2.1; rw [hnz, hnyz] at h2'; nlinarith
      set a : ℝ := dist p0 p2 + dist p1 p2
      set c : ℝ := (dist p0 p1 + dist p0 p2) / 2 + dist p1 p2
      have hca : c ≤ a := by dsimp only [a, c]; linarith
      have haM : a < M / Real.sqrt (n : ℝ) := by
        rw [lt_div_iff₀ hsq_pos]
        have h3' := hc.2.2; rw [hnz, hnyz] at h3'; linarith
      have hca_eq : a - c = (dist p0 p2 - dist p0 p1) / 2 := by dsimp only [a, c]; ring
      -- For every `r : ιR → Plane`, compare `tripleBonus` to `shifted_layer_cake_le`.
      let r3 : (ιR → Plane) → ℝ := fun r ↦ minDistExcl (e3.symm ((p0, p1, p2), r)) h0 E3
      have hr3_meas : Measurable r3 :=
        (continuous_minDistExcl h0 E3).measurable.comp
          (e3.symm.measurable.comp (measurable_const.prodMk measurable_id))
      have hpt_r : ∀ r : ιR → Plane,
          (if a < r3 r then a - c else 0) +
            (∫ s in Set.Ioo a (M / Real.sqrt (n : ℝ)), (if s < r3 r then (1 : ℝ) else 0)) ≤
            tripleBonus (e3.symm ((p0, p1, p2), r)) h0 h1 h2 := by
        intro r
        have he_vals : e3.symm ((p0, p1, p2), r) h0 = p0 ∧
            e3.symm ((p0, p1, p2), r) h1 = p1 ∧
            e3.symm ((p0, p1, p2), r) h2 = p2 := by
          refine ⟨by simp [e3], by simp [e3, h01.symm], by simp [e3, h02.symm, h12.symm]⟩
        have htb_eq : tripleBonus (e3.symm ((p0, p1, p2), r)) h0 h1 h2 =
            if a < r3 r then r3 r - c else 0 := by
          rw [tripleBonus_eq, he_vals.1, he_vals.2.1, he_vals.2.2]
          have hiff : (h0 ≠ h1 ∧ h0 ≠ h2 ∧ h1 ≠ h2 ∧ dist p0 p1 < dist p0 p2 ∧
              dist p0 p2 < dist p1 p2 ∧ dist p0 p2 + dist p1 p2 < r3 r) ↔ a < r3 r :=
            ⟨fun h ↦ h.2.2.2.2.2, fun h ↦ ⟨h01, h02, h12, hd12, hd23, h⟩⟩
          dsimp only [a, c, r3, E3] at hiff ⊢
          rw [if_congr hiff rfl rfl]
          split_ifs <;> ring
        rw [htb_eq]
        exact shifted_layer_cake_le haM
      -- Probability `μR { r | s < r3 r } = (1 - π s²)^{n - 3}` for `s ∈ [a, M / √n]`.
      have hprob_r3 : ∀ s : ℝ, 0 ≤ s → s ≤ M / Real.sqrt (n : ℝ) →
          μR.real { r : ιR → Plane | s < r3 r } = (1 - Real.pi * s ^ 2) ^ (n - 3) := by
        intro s hs0 hsM
        have hne_E3 : (Finset.univ \ E3).Nonempty :=
          ⟨⟨3, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [E3, h0, h1, h2,
            Fin.ext_iff]⟩⟩
        have hset_eq : { r : ιR → Plane | s < r3 r } =
            Set.univ.pi (fun _ : ιR ↦ (Metric.closedBall p0 s)ᶜ) := by
          ext r
          simp only [Set.mem_ofPred_eq, r3, lt_minDistExcl_iff _ h0 hne_E3, Set.mem_pi,
            Set.mem_univ, forall_const, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
          constructor
          · intro h m
            have hm := m.2
            have hm_not : m.val ∉ E3 := hm
            have h1' := h m.val hm_not
            have hm' : m.val ≠ h0 ∧ m.val ≠ h1 ∧ m.val ≠ h2 := by
              simp only [E3, Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact hm
            simp only [e3, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
              ↓reduceDIte, hm'.1, hm'.2.1, hm'.2.2] at h1'
            rwa [dist_comm]
          · intro h m hm
            have hm' : m ≠ h0 ∧ m ≠ h1 ∧ m ≠ h2 := by
              simp only [E3, Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact hm
            simp only [e3, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
              ↓reduceDIte, hm'.1, hm'.2.1, hm'.2.2]
            rw [dist_comm]; exact h ⟨m, hm⟩
        have hball := uniformMeasure_closedBall_of_mem_innerSquare hs0 hp0 hsM
        have h1u : 0 ≤ 1 - Real.pi * s ^ 2 := by
          have hle1 : ν (Metric.closedBall p0 s) ≤ 1 := prob_le_one
          rw [hball, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle1
          linarith
        rw [measureReal_def, hset_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_R,
          prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet, hball,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_pow h1u,
          ENNReal.toReal_ofReal (pow_nonneg h1u _)]
      -- Integrate `hpt_r` over `r` via Fubini and change variable `s = t / √n`.
      have hInt_tb : Integrable (fun r : ιR → Plane ↦
          tripleBonus (e3.symm ((p0, p1, p2), r)) h0 h1 h2) μR := by
        have h1' : Integrable (fun r : ιR → Plane ↦ (if a < r3 r then r3 r - c else 0)) μR := by
          have hp0_in : p0 ∈ unitSquare :=
            closedBall_subset_unitSquare_of_mem_innerSquare hp0 (by positivity)
              (Metric.mem_closedBall_self (by positivity))
          refine Integrable.of_bound
            (Measurable.ite (measurableSet_lt measurable_const hr3_meas)
              (hr3_meas.sub measurable_const) measurable_const).aestronglyMeasurable 2 ?_
          filter_upwards [ae_mem_unitSquare_pi_gen (ι := ιR)] with r hr
          split_ifs with hlt
          · obtain ⟨m₀⟩ := hR_ne
            have hm' : m₀.val ≠ h0 ∧ m₀.val ≠ h1 ∧ m₀.val ≠ h2 := by
              have := m₀.2; simp only [E3, Finset.mem_insert, Finset.mem_singleton,
                not_or] at this; exact this
            have hle_m : r3 r ≤ dist p0 (r m₀) := by
              have hle1 := minDistExcl_le (e3.symm ((p0, p1, p2), r)) h0 m₀.2
              simpa [r3, e3, hm'.1, hm'.2.1, hm'.2.2] using hle1
            have hd2 := dist_le_two_of_mem_unitSquare hp0_in (hr m₀)
            have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
            rw [Real.norm_of_nonneg (by linarith)]; linarith
          · norm_num
        refine h1'.congr (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp only
        have he_vals : e3.symm ((p0, p1, p2), r) h0 = p0 ∧
            e3.symm ((p0, p1, p2), r) h1 = p1 ∧
            e3.symm ((p0, p1, p2), r) h2 = p2 :=
          ⟨by simp [e3], by simp [e3, h01.symm], by simp [e3, h02.symm, h12.symm]⟩
        rw [tripleBonus_eq, he_vals.1, he_vals.2.1, he_vals.2.2]
        have hiff : (h0 ≠ h1 ∧ h0 ≠ h2 ∧ h1 ≠ h2 ∧ dist p0 p1 < dist p0 p2 ∧
            dist p0 p2 < dist p1 p2 ∧ dist p0 p2 + dist p1 p2 < r3 r) ↔ a < r3 r :=
          ⟨fun h ↦ h.2.2.2.2.2, fun h ↦ ⟨h01, h02, h12, hd12, hd23, h⟩⟩
        dsimp only [a, c, r3, E3] at hiff ⊢
        rw [if_congr hiff rfl rfl]
        split_ifs <;> ring
      let G2 : (ιR → Plane) × ℝ → ℝ := fun q ↦ if q.2 < r3 q.1 then 1 else 0
      have hG2_int : Integrable G2 (μR.prod (volume.restrict (Set.Ioo a (M / Real.sqrt (n : ℝ)))))
        := by
        have _ : IsFiniteMeasure (volume.restrict (Set.Ioo a (M / Real.sqrt (n : ℝ)))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        have hm : Measurable G2 :=
          Measurable.ite (measurableSet_lt measurable_snd (hr3_meas.comp measurable_fst))
            measurable_const measurable_const
        refine Integrable.of_bound hm.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun q ↦ ?_)
        dsimp only [G2]; split_ifs <;> norm_num
      have hterm1_int : Integrable (fun r : ιR → Plane ↦ if a < r3 r then a - c else 0) μR := by
        have hm : Measurable (fun r : ιR → Plane ↦ if a < r3 r then a - c else 0) :=
          Measurable.ite (measurableSet_lt measurable_const hr3_meas) measurable_const
            measurable_const
        refine Integrable.of_bound hm.aestronglyMeasurable (a -
          c) (Filter.Eventually.of_forall fun r ↦ ?_)
        split_ifs
        · rw [Real.norm_of_nonneg (by linarith)]
        · rw [norm_zero]; linarith
      have hsum_int : Integrable (fun r : ιR → Plane ↦
          (if a < r3 r then a - c else 0) +
            ∫ s in Set.Ioo a (M / Real.sqrt (n : ℝ)), G2 (r, s)) μR :=
        hterm1_int.add hG2_int.integral_prod_left
      have hmono := integral_mono hsum_int hInt_tb hpt_r
      rw [integral_add hterm1_int hG2_int.integral_prod_left,
        MeasureTheory.integral_integral_swap hG2_int]
        at hmono
      have hterm1_val : ∫ r : ιR → Plane, (if a < r3 r then a - c else 0) ∂μR =
          (a - c) * (1 - Real.pi * a ^ 2) ^ (n - 3) := by
        have hEq : (fun r : ιR → Plane ↦ if a < r3 r then a - c else 0) =
            { r : ιR → Plane | a < r3 r }.indicator (fun _ ↦ a - c) := by
          ext r; simp [Set.indicator]
        rw [hEq, integral_indicator (measurableSet_lt measurable_const hr3_meas),
          setIntegral_const, smul_eq_mul, mul_comm,
          hprob_r3 a (by dsimp only [a]; positivity) (le_of_lt haM)]
      have hterm2_val : ∫ s in Set.Ioo a (M / Real.sqrt (n : ℝ)), (∫ r : ιR →
        Plane, G2 (r, s) ∂μR) =
          (1 / Real.sqrt (n : ℝ)) * ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M,
            (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) := by
        have hper_s : ∀ s ∈ Set.Ioo a (M / Real.sqrt (n : ℝ)),
            ∫ r : ιR → Plane, G2 (r, s) ∂μR = (1 - Real.pi * s ^ 2) ^ (n - 3) := fun s hs ↦ by
          have hEq : (fun r : ιR → Plane ↦ G2 (r, s)) =
              { r : ιR → Plane | s < r3 r }.indicator (1 : (ιR → Plane) → ℝ) := by
            ext r; simp [G2, Set.indicator]
          have ha0 : 0 ≤ a := by dsimp only [a]; positivity
          rw [hEq, integral_indicator_one (measurableSet_lt measurable_const hr3_meas),
            hprob_r3 s (by linarith [hs.1, ha0]) (le_of_lt hs.2)]
        rw [setIntegral_congr_fun measurableSet_Ioo hper_s,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (le_of_lt haM)]
        have hsub := intervalIntegral.integral_comp_mul_left
          (f := fun s : ℝ ↦ (1 - Real.pi * s ^ 2) ^ (n - 3))
          (a := ‖z‖ + ‖y - z‖) (b := M) (c := (Real.sqrt (n : ℝ))⁻¹)
        have hlo : (Real.sqrt (n : ℝ))⁻¹ * (‖z‖ + ‖y - z‖) = a := by
          rw [hnz, hnyz]; dsimp only [a]; field_simp [hsq_pos.ne']
        have hhi : (Real.sqrt (n : ℝ))⁻¹ * M = M / Real.sqrt (n : ℝ) := by rw [div_eq_inv_mul]
        rw [hlo, hhi, inv_inv] at hsub
        rw [intervalIntegral.integral_of_le (le_of_lt hc.2.2),
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsub
        have hEq_f : ∀ t : ℝ,
            (1 - Real.pi * ((Real.sqrt (n : ℝ))⁻¹ * t) ^ 2) ^ (n - 3) =
              (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) := fun t ↦ by
          rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
        simp_rw [hEq_f] at hsub
        have hsub' := hsub (inv_ne_zero hsq_pos.ne')
        rw [smul_eq_mul] at hsub'
        have : ∫ s in a..M / Real.sqrt (n : ℝ), (1 - Real.pi * s ^ 2) ^ (n - 3) =
            (1 / Real.sqrt (n : ℝ)) *
              ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M, (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 3) := by
          rw [hsub']; field_simp [hsq_pos.ne']
        exact this
      rw [hterm1_val, hterm2_val] at hmono
      have hterm1_scaled : (a - c) * (1 - Real.pi * a ^ 2) ^ (n - 3) =
          (1 / Real.sqrt (n : ℝ)) *
            ((‖z‖ - ‖y‖) / 2 * (1 - Real.pi * (‖z‖ + ‖y - z‖) ^ 2 / (n : ℝ)) ^ (n - 3)) := by
        rw [hca_eq, hny, hnz, hnyz]
        have ha_eq : a ^ 2 =
          (Real.sqrt (n : ℝ) * dist p0 p2 + Real.sqrt (n : ℝ) * dist p1 p2) ^ 2 / (n : ℝ) := by
          dsimp only [a]
          rw [← mul_add, mul_pow, Real.sq_sqrt (le_of_lt hn_pos), mul_div_cancel_left₀ _ hn_pos.ne']
        rw [ha_eq]
        field_simp [hsq_pos.ne']
      rw [hterm1_scaled, ← mul_add] at hmono
      exact hmono
    · rw [mul_zero]
      exact integral_nonneg fun r ↦ tripleBonus_nonneg _ _ _ _
  -- Step D: Integrate `hinner_ge` over `(p0, p1, p2)` via translation + scaling on `p1, p2`.
  let g_inner : Plane × Plane × Plane → ℝ := fun p ↦
    ∫ r : ιR → Plane, tripleBonus (e3.symm (p, r)) h0 h1 h2 ∂μR
  have hg_int : Integrable g_inner (ν.prod (ν.prod ν)) := htb_pull_int.integral_prod_left
  have hg_nn : ∀ p : Plane × Plane × Plane, 0 ≤ g_inner p := fun p ↦
    integral_nonneg fun r ↦ tripleBonus_nonneg _ _ _ _
  have hvol_rescale : ∀ p0 ∈ D,
      (1 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) *
        (∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S, K_n n y z) ≤
      ∫ p12 : Plane × Plane, g_inner (p0, p12) ∂(ν.prod ν) := by
    intro p0 hp0
    have hball_sub : Metric.ball p0 (S / Real.sqrt (n : ℝ)) ⊆ unitSquare := fun p hp ↦
      closedBall_subset_unitSquare_of_mem_innerSquare hp0
        (div_le_div_of_nonneg_right hSM (le_of_lt hsq_pos))
        (Metric.ball_subset_closedBall hp)
    have hν_res : ν.restrict (Metric.ball p0 (S / Real.sqrt (n : ℝ))) =
        volume.restrict (Metric.ball p0 (S / Real.sqrt (n : ℝ))) := by
      dsimp only [ν]
      rw [uniformMeasure_unitSquare, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hball_sub]
    -- Affine map `φ y = p0 + (1 / √n) • y` pushes `volume.restrict (ball 0 S)` to `n •
    -- volume.restrict (ball p0 (S / √n))`.
    let φ : Plane → Plane := fun y ↦ p0 + (1 / Real.sqrt (n : ℝ)) • y
    have hφ_meas : Measurable φ := by fun_prop
    have hφ_pre : φ ⁻¹' Metric.ball p0 (S / Real.sqrt (n : ℝ)) = Metric.ball 0 S := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_ball, φ, dist_self_add_left, dist_zero_right,
        norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (n : ℝ)),
        one_div_mul_eq_div]
      exact div_lt_div_iff_of_pos_right hsq_pos
    have hφ_map : Measure.map φ (volume.restrict (Metric.ball (0 : Plane) S)) =
        ENNReal.ofReal (n : ℝ) • volume.restrict (Metric.ball p0 (S / Real.sqrt (n : ℝ))) := by
      have hmap_vol : Measure.map φ volume = ENNReal.ofReal (n : ℝ) • volume := by
        ext A hA
        rw [Measure.map_apply hφ_meas hA, smul_apply, smul_eq_mul]
        have hpre : φ ⁻¹' A = Real.sqrt (n : ℝ) • ((-p0) +ᵥ A) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add, φ]
          constructor
          · intro hy
            refine ⟨(1 / Real.sqrt (n : ℝ)) • y, ⟨p0 + (1 / Real.sqrt (n : ℝ)) • y, hy, by abel⟩,
              by rw [smul_smul, mul_one_div_cancel hsq_pos.ne', one_smul]⟩
          · rintro ⟨w, ⟨a, ha, hwa⟩, hy⟩
            have h1' : (1 / Real.sqrt (n : ℝ)) • y = w := by
              rw [← hy, smul_smul, one_div_mul_cancel hsq_pos.ne', one_smul]
            rw [h1', ← hwa]; simpa [add_neg_cancel_left] using ha
        rw [hpre, Measure.addHaar_smul_of_nonneg volume (le_of_lt hsq_pos),
          finrank_euclideanSpace.trans (Fintype.card_fin 2), Real.sq_sqrt (le_of_lt hn_pos),
          measure_vadd]
      rw [← hφ_pre, ← Measure.restrict_map hφ_meas Metric.isOpen_ball.measurableSet, hmap_vol,
        Measure.restrict_smul]
    have hφ_inv : ∀ y : Plane, Real.sqrt (n : ℝ) • (φ y - p0) = y := fun y ↦ by
      dsimp only [φ]; rw [add_sub_cancel_left, smul_smul, mul_one_div_cancel hsq_pos.ne', one_smul]
    -- Compare integral on `ν × ν` to integral on `(ball p0 (S/√n)) × (ball p0 (S/√n))`.
    let B := Metric.ball p0 (S / Real.sqrt (n : ℝ))
    have hInt_p12 : Integrable (fun p12 : Plane × Plane ↦ g_inner (p0, p12)) (ν.prod ν) := by
      have hbd : ∀ p12 : Plane × Plane, ‖g_inner (p0, p12)‖ ≤ 2 := fun p12 ↦ by
        rw [Real.norm_of_nonneg (hg_nn _)]
        have hp0_in : p0 ∈ unitSquare :=
          closedBall_subset_unitSquare_of_mem_innerSquare hp0 (by positivity)
            (Metric.mem_closedBall_self (by positivity))
        have hle_2 : ∀ᵐ r : ιR → Plane ∂μR, tripleBonus (e3.symm ((p0, p12), r)) h0 h1 h2 ≤ 2 := by
          filter_upwards [ae_mem_unitSquare_pi_gen (ι := ιR)] with r hr
          rw [tripleBonus_eq]; split_ifs
          · obtain ⟨m₀⟩ := hR_ne
            have hm' : m₀.val ≠ h0 ∧ m₀.val ≠ h1 ∧ m₀.val ≠ h2 := by
              have := m₀.2; simp only [E3, Finset.mem_insert, Finset.mem_singleton,
                not_or] at this; exact this
            have hle_m : minDistExcl (e3.symm ((p0, p12), r)) h0 {h0, h1, h2} ≤ dist p0 (r m₀) := by
              have hle1 := minDistExcl_le (e3.symm ((p0, p12), r)) h0 m₀.2
              simpa [e3, hm'.1, hm'.2.1, hm'.2.2] using hle1
            have hd2 := dist_le_two_of_mem_unitSquare hp0_in (hr m₀)
            linarith [dist_nonneg (x := e3.symm ((p0, p12), r) h0) (y := e3.symm ((p0, p12), r) h1),
              dist_nonneg (x := e3.symm ((p0, p12), r) h0) (y := e3.symm ((p0, p12), r) h2),
              dist_nonneg (x := e3.symm ((p0, p12), r) h1) (y := e3.symm ((p0, p12), r) h2)]
          · norm_num
        have htb_p12 : Integrable (fun r : ιR →
          Plane ↦ tripleBonus (e3.symm ((p0, p12), r)) h0 h1 h2) μR := by
          refine Integrable.of_bound
            ((measurable_tripleBonus h0 h1 h2).comp
              (e3.symm.measurable.comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable 2 ?_
          filter_upwards [hle_2] with r hr
          rw [Real.norm_of_nonneg (tripleBonus_nonneg _ _ _ _)]; exact hr
        calc g_inner (p0, p12)
            ≤ ∫ _r : ιR → Plane, (2 : ℝ) ∂μR := integral_mono_ae htb_p12 (integrable_const 2) hle_2
          _ = 2 := by rw [integral_const, probReal_univ, one_smul]
      have hg_meas : StronglyMeasurable (fun p12 : Plane × Plane ↦ g_inner (p0, p12)) :=
        ((measurable_tripleBonus h0 h1 h2).comp
          (e3.symm.measurable.comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).stronglyMeasurable
          |>.integral_prod_right'
      exact Integrable.of_bound hg_meas.aestronglyMeasurable 2 (Filter.Eventually.of_forall hbd)
    have hdrop : ∫ p12 in B ×ˢ B, g_inner (p0, p12) ∂(ν.prod ν) ≤
        ∫ p12 : Plane × Plane, g_inner (p0, p12) ∂(ν.prod ν) :=
      setIntegral_le_integral hInt_p12 (Filter.Eventually.of_forall fun p12 ↦ hg_nn (p0, p12))
    have hprod_map : Measure.map (Prod.map φ φ)
        ((volume.restrict (Metric.ball (0 : Plane) S)).prod
          (volume.restrict (Metric.ball (0 : Plane) S))) =
        ENNReal.ofReal ((n : ℝ) ^ 2) • ((ν.prod ν).restrict (B ×ˢ B)) := by
      have _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) S)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have _ : IsFiniteMeasure (ENNReal.ofReal (n : ℝ) • ν.restrict B) :=
        ⟨by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      rw [← Measure.map_prod_map _ _ hφ_meas hφ_meas, hφ_map, ← hν_res]
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← Measure.prod_restrict, Measure.prod_prod, sq, ENNReal.ofReal_mul (le_of_lt hn_pos)]
      dsimp only [B]
      ring
    have hscale_int : ∫ p12 in B ×ˢ B, g_inner (p0, p12) ∂(ν.prod ν) =
        (1 / (n : ℝ) ^ 2) * ∫ yz : Plane × Plane, g_inner (p0, (φ yz.1, φ yz.2))
          ∂((volume.restrict (Metric.ball (0 : Plane) S)).prod
            (volume.restrict (Metric.ball (0 : Plane) S))) := by
      have hac : Measure.map (Prod.map φ φ)
          ((volume.restrict (Metric.ball (0 : Plane) S)).prod
            (volume.restrict (Metric.ball (0 : Plane) S))) ≪ (ν.prod ν).restrict (B ×ˢ B) := by
        rw [hprod_map]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      have h1' := integral_map (hφ_meas.prodMap hφ_meas).aemeasurable
        (hInt_p12.integrableOn (s := B ×ˢ B) |>.aestronglyMeasurable.mono_ac hac)
      rw [hprod_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        at h1'
      have hEq : ∫ p12 in B ×ˢ B, g_inner (p0, p12) ∂(ν.prod ν) =
          (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * ∫ p12 in B ×ˢ B, g_inner (p0, p12) ∂(ν.prod ν)) := by
        field_simp [hn_pos.ne']
      rw [hEq, h1']; rfl
    have hInt_Kn : Integrable (fun yz : Plane × Plane ↦ (1 / Real.sqrt (n : ℝ)) * K_n n yz.1 yz.2)
        ((volume.restrict (Metric.ball (0 : Plane) S)).prod
          (volume.restrict (Metric.ball (0 : Plane) S))) := by
      have _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) S)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact (Integrable.of_bound (measurable_clusterKernelFin M n).aestronglyMeasurable (2 * M)
        (Filter.Eventually.of_forall (norm_clusterKernelFin_le hM_pos hpi))).const_mul _
    have hInt_pull_g : Integrable (fun yz : Plane × Plane ↦ g_inner (p0, (φ yz.1, φ yz.2)))
        ((volume.restrict (Metric.ball (0 : Plane) S)).prod
          (volume.restrict (Metric.ball (0 : Plane) S))) := by
      have _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) S)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have h1' : Integrable (fun p12 : Plane × Plane ↦ g_inner (p0, p12))
          (ENNReal.ofReal ((n : ℝ) ^ 2) • ((ν.prod ν).restrict (B ×ˢ B))) :=
        hInt_p12.integrableOn.smul_measure ENNReal.ofReal_ne_top
      rw [← hprod_map] at h1'
      exact h1'.comp_measurable (hφ_meas.prodMap hφ_meas)
    have hmono_yz : ∫ yz : Plane × Plane, (1 / Real.sqrt (n : ℝ)) * K_n n yz.1 yz.2
          ∂((volume.restrict (Metric.ball (0 : Plane) S)).prod
            (volume.restrict (Metric.ball (0 : Plane) S))) ≤
        ∫ yz : Plane × Plane, g_inner (p0, (φ yz.1, φ yz.2))
          ∂((volume.restrict (Metric.ball (0 : Plane) S)).prod
            (volume.restrict (Metric.ball (0 : Plane) S))) := by
      refine integral_mono_ae hInt_Kn hInt_pull_g ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff'
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)).mpr
        (Filter.Eventually.of_forall fun yz hyz ↦ ?_)
      have hp1 : φ yz.1 ∈ B := by have h := hyz.1; rw [← hφ_pre] at h; exact h
      have hp2 : φ yz.2 ∈ B := by have h := hyz.2; rw [← hφ_pre] at h; exact h
      have h := hinner_ge p0 (φ yz.1) (φ yz.2) hp0 hp1 hp2
      rwa [hφ_inv yz.1, hφ_inv yz.2] at h
    have hKn_fub : ∫ yz : Plane × Plane, (1 / Real.sqrt (n : ℝ)) * K_n n yz.1 yz.2
          ∂((volume.restrict (Metric.ball (0 : Plane) S)).prod
            (volume.restrict (Metric.ball (0 : Plane) S))) =
        (1 / Real.sqrt (n : ℝ)) *
          ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S, K_n n y z := by
      rw [integral_const_mul, MeasureTheory.integral_prod _ (by
        simpa [one_div] using (hInt_Kn.const_mul (Real.sqrt (n : ℝ))).congr
          (Filter.Eventually.of_forall fun yz ↦ by field_simp [hsq_pos.ne']))]
    calc (1 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) *
          (∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S, K_n n y z)
        = (1 / (n : ℝ) ^ 2) *
            ((1 / Real.sqrt (n : ℝ)) *
              ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S, K_n n y z) := by
          ring
      _ = (1 / (n : ℝ) ^ 2) *
            ∫ yz : Plane × Plane, (1 / Real.sqrt (n : ℝ)) * K_n n yz.1 yz.2
              ∂((volume.restrict (Metric.ball (0 : Plane) S)).prod
                (volume.restrict (Metric.ball (0 : Plane) S))) := by rw [hKn_fub]
      _ ≤ (1 / (n : ℝ) ^ 2) *
            ∫ yz : Plane × Plane, g_inner (p0, (φ yz.1, φ yz.2))
              ∂((volume.restrict (Metric.ball (0 : Plane) S)).prod
                (volume.restrict (Metric.ball (0 : Plane) S))) :=
          mul_le_mul_of_nonneg_left hmono_yz (by positivity)
      _ = ∫ p12 in B ×ˢ B, g_inner (p0, p12) ∂(ν.prod ν) := hscale_int.symm
      _ ≤ ∫ p12 : Plane × Plane, g_inner (p0, p12) ∂(ν.prod ν) := hdrop
  -- Integrate `hvol_rescale` over `p0 ∈ D`.
  have htb_lower : (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 *
      ((1 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) *
        ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S, K_n n y z) ≤
      ∫ x, tripleBonus x h0 h1 h2 ∂μ := by
    rw [htb_fub, MeasureTheory.integral_prod _ hg_int]
    have hdropD : ∫ p0 in D, (∫ p12 : Plane × Plane, g_inner (p0, p12) ∂(ν.prod ν)) ∂ν ≤
        ∫ p0 : Plane, (∫ p12 : Plane × Plane, g_inner (p0, p12) ∂(ν.prod ν)) ∂ν :=
      setIntegral_le_integral hg_int.integral_prod_left
        (Filter.Eventually.of_forall fun p0 ↦ integral_nonneg fun p12 ↦ hg_nn (p0, p12))
    have hconst_le : ∫ _p0 in D, ((1 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) *
          ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S, K_n n y z) ∂ν ≤
        ∫ p0 in D, (∫ p12 : Plane × Plane, g_inner (p0, p12) ∂(ν.prod ν)) ∂ν :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν D))
        hg_int.integral_prod_left.integrableOn hD_meas hvol_rescale
    rw [setIntegral_const, smul_eq_mul, hD_real] at hconst_le
    exact hconst_le.trans hdropD
  exact htb_lower

/-- Expected isolated 3-cluster excess, normalized by `√n`, is asymptotically at least
`53 / (4608 * π)`. -/
private theorem liminf_pointBonus_ge :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      53 / (4608 * Real.pi) - ε ≤
        (∫ x : Fin n → Plane, (∑ i : Fin n, pointBonus x i)
          ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) / Real.sqrt (n : ℝ) := by
  intro ε hε
  obtain ⟨k, hk1, hk_gt⟩ := exists_trunc_cluster_gt (half_pos hε)
  set S : ℝ := (k : ℝ)
  set M : ℝ := 4 * S
  have hS_pos : 0 < S := Nat.cast_pos.mpr hk1
  have hM_pos : 0 < M := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 4 (max (Real.pi * M ^ 2) (4 * M ^ 2)))
  have hN0_4 : 4 ≤ N0 := by
    have : (4 : ℝ) < (N0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN0
    exact_mod_cast le_of_lt this
  have hN0_pi : Real.pi * M ^ 2 < (N0 : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hN0_sq : 2 * M < Real.sqrt (N0 : ℝ) := by
    have hsq : 4 * M ^ 2 < (N0 : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * M)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hKn_lim := liminf_pointBonus_kernel_lim hS_pos hM_pos hN0_pi
  have hKn_ev : ∀ᶠ n : ℕ in atTop,
      53 / (4608 * Real.pi) - ε ≤
        (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) *
          (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 *
          ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
            clusterKernelFin M n y z := by
    have hgap : 0 < (∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
        clusterKernelPlane M y z) - (53 / (4608 * Real.pi) - ε) := by linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hKn_lim) _ hgap
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have h1 := hN n hn
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]⟩
  filter_upwards [hKn_ev, Filter.eventually_ge_atTop N0] with n hKn_ge hnN0
  have hn4 : 4 ≤ n := le_trans hN0_4 hnN0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hMsq : 2 * M < Real.sqrt (n : ℝ) :=
    lt_of_lt_of_le hN0_sq (Real.sqrt_le_sqrt (by exact_mod_cast hnN0))
  have hpi_n : Real.pi * M ^ 2 < (n : ℝ) := lt_of_lt_of_le hN0_pi (Nat.cast_le.mpr hnN0)
  have htb_lower :=
    tripleBonus_integral_ge (S := S) hM_pos (by dsimp only [M]; linarith) hn4 hpi_n hMsq
  rw [sum_pointBonus_eq_triple hn4]
  have hmul_scale :
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
        ((1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 *
          ((1 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) *
            ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
              clusterKernelFin M n y z))) /
        Real.sqrt (n : ℝ) =
      (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 *
        ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
          clusterKernelFin M n y z := by
    field_simp [hn_pos.ne', hsq_pos.ne']
    rw [Real.sq_sqrt (le_of_lt hn_pos)]
    ring
  have hfinal_le : (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        (1 - 2 * M / Real.sqrt (n : ℝ)) ^ 2 *
        ∫ y in Metric.ball (0 : Plane) S, ∫ z in Metric.ball (0 : Plane) S,
          clusterKernelFin M n y z ≤
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
        ∫ x : Fin n → Plane, tripleBonus x ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) / Real.sqrt (n : ℝ) := by
    rw [← hmul_scale]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left htb_lower (by positivity)) (le_of_lt hsq_pos)
  exact hKn_ge.trans hfinal_le

/-- Quantitative lower bound `betaLower < tspBeta` (`0.62866 < β`) on the Euclidean TSP constant. -/
theorem betaLower_lt_tspBeta : betaLower < tspBeta := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hconst_lt : betaLower < 5 / 8 + 53 / (4608 * Real.pi) := by
    rw [betaLower_eq]
    have h1 : (53 : ℝ) / (4608 * 3.1416) < 53 / (4608 * Real.pi) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    norm_num at h1 ⊢
    linarith
  have hle : 5 / 8 + 53 / (4608 * Real.pi) ≤ tspBeta := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := liminf_nn12Sum_ge (ε / 4) (by linarith)
    have h2 := liminf_pointBonus_ge (ε / 4) (by linarith)
    have h3 : ∀ᶠ n : ℕ in atTop, tspMean n / Real.sqrt (n : ℝ) < tspBeta + ε / 2 :=
      (tendsto_tspMean_div_sqrt.eventually (gt_mem_nhds (by linarith)))
    have h4 : ∀ᶠ n : ℕ in atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (h1.and (h2.and (h3.and h4))).exists
    let ν := uniformMeasure unitSquare
    have hprobν : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
    let μ := Measure.pi (fun _ : Fin n ↦ ν)
    have hnn_int : Integrable (fun x : Fin n →
      Plane ↦ (1 / 2 : ℝ) * ∑ i : Fin n, nn12Sum x i) μ := by
      refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul (1 / 2)
      refine Integrable.of_bound (continuous_nn12Sum i).aestronglyMeasurable 4 ?_
      filter_upwards [ae_mem_unitSquare_pi_gen (ι := Fin n)] with x hx
      have hnn_nn : 0 ≤ nn12Sum x i := by
        have ha := nn1Dist_nonneg x i; have hb := nn2Dist_nonneg (by omega) x i
        rw [← nn1Dist_add_nn2Dist]; linarith
      have hc : 1 < (Finset.univ.erase i).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
      have hle' := nn12Sum_le x (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hab
      have hda := dist_le_two_of_mem_unitSquare (hx i) (hx a)
      have hdb := dist_le_two_of_mem_unitSquare (hx i) (hx b)
      rw [Real.norm_of_nonneg hnn_nn]; linarith
    have hpb_int : Integrable (fun x : Fin n → Plane ↦ ∑ i : Fin n, pointBonus x i) μ := by
      refine integrable_finsetSum _ fun i _ ↦ ?_
      have hmono : ∀ᵐ x : Fin n → Plane ∂μ, ‖pointBonus x i‖ ≤ 3 * Real.sqrt (n : ℝ) + 6 := by
        filter_upwards [ae_mem_unitSquare_pi_gen (ι := Fin n), ae_injective_pi_uniform n]
          with x hx hinj
        rw [Real.norm_of_nonneg (pointBonus_nonneg x i)]
        have h1' := nn12_add_bonus_le_tspCostFin hn4 hinj
        have h2' := tspCostFin_le_of_mem_unitSquare hx
        have h3' : 0 ≤ ∑ j : Fin n, nn12Sum x j := Finset.sum_nonneg fun j _ ↦ by
          have ha := nn1Dist_nonneg x j; have hb := nn2Dist_nonneg (by omega) x j
          rw [← nn1Dist_add_nn2Dist]; linarith
        have h4' : pointBonus x i ≤ ∑ j : Fin n, pointBonus x j :=
          Finset.single_le_sum (fun j _ ↦ pointBonus_nonneg x j) (Finset.mem_univ i)
        linarith
      exact Integrable.of_bound (measurable_pointBonus i).aestronglyMeasurable _ hmono
    have htsp_int : Integrable (tspCostFin n) μ := integrable_tspCostFin n
    have hint_le : (1 / 2 : ℝ) * (∫ x, (∑ i : Fin n, nn12Sum x i) ∂μ) +
        (∫ x, (∑ i : Fin n, pointBonus x i) ∂μ) ≤ tspMean n := by
      rw [← integral_const_mul, ← integral_add hnn_int hpb_int, tspMean_eq]
      refine integral_mono_ae (hnn_int.add hpb_int) htsp_int ?_
      filter_upwards [ae_injective_pi_uniform n] with x hx
      exact nn12_add_bonus_le_tspCostFin hn4 hx
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hdiv_le : (1 / 2 : ℝ) * (∫ x, (∑ i : Fin n, nn12Sum x i) ∂μ) / Real.sqrt (n : ℝ) +
        (∫ x, (∑ i : Fin n, pointBonus x i) ∂μ) / Real.sqrt (n : ℝ) ≤
        tspMean n / Real.sqrt (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hint_le (le_of_lt hsq_pos)
    linarith
  exact lt_of_lt_of_le hconst_lt hle

end TruncatedClusterConvergence

end Papers.arxiv_2109_06958

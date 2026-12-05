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

public import Papers.arxiv_2106_10475.MeanValueKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Boundary Limits and Unit-Ball Mean Value Identity

This module establishes the boundary limits as $t \to 1^-$ and $t \to 0^+$ of the auxiliary
Pini–Watson functional, Fubini evaluation of its derivative integral, and the unit-ball caloric mean
value identity `integral_piniWatsonBall_one_zero` on $\Omega_1(0)$.

## Main declarations

* `Papers.arxiv_2106_10475.tendsto_piniWatsonAuxFunctional_one`,
  `Papers.arxiv_2106_10475.tendsto_piniWatsonAuxFunctional_zero`: boundary limits
  $\lim_{t \to 1^-} F(t) = 0$ and $\lim_{t \to 0^+} F(t) = w(0)$.
* `Papers.arxiv_2106_10475.continuousOn_piniWatsonAuxDeriv`,
  `Papers.arxiv_2106_10475.integral_Ioo_piniWatsonAuxDeriv`: continuity and Fubini evaluation
  of $\int_0^1 F'(t)\, dt = -M_1(w)(0)$.
* `Papers.arxiv_2106_10475.integral_piniWatsonBall_one_zero`: the unit-ball caloric mean value
  identity $u(0) = M_1(u)(0)$ for caloric $u$ on an open neighborhood of $\overline{\Omega_1(0)}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Interval

/-- Left-hand boundary limit $\lim_{t \to 1^-} F(t) = 0$ of the Pini–Watson functional. -/
theorem tendsto_piniWatsonAuxFunctional_one {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) :
    Tendsto (piniWatsonAuxFunctional N w) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.succ_le_iff.mp hN⟩⟩
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let R : ℝ → ℝ := piniWatsonRadius N
  let Rmax : ℝ := Real.sqrt (2 * (N : ℝ)) + 1
  have hRmax_pos : 0 < Rmax := by dsimp [Rmax]; positivity
  let K : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t η ↦ TauCeti.heatKernel t η
  let φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := piniWatsonLogKernel N
  let Φ : ℝ → ℝ := fun t ↦
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), (K t η - c₀) * w (η, -t)
  let Ψ : ℝ → ℝ := fun t ↦
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), φ t η * w (η, -t)
  obtain ⟨Mw, hMw0, hw_bound⟩ := bound_of_continuous_hasCompactSupport hw_cd.continuous hw_supp
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hV₁_nonneg : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hvol_ball : ∀ {r : ℝ}, 0 ≤ r →
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal = r ^ N * V₁ := by
    intro r hr
    rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr N)]
  have hR_tendsto_one : Tendsto R (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
    tendsto_piniWatsonRadius_one N
  have hR_nhds : ∀ᶠ t in nhdsWithin 1 (Iio 1), R t < 1 :=
    hR_tendsto_one (Iio_mem_nhds zero_lt_one)
  have hIoo_nhds : ∀ᶠ t in nhdsWithin 1 (Iio 1), t ∈ Ioo ((1 : ℝ) / 2) 1 :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
  have hbound_one : Tendsto (fun t : ℝ ↦
      (((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw +
        c₀ * ((Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw)) *
        (R t * V₁))
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    have hlog1 : Tendsto (fun t : ℝ ↦ Real.log (1 / t)) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ ↦ Real.log (1 / t)) 1 :=
        (continuousAt_const.div continuousAt_id one_ne_zero).log (by norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun t : ℝ ↦
        (((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw +
          c₀ * ((Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw)))
        (nhdsWithin 1 (Iio 1))
        (𝓝 (((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw +
          c₀ * ((Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * 0) * Mw))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hlog1)).mul tendsto_const_nhds))
    simpa using h1.mul (hR_tendsto_one.mul tendsto_const_nhds)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_one
      (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hR_nhds, hIoo_nhds] with t hR1 ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hR0 : 0 ≤ R t := (piniWatsonRadius_pos hN ht0 ht.2).le
  have hvol_le : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal ≤ R t * V₁ := by
    rw [hvol_ball hR0]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one hR0 hR1.le hN).trans_eq (pow_one _)) hV₁_nonneg
  have hΦ_le : |Φ t| ≤ ((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal := by
    dsimp [Φ]
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const
      (C := ((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw)
      measure_ball_lt_top fun η _ ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have hK_le : |K t η - c₀| ≤ (4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀ := by
        calc |K t η - c₀| ≤ |K t η| + |c₀| := abs_sub _ _
          _ = K t η + c₀ := by rw [abs_of_pos (TauCeti.heatKernel_pos ht0 η), abs_of_pos hc₀_pos]
          _ ≤ (4 * π * t) ^ (-(N : ℝ) / 2) + c₀ := by
              gcongr
              simpa [K, finrank_euclideanSpace_fin] using TauCeti.heatKernel_le ht0 η
          _ ≤ (4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀ := by
              refine add_le_add_left ?_ c₀
              rw [show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring,
                Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity)
                (Real.rpow_le_rpow (by positivity) (by gcongr; exact ht.1.le) (by positivity))
      exact mul_le_mul hK_le (by simpa [Real.norm_eq_abs] using hw_bound _) (abs_nonneg _)
        (by positivity)
    · rw [Measure.real]
  have hΨ_le : |Ψ t| ≤ (Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal := by
    dsimp [Ψ]
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const
      (C := (Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw)
      measure_ball_lt_top fun η hη ↦ ?_).trans_eq ?_
    · rw [mem_ball, dist_zero_right] at hη
      rw [Real.norm_eq_abs, abs_mul]
      have hη_max : ‖η‖ ≤ Rmax :=
        hη.le.trans ((piniWatsonRadius_le ht0 ht.2).trans (by dsimp [Rmax]; linarith))
      have hφ_le : |φ t η| ≤ Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t) := by
        dsimp [φ]
        rw [piniWatsonLogKernel_apply]
        have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht.2
        have hlog_inv : |Real.log t| = Real.log (1 / t) := by
          rw [abs_of_neg hlog_neg, one_div, Real.log_inv]
        calc |‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log t|
            ≤ |‖η‖ ^ 2 / (4 * t)| + |((N : ℝ) / 2) * Real.log t| := abs_add_le _ _
          _ = ‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log (1 / t) := by
              rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity), hlog_inv]
          _ ≤ Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t) := by
              gcongr; exact ht.1.le
      have hlog1_nn : 0 ≤ Real.log (1 / t) := (Real.log_pos ((one_lt_div ht0).mpr ht.2)).le
      exact mul_le_mul hφ_le (by simpa [Real.norm_eq_abs] using hw_bound _) (abs_nonneg _)
        (by positivity)
    · rw [Measure.real]
  rw [Real.norm_eq_abs, piniWatsonAuxFunctional_apply]
  change |Φ t + c₀ * Ψ t| ≤ _
  calc |Φ t + c₀ * Ψ t| ≤ |Φ t| + |c₀ * Ψ t| := abs_add_le _ _
    _ = |Φ t| + c₀ * |Ψ t| := by rw [abs_mul, abs_of_pos hc₀_pos]
    _ ≤ (((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal) +
        c₀ * ((Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal) := by
        gcongr
    _ ≤ (((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw +
          c₀ * ((Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw)) *
          (R t * V₁) := by
        have heq_fac :
            (((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal) +
            c₀ * ((Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal) =
            (((4 * π * (1 / 2)) ^ (-(N : ℝ) / 2) + c₀) * Mw +
              c₀ * ((Rmax ^ 2 / (4 * (1 / 2)) + ((N : ℝ) / 2) * Real.log (1 / t)) * Mw)) *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal := by ring
        rw [heq_fac]
        have hlog1_nn : 0 ≤ Real.log (1 / t) := (Real.log_pos ((one_lt_div ht0).mpr ht.2)).le
        exact mul_le_mul_of_nonneg_left hvol_le (by positivity)

/-- Right-hand boundary limit $\lim_{t \to 0^+} F(t) = w(0)$ of the Pini–Watson functional. -/
theorem tendsto_piniWatsonAuxFunctional_zero {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) :
    Tendsto (piniWatsonAuxFunctional N w) (nhdsWithin 0 (Ioi 0)) (𝓝 (w 0)) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.succ_le_iff.mp hN⟩⟩
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let R : ℝ → ℝ := piniWatsonRadius N
  let K : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t η ↦ TauCeti.heatKernel t η
  let φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := piniWatsonLogKernel N
  let Φ : ℝ → ℝ := fun t ↦
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), (K t η - c₀) * w (η, -t)
  let Ψ : ℝ → ℝ := fun t ↦
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), φ t η * w (η, -t)
  obtain ⟨Mw, hMw0, hw_bound⟩ := bound_of_continuous_hasCompactSupport hw_cd.continuous hw_supp
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hV₁_nonneg : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hvol_ball : ∀ {r : ℝ}, 0 ≤ r →
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal = r ^ N * V₁ := by
    intro r hr
    rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr N)]
  have hR_tendsto_zero : Tendsto R (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_piniWatsonRadius_zero N
  have hΨ_tendsto_zero : Tendsto Ψ (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hR_nhds : ∀ᶠ t in nhdsWithin 0 (Ioi 0), R t < 1 :=
      hR_tendsto_zero (Iio_mem_nhds zero_lt_one)
    have hIoo_nhds : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) 1 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have ht_log_cube : Tendsto (fun t : ℝ ↦ t * Real.log (1 / t) ^ 3)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hrpow_tendsto : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3))
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        have h0 : (0 : ℝ) ^ ((1 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
        simpa [h0] using
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0).mono_left
            nhdsWithin_le_nhds
      have hrpow_pos : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ^ ((1 : ℝ) / 3) ∈ Ioi (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.rpow_pos_of_pos ht _
      have hrpow_nhds : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3))
          (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hrpow_tendsto, hrpow_pos⟩
      have hmul_log : Tendsto (fun s : ℝ ↦ s * Real.log s) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcomp := (hmul_log.comp hrpow_nhds).pow 3
      have hlim : Tendsto (fun t : ℝ ↦ -27 * (t ^ ((1 : ℝ) / 3) * Real.log (t ^ ((1 : ℝ) / 3))) ^ 3)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (-27 : ℝ))).mul hcomp
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [one_div t, Real.log_inv, Real.log_rpow ht0]
      have hcube : (t ^ ((1 : ℝ) / 3)) ^ 3 = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        norm_num
      calc -27 * (t ^ ((1 : ℝ) / 3) * ((1 / 3) * Real.log t)) ^ 3
          = (t ^ ((1 : ℝ) / 3)) ^ 3 * (-Real.log t) ^ 3 := by ring
        _ = t * (-Real.log t) ^ 3 := by rw [hcube]
    have hR_log_tendsto : Tendsto (fun t : ℝ ↦ R t * Real.log (1 / t))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * (N : ℝ) * (t * Real.log (1 / t) ^ 3)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        have h1 := (tendsto_const_nhds (x := 2 * (N : ℝ))).mul ht_log_cube
        have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
        rw [mul_zero, Real.sqrt_zero] at h2
        exact h2
      refine hlim.congr' ?_
      filter_upwards [hIoo_nhds] with t ht
      have hlog_nn : 0 ≤ Real.log (1 / t) := (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le
      dsimp [R]
      rw [piniWatsonRadius_apply, show 2 * (N : ℝ) * (t * Real.log (1 / t) ^ 3) =
          (2 * (N : ℝ) * t * Real.log (1 / t)) * Real.log (1 / t) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg (mul_nonneg (by positivity) ht.1.le) hlog_nn),
        Real.sqrt_sq hlog_nn]
    have hbound0 : Tendsto (fun t : ℝ ↦
        ((N : ℝ) / 2) * (R t * Real.log (1 / t)) * Mw * V₁)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa using (((tendsto_const_nhds.mul hR_log_tendsto).mul tendsto_const_nhds).mul
        tendsto_const_nhds)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0
        (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hR_nhds, hIoo_nhds] with t hR1 ht
    have hR0 : 0 ≤ R t := (piniWatsonRadius_pos hN ht.1 ht.2).le
    have hvol_le :
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal ≤ R t * V₁ := by
      rw [hvol_ball hR0]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hR0 hR1.le hN).trans_eq (pow_one _)) hV₁_nonneg
    dsimp [Ψ]
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const
      (C := ((N : ℝ) / 2) * Real.log (1 / t) * Mw) measure_ball_lt_top fun η hη ↦ ?_).trans ?_
    · rw [mem_ball, dist_zero_right] at hη
      rw [Real.norm_eq_abs, abs_mul]
      have hφ_nonpos : φ t η ≤ 0 := by
        dsimp [φ]
        rw [piniWatsonLogKernel_apply]
        have hsq_le : ‖η‖ ^ 2 ≤ R t ^ 2 := pow_le_pow_left₀ (norm_nonneg η) hη.le 2
        rw [piniWatsonRadius_sq ht.1 ht.2, one_div, Real.log_inv] at hsq_le
        have ht_ne : t ≠ 0 := ht.1.ne'
        have h1 : ‖η‖ ^ 2 / (4 * t) ≤ (2 * (N : ℝ) * t * -Real.log t) / (4 * t) :=
          div_le_div_of_nonneg_right hsq_le (by linarith [ht.1])
        have h2 : (2 * (N : ℝ) * t * -Real.log t) / (4 * t) = -(((N : ℝ) / 2) * Real.log t) := by
          field_simp; ring
        linarith
      have hφ_ge : -(((N : ℝ) / 2) * Real.log (1 / t)) ≤ φ t η := by
        dsimp [φ]
        rw [piniWatsonLogKernel_apply, one_div, Real.log_inv]
        have : 0 ≤ ‖η‖ ^ 2 / (4 * t) := div_nonneg (sq_nonneg _) (by linarith [ht.1])
        linarith
      have hφ_abs : |φ t η| ≤ ((N : ℝ) / 2) * Real.log (1 / t) := by
        rw [abs_of_nonpos hφ_nonpos]; linarith
      have hlog_nn : 0 ≤ Real.log (1 / t) := (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le
      exact mul_le_mul hφ_abs (by simpa [Real.norm_eq_abs] using hw_bound _) (abs_nonneg _)
        (by positivity)
    · rw [Measure.real]
      have hlog_nn : 0 ≤ Real.log (1 / t) := (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le
      calc ((N : ℝ) / 2) * Real.log (1 / t) * Mw *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal
          ≤ ((N : ℝ) / 2) * Real.log (1 / t) * Mw * (R t * V₁) := by
            gcongr
        _ = ((N : ℝ) / 2) * (R t * Real.log (1 / t)) * Mw * V₁ := by ring
  have hconst_ball_zero : Tendsto
      (fun t : ℝ ↦ c₀ * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), w (η, -t))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hR_nhds : ∀ᶠ t in nhdsWithin 0 (Ioi 0), R t < 1 :=
      hR_tendsto_zero (Iio_mem_nhds zero_lt_one)
    have hIoo_nhds : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) 1 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have hbound0 : Tendsto (fun t : ℝ ↦ c₀ * (Mw * (R t * V₁)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (hR_tendsto_zero.mul tendsto_const_nhds)))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0
        (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hR_nhds, hIoo_nhds] with t hR1 ht
    have hR0 : 0 ≤ R t := (piniWatsonRadius_pos hN ht.1 ht.2).le
    have hvol_le :
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))).toReal ≤ R t * V₁ := by
      rw [hvol_ball hR0]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hR0 hR1.le hN).trans_eq (pow_one _)) hV₁_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc₀_pos]
    refine mul_le_mul_of_nonneg_left ?_ hc₀_pos.le
    refine (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun η _ ↦
      hw_bound _).trans ?_
    rw [Measure.real]
    exact mul_le_mul_of_nonneg_left hvol_le hMw0
  have htail_zero : Tendsto
      (fun t : ℝ ↦ ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ,
        K t η * w (η, -t))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hIoo_nhds : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) 1 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have hbound0 : Tendsto (fun t : ℝ ↦ Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hrpow : Tendsto (fun t : ℝ ↦ t ^ ((N : ℝ) / 4)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa [Real.zero_rpow (by positivity : (N : ℝ) / 4 ≠ 0)] using
          (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ) / 4)).tendsto 0 |>.mono_left
            nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul hrpow)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0
        (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hIoo_nhds] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have h2t_pos : 0 < 2 * t := by positivity
    have hdom : ∀ η ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ,
        ‖K t η * w (η, -t)‖ ≤ (Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4)) * K (2 * t) η := by
      intro η hη
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hη
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht0 η)]
      have hK_le : K t η ≤ 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4) * K (2 * t) η := by
        dsimp [K]
        rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
        have hsq_ge : R t ^ 2 ≤ ‖η‖ ^ 2 :=
          pow_le_pow_left₀ (piniWatsonRadius_pos hN ht0 ht1).le hη 2
        rw [piniWatsonRadius_sq ht0 ht1] at hsq_ge
        have hexp_split : Real.exp (-‖η‖ ^ 2 / (4 * t)) =
            Real.exp (-‖η‖ ^ 2 / (8 * t)) * Real.exp (-‖η‖ ^ 2 / (8 * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_tail : Real.exp (-‖η‖ ^ 2 / (8 * t)) ≤ t ^ ((N : ℝ) / 4) := by
          have h1 : -‖η‖ ^ 2 / (8 * t) ≤ Real.log t * ((N : ℝ) / 4) := by
            rw [one_div, Real.log_inv] at hsq_ge
            have ht_ne : t ≠ 0 := ht0.ne'
            have hdiv : -(‖η‖ ^ 2) / (8 * t) ≤ -(2 * (N : ℝ) * t * -Real.log t) / (8 * t) :=
              div_le_div_of_nonneg_right (neg_le_neg hsq_ge) (by positivity)
            have heq : -(2 * (N : ℝ) * t * -Real.log t) / (8 * t) = Real.log t * ((N : ℝ) / 4) := by
              field_simp; ring
            linarith
          calc Real.exp (-‖η‖ ^ 2 / (8 * t)) ≤ Real.exp (Real.log t * ((N : ℝ) / 4)) :=
                Real.exp_le_exp.mpr h1
            _ = t ^ ((N : ℝ) / 4) := (Real.rpow_def_of_pos ht0 _).symm
        have hpref : (4 * π * t) ^ (-(N : ℝ) / 2) =
            2 ^ ((N : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) := by
          have h4π2 : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
          conv_rhs => rw [h4π2, Real.mul_rpow (by positivity) (by positivity)]
          rw [← mul_assoc, ← Real.rpow_add (two_pos : (0 : ℝ) < 2),
            show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
        rw [hpref, hexp_split, show 4 * (2 * t) = 8 * t by ring]
        calc 2 ^ ((N : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) *
              (Real.exp (-‖η‖ ^ 2 / (8 * t)) * Real.exp (-‖η‖ ^ 2 / (8 * t)))
            ≤ 2 ^ ((N : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) *
              (t ^ ((N : ℝ) / 4) * Real.exp (-‖η‖ ^ 2 / (8 * t))) := by gcongr
          _ = 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4) *
              ((4 * π * (2 * t)) ^ (-(N : ℝ) / 2) * Real.exp (-‖η‖ ^ 2 / (8 * t))) := by ring
      have hnonneg_pref : 0 ≤ 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4) * K (2 * t) η :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ht0.le _))
          (TauCeti.heatKernel_pos h2t_pos η).le
      calc K t η * ‖w (η, -t)‖
          ≤ (2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4) * K (2 * t) η) * Mw :=
            mul_le_mul hK_le (hw_bound _) (norm_nonneg _) hnonneg_pref
        _ = (Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4)) * K (2 * t) η := by ring
    have hint_lhs : IntegrableOn (fun η ↦ K t η * w (η, -t))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ volume := by
      have hw_slice_cont : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ w (η, -t) :=
        hw_cd.continuous.comp
          (continuous_id.prodMk
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N) ↦ -t))
      exact (((TauCeti.integrable_heatKernel ht0).bdd_mul hw_slice_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun η ↦ hw_bound _)).congr
          (Filter.Eventually.of_forall fun η ↦ mul_comm _ _)).integrableOn
    have hint_rhs : IntegrableOn
        (fun η ↦ (Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4)) * K (2 * t) η)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ volume :=
      ((TauCeti.integrable_heatKernel h2t_pos).const_mul _).integrableOn
    have hcoeff_nn : 0 ≤ Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4) :=
      mul_nonneg (mul_nonneg hMw0 (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg ht0.le _)
    calc ‖∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ, K t η * w (η, -t)‖
        ≤ ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ,
            ‖K t η * w (η, -t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ,
            (Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4)) * K (2 * t) η :=
          setIntegral_mono_on hint_lhs.norm hint_rhs measurableSet_ball.compl hdom
      _ ≤ ∫ η : EuclideanSpace ℝ (Fin N),
            (Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4)) * K (2 * t) η :=
          setIntegral_le_integral
            ((TauCeti.integrable_heatKernel h2t_pos).const_mul _)
            (Filter.Eventually.of_forall fun η ↦
              mul_nonneg hcoeff_nn (TauCeti.heatKernel_pos h2t_pos η).le)
      _ = Mw * 2 ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 4) := by
          rw [integral_const_mul]
          dsimp [K]
          rw [TauCeti.integral_heatKernel h2t_pos, mul_one]
  have hfull_tendsto : Tendsto
      (fun t : ℝ ↦ ∫ η : EuclideanSpace ℝ (Fin N), K t η * w (η, -t))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (w 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
      (hw_cd.continuous.continuousAt (x := 0)) (ε / 2) (half_pos hε)
    have htail_far : Tendsto
        (fun t : ℝ ↦ 2 * Mw * 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ ↦ -δ ^ 2 / (8 * t)) (nhdsWithin 0 (Ioi 0)) atBot := by
        have h1 : Tendsto (fun t : ℝ ↦ t⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero
        have heq : (fun t : ℝ ↦ -δ ^ 2 / (8 * t)) = fun t : ℝ ↦ -(δ ^ 2 / 8) * t⁻¹ := by
          ext t; ring
        rw [heq]
        exact Filter.Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (by positivity : 0 < δ ^ 2 / 8)) h1
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlim)
    have hfar_nhds : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
        2 * Mw * 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) < ε / 2 :=
      htail_far (Iio_mem_nhds (half_pos hε))
    have ht_nhds : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) δ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos))
    filter_upwards [hfar_nhds, ht_nhds] with t hfar ht
    obtain ⟨ht0, htδ⟩ := ht
    have h2t_pos : 0 < 2 * t := by positivity
    have h1 : ∫ η : EuclideanSpace ℝ (Fin N), K t η * w 0 = w 0 := by
      rw [integral_mul_const]
      dsimp [K]
      rw [TauCeti.integral_heatKernel ht0, one_mul]
    have hint_Kw : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ K t η * w (η, -t)) volume := by
      have hw_slice_cont : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ w (η, -t) :=
        hw_cd.continuous.comp
          (continuous_id.prodMk
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N) ↦ -t))
      exact ((TauCeti.integrable_heatKernel ht0).bdd_mul hw_slice_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun η ↦ hw_bound _)).congr
          (Filter.Eventually.of_forall fun η ↦ mul_comm _ _)
    have hint_Kw0 : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ K t η * w 0) volume :=
      (TauCeti.integrable_heatKernel ht0).mul_const (w 0)
    have hint_Kdiff : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦
        K t η * (w (η, -t) - w 0)) volume :=
      (hint_Kw.sub hint_Kw0).congr (Filter.Eventually.of_forall fun η ↦ by simp [mul_sub])
    have hdiff_eq : (∫ η : EuclideanSpace ℝ (Fin N), K t η * w (η, -t)) - w 0 =
        (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ, K t η * (w (η, -t) - w 0)) +
          ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ, K t η * (w (η, -t) - w 0) := by
      calc (∫ η : EuclideanSpace ℝ (Fin N), K t η * w (η, -t)) - w 0
          = (∫ η : EuclideanSpace ℝ (Fin N), K t η * w (η, -t)) -
              ∫ η : EuclideanSpace ℝ (Fin N), K t η * w 0 := by rw [h1]
        _ = ∫ η : EuclideanSpace ℝ (Fin N), K t η * (w (η, -t) - w 0) := by
            rw [← integral_sub hint_Kw hint_Kw0]
            congr 1; ext η; ring
        _ = (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ, K t η * (w (η, -t) - w 0)) +
              ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ,
                K t η * (w (η, -t) - w 0) :=
            (integral_add_compl measurableSet_ball hint_Kdiff).symm
    have hnear_le : ‖∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ,
        K t η * (w (η, -t) - w 0)‖ ≤ ε / 2 := by
      calc ‖∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ, K t η * (w (η, -t) - w 0)‖
          ≤ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ,
              ‖K t η * (w (η, -t) - w 0)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ, (ε / 2) * K t η := by
            refine setIntegral_mono_on hint_Kdiff.integrableOn.norm
              ((TauCeti.integrable_heatKernel ht0).const_mul (ε / 2)).integrableOn
              measurableSet_ball fun η hη ↦ ?_
            rw [mem_ball, dist_zero_right] at hη
            have hdist_st : dist ((η, -t) : SpaceTime N) 0 < δ := by
              rw [Prod.dist_eq, Real.dist_eq]
              simp only [Prod.fst_zero, dist_zero_right, Prod.snd_zero, sub_zero, abs_neg,
                abs_of_pos ht0]
              exact max_lt hη htδ
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht0 η), mul_comm]
            exact mul_le_mul_of_nonneg_right (hδ_cont hdist_st).le
              (TauCeti.heatKernel_pos ht0 η).le
        _ ≤ ∫ η : EuclideanSpace ℝ (Fin N), (ε / 2) * K t η :=
            setIntegral_le_integral ((TauCeti.integrable_heatKernel ht0).const_mul (ε / 2))
              (Filter.Eventually.of_forall fun η ↦
                mul_nonneg (by positivity) (TauCeti.heatKernel_pos ht0 η).le)
        _ = ε / 2 := by
            rw [integral_const_mul]; dsimp [K]
            rw [TauCeti.integral_heatKernel ht0, mul_one]
    have hfar_le : ‖∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ,
        K t η * (w (η, -t) - w 0)‖ ≤
        2 * Mw * 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) := by
      calc ‖∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ, K t η * (w (η, -t) - w 0)‖
          ≤ ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ,
              ‖K t η * (w (η, -t) - w 0)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ,
              (2 * Mw * 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t))) * K (2 * t) η := by
            refine setIntegral_mono_on hint_Kdiff.integrableOn.norm
              ((TauCeti.integrable_heatKernel h2t_pos).const_mul _).integrableOn
              measurableSet_ball.compl fun η hη ↦ ?_
            rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hη
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht0 η)]
            have hw_diff_le : ‖w (η, -t) - w 0‖ ≤ 2 * Mw := by
              calc ‖w (η, -t) - w 0‖ ≤ ‖w (η, -t)‖ + ‖w 0‖ := norm_sub_le _ _
                _ ≤ Mw + Mw := add_le_add (hw_bound _) (hw_bound _)
                _ = 2 * Mw := by ring
            have hK_le : K t η ≤ 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) * K (2 * t) η := by
              dsimp [K]
              rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
              have hsq_ge : δ ^ 2 ≤ ‖η‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hη 2
              have hexp_split : Real.exp (-‖η‖ ^ 2 / (4 * t)) =
                  Real.exp (-‖η‖ ^ 2 / (8 * t)) * Real.exp (-‖η‖ ^ 2 / (8 * t)) := by
                rw [← Real.exp_add]; congr 1; ring
              have hexp_tail : Real.exp (-‖η‖ ^ 2 / (8 * t)) ≤ Real.exp (-δ ^ 2 / (8 * t)) :=
                Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq_ge) (by positivity))
              have hpref : (4 * π * t) ^ (-(N : ℝ) / 2) =
                  2 ^ ((N : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) := by
                have h4π2 : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
                conv_rhs => rw [h4π2, Real.mul_rpow (by positivity) (by positivity)]
                rw [← mul_assoc, ← Real.rpow_add (two_pos : (0 : ℝ) < 2),
                  show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
              rw [hpref, hexp_split, show 4 * (2 * t) = 8 * t by ring]
              calc 2 ^ ((N : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) *
                    (Real.exp (-‖η‖ ^ 2 / (8 * t)) * Real.exp (-‖η‖ ^ 2 / (8 * t)))
                  ≤ 2 ^ ((N : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) *
                    (Real.exp (-δ ^ 2 / (8 * t)) * Real.exp (-‖η‖ ^ 2 / (8 * t))) := by gcongr
                _ = 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) *
                    ((4 * π * (2 * t)) ^ (-(N : ℝ) / 2) * Real.exp (-‖η‖ ^ 2 / (8 * t))) := by ring
            have hfar_pref_nn : 0 ≤ 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) * K (2 * t) η :=
              mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_nonneg _))
                (TauCeti.heatKernel_pos h2t_pos η).le
            calc K t η * ‖w (η, -t) - w 0‖
                ≤ (2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) * K (2 * t) η) * (2 * Mw) :=
                  mul_le_mul hK_le hw_diff_le (norm_nonneg _) hfar_pref_nn
              _ = (2 * Mw * 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t))) * K (2 * t) η := by
                  ring
        _ ≤ ∫ η : EuclideanSpace ℝ (Fin N),
              (2 * Mw * 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t))) * K (2 * t) η :=
            setIntegral_le_integral
              ((TauCeti.integrable_heatKernel h2t_pos).const_mul _)
              (Filter.Eventually.of_forall fun η ↦
                mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * Mw)
                  (Real.rpow_nonneg (by norm_num) _)) (Real.exp_nonneg _))
                  (TauCeti.heatKernel_pos h2t_pos η).le)
        _ = 2 * Mw * 2 ^ ((N : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) := by
            rw [integral_const_mul]; dsimp [K]
            rw [TauCeti.integral_heatKernel h2t_pos, mul_one]
    rw [Real.dist_eq, hdiff_eq]
    calc ‖(∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ, K t η * (w (η, -t) - w 0)) +
            ∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ, K t η * (w (η, -t) - w 0)‖
        ≤ ‖∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ, K t η * (w (η, -t) - w 0)‖ +
            ‖∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) δ)ᶜ, K t η * (w (η, -t) - w 0)‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnear_le (hfar_le.trans_lt hfar)
      _ = ε := add_halves ε
  have hF_split : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      piniWatsonAuxFunctional N w t =
        (∫ η : EuclideanSpace ℝ (Fin N), K t η * w (η, -t)) -
        (∫ η in (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))ᶜ, K t η * w (η, -t)) -
        (c₀ * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), w (η, -t)) +
        c₀ * Ψ t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hint_Kw : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ K t η * w (η, -t)) volume := by
      have hw_slice_cont : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ w (η, -t) :=
        hw_cd.continuous.comp
          (continuous_id.prodMk
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N) ↦ -t))
      exact ((TauCeti.integrable_heatKernel ht0).bdd_mul hw_slice_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun η ↦ hw_bound _)).congr
          (Filter.Eventually.of_forall fun η ↦ mul_comm _ _)
    have hsplit_ball :=
      integral_add_compl (s := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t))
        measurableSet_ball hint_Kw
    have hint_K_ball : IntegrableOn (fun η ↦ K t η * w (η, -t))
        (Metric.ball 0 (R t)) volume := hint_Kw.integrableOn
    have hint_c₀_ball : IntegrableOn (fun η ↦ c₀ * w (η, -t))
        (Metric.ball 0 (R t)) volume :=
      ((continuous_const.mul (hw_cd.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R t))).mono_set ball_subset_closedBall
    rw [piniWatsonAuxFunctional_apply]
    change Φ t + c₀ * Ψ t = _
    have hΦ_eq : Φ t =
        (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), K t η * w (η, -t)) -
          c₀ * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), w (η, -t) := by
      dsimp [Φ]
      rw [← integral_const_mul, ← integral_sub hint_K_ball hint_c₀_ball]
      refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ by ring
    rw [hΦ_eq]
    linarith
  have hlim_comb := (((hfull_tendsto.sub htail_zero).sub hconst_ball_zero).add
    ((tendsto_const_nhds (x := c₀)).mul hΨ_tendsto_zero))
  simp only [sub_zero, mul_zero, add_zero] at hlim_comb
  exact hlim_comb.congr' (hF_split.mono fun _ h ↦ h.symm)

/-- Continuity on $(0, 1)$ of the Pini–Watson derivative integrand `piniWatsonAuxDeriv N w`. -/
theorem continuousOn_piniWatsonAuxDeriv {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) :
    ContinuousOn (piniWatsonAuxDeriv N w) (Ioo 0 1) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.succ_le_iff.mp hN⟩⟩
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  let R : ℝ → ℝ := piniWatsonRadius N
  let Rmax : ℝ := Real.sqrt (2 * (N : ℝ)) + 1
  obtain ⟨Mw, hMw0, hw_bound⟩ := bound_of_continuous_hasCompactSupport hw_cd.continuous hw_supp
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  let a : ℝ := t₀ / 2
  let b : ℝ := (t₀ + 1) / 2
  have ha0 : 0 < a := half_pos ht₀.1
  have hb1 : b < 1 := by dsimp [b]; linarith [ht₀.2]
  have hab : t₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith [ht₀.1], by dsimp [b]; linarith [ht₀.2]⟩
  have hR_contAt : ∀ {t : ℝ}, 0 < t → ContinuousAt R t := by
    intro t ht
    rw [show R = fun s ↦ Real.sqrt (2 * (N : ℝ) * s * Real.log (1 / s))
      from funext (piniWatsonRadius_apply N)]
    refine Real.continuous_sqrt.continuousAt.comp ?_
    exact ((continuous_const.mul continuous_id).continuousAt.mul
      ((continuousAt_const.div continuousAt_id ht.ne').log (one_div_pos.mpr ht).ne'))
  let B₁ : ℝ := Mw * ((1 / 4) * (Rmax / a) ^ 2)
  have hB₁0 : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hint_lim : ContinuousAt
      (fun t : ℝ ↦ ∫ η : EuclideanSpace ℝ (Fin N),
        {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t}.indicator
          (fun y ↦ w (y, -t) * ((1 / 4) * (‖y‖ / t) ^ 2)) η) t₀ := by
    refine continuousAt_of_dominated (μ := volume)
      (bound := (closedBall (0 : EuclideanSpace ℝ (Fin N)) Rmax).indicator (fun _ ↦ B₁)) ?_ ?_
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)
        (hC := ENNReal.coe_ne_top)).integrable_indicator measurableSet_closedBall) ?_
    · refine .of_forall fun t ↦ ?_
      have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t} :=
        isOpen_lt continuous_norm continuous_const |>.measurableSet
      exact ((hw_cd.continuous.comp (continuous_id.prodMk continuous_const)).mul
        (continuous_const.mul ((continuous_norm.div_const t).pow 2))).aestronglyMeasurable.indicator
        hmeas
    · filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
      have ht0 : 0 < t := ha0.trans ht.1
      have ht1 : t < 1 := ht.2.trans hb1
      refine .of_forall fun η ↦ ?_
      by_cases hη : ‖η‖ < R t
      · have hη_max : η ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) Rmax := by
          rw [mem_closedBall, dist_zero_right]
          exact hη.le.trans ((piniWatsonRadius_le ht0 ht1).trans (by dsimp [Rmax]; linarith))
        rw [indicator_of_mem hη, indicator_of_mem hη_max, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hw_bound _) ?_ (abs_nonneg _) hMw0
        rw [abs_of_nonneg (by positivity)]
        have hη_le : ‖η‖ ≤ Rmax := by
          rw [mem_closedBall, dist_zero_right] at hη_max; exact hη_max
        gcongr
        exact ht.1.le
      · simp [hη, indicator_nonneg (fun _ _ ↦ hB₁0) η]
    · have hsphere0 : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (R t₀)) = 0 :=
        Measure.addHaar_sphere volume 0 (R t₀)
      have hae_ne : ∀ᵐ η : EuclideanSpace ℝ (Fin N) ∂volume, ‖η‖ ≠ R t₀ := by
        rw [ae_iff]
        have hset : {η : EuclideanSpace ℝ (Fin N) | ¬‖η‖ ≠ R t₀} =
            Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (R t₀) := by
          ext η; simp
        rw [hset]; exact hsphere0
      filter_upwards [hae_ne] with η hη_ne
      rcases lt_or_gt_of_ne hη_ne with hlt | hgt
      · have hev : (fun t : ℝ ↦ {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t}.indicator
            (fun y ↦ w (y, -t) * ((1 / 4) * (‖y‖ / t) ^ 2)) η) =ᶠ[𝓝 t₀]
            fun t ↦ w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2) := by
          filter_upwards [(hR_contAt ht₀.1).preimage_mem_nhds (Ioi_mem_nhds hlt)] with t ht
          simp [show ‖η‖ < R t from ht]
        have hc : ContinuousAt (fun t : ℝ ↦ w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2)) t₀ :=
          (hw_cd.continuous.comp (continuous_const.prodMk continuous_neg)).continuousAt.mul
            (continuousAt_const.mul ((continuousAt_const.div continuousAt_id ht₀.1.ne').pow 2))
        exact hc.congr_of_eventuallyEq hev
      · have hev : (fun t : ℝ ↦ {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t}.indicator
            (fun y ↦ w (y, -t) * ((1 / 4) * (‖y‖ / t) ^ 2)) η) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(hR_contAt ht₀.1).preimage_mem_nhds (Iio_mem_nhds hgt)] with t ht
          simp [not_lt.mpr (le_of_lt ht)]
        exact continuousAt_const.congr_of_eventuallyEq hev
  have heq_fn : piniWatsonAuxDeriv N w = fun t : ℝ ↦ -c₀ * ∫ η : EuclideanSpace ℝ (Fin N),
      {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t}.indicator
        (fun y ↦ w (y, -t) * ((1 / 4) * (‖y‖ / t) ^ 2)) η := by
    ext t
    have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t) =
        {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < R t} := by
      ext y; simp [mem_ball, dist_zero_right]
    rw [piniWatsonAuxDeriv_apply]
    dsimp [c₀, R]
    rw [hball_eq, integral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]
  rw [heq_fn]
  exact continuousAt_const.mul hint_lim

private lemma measurePreserving_piniWatsonSlice (N : ℕ) :
    MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.2, -p.1))
      (volume.prod volume) volume := by
  have hswap : MeasurePreserving (Prod.swap : ℝ × EuclideanSpace ℝ (Fin N) → SpaceTime N)
      (volume.prod volume)
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) :=
    Measure.measurePreserving_swap
  have hneg : MeasurePreserving (Homeomorph.refl (EuclideanSpace ℝ (Fin N)) |>.prodCongr
      (Homeomorph.neg ℝ)) ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume)
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  rw [Measure.volume_eq_prod]
  exact hneg.comp hswap

private lemma piniWatsonSlice_preimage {N : ℕ} (hN : 1 ≤ N) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.2, -p.1)) ⁻¹' piniWatsonBall 0 1 =
      {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball 0 (piniWatsonRadius N p.1)} := by
  ext ⟨t, η⟩
  simp only [mem_preimage, mem_ofPred_eq, mem_Ioo]
  by_cases ht : 0 < t ∧ t < 1
  · simp only [ht, true_and]
    exact (mem_ball_piniWatsonRadius_iff hN ht.1 ht.2 η).symm
  · simp only [ht, false_and, iff_false]
    intro hmem
    have hgeom := (mem_piniWatsonBall_iff_geom hN zero_lt_one).mp hmem
    simp only [Prod.fst_zero, sub_zero, Prod.snd_zero, zero_sub, neg_neg] at hgeom
    exact ht ⟨hgeom.1, hgeom.2.1⟩

private lemma setIntegral_piniWatsonBall_zero_one {N : ℕ} (hN : 1 ≤ N)
    {g : SpaceTime N → ℝ} (hg : IntegrableOn g (piniWatsonBall 0 1) volume) :
    (∫ ζ in piniWatsonBall 0 1, g ζ) =
      ∫ t in Ioo (0 : ℝ) 1,
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t), g (η, -t) := by
  let R : ℝ → ℝ := piniWatsonRadius N
  let e_homeo : ℝ × EuclideanSpace ℝ (Fin N) ≃ₜ SpaceTime N :=
    (Homeomorph.prodComm ℝ (EuclideanSpace ℝ (Fin N))).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ))
  have he_me : MeasurableEmbedding (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.2, -p.1)) :=
    e_homeo.measurableEmbedding
  have hmp := measurePreserving_piniWatsonSlice N
  let E_prod : Set (ℝ × EuclideanSpace ℝ (Fin N)) :=
    {p | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Metric.ball 0 (R p.1)}
  have hpreimg : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.2, -p.1)) ⁻¹' piniWatsonBall 0 1 =
      E_prod :=
    piniWatsonSlice_preimage hN
  have hE_meas : MeasurableSet E_prod :=
    hpreimg ▸ hmp.measurable (isOpen_piniWatsonBall 0 1).measurableSet
  have hint_prod : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ g (p.2, -p.1))
      E_prod (volume.prod volume) := by
    rw [← hpreimg]
    exact (hmp.integrableOn_comp_preimage he_me (f := g)).mpr hg
  have hint_ind : Integrable (E_prod.indicator fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ g (p.2, -p.1))
      (volume.prod volume) :=
    hint_prod.integrable_indicator hE_meas
  have hslice : ∀ t : ℝ,
      Prod.mk t ⁻¹' E_prod =
        if t ∈ Ioo (0 : ℝ) 1 then Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t) else ∅ := by
    intro t; ext η
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [E_prod, mem_preimage, mem_ofPred_eq, ht, true_and, ↓reduceIte]
    · simp only [E_prod, mem_preimage, mem_ofPred_eq, ht, false_and, ↓reduceIte,
        mem_empty_iff_false]
  have hind_slice : ∀ t : ℝ,
      (fun η : EuclideanSpace ℝ (Fin N) ↦
        E_prod.indicator (fun q ↦ g (q.2, -q.1)) (t, η)) =
      (Prod.mk t ⁻¹' E_prod).indicator (fun η ↦ g (η, -t)) := by
    intro t; ext η
    by_cases hη : (t, η) ∈ E_prod
    · have hη' : η ∈ Prod.mk t ⁻¹' E_prod := hη
      simp only [indicator_of_mem hη, indicator_of_mem hη']
    · have hη' : η ∉ Prod.mk t ⁻¹' E_prod := hη
      simp only [indicator_of_notMem hη, indicator_of_notMem hη']
  rw [← hmp.setIntegral_preimage_emb he_me g (piniWatsonBall 0 1), hpreimg]
  calc ∫ p in E_prod, g (p.2, -p.1) ∂(volume.prod volume)
      = ∫ p : ℝ × EuclideanSpace ℝ (Fin N),
          E_prod.indicator (fun q ↦ g (q.2, -q.1)) p ∂(volume.prod volume) :=
        (integral_indicator hE_meas).symm
    _ = ∫ t : ℝ, ∫ η : EuclideanSpace ℝ (Fin N),
          E_prod.indicator (fun q ↦ g (q.2, -q.1)) (t, η) :=
        MeasureTheory.integral_prod _ hint_ind
    _ = ∫ t : ℝ, ∫ η in Prod.mk t ⁻¹' E_prod, g (η, -t) := by
        congr 1; ext t
        rw [hind_slice t, integral_indicator (hE_meas.preimage measurable_prodMk_left)]
    _ = ∫ t in Ioo (0 : ℝ) 1,
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), g (η, -t) := by
        rw [← integral_indicator measurableSet_Ioo]
        congr 1; ext t
        rw [hslice t]
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · simp only [ht, ↓reduceIte, indicator_of_mem]
        · simp only [ht, ↓reduceIte, not_false_eq_true, indicator_of_notMem, setIntegral_empty]

/-- Fubini slice integrability on $(0, 1)$ of the spatial integral over the Pini–Watson ball
of radius `piniWatsonRadius N t`. -/
theorem integrableOn_ball_piniWatsonRadius {N : ℕ} (hN : 1 ≤ N)
    {g : SpaceTime N → ℝ} (hg : IntegrableOn g (piniWatsonBall 0 1) volume) :
    IntegrableOn (fun t : ℝ ↦
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t), g (η, -t))
      (Ioo (0 : ℝ) 1) volume := by
  let R : ℝ → ℝ := piniWatsonRadius N
  let e_homeo : ℝ × EuclideanSpace ℝ (Fin N) ≃ₜ SpaceTime N :=
    (Homeomorph.prodComm ℝ (EuclideanSpace ℝ (Fin N))).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ))
  have he_me : MeasurableEmbedding (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.2, -p.1)) :=
    e_homeo.measurableEmbedding
  have hmp := measurePreserving_piniWatsonSlice N
  let E_prod : Set (ℝ × EuclideanSpace ℝ (Fin N)) :=
    {p | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Metric.ball 0 (R p.1)}
  have hpreimg : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (p.2, -p.1)) ⁻¹' piniWatsonBall 0 1 =
      E_prod :=
    piniWatsonSlice_preimage hN
  have hE_meas : MeasurableSet E_prod :=
    hpreimg ▸ hmp.measurable (isOpen_piniWatsonBall 0 1).measurableSet
  have hint_prod : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ g (p.2, -p.1))
      E_prod (volume.prod volume) := by
    rw [← hpreimg]
    exact (hmp.integrableOn_comp_preimage he_me (f := g)).mpr hg
  have hint_ind : Integrable (E_prod.indicator fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ g (p.2, -p.1))
      (volume.prod volume) :=
    hint_prod.integrable_indicator hE_meas
  have hproj : Integrable (fun t : ℝ ↦ ∫ η : EuclideanSpace ℝ (Fin N),
      E_prod.indicator (fun q ↦ g (q.2, -q.1)) (t, η)) volume :=
    hint_ind.integral_prod_left
  have hslice : ∀ t : ℝ,
      Prod.mk t ⁻¹' E_prod =
        if t ∈ Ioo (0 : ℝ) 1 then Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t) else ∅ := by
    intro t; ext η
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [E_prod, mem_preimage, mem_ofPred_eq, ht, true_and, ↓reduceIte]
    · simp only [E_prod, mem_preimage, mem_ofPred_eq, ht, false_and, ↓reduceIte,
        mem_empty_iff_false]
  have hind_slice : ∀ t : ℝ,
      (fun η : EuclideanSpace ℝ (Fin N) ↦
        E_prod.indicator (fun q ↦ g (q.2, -q.1)) (t, η)) =
      (Prod.mk t ⁻¹' E_prod).indicator (fun η ↦ g (η, -t)) := by
    intro t; ext η
    by_cases hη : (t, η) ∈ E_prod
    · have hη' : η ∈ Prod.mk t ⁻¹' E_prod := hη
      simp only [indicator_of_mem hη, indicator_of_mem hη']
    · have hη' : η ∉ Prod.mk t ⁻¹' E_prod := hη
      simp only [indicator_of_notMem hη, indicator_of_notMem hη']
  have hproj_eq : (fun t : ℝ ↦ ∫ η : EuclideanSpace ℝ (Fin N),
      E_prod.indicator (fun q ↦ g (q.2, -q.1)) (t, η)) =
      (Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), g (η, -t)) := by
    ext t
    rw [hind_slice t, integral_indicator (hE_meas.preimage measurable_prodMk_left), hslice t]
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [ht, ↓reduceIte, indicator_of_mem]
    · simp only [ht, ↓reduceIte, not_false_eq_true, indicator_of_notMem, setIntegral_empty]
  rw [hproj_eq, integrable_indicator_iff measurableSet_Ioo] at hproj
  exact hproj

/-- Fubini evaluation $\int_0^1 F'(t)\, dt = -M_1(w)(0)$ for $w \in C^2_c(\mathbb{R}^{N+1})$. -/
theorem integral_Ioo_piniWatsonAuxDeriv {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w) :
    (∫ t in Ioo (0 : ℝ) 1, piniWatsonAuxDeriv N w t) = -piniWatsonAverage 1 w 0 := by
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  let R : ℝ → ℝ := piniWatsonRadius N
  obtain ⟨Mw, _, hw_bound⟩ := bound_of_continuous_hasCompactSupport hw_cd.continuous hw_supp
  have hint_pw : IntegrableOn (fun ζ : SpaceTime N ↦ w ζ * watsonKernel (-ζ))
      (piniWatsonBall 0 1) volume := by
    have hint_W := integrableOn_watsonKernel_sub hN (0 : SpaceTime N) zero_lt_one
    simp only [zero_sub] at hint_W
    refine (hint_W.const_mul Mw).mono'
      ((hw_cd.continuous.aestronglyMeasurable.restrict).mul hint_W.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isOpen_piniWatsonBall 0 1).measurableSet] with ζ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (watsonKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hw_bound _) (watsonKernel_nonneg _)
  have hset_eq : (∫ ζ in piniWatsonBall 0 1, w ζ * watsonKernel (-ζ)) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t),
        w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2) := by
    rw [setIntegral_piniWatsonBall_zero_one hN hint_pw]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
    rw [watsonKernel_apply]; simp
  have hderiv_eq : piniWatsonAuxDeriv N w = fun t ↦ -c₀ *
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t),
        w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2) := by
    ext t; exact piniWatsonAuxDeriv_apply N w t
  rw [hderiv_eq, integral_const_mul, ← hset_eq, piniWatsonAverage_apply]
  dsimp [c₀]
  simp only [mul_one, zero_sub, neg_mul]
  congr 1
  rw [show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring, Real.rpow_neg (by positivity), one_div,
    Real.inv_rpow (by positivity)]

theorem integral_piniWatsonBall_one_zero {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu : IsCaloricOn u Ω) (hsub : closure (piniWatsonBall 0 1) ⊆ Ω) :
    u 0 = piniWatsonAverage 1 u 0 := by
  classical
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_supp, hψ_tsupp⟩ :=
    (isCompact_closure_piniWatsonBall hN 0 zero_lt_one).exists_contDiff_cutoff hΩ hsub
  let w : SpaceTime N → ℝ := fun z ↦ ψ z * u z
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact (((hψ_cd.of_le (by simp)).contDiffOn.mul hu.contDiffOn_two).contDiffAt
        (hΩ.mem_nhds hz))
    · have hnot_tsupp : z ∈ (tsupport ψ)ᶜ := fun h ↦ hz (hψ_tsupp h)
      have hev : w =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot_tsupp] with y hy
        have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [w, hψ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_supp : HasCompactSupport w := hψ_supp.mul_right
  have hw_eq_u : ∀ z ∈ closure (piniWatsonBall 0 1), w z = u z := by
    intro z hz
    have h1 : ψ z = 1 := interior_subset (hψ_one hz)
    simp [w, h1]
  have hw_cal : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z = 0 := by
    intro z hz
    have hev : w =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_interior.mem_nhds (hψ_one hz)] with y hy
      have h1 : ψ y = 1 := interior_subset hy
      simp [w, h1]
    rw [heatOp_congr_nhds hev, hu.heatOp_eq_zero (hsub hz)]
  have hw0 : w 0 = u 0 := hw_eq_u 0 (zero_mem_closure_piniWatsonBall_one hN)
  have havg_eq : piniWatsonAverage 1 w 0 = piniWatsonAverage 1 u 0 := by
    simp only [piniWatsonAverage_apply]
    congr 1
    refine setIntegral_congr_fun (isOpen_piniWatsonBall 0 1).measurableSet fun z hz ↦ ?_
    rw [hw_eq_u z (subset_closure hz)]
  rw [← hw0, ← havg_eq]
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let R : ℝ → ℝ := piniWatsonRadius N
  obtain ⟨Mw, _, hw_bound⟩ := bound_of_continuous_hasCompactSupport hw_cd.continuous hw_supp
  have hF_deriv : ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (piniWatsonAuxFunctional N w) (piniWatsonAuxDeriv N w t₀) t₀ :=
    fun _ ht₀ ↦ hasDerivAt_piniWatsonAuxFunctional hN hw_cd hw_supp hw_cal ht₀
  have hF_tendsto_one : Tendsto (piniWatsonAuxFunctional N w) (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
    tendsto_piniWatsonAuxFunctional_one hN hw_cd hw_supp
  have hF_tendsto_zero : Tendsto (piniWatsonAuxFunctional N w) (nhdsWithin 0 (Ioi 0)) (𝓝 (w 0)) :=
    tendsto_piniWatsonAuxFunctional_zero hN hw_cd hw_supp
  have hF'_cont : ContinuousOn (piniWatsonAuxDeriv N w) (Ioo 0 1) :=
    continuousOn_piniWatsonAuxDeriv hN hw_cd hw_supp
  have hfubini : (∫ t in Ioo (0 : ℝ) 1, piniWatsonAuxDeriv N w t) = -piniWatsonAverage 1 w 0 :=
    integral_Ioo_piniWatsonAuxDeriv hN hw_cd hw_supp
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt_half : ∀ n, ε n < 1 / 2 := fun n ↦ by
    dsimp [ε]
    have hn : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_lt_one_div_of_lt two_pos hn
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1mε_tendsto : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε_tendsto
  have hε_gt0 : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto, .of_forall hε_pos⟩
  have h1mε_lt1 : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (nhdsWithin 1 (Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1mε_tendsto, .of_forall fun n ↦ sub_lt_self 1 (hε_pos n)⟩
  have hftc : ∀ n : ℕ, ∫ t in ε n..(1 - ε n), piniWatsonAuxDeriv N w t =
      piniWatsonAuxFunctional N w (1 - ε n) - piniWatsonAuxFunctional N w (ε n) := by
    intro n
    have hle : ε n ≤ 1 - ε n := by linarith [hε_lt_half n]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (fun t ht ↦
        (hF_deriv t ⟨by linarith [ht.1, hε_pos n], by linarith [ht.2, hε_pos n]⟩).continuousAt
          |>.continuousWithinAt)
      (fun t ht ↦ hF_deriv t ⟨by linarith [ht.1, hε_pos n], by linarith [ht.2, hε_pos n]⟩)
      ((hF'_cont.mono fun t ht ↦
        ⟨by linarith [ht.1, hε_pos n], by linarith [ht.2, hε_pos n]⟩).intervalIntegrable_of_Icc hle)
  have hint_F'_Ioo : IntegrableOn (piniWatsonAuxDeriv N w) (Ioo (0 : ℝ) 1) volume := by
    have hmeas : AEStronglyMeasurable (piniWatsonAuxDeriv N w) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hF'_cont.aestronglyMeasurable measurableSet_Ioo
    have hint_W := integrableOn_watsonKernel_sub hN (0 : SpaceTime N) zero_lt_one
    simp only [zero_sub] at hint_W
    let g_abs : ℝ → ℝ := fun t ↦ c₀ * Mw * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t),
      (1 / 4) * (‖η‖ / t) ^ 2
    have h_abs_int : IntegrableOn g_abs (Ioo (0 : ℝ) 1) volume := by
      have hball_int := integrableOn_ball_piniWatsonRadius hN hint_W
      have hball_eq : IntegrableOn (fun t : ℝ ↦
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t),
            (1 / 4) * (‖η‖ / t) ^ 2) (Ioo (0 : ℝ) 1) volume := by
        refine hball_int.congr_fun ?_ measurableSet_Ioo
        intro t _
        refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
        rw [watsonKernel_apply]; simp
      exact hball_eq.const_mul (c₀ * Mw)
    refine h_abs_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hnorm_eq : ‖piniWatsonAuxDeriv N w t‖ =
        c₀ * |∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t),
          w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2)| := by
      rw [piniWatsonAuxDeriv_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc₀_pos]
    rw [hnorm_eq]
    dsimp [g_abs, R]
    rw [mul_assoc]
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
        Mw * ((1 / 4) * (‖η‖ / t) ^ 2))
        (Metric.ball 0 (piniWatsonRadius N t)) volume :=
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
  have hint_tendsto : Tendsto (fun n : ℕ ↦ ∫ t in ε n..(1 - ε n), piniWatsonAuxDeriv N w t)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, piniWatsonAuxDeriv N w t)) := by
    have heq : ∀ n : ℕ, (∫ t in ε n..(1 - ε n), piniWatsonAuxDeriv N w t) =
        ∫ t in Ioo (0 : ℝ) 1, (Ioo (ε n) (1 - ε n)).indicator (piniWatsonAuxDeriv N w) t := by
      intro n
      have hle : ε n ≤ 1 - ε n := by linarith [hε_lt_half n]
      have hsub_Ioo : Ioo (ε n) (1 - ε n) ⊆ Ioo (0 : ℝ) 1 :=
        fun t ht ↦ ⟨by linarith [ht.1, hε_pos n], by linarith [ht.2, hε_pos n]⟩
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
        setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_Ioo]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖piniWatsonAuxDeriv N w t‖)
      (fun n ↦ (hint_F'_Ioo.aestronglyMeasurable.indicator measurableSet_Ioo))
      hint_F'_Ioo.norm
      (fun n ↦ Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t _ ↦ by
        rw [norm_indicator_eq_indicator_norm]
        by_cases ht_mem : t ∈ Ioo (ε n) (1 - ε n)
        · simp [ht_mem]
        · simp [ht_mem])
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t ht ↦ ?_)
    have h1 : ∀ᶠ n in atTop, ε n < t := hε_tendsto (Iio_mem_nhds ht.1)
    have h2 : ∀ᶠ n in atTop, t < 1 - ε n := h1mε_tendsto (Ioi_mem_nhds ht.2)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.find (eventually_atTop.mp (h1.and h2))) ?_
    intro n hn
    have hboth : t ∈ Ioo (ε n) (1 - ε n) := Nat.find_spec (eventually_atTop.mp (h1.and h2)) n hn
    rw [indicator_of_mem hboth]
  have hrhs_tendsto : Tendsto (fun n : ℕ ↦
      piniWatsonAuxFunctional N w (1 - ε n) - piniWatsonAuxFunctional N w (ε n))
      atTop (𝓝 (0 - w 0)) :=
    (hF_tendsto_one.comp h1mε_lt1).sub (hF_tendsto_zero.comp hε_gt0)
  have hlhs_eq : (fun n : ℕ ↦ ∫ t in ε n..(1 - ε n), piniWatsonAuxDeriv N w t) =
      fun n ↦ piniWatsonAuxFunctional N w (1 - ε n) - piniWatsonAuxFunctional N w (ε n) :=
    funext hftc
  rw [hlhs_eq] at hint_tendsto
  have hfinal := tendsto_nhds_unique hint_tendsto hrhs_tendsto
  rw [hfubini] at hfinal
  linarith

end Papers.arxiv_2106_10475

end

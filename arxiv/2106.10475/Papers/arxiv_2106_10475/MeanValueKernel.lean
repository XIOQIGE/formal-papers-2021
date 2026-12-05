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

public import Papers.arxiv_2106_10475.RadialCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Pini–Watson Kernel Derivative and Boundary Limits

This module establishes the derivative identity and boundary limits for the Pini–Watson auxiliary
integral functional on the unit Pini–Watson ball $\Omega_1(0)$, yielding the unit-ball caloric mean
value identity (`integral_piniWatsonBall_one_zero`).

## Main declarations

* `Papers.arxiv_2106_10475.piniWatsonRadius`: the Pini–Watson ball spatial slice radius
  $R(t) = \sqrt{2 N t \log(1 / t)}$.
* `Papers.arxiv_2106_10475.piniWatsonAuxFunctional`,
  `Papers.arxiv_2106_10475.piniWatsonAuxDeriv`: the regularized kernel integral $F(t)$ and its
  exact derivative $F'(t)$.
* `Papers.arxiv_2106_10475.hasDerivAt_piniWatsonAuxFunctional`: differentiation of $F(t)$ for
  $t \in (0, 1)$.
* `Papers.arxiv_2106_10475.tendsto_piniWatsonAuxFunctional_one`,
  `Papers.arxiv_2106_10475.tendsto_piniWatsonAuxFunctional_zero`: boundary limits
  $\lim_{t \to 1^-} F(t) = 0$ and $\lim_{t \to 0^+} F(t) = w(0)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Interval

/-- Spatial slice radius $R(t) = \sqrt{2 N t \log(1 / t)}$ of the unit Pini–Watson ball
$\Omega_1(0)$ at negative time $-t$. -/
def piniWatsonRadius (N : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 * (N : ℝ) * t * Real.log (1 / t))

/-- Pointwise unfolding of `piniWatsonRadius`. -/
theorem piniWatsonRadius_def (N : ℕ) (t : ℝ) :
    piniWatsonRadius N t = Real.sqrt (2 * (N : ℝ) * t * Real.log (1 / t)) := by
  rw [piniWatsonRadius]

@[simp, grind =]
theorem piniWatsonRadius_apply (N : ℕ) (t : ℝ) :
    piniWatsonRadius N t = Real.sqrt (2 * (N : ℝ) * t * Real.log (1 / t)) := by
  rw [piniWatsonRadius]

theorem piniWatsonRadius_pos {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < piniWatsonRadius N t := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hlog : 0 < Real.log (1 / t) := Real.log_pos ((one_lt_div ht0).mpr ht1)
  rw [piniWatsonRadius_apply]
  exact Real.sqrt_pos.mpr (by positivity)

theorem piniWatsonRadius_sq {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    piniWatsonRadius N t ^ 2 = 2 * (N : ℝ) * t * Real.log (1 / t) := by
  have hlog : 0 < Real.log (1 / t) := Real.log_pos ((one_lt_div ht0).mpr ht1)
  rw [piniWatsonRadius_apply]
  exact Real.sq_sqrt (by positivity)

theorem piniWatsonRadius_le {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    piniWatsonRadius N t ≤ Real.sqrt (2 * (N : ℝ)) := by
  rw [piniWatsonRadius_apply]
  refine Real.sqrt_le_sqrt ?_
  have hlog_le : Real.log (1 / t) ≤ 1 / t :=
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)).trans (by linarith)
  calc 2 * (N : ℝ) * t * Real.log (1 / t) ≤ 2 * (N : ℝ) * t * (1 / t) := by gcongr
    _ = 2 * (N : ℝ) := by field_simp

theorem mem_ball_piniWatsonRadius_iff {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (η : EuclideanSpace ℝ (Fin N)) :
    η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t) ↔
      (η, -t) ∈ piniWatsonBall 0 1 := by
  rw [mem_ball, dist_zero_right, mem_piniWatsonBall_iff_geom hN zero_lt_one]
  simp only [Prod.fst_zero, sub_zero, Prod.snd_zero, zero_sub, neg_neg]
  refine ⟨fun hlt ↦ ⟨ht0, ht1, ?_⟩, fun ⟨_, _, hlt⟩ ↦ ?_⟩
  · calc ‖η‖ ^ 2 < piniWatsonRadius N t ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg η) two_ne_zero
      _ = 2 * (N : ℝ) * t * Real.log (1 / t) := piniWatsonRadius_sq ht0 ht1
  · rw [← piniWatsonRadius_sq ht0 ht1] at hlt
    by_contra hnot
    rw [not_lt] at hnot
    linarith [pow_le_pow_left₀ (piniWatsonRadius_pos hN ht0 ht1).le hnot 2]

theorem hasDerivAt_piniWatsonRadius {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (piniWatsonRadius N)
      (((N : ℝ) * (Real.log (1 / t) - 1)) / piniWatsonRadius N t) t := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hlog : 0 < Real.log (1 / t) := Real.log_pos ((one_lt_div ht0).mpr ht1)
  have hrad_pos : 0 < 2 * (N : ℝ) * t * Real.log (1 / t) := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) (-t⁻¹) t := by
    have heq : (fun s : ℝ ↦ Real.log (1 / s)) = fun s ↦ -Real.log s := by
      ext s; rw [one_div, Real.log_inv]
    rw [heq]
    exact (Real.hasDerivAt_log ht0.ne').neg
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (N : ℝ) * s * Real.log (1 / s))
      (2 * (N : ℝ) * (Real.log (1 / t) - 1)) t := by
    have hmul := ((hasDerivAt_id t).const_mul (2 * (N : ℝ))).mul h1
    refine hmul.congr_deriv ?_
    have ht_ne : t ≠ 0 := ht0.ne'
    simp only [id_eq]
    field_simp
    ring
  rw [show piniWatsonRadius N = fun s ↦ Real.sqrt (2 * (N : ℝ) * s * Real.log (1 / s))
    from funext (piniWatsonRadius_apply N)]
  refine ((Real.hasDerivAt_sqrt hrad_pos.ne').comp t h2).congr_deriv ?_
  have hR_ne : Real.sqrt (2 * (N : ℝ) * t * Real.log (1 / t)) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad_pos).ne'
  dsimp only
  field_simp

theorem tendsto_piniWatsonRadius_one (N : ℕ) :
    Tendsto (piniWatsonRadius N) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (N : ℝ) * t * Real.log (1 / t))
      (nhdsWithin 1 (Iio 1)) (𝓝 (2 * (N : ℝ) * 1 * Real.log (1 / 1))) :=
    ((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_const.div continuousAt_id one_ne_zero).log
        (by norm_num : ((1 : ℝ) / 1) ≠ 0))).continuousWithinAt
  simp only [mul_one, div_one, Real.log_one, mul_zero] at hlim
  rw [show piniWatsonRadius N = fun s ↦ Real.sqrt (2 * (N : ℝ) * s * Real.log (1 / s))
    from funext (piniWatsonRadius_apply N)]
  have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simpa [Real.sqrt_zero, Function.comp_def] using hc

theorem tendsto_piniWatsonRadius_zero (N : ℕ) :
    Tendsto (piniWatsonRadius N) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hmul_log : Tendsto (fun t : ℝ ↦ t * Real.log t) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (N : ℝ) * t * Real.log (1 / t))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have heq : (fun t : ℝ ↦ 2 * (N : ℝ) * t * Real.log (1 / t)) =
        fun t : ℝ ↦ -(2 * (N : ℝ)) * (t * Real.log t) := by
      ext t; rw [one_div, Real.log_inv]; ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := -(2 * (N : ℝ)))).mul hmul_log
  rw [show piniWatsonRadius N = fun s ↦ Real.sqrt (2 * (N : ℝ) * s * Real.log (1 / s))
    from funext (piniWatsonRadius_apply N)]
  have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simpa [Real.sqrt_zero, Function.comp_def] using hc

/-- Auxiliary Pini–Watson log-kernel
$\varphi(t, \eta) = \frac{|\eta|^2}{4 t} + \frac{N}{2}\log t$. -/
def piniWatsonLogKernel (N : ℕ) (t : ℝ) (η : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log t

@[simp, grind =]
theorem piniWatsonLogKernel_apply (N : ℕ) (t : ℝ) (η : EuclideanSpace ℝ (Fin N)) :
    piniWatsonLogKernel N t η = ‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log t := by
  rw [piniWatsonLogKernel]

theorem bound_of_continuous_hasCompactSupport {N : ℕ} {w : SpaceTime N → ℝ}
    (hw_cont : Continuous w) (hw_supp : HasCompactSupport w) :
    ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ z : SpaceTime N, ‖w z‖ ≤ Mw := by
  obtain ⟨Mw_raw, hMw_raw⟩ := hw_supp.isCompact.exists_bound_of_continuousOn hw_cont.continuousOn
  refine ⟨max Mw_raw 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport w
  · exact (hMw_raw z hz).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Regularized auxiliary Pini–Watson functional $F(t)$ for $t \in (0, 1)$. -/
def piniWatsonAuxFunctional (N : ℕ) (w : SpaceTime N → ℝ) (t : ℝ) : ℝ :=
  (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
      (TauCeti.heatKernel t η - (4 * Real.pi) ^ (-(N : ℝ) / 2)) * w (η, -t)) +
    (4 * Real.pi) ^ (-(N : ℝ) / 2) *
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
        piniWatsonLogKernel N t η * w (η, -t)

theorem piniWatsonAuxFunctional_apply (N : ℕ) (w : SpaceTime N → ℝ) (t : ℝ) :
    piniWatsonAuxFunctional N w t =
      (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
          (TauCeti.heatKernel t η - (4 * Real.pi) ^ (-(N : ℝ) / 2)) * w (η, -t)) +
        (4 * Real.pi) ^ (-(N : ℝ) / 2) *
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
            piniWatsonLogKernel N t η * w (η, -t) := by
  rw [piniWatsonAuxFunctional]

/-- Expected derivative $F'(t)$ of the auxiliary Pini–Watson functional for $t \in (0, 1)$. -/
def piniWatsonAuxDeriv (N : ℕ) (w : SpaceTime N → ℝ) (t : ℝ) : ℝ :=
  -((4 * Real.pi) ^ (-(N : ℝ) / 2)) *
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
      w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2)

theorem piniWatsonAuxDeriv_apply (N : ℕ) (w : SpaceTime N → ℝ) (t : ℝ) :
    piniWatsonAuxDeriv N w t =
      -((4 * Real.pi) ^ (-(N : ℝ) / 2)) *
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (piniWatsonRadius N t),
          w (η, -t) * ((1 / 4) * (‖η‖ / t) ^ 2) := by
  rw [piniWatsonAuxDeriv]

private theorem heatKernel_eq_on_piniWatsonRadius {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {η : EuclideanSpace ℝ (Fin N)} (hη : ‖η‖ = piniWatsonRadius N t) :
    TauCeti.heatKernel t η = (4 * Real.pi) ^ (-(N : ℝ) / 2) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, hη, piniWatsonRadius_sq ht0 ht1]
  have ht_ne : t ≠ 0 := ht0.ne'
  have hexp_arg : -(2 * (N : ℝ) * t * Real.log (1 / t)) / (4 * t) =
      Real.log t * ((N : ℝ) / 2) := by
    rw [one_div, Real.log_inv]; field_simp; ring
  rw [hexp_arg, ← Real.rpow_def_of_pos ht0, mul_rpow (by positivity) ht0.le, mul_assoc,
    ← Real.rpow_add ht0, show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]

private theorem piniWatsonLogKernel_eq_zero_on_radius {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {η : EuclideanSpace ℝ (Fin N)} (hη : ‖η‖ = piniWatsonRadius N t) :
    piniWatsonLogKernel N t η = 0 := by
  have ht_ne : t ≠ 0 := ht0.ne'
  simp only [piniWatsonLogKernel_apply, hη, piniWatsonRadius_sq ht0 ht1, one_div, Real.log_inv]
  field_simp
  ring

private theorem gradient_heatKernel_eq {N : ℕ} {t : ℝ}
    (x : EuclideanSpace ℝ (Fin N)) :
    gradient (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin N) → ℝ) x =
      (-(1 / (2 * t)) * TauCeti.heatKernel t x) • x := by
  have hsq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin N)) x
  have h1 : HasDerivAt (fun u : ℝ ↦
        (4 * π * t) ^ (-(N : ℝ) / 2) * Real.exp (-u / (4 * t)))
      (-(1 / (4 * t)) * TauCeti.heatKernel t x) (‖x‖ ^ 2) := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -u / (4 * t)) (-(1 / (4 * t))) (‖x‖ ^ 2) := by
      refine ((hasDerivAt_id _).neg.div_const (4 * t)).congr_deriv ?_; ring
    refine ((hlin.exp).const_mul ((4 * π * t) ^ (-(N : ℝ) / 2))).congr_deriv ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]; ring
  have hcomp := _root_.HasDerivAt.comp_hasGradientAt
    (g := fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) h1 hsq
  have heq_f : (fun u : ℝ ↦ (4 * π * t) ^ (-(N : ℝ) / 2) * Real.exp (-u / (4 * t))) ∘
      (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) =
      (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin N) → ℝ) := by
    ext z
    simp only [Function.comp_apply]
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  rw [heq_f] at hcomp
  exact (by rwa [smul_smul, show -(1 / (4 * t)) * TauCeti.heatKernel t x * 2 =
    -(1 / (2 * t)) * TauCeti.heatKernel t x by ring] at hcomp :
    HasGradientAt (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin N) → ℝ)
      ((-(1 / (2 * t)) * TauCeti.heatKernel t x) • x) x).gradient

private theorem gradient_piniWatsonKernelCombination {N : ℕ} (t : ℝ)
    (η : EuclideanSpace ℝ (Fin N)) :
    let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦
        TauCeti.heatKernel t z - c₀ + c₀ * piniWatsonLogKernel N t z)
      ((-(1 / (2 * t)) * TauCeti.heatKernel t η + c₀ / (2 * t)) • η) η := by
  intro c₀
  have hsq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) ((2 : ℝ) • η) η := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin N)) η
  have h1 : HasDerivAt (fun u : ℝ ↦
        (4 * π * t) ^ (-(N : ℝ) / 2) * Real.exp (-u / (4 * t)) - c₀ +
          c₀ * (u / (4 * t) + ((N : ℝ) / 2) * Real.log t))
      (-(1 / (4 * t)) * TauCeti.heatKernel t η + c₀ / (4 * t)) (‖η‖ ^ 2) := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -u / (4 * t)) (-(1 / (4 * t))) (‖η‖ ^ 2) := by
      refine ((hasDerivAt_id _).neg.div_const (4 * t)).congr_deriv ?_; ring
    have ha := ((hlin.exp).const_mul ((4 * π * t) ^ (-(N : ℝ) / 2))).sub_const c₀
    have hb := (((hasDerivAt_id (‖η‖ ^ 2)).div_const (4 * t)).add_const
      (((N : ℝ) / 2) * Real.log t)).const_mul c₀
    refine (ha.add hb).congr_deriv ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]; ring
  have hcomp := _root_.HasDerivAt.comp_hasGradientAt
    (g := fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) h1 hsq
  have heq_f : (fun u : ℝ ↦
        (4 * π * t) ^ (-(N : ℝ) / 2) * Real.exp (-u / (4 * t)) - c₀ +
          c₀ * (u / (4 * t) + ((N : ℝ) / 2) * Real.log t)) ∘
      (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) =
      fun z : EuclideanSpace ℝ (Fin N) ↦
        TauCeti.heatKernel t z - c₀ + c₀ * piniWatsonLogKernel N t z := by
    ext z; simp only [Function.comp_apply, piniWatsonLogKernel_apply]
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  rw [heq_f] at hcomp
  rwa [smul_smul, show (-(1 / (4 * t)) * TauCeti.heatKernel t η + c₀ / (4 * t)) * 2 =
    -(1 / (2 * t)) * TauCeti.heatKernel t η + c₀ / (2 * t) by ring] at hcomp

theorem hasDerivAt_piniWatsonAuxFunctional {N : ℕ} (hN : 1 ≤ N) {w : SpaceTime N → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w)
    (hw_cal : ∀ z ∈ closure (piniWatsonBall 0 1), heatOp w z = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (piniWatsonAuxFunctional N w) (piniWatsonAuxDeriv N w t₀) t₀ := by
  have hN_pos : 0 < N := Nat.succ_le_iff.mp hN
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let c₀ : ℝ := (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let R : ℝ → ℝ := piniWatsonRadius N
  have hR_pos : ∀ {t : ℝ}, 0 < t → t < 1 → 0 < R t :=
    fun ht0 ht1 ↦ piniWatsonRadius_pos hN ht0 ht1
  have hR_sq : ∀ {t : ℝ}, 0 < t → t < 1 → R t ^ 2 = 2 * (N : ℝ) * t * Real.log (1 / t) :=
    fun ht0 ht1 ↦ piniWatsonRadius_sq ht0 ht1
  have hR_le : ∀ {t : ℝ}, 0 < t → t < 1 → R t ≤ Real.sqrt (2 * (N : ℝ)) :=
    fun ht0 ht1 ↦ piniWatsonRadius_le ht0 ht1
  let Rmax : ℝ := Real.sqrt (2 * (N : ℝ)) + 1
  have hRmax_pos : 0 < Rmax := by dsimp [Rmax]; positivity
  let K : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t η ↦ TauCeti.heatKernel t η
  let φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := piniWatsonLogKernel N
  obtain ⟨Mw, hMw0, hw_bound_norm⟩ := bound_of_continuous_hasCompactSupport hw_cd.continuous hw_supp
  have hw_bound : ∀ z : SpaceTime N, |w z| ≤ Mw := fun z ↦ by
    simpa [Real.norm_eq_abs] using hw_bound_norm z
  obtain ⟨Mdw_raw, hMdw_raw⟩ := hw_supp.isCompact.exists_bound_of_continuousOn
    ((hw_cd.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const : Continuous fun _ : SpaceTime N ↦
        ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ)))).continuousOn
  let Mdw : ℝ := max Mdw_raw 0
  have hMdw0 : 0 ≤ Mdw := le_max_right _ _
  have hdw_bound : ∀ z : SpaceTime N, |fderiv ℝ w z (0, 1)| ≤ Mdw := by
    intro z
    by_cases hz : z ∈ tsupport w
    · rw [← Real.norm_eq_abs]; exact (hMdw_raw z hz).trans (le_max_left Mdw_raw 0)
    · have hev : w =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfz : fderiv ℝ w z = 0 := by rw [hev.fderiv_eq]; simp
      simp [hfz, hMdw0]
  let a : ℝ := t₀ / 2
  let b : ℝ := (t₀ + 1) / 2
  have ha0 : 0 < a := half_pos ht₀.1
  have ha1 : a < 1 := by dsimp [a]; linarith [ht₀.2]
  have hb0 : 0 < b := by dsimp [b]; linarith [ht₀.1]
  have hb1 : b < 1 := by dsimp [b]; linarith [ht₀.2]
  have hab : t₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith [ht₀.1], by dsimp [b]; linarith [ht₀.2]⟩
  let H : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun t η ↦ (K t η - c₀ + c₀ * φ t η) * w (η, -t)
  have hF_ball : ∀ {t : ℝ}, 0 < t → t < 1 →
      piniWatsonAuxFunctional N w t =
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), H t η := by
    intro t ht0 ht1
    have hint_K : IntegrableOn (fun η ↦ (K t η - c₀) * w (η, -t))
        (Metric.ball 0 (R t)) volume :=
      ((((TauCeti.contDiff_heatKernel (k := 2) t).continuous.sub continuous_const).mul
        (hw_cd.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (R t))).mono_set ball_subset_closedBall
    have hint_φ : IntegrableOn (fun η ↦ c₀ * (φ t η * w (η, -t)))
        (Metric.ball 0 (R t)) volume :=
      ((continuous_const.mul
        ((((continuous_norm.pow 2).div_const (4 * t)).add continuous_const).mul
          (hw_cd.continuous.comp
            (continuous_id.prodMk continuous_const)))).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 (R t))).mono_set ball_subset_closedBall
    rw [piniWatsonAuxFunctional_apply]
    change (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), (K t η - c₀) * w (η, -t)) +
        c₀ * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t), φ t η * w (η, -t) = _
    rw [← integral_const_mul, ← integral_add hint_K hint_φ]
    refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
    dsimp [H]; ring
  have hF_unit : ∀ t ∈ Ioo a b, piniWatsonAuxFunctional N w t =
      (R t) ^ N * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, H t (R t • y) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans ht.1
    have ht1 : t < 1 := ht.2.trans hb1
    rw [hF_ball ht0 ht1, setIntegral_ball_smul (hR_pos ht0 ht1)]
  let R' : ℝ → ℝ := fun t ↦ ((N : ℝ) * (Real.log (1 / t) - 1)) / R t
  let H_t : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t η ↦
    (Laplacian.laplacian (K t) η + c₀ * (-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t))) *
        w (η, -t) -
      (K t η - c₀ + c₀ * φ t η) * (fderiv ℝ w (η, -t) (0, 1))
  let H_η : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun t η ↦
    ((-(1 / (2 * t)) * K t η + c₀ / (2 * t)) * w (η, -t)) • η +
      (K t η - c₀ + c₀ * φ t η) • gradient (fun x ↦ w (x, -t)) η
  let J : ℝ → ℝ := fun t ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, H t (R t • y)
  let J' : ℝ → ℝ := fun t ↦
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      (H_t t (R t • y) + R' t * inner ℝ (H_η t (R t • y)) y)
  let r_low : ℝ := Real.sqrt (2 * (N : ℝ) * a * Real.log (1 / b))
  have hr_low_pos : 0 < r_low := by
    dsimp [r_low]
    have hlog : 0 < Real.log (1 / b) := Real.log_pos ((one_lt_div hb0).mpr hb1)
    exact Real.sqrt_pos.mpr (by positivity)
  have hR_ge_low : ∀ t ∈ Ioo a b, r_low ≤ R t := by
    intro t ht
    have ht0 : 0 < t := ha0.trans ht.1
    dsimp [r_low, R, piniWatsonRadius]
    refine Real.sqrt_le_sqrt ?_
    have hlog_le : Real.log (1 / b) ≤ Real.log (1 / t) :=
      Real.log_le_log (one_div_pos.mpr hb0) (one_div_le_one_div_of_le ht0 ht.2.le)
    have hlog_pos : 0 < Real.log (1 / b) := Real.log_pos ((one_lt_div hb0).mpr hb1)
    gcongr
    exact ht.1.le
  obtain ⟨Mgrad_w_raw, hMgrad_w_raw⟩ := hw_supp.isCompact.exists_bound_of_continuousOn
    ((hw_cd.continuous_fderiv (by norm_num)).continuousOn)
  let Mgrad_w : ℝ := max Mgrad_w_raw 0
  have hMgrad_w0 : 0 ≤ Mgrad_w := le_max_right _ _
  have hgrad_w_bound : ∀ z : SpaceTime N, ‖fderiv ℝ w z‖ ≤ Mgrad_w := by
    intro z
    by_cases hz : z ∈ tsupport w
    · exact (hMgrad_w_raw z hz).trans (le_max_left _ _)
    · have hev : w =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfz : fderiv ℝ w z = 0 := by rw [hev.fderiv_eq]; simp
      simp [hfz, hMgrad_w0]
  let B_Ht : ℝ :=
    ((Rmax ^ 2 / (4 * a ^ 2) + (N : ℝ) / (2 * a)) * (4 * π * a) ^ (-(N : ℝ) / 2) +
        c₀ * (Rmax ^ 2 / (4 * a ^ 2) + (N : ℝ) / (2 * a))) * Mw +
      ((4 * π * a) ^ (-(N : ℝ) / 2) + c₀ +
        c₀ * (Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a|)) * Mdw
  let B_R' : ℝ := ((N : ℝ) * (|Real.log a| + 1)) / r_low
  let B_Hη : ℝ :=
    ((1 / (2 * a) * (4 * π * a) ^ (-(N : ℝ) / 2) + c₀ / (2 * a)) * Mw) * Rmax +
      ((4 * π * a) ^ (-(N : ℝ) / 2) + c₀ +
        c₀ * (Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a|)) * Mgrad_w
  let B_J : ℝ := B_Ht + B_R' * B_Hη
  have hB_J0 : 0 ≤ B_J := by dsimp [B_J, B_Ht, B_R', B_Hη]; positivity
  have hH_cont : ∀ t : ℝ, Continuous (H t) := fun t ↦ by
    have hc1 : Continuous (K t) := (TauCeti.contDiff_heatKernel (k := 2) t).continuous
    have hc2 : Continuous (φ t) := by
      rw [show φ t = fun η : EuclideanSpace ℝ (Fin N) ↦ ‖η‖ ^ 2 / (4 * t) +
        ((N : ℝ) / 2) * Real.log t from funext (piniWatsonLogKernel_apply N t)]
      exact ((continuous_norm.pow 2).div_const (4 * t)).add continuous_const
    have hcw : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ w (η, -t) :=
      hw_cd.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((hc1.sub continuous_const).add (continuous_const.mul hc2)).mul hcw
  have hH_comp_cont : ∀ t : ℝ,
      Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ H t (R t • y)) := fun t ↦
    (hH_cont t).comp (continuous_const_smul (R t))
  have hJ_deriv : HasDerivAt J (J' t₀) t₀ := by
    have hB_J_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ B_J)
        (Metric.ball 0 1) volume :=
      (((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N) ↦
          B_J).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Metric.ball 0 1))
      (F := fun t y ↦ H t (R t • y))
      (F' := fun t y ↦ H_t t (R t • y) + R' t * inner ℝ (H_η t (R t • y)) y)
      (bound := fun _ ↦ B_J)
      (Ioo_mem_nhds hab.1 hab.2) ?_ ?_ ?_ ?_ hB_J_int ?_).2
    · refine .of_forall fun t ↦ (hH_comp_cont t).aestronglyMeasurable
    · exact ((hH_comp_cont t₀).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    · have hc_Ht : Continuous (H_t t₀) := by
        have hc1 : Continuous (Laplacian.laplacian (K t₀)) :=
          (TauCeti.contDiff_heatKernel (k := 2) t₀).continuous_laplacian
        have hc2 : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦
            c₀ * (-‖η‖ ^ 2 / (4 * t₀ ^ 2) + (N : ℝ) / (2 * t₀)) :=
          continuous_const.mul ((((continuous_norm.pow 2).neg).div_const (4 * t₀ ^ 2)).add
            continuous_const)
        have hcw : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ w (η, -t₀) :=
          hw_cd.continuous.comp (continuous_id.prodMk continuous_const)
        have hcK : Continuous (K t₀) := (TauCeti.contDiff_heatKernel (k := 2) t₀).continuous
        have hcφ : Continuous (φ t₀) := by
          rw [show φ t₀ = fun η : EuclideanSpace ℝ (Fin N) ↦ ‖η‖ ^ 2 / (4 * t₀) +
            ((N : ℝ) / 2) * Real.log t₀ from funext (piniWatsonLogKernel_apply N t₀)]
          exact ((continuous_norm.pow 2).div_const (4 * t₀)).add continuous_const
        have hcdw : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ w (η, -t₀) (0, 1) :=
          ((hw_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
            (continuous_id.prodMk continuous_const)
        exact ((hc1.add hc2).mul hcw).sub
          (((hcK.sub continuous_const).add (continuous_const.mul hcφ)).mul hcdw)
      have hc_Hη : Continuous (H_η t₀) := by
        have hcK : Continuous (K t₀) := (TauCeti.contDiff_heatKernel (k := 2) t₀).continuous
        have hcφ : Continuous (φ t₀) := by
          rw [show φ t₀ = fun η : EuclideanSpace ℝ (Fin N) ↦ ‖η‖ ^ 2 / (4 * t₀) +
            ((N : ℝ) / 2) * Real.log t₀ from funext (piniWatsonLogKernel_apply N t₀)]
          exact ((continuous_norm.pow 2).div_const (4 * t₀)).add continuous_const
        have hcw : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ w (η, -t₀) :=
          hw_cd.continuous.comp (continuous_id.prodMk continuous_const)
        have hgrad_x : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦
            gradient (fun x ↦ w (x, -t₀)) η :=
          (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
            (((hw_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
              (by norm_num)).continuous_fderiv one_ne_zero)
        exact ((((continuous_const.mul hcK).add continuous_const).mul hcw).smul continuous_id).add
          (((hcK.sub continuous_const).add (continuous_const.mul hcφ)).smul hgrad_x)
      have hmap : Continuous fun y : EuclideanSpace ℝ (Fin N) ↦ R t₀ • y :=
        continuous_const_smul (R t₀)
      exact ((hc_Ht.comp hmap).add
        (continuous_const.mul ((hc_Hη.comp hmap).inner continuous_id))).aestronglyMeasurable
    · refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun y hy t ht ↦ ?_
      have hy' : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
      have ht0 : 0 < t := ha0.trans ht.1
      have ht1 : t < 1 := ht.2.trans hb1
      have hR_pos_t : 0 < R t := hR_pos ht0 ht1
      let η := R t • y
      have hη_le : ‖η‖ ≤ Rmax := by
        dsimp [η]
        rw [norm_smul, Real.norm_of_nonneg hR_pos_t.le]
        calc R t * ‖y‖ ≤ Rmax * 1 :=
              mul_le_mul ((hR_le ht0 ht1).trans (by dsimp [Rmax]; linarith))
                hy'.le (norm_nonneg y) hRmax_pos.le
          _ = Rmax := mul_one _
      have hK_le : |K t η| ≤ (4 * π * a) ^ (-(N : ℝ) / 2) := by
        rw [abs_of_pos (TauCeti.heatKernel_pos ht0 η)]
        calc K t η ≤ (4 * π * t) ^ (-(N : ℝ) / 2) := by
              simpa [K, finrank_euclideanSpace_fin] using TauCeti.heatKernel_le ht0 η
          _ ≤ (4 * π * a) ^ (-(N : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact ht.1.le)
                (by linarith : -(N : ℝ) / 2 ≤ 0)
      have hΔK_le : |Laplacian.laplacian (K t) η| ≤
          (Rmax ^ 2 / (4 * a ^ 2) + (N : ℝ) / (2 * a)) * (4 * π * a) ^ (-(N : ℝ) / 2) := by
        dsimp [K]
        rw [TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, abs_mul]
        refine mul_le_mul ?_ hK_le (abs_nonneg _) (by positivity)
        calc |‖η‖ ^ 2 / (4 * t ^ 2) - (N : ℝ) / (2 * t)|
            ≤ |‖η‖ ^ 2 / (4 * t ^ 2)| + |(N : ℝ) / (2 * t)| := abs_sub _ _
          _ = ‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t) := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ Rmax ^ 2 / (4 * a ^ 2) + (N : ℝ) / (2 * a) := by
              gcongr
              · exact ht.1.le
              · exact ht.1.le
      have hφ_dt_le : |-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t)| ≤
          Rmax ^ 2 / (4 * a ^ 2) + (N : ℝ) / (2 * a) := by
        calc |-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t)|
            ≤ |-‖η‖ ^ 2 / (4 * t ^ 2)| + |(N : ℝ) / (2 * t)| := abs_add_le _ _
          _ = ‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t) := by
              rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity),
                abs_of_nonneg (by positivity)]
          _ ≤ Rmax ^ 2 / (4 * a ^ 2) + (N : ℝ) / (2 * a) := by
              gcongr
              · exact ht.1.le
              · exact ht.1.le
      have hφ_le : |φ t η| ≤ Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a| := by
        dsimp [φ, piniWatsonLogKernel]
        have hlog_le : |Real.log t| ≤ |Real.log a| := by
          rw [abs_of_neg (Real.log_neg ht0 ht1), abs_of_neg (Real.log_neg ha0 ha1)]
          exact neg_le_neg (Real.log_le_log ha0 ht.1.le)
        calc |‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * Real.log t|
            ≤ |‖η‖ ^ 2 / (4 * t)| + |((N : ℝ) / 2) * Real.log t| := abs_add_le _ _
          _ = ‖η‖ ^ 2 / (4 * t) + ((N : ℝ) / 2) * |Real.log t| := by
              rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity)]
          _ ≤ Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a| := by
              gcongr; exact ht.1.le
      have hHt_le : |H_t t η| ≤ B_Ht := by
        dsimp [H_t, B_Ht]
        calc |(Laplacian.laplacian (K t) η +
                c₀ * (-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t))) * w (η, -t) -
              (K t η - c₀ + c₀ * φ t η) * (fderiv ℝ w (η, -t) (0, 1))|
            ≤ (|Laplacian.laplacian (K t) η| +
                  c₀ * |-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t)|) * |w (η, -t)| +
                (|K t η| + c₀ + c₀ * |φ t η|) * |fderiv ℝ w (η, -t) (0, 1)| := by
              calc _ ≤ |(Laplacian.laplacian (K t) η +
                      c₀ * (-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t))) * w (η, -t)| +
                    |(K t η - c₀ + c₀ * φ t η) * (fderiv ℝ w (η, -t) (0, 1))| := abs_sub _ _
                _ ≤ _ := by
                    rw [abs_mul, abs_mul]
                    gcongr
                    · calc |Laplacian.laplacian (K t) η +
                              c₀ * (-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t))|
                          ≤ |Laplacian.laplacian (K t) η| +
                              |c₀ * (-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t))| := abs_add_le _ _
                        _ = |Laplacian.laplacian (K t) η| +
                              c₀ * |-‖η‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t)| := by
                            rw [abs_mul, abs_of_pos hc₀_pos]
                    · calc |K t η - c₀ + c₀ * φ t η|
                          ≤ |K t η - c₀| + |c₀ * φ t η| := abs_add_le _ _
                        _ ≤ (|K t η| + |c₀|) + c₀ * |φ t η| := by
                            gcongr
                            · exact abs_sub _ _
                            · rw [abs_mul, abs_of_pos hc₀_pos]
                        _ = |K t η| + c₀ + c₀ * |φ t η| := by rw [abs_of_pos hc₀_pos]
          _ ≤ _ := by gcongr; exacts [hw_bound _, hdw_bound _]
      have hR'_le : |R' t| ≤ B_R' := by
        dsimp [R', B_R']
        rw [abs_div, abs_of_pos hR_pos_t, abs_mul, abs_of_pos hN_real]
        have hlog_abs : |Real.log (1 / t) - 1| ≤ |Real.log a| + 1 := by
          have hlog_pos : 0 ≤ Real.log (1 / t) := (Real.log_pos ((one_lt_div ht0).mpr ht1)).le
          have hlog_le : Real.log (1 / t) ≤ |Real.log a| := by
            rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg ha0 ha1)]
            exact neg_le_neg (Real.log_le_log ha0 ht.1.le)
          calc |Real.log (1 / t) - 1| ≤ |Real.log (1 / t)| + |(1 : ℝ)| := abs_sub _ _
            _ = Real.log (1 / t) + 1 := by rw [abs_of_nonneg hlog_pos, abs_one]
            _ ≤ |Real.log a| + 1 := by linarith
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_abs hN_real.le)
          hr_low_pos (hR_ge_low t ht)
      have hgrad_x_le : ‖gradient (fun x ↦ w (x, -t)) η‖ ≤ Mgrad_w := by
        have hfd_eq : fderiv ℝ (fun x ↦ w (x, -t)) η =
            (fderiv ℝ w (η, -t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) :=
          ((hw_cd.differentiable (by norm_num) (η, -t)).hasFDerivAt.comp η
            ((hasFDerivAt_id η).prodMk (hasFDerivAt_const (-t) η))).fderiv
        rw [gradient, LinearIsometryEquiv.norm_map, hfd_eq]
        have hinl_le : ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
            simp [Prod.norm_def]
        calc ‖(fderiv ℝ w (η, -t)).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)‖
            ≤ ‖fderiv ℝ w (η, -t)‖ *
                ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Mgrad_w * 1 := mul_le_mul (hgrad_w_bound _) hinl_le (norm_nonneg _) hMgrad_w0
          _ = Mgrad_w := mul_one _
      have hHη_le : ‖H_η t η‖ ≤ B_Hη := by
        dsimp [H_η, B_Hη]
        calc ‖((-(1 / (2 * t)) * K t η + c₀ / (2 * t)) * w (η, -t)) • η +
                (K t η - c₀ + c₀ * φ t η) • gradient (fun x ↦ w (x, -t)) η‖
            ≤ ‖((-(1 / (2 * t)) * K t η + c₀ / (2 * t)) * w (η, -t)) • η‖ +
                ‖(K t η - c₀ + c₀ * φ t η) • gradient (fun x ↦ w (x, -t)) η‖ := norm_add_le _ _
          _ = |-(1 / (2 * t)) * K t η + c₀ / (2 * t)| * |w (η, -t)| * ‖η‖ +
                |K t η - c₀ + c₀ * φ t η| * ‖gradient (fun x ↦ w (x, -t)) η‖ := by
              rw [norm_smul ((-(1 / (2 * t)) * K t η + c₀ / (2 * t)) * w (η, -t)) η,
                norm_smul (K t η - c₀ + c₀ * φ t η), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          _ ≤ _ := by
              have h1 : |-(1 / (2 * t)) * K t η + c₀ / (2 * t)| ≤
                  1 / (2 * a) * (4 * π * a) ^ (-(N : ℝ) / 2) + c₀ / (2 * a) := by
                calc |-(1 / (2 * t)) * K t η + c₀ / (2 * t)|
                    ≤ |-(1 / (2 * t)) * K t η| + |c₀ / (2 * t)| := abs_add_le _ _
                  _ = (1 / (2 * t)) * |K t η| + c₀ / (2 * t) := by
                      rw [abs_mul, abs_neg, abs_of_pos (by positivity),
                        abs_of_pos (div_pos hc₀_pos (by positivity))]
                  _ ≤ (1 / (2 * a)) * (4 * π * a) ^ (-(N : ℝ) / 2) + c₀ / (2 * a) := by
                      gcongr
                      · exact ht.1.le
                      · exact ht.1.le
              have h2 : |K t η - c₀ + c₀ * φ t η| ≤
                  (4 * π * a) ^ (-(N : ℝ) / 2) + c₀ +
                    c₀ * (Rmax ^ 2 / (4 * a) + ((N : ℝ) / 2) * |Real.log a|) := by
                calc |K t η - c₀ + c₀ * φ t η|
                    ≤ |K t η| + c₀ + c₀ * |φ t η| := by
                      calc _ ≤ |K t η - c₀| + |c₀ * φ t η| := abs_add_le _ _
                        _ ≤ (|K t η| + |c₀|) + c₀ * |φ t η| := by
                            gcongr
                            · exact abs_sub _ _
                            · rw [abs_mul, abs_of_pos hc₀_pos]
                        _ = |K t η| + c₀ + c₀ * |φ t η| := by rw [abs_of_pos hc₀_pos]
                  _ ≤ _ := by gcongr
              gcongr
              exact hw_bound _
      rw [Real.norm_eq_abs]
      calc |H_t t η + R' t * inner ℝ (H_η t η) y|
          ≤ |H_t t η| + |R' t| * |inner ℝ (H_η t η) y| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ B_Ht + B_R' * (B_Hη * 1) := by
            have h_in : |inner ℝ (H_η t η) y| ≤ B_Hη * 1 :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul hHη_le hy'.le (norm_nonneg y) (by dsimp [B_Hη]; positivity))
            gcongr
        _ = B_J := by dsimp [B_J]; ring
    · refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun y _ t ht ↦ ?_
      have ht0 : 0 < t := ha0.trans ht.1
      have ht1 : t < 1 := ht.2.trans hb1
      have hR_t : HasDerivAt R (R' t) t := hasDerivAt_piniWatsonRadius hN ht0 ht1
      have hR_pos_t : 0 < R t := hR_pos ht0 ht1
      have hcurve_R : HasDerivAt (fun s : ℝ ↦ R s • y) (R' t • y) t :=
        hR_t.smul_const y
      have hcurve_st : HasDerivAt (fun s : ℝ ↦ ((R s • y, -s) : SpaceTime N)) (R' t • y, -1) t :=
        hcurve_R.prodMk (hasDerivAt_id t).neg
      have hd_K : HasDerivAt (fun s : ℝ ↦ K s (R s • y))
          (Laplacian.laplacian (K t) (R t • y) +
            inner ℝ (gradient (K t) (R t • y)) (R' t • y)) t := by
        have h4πt : 0 < 4 * π * t := by positivity
        have hpow : HasDerivAt (fun s : ℝ ↦ (4 * π * s) ^ (-(N : ℝ) / 2))
            (4 * π * (-(N : ℝ) / 2) * (4 * π * t) ^ (-(N : ℝ) / 2) / (4 * π * t)) t := by
          refine (((hasDerivAt_id t).const_mul (4 * π)).rpow_const (p := -(N : ℝ) / 2)
            (Or.inl h4πt.ne')).congr_deriv ?_
          rw [id, Real.rpow_sub_one h4πt.ne']
          ring
        have harg : HasDerivAt (fun s : ℝ ↦ -‖R s • y‖ ^ 2 / (4 * s))
            (-(2 * R t * R' t * ‖y‖ ^ 2 * (4 * t) - R t ^ 2 * ‖y‖ ^ 2 * 4) / (4 * t) ^ 2) t := by
          have heq_fn : (fun s : ℝ ↦ -‖R s • y‖ ^ 2 / (4 * s)) =
              fun s : ℝ ↦ -(R s ^ 2 * ‖y‖ ^ 2) / (4 * s) := by
            ext s
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          rw [heq_fn]
          have hnum : HasDerivAt (fun s : ℝ ↦ -(R s ^ 2 * ‖y‖ ^ 2))
              (-(2 * R t * R' t * ‖y‖ ^ 2)) t := by
            have hp2 := ((hR_t.pow 2).mul_const (‖y‖ ^ 2)).neg
            refine hp2.congr_deriv ?_
            simp only [Nat.cast_ofNat]; ring
          have hden : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
            simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          refine (hnum.div hden (by linarith)).congr_deriv ?_
          ring
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-‖R s • y‖ ^ 2 / (4 * s)))
            (Real.exp (-‖R t • y‖ ^ 2 / (4 * t)) *
              (-(2 * R t * R' t * ‖y‖ ^ 2 * (4 * t) - R t ^ 2 * ‖y‖ ^ 2 * 4) / (4 * t) ^ 2)) t :=
          harg.exp
        have hK_eq : (fun s : ℝ ↦ K s (R s • y)) =
            fun s : ℝ ↦ (4 * π * s) ^ (-(N : ℝ) / 2) * Real.exp (-‖R s • y‖ ^ 2 / (4 * s)) := by
          ext s; dsimp [K]; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
        rw [hK_eq]
        refine (hpow.mul hexp).congr_deriv ?_
        dsimp [K]
        rw [gradient_heatKernel_eq (R t • y), inner_smul_left, inner_smul_right,
          inner_smul_left, TauCeti.laplacian_heatKernel, TauCeti.heatKernel_apply,
          finrank_euclideanSpace_fin, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg hR_pos_t.le, mul_pow]
        simp only [starRingEnd_apply, star_trivial]
        have ht_ne : t ≠ 0 := ht0.ne'
        field_simp
        ring
      have hd_φ : HasDerivAt (fun s : ℝ ↦ φ s (R s • y))
          ((-‖R t • y‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t)) +
            inner ℝ (((1 / (2 * t)) : ℝ) • (R t • y)) (R' t • y)) t := by
        have heq_fn : (fun s : ℝ ↦ φ s (R s • y)) =
            fun s : ℝ ↦ (R s ^ 2 * ‖y‖ ^ 2) / (4 * s) + ((N : ℝ) / 2) * Real.log s := by
          ext s; dsimp [φ, piniWatsonLogKernel]
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [heq_fn]
        have h1 : HasDerivAt (fun s : ℝ ↦ (R s ^ 2 * ‖y‖ ^ 2) / (4 * s))
            ((2 * R t * R' t * ‖y‖ ^ 2 * (4 * t) - R t ^ 2 * ‖y‖ ^ 2 * 4) / (4 * t) ^ 2) t := by
          have hnum : HasDerivAt (fun s : ℝ ↦ R s ^ 2 * ‖y‖ ^ 2)
              (2 * R t * R' t * ‖y‖ ^ 2) t := by
            refine ((hR_t.pow 2).mul_const (‖y‖ ^ 2)).congr_deriv ?_
            simp only [Nat.cast_ofNat]; ring
          have hden : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
            simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          exact hnum.div hden (by linarith)
        have h2 : HasDerivAt (fun s : ℝ ↦ ((N : ℝ) / 2) * Real.log s) ((N : ℝ) / (2 * t)) t := by
          refine ((Real.hasDerivAt_log ht0.ne').const_mul ((N : ℝ) / 2)).congr_deriv ?_
          field_simp
        refine (h1.add h2).congr_deriv ?_
        rw [inner_smul_left, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_of_nonneg hR_pos_t.le, mul_pow]
        simp only [starRingEnd_apply, star_trivial]
        have ht_ne : t ≠ 0 := ht0.ne'
        field_simp
        ring
      have hd_w : HasDerivAt (fun s : ℝ ↦ w (R s • y, -s))
          (-(fderiv ℝ w (R t • y, -t) (0, 1)) +
            inner ℝ (gradient (fun x ↦ w (x, -t)) (R t • y)) (R' t • y)) t := by
        have hfd := ((hw_cd.differentiable (by norm_num) (R t • y, -t)).hasFDerivAt.comp_hasDerivAt
          t hcurve_st)
        refine hfd.congr_deriv ?_
        have hdecomp : ((R' t • y, -1) : SpaceTime N) =
            -((0, 1) : SpaceTime N) +
              ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ (R' t • y) := by
          ext <;> simp
        rw [hdecomp, map_add, map_neg]
        congr 1
        have hfd_x : fderiv ℝ (fun x ↦ w (x, -t)) (R t • y) =
            (fderiv ℝ w (R t • y, -t)).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) :=
          ((hw_cd.differentiable (by norm_num) (R t • y, -t)).hasFDerivAt.comp (R t • y)
            ((hasFDerivAt_id (R t • y)).prodMk (hasFDerivAt_const (-t) (R t • y)))).fderiv
        have hcomp_app : (fderiv ℝ w (R t • y, -t))
            ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) (R' t • y)) =
            fderiv ℝ (fun x ↦ w (x, -t)) (R t • y) (R' t • y) := by
          rw [hfd_x, ContinuousLinearMap.comp_apply]
        rw [hcomp_app, ← inner_gradient_left]
      have hd_prod : HasDerivAt
          (fun s ↦ (K s (R s • y) - c₀ + c₀ * φ s (R s • y)) *
            w (R s • y, -s))
          (((Laplacian.laplacian (K t) (R t • y) +
              inner ℝ (gradient (K t) (R t • y)) (R' t • y)) +
            c₀ * ((-‖R t • y‖ ^ 2 / (4 * t ^ 2) + (N : ℝ) / (2 * t)) +
              inner ℝ (((1 / (2 * t)) : ℝ) • (R t • y)) (R' t • y))) * w (R t • y, -t) +
            (K t (R t • y) - c₀ + c₀ * φ t (R t • y)) *
              (-(fderiv ℝ w (R t • y, -t) (0, 1)) +
                inner ℝ (gradient (fun x ↦ w (x, -t)) (R t • y)) (R' t • y))) t :=
        ((hd_K.sub_const c₀).add (hd_φ.const_mul c₀)).mul hd_w
      refine hd_prod.congr_deriv ?_
      dsimp [H_t, H_η, K]
      rw [gradient_heatKernel_eq (R t • y)]
      simp only [inner_add_left, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      ring
  have hF_deriv_unit : HasDerivAt (piniWatsonAuxFunctional N w)
      ((N : ℝ) * R t₀ ^ (N - 1) * R' t₀ * J t₀ + R t₀ ^ N * J' t₀) t₀ := by
    have hpow_R : HasDerivAt (fun t : ℝ ↦ R t ^ N) ((N : ℝ) * R t₀ ^ (N - 1) * R' t₀) t₀ :=
      (hasDerivAt_piniWatsonRadius hN ht₀.1 ht₀.2).pow N
    exact (hpow_R.mul hJ_deriv).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hab.1 hab.2) hF_unit)
  have hR_t₀_pos : 0 < R t₀ := hR_pos ht₀.1 ht₀.2
  have hR_t₀_ne : R t₀ ≠ 0 := hR_t₀_pos.ne'
  have hJ_back : (R t₀) ^ N * J t₀ =
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H t₀ η := by
    dsimp [J]; rw [setIntegral_ball_smul hR_t₀_pos]
  have hJ'_back : (R t₀) ^ N * J' t₀ =
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
        (H_t t₀ η + (R' t₀ / R t₀) * inner ℝ (H_η t₀ η) η) := by
    dsimp [J']
    rw [setIntegral_ball_smul hR_t₀_pos (fun η ↦ H_t t₀ η + (R' t₀ / R t₀) * inner ℝ (H_η t₀ η) η)]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    rw [inner_smul_right]
    field_simp
  have hH_t₀_cd : ContDiff ℝ 1 (H t₀) := by
    dsimp [H, K, φ]
    rw [show piniWatsonLogKernel N t₀ = fun η : EuclideanSpace ℝ (Fin N) ↦
      ‖η‖ ^ 2 / (4 * t₀) + ((N : ℝ) / 2) * Real.log t₀
      from funext (piniWatsonLogKernel_apply N t₀)]
    exact ((((TauCeti.contDiff_heatKernel (k := 2) t₀).of_le
        (by norm_num)).sub contDiff_const).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).div_const (4 * t₀) |>.add contDiff_const))).mul
      ((hw_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const))
  have hH_t₀_bdry : ∀ η : EuclideanSpace ℝ (Fin N), ‖η‖ = R t₀ → H t₀ η = 0 := by
    intro η hη
    dsimp [H, K, φ, c₀]
    rw [heatKernel_eq_on_piniWatsonRadius ht₀.1 ht₀.2 hη,
      piniWatsonLogKernel_eq_zero_on_radius ht₀.1 ht₀.2 hη]
    ring
  have hH_t₀_grad : ∀ η : EuclideanSpace ℝ (Fin N), gradient (H t₀) η = H_η t₀ η := by
    intro η
    have hK_grad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ K t₀ z - c₀ + c₀ * φ t₀ z)
        ((-(1 / (2 * t₀)) * K t₀ η + c₀ / (2 * t₀)) • η) η :=
      gradient_piniWatsonKernelCombination t₀ η
    have hw_grad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ w (z, -t₀))
        (gradient (fun z : EuclideanSpace ℝ (Fin N) ↦ w (z, -t₀)) η) η :=
      (((hw_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by norm_num) η).hasFDerivAt).hasGradientAt
    have hmul : HasGradientAt (H t₀) (H_η t₀ η) η := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1fd := hasGradientAt_iff_hasFDerivAt.mp hK_grad
      have h2fd := hasGradientAt_iff_hasFDerivAt.mp hw_grad
      refine (h1fd.mul h2fd).congr_fderiv ?_
      ext v
      dsimp [H_η]
      simp only [add_apply, smul_apply, toDual_apply_apply, inner_add_left, inner_smul_left,
        smul_eq_mul, starRingEnd_apply, star_trivial]
      ring
    exact hmul.gradient
  have hdiv0 := integral_div_radial_eq_zero hN hR_t₀_pos hH_t₀_cd hH_t₀_bdry
  simp_rw [hH_t₀_grad] at hdiv0
  have hint_Ht : IntegrableOn (H_t t₀) (Metric.ball 0 (R t₀)) volume := by
    have hc : Continuous (H_t t₀) := by
      dsimp [H_t, K, φ]
      rw [show piniWatsonLogKernel N t₀ = fun η : EuclideanSpace ℝ (Fin N) ↦
        ‖η‖ ^ 2 / (4 * t₀) + ((N : ℝ) / 2) * Real.log t₀
        from funext (piniWatsonLogKernel_apply N t₀)]
      exact (((TauCeti.contDiff_heatKernel (k := 2) t₀).continuous_laplacian.add
        (continuous_const.mul ((((continuous_norm.pow 2).neg).div_const (4 * t₀ ^ 2)).add
          continuous_const))).mul
        (hw_cd.continuous.comp (continuous_id.prodMk continuous_const))).sub
        ((((TauCeti.contDiff_heatKernel (k := 2) t₀).continuous.sub continuous_const).add
          (continuous_const.mul ((continuous_norm.pow 2).div_const (4 * t₀) |>.add
            continuous_const))).mul
          (((hw_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
            (continuous_id.prodMk continuous_const)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R t₀))).mono_set
      ball_subset_closedBall
  have hint_Hη_in : IntegrableOn (fun η ↦ inner ℝ (H_η t₀ η) η)
      (Metric.ball 0 (R t₀)) volume := by
    have hc : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦ inner ℝ (H_η t₀ η) η := by
      have hgrad_x : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦
          gradient (fun x ↦ w (x, -t₀)) η :=
        (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
          (((hw_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)).continuous_fderiv
            one_ne_zero)
      have hc_Hη : Continuous (H_η t₀) := by
        dsimp [H_η, K, φ]
        rw [show piniWatsonLogKernel N t₀ = fun η : EuclideanSpace ℝ (Fin N) ↦
          ‖η‖ ^ 2 / (4 * t₀) + ((N : ℝ) / 2) * Real.log t₀
          from funext (piniWatsonLogKernel_apply N t₀)]
        exact (((continuous_const.mul (TauCeti.contDiff_heatKernel (k := 2) t₀).continuous |>.add
          continuous_const).mul
          (hw_cd.continuous.comp (continuous_id.prodMk continuous_const))).smul continuous_id).add
          ((((TauCeti.contDiff_heatKernel (k := 2) t₀).continuous.sub continuous_const).add
            (continuous_const.mul ((continuous_norm.pow 2).div_const (4 * t₀) |>.add
              continuous_const))).smul hgrad_x)
      exact hc_Hη.inner continuous_id
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R t₀))).mono_set
      ball_subset_closedBall
  have hint_H : IntegrableOn (H t₀) (Metric.ball 0 (R t₀)) volume :=
    (hH_t₀_cd.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hF_deriv_eq_Ht :
      (N : ℝ) * R t₀ ^ (N - 1) * R' t₀ * J t₀ + R t₀ ^ N * J' t₀ =
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H_t t₀ η := by
    have hpow_split : (N : ℝ) * R t₀ ^ (N - 1) * R' t₀ =
        (R' t₀ / R t₀) * ((N : ℝ) * R t₀ ^ N) := by
      have hNpow : R t₀ ^ N = R t₀ ^ (N - 1) * R t₀ := by
        rw [← pow_succ, Nat.sub_add_cancel hN]
      rw [hNpow]
      field_simp
    rw [hpow_split, mul_assoc (R' t₀ / R t₀) ((N : ℝ) * R t₀ ^ N) (J t₀),
      mul_assoc (N : ℝ) (R t₀ ^ N) (J t₀), hJ_back, hJ'_back,
      integral_add hint_Ht (hint_Hη_in.const_mul (R' t₀ / R t₀)),
      integral_const_mul (R' t₀ / R t₀)]
    calc _ = (R' t₀ / R t₀) *
            ((N : ℝ) * (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H t₀ η) +
              ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
                inner ℝ (H_η t₀ η) η) +
            ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H_t t₀ η := by ring
      _ = (R' t₀ / R t₀) * (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            ((N : ℝ) * H t₀ η + inner ℝ (H_η t₀ η) η)) +
            ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H_t t₀ η := by
          rw [integral_add (hint_H.const_mul (N : ℝ)) hint_Hη_in, integral_const_mul]
      _ = ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H_t t₀ η := by
          rw [hdiv0, mul_zero, zero_add]
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ w (η, -t₀)
  have hf_cd : ContDiff ℝ 2 f := hw_cd.comp (contDiff_id.prodMk contDiff_const)
  have hf_heat : ∀ η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
      fderiv ℝ w (η, -t₀) (0, 1) = Laplacian.laplacian f η := by
    intro η hη
    have hmem_pw : (η, -t₀) ∈ closure (piniWatsonBall 0 1) :=
      subset_closure ((mem_ball_piniWatsonRadius_iff hN ht₀.1 ht₀.2 η).mp hη)
    have h0 := hw_cal (η, -t₀) hmem_pw
    rw [heatOp_def] at h0
    have hlap_eq : Laplacian.laplacian (fun y ↦ w (y, (η, -t₀).2)) (η, -t₀).1 =
        Laplacian.laplacian f η := rfl
    have hdt_eq : deriv (fun t ↦ w ((η, -t₀).1, t)) (η, -t₀).2 = fderiv ℝ w (η, -t₀) (0, 1) := by
      have hd := ((hw_cd.differentiable (by norm_num) (η, -t₀)).hasFDerivAt.comp (-t₀)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) η (-t₀))).hasDerivAt
      change deriv (w ∘ fun t ↦ (η, t)) (-t₀) = _
      rw [hd.deriv]; simp
    rw [hlap_eq, hdt_eq] at h0
    linarith
  let g₁ : ℝ → ℝ := fun u ↦ (4 * π * t₀) ^ (-(N : ℝ) / 2) * Real.exp (-u / (4 * t₀)) - c₀
  have hg₁_cd : ContDiff ℝ 1 g₁ :=
    (contDiff_const.mul ((contDiff_id.neg.div_const (4 * t₀)).exp)).sub contDiff_const
  have hg₁_bdry : g₁ (R t₀ ^ 2) = 0 := by
    dsimp [g₁]
    rw [hR_sq ht₀.1 ht₀.2]
    have ht₀_ne : t₀ ≠ 0 := ht₀.1.ne'
    have hexp_arg : -(2 * (N : ℝ) * t₀ * Real.log (1 / t₀)) / (4 * t₀) =
        Real.log t₀ * ((N : ℝ) / 2) := by
      rw [one_div, Real.log_inv]; field_simp; ring
    rw [hexp_arg, ← Real.rpow_def_of_pos ht₀.1, mul_rpow (by positivity) ht₀.1.le, mul_assoc,
      ← Real.rpow_add ht₀.1, show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
    simp [c₀]
  have hdg₁ : ∀ u : ℝ, deriv g₁ u = -(1 / (4 * t₀)) *
      ((4 * π * t₀) ^ (-(N : ℝ) / 2) * Real.exp (-u / (4 * t₀))) := by
    intro u
    have hd : HasDerivAt g₁
        ((4 * π * t₀) ^ (-(N : ℝ) / 2) * (Real.exp (-u / (4 * t₀)) * (-(1 / (4 * t₀))))) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -x / (4 * t₀)) (-(1 / (4 * t₀))) u := by
        refine ((hasDerivAt_id u).neg.div_const (4 * t₀)).congr_deriv ?_; ring
      simpa [g₁] using ((hlin.exp).const_mul ((4 * π * t₀) ^ (-(N : ℝ) / 2))).sub_const c₀
    rw [hd.deriv]; ring
  let g₂ : ℝ → ℝ := fun u ↦ u / (4 * t₀) + ((N : ℝ) / 2) * Real.log t₀
  have hg₂_cd : ContDiff ℝ 1 g₂ := (contDiff_id.div_const (4 * t₀)).add contDiff_const
  have hg₂_bdry : g₂ (R t₀ ^ 2) = 0 := by
    dsimp [g₂]
    have ht₀_ne : t₀ ≠ 0 := ht₀.1.ne'
    rw [hR_sq ht₀.1 ht₀.2, one_div, Real.log_inv]
    field_simp
    ring
  have hdg₂ : ∀ u : ℝ, deriv g₂ u = 1 / (4 * t₀) := by
    intro u
    have hd : HasDerivAt g₂ (1 / (4 * t₀)) u := by
      simpa [g₂] using
        ((hasDerivAt_id u).div_const (4 * t₀)).add_const (((N : ℝ) / 2) * Real.log t₀)
    exact hd.deriv
  have hgreen1 := radial_green_ibp hR_t₀_pos hf_cd hg₁_cd hg₁_bdry
  have hgreen2 := radial_green_ibp hR_t₀_pos hf_cd hg₂_cd hg₂_bdry
  let h₁ : ℝ → ℝ := fun s ↦ g₁ (s ^ 2)
  have hh₁_cd : ContDiff ℝ 1 h₁ := hg₁_cd.comp (contDiff_id.pow 2)
  have hh₁_bdry : h₁ (R t₀) = 0 := hg₁_bdry
  have hdh₁ : ∀ s : ℝ, deriv h₁ s = -(s / (2 * t₀)) *
      ((4 * π * t₀) ^ (-(N : ℝ) / 2) * Real.exp (-s ^ 2 / (4 * t₀))) := by
    intro s
    have hsq_d : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * s + s * 1) s :=
        (hasDerivAt_id s).mul (hasDerivAt_id s)
      have hfn : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ x * x := funext sq
      rw [hfn]
      exact hmul.congr_deriv (by ring)
    have hd : HasDerivAt (g₁ ∘ fun x : ℝ ↦ x ^ 2) (deriv g₁ (s ^ 2) * (2 * s)) s :=
      (hg₁_cd.differentiable one_ne_zero (s ^ 2)).hasDerivAt.comp s hsq_d
    change deriv (g₁ ∘ fun x : ℝ ↦ x ^ 2) s = _
    rw [hd.deriv, hdg₁]; ring
  have hball1 := radial_ball_ibp hN hR_t₀_pos (hf_cd.of_le (by norm_num)) hh₁_cd hh₁_bdry
  have hgrad_f_cont : Continuous (gradient f) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      ((hf_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hint_grad : IntegrableOn (fun η ↦ inner ℝ (gradient f η) η)
      (Metric.ball 0 (R t₀)) volume :=
    ((hgrad_f_cont.inner continuous_id).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hint_f : IntegrableOn f (Metric.ball 0 (R t₀)) volume :=
    (hf_cd.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hint_h1_grad : IntegrableOn (fun η ↦ h₁ ‖η‖ * inner ℝ (gradient f η) η)
      (Metric.ball 0 (R t₀)) volume :=
    (((hh₁_cd.continuous.comp continuous_norm).mul
      (hgrad_f_cont.inner continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hint_ΔKf : IntegrableOn (fun η ↦ Laplacian.laplacian (K t₀) η * f η)
      (Metric.ball 0 (R t₀)) volume :=
    (((TauCeti.contDiff_heatKernel (k := 2) t₀).continuous_laplacian.mul
      hf_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hint_φdt_f : IntegrableOn
      (fun η ↦ (c₀ * (-‖η‖ ^ 2 / (4 * t₀ ^ 2) + (N : ℝ) / (2 * t₀))) * f η)
      (Metric.ball 0 (R t₀)) volume := by
    have hc : Continuous fun η : EuclideanSpace ℝ (Fin N) ↦
        (c₀ * (-‖η‖ ^ 2 / (4 * t₀ ^ 2) + (N : ℝ) / (2 * t₀))) * f η :=
      (continuous_const.mul (((continuous_norm.pow 2).neg.div_const (4 * t₀ ^ 2)).add
        continuous_const)).mul hf_cd.continuous
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R t₀))).mono_set
      ball_subset_closedBall
  have hint_g1Δf : IntegrableOn (fun η ↦ g₁ (‖η‖ ^ 2) * Laplacian.laplacian f η)
      (Metric.ball 0 (R t₀)) volume :=
    (((hg₁_cd.continuous.comp (continuous_norm.pow 2)).mul
      hf_cd.continuous_laplacian).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hint_g2Δf : IntegrableOn (fun η ↦ g₂ (‖η‖ ^ 2) * Laplacian.laplacian f η)
      (Metric.ball 0 (R t₀)) volume :=
    (((hg₂_cd.continuous.comp (continuous_norm.pow 2)).mul
      hf_cd.continuous_laplacian).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hint_W_f : IntegrableOn (fun η ↦ f η * ((1 / 4) * (‖η‖ / t₀) ^ 2))
      (Metric.ball 0 (R t₀)) volume :=
    ((hf_cd.continuous.mul (continuous_const.mul
      ((continuous_norm.div_const t₀).pow 2))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R t₀))).mono_set ball_subset_closedBall
  have hgreen1_rew :
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
        g₁ (‖η‖ ^ 2) * Laplacian.laplacian f η =
      (1 / (2 * t₀)) *
        ((∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            h₁ ‖η‖ * inner ℝ (gradient f η) η) +
          c₀ * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            inner ℝ (gradient f η) η) := by
    rw [hgreen1, ← integral_const_mul, ← integral_add hint_h1_grad (hint_grad.const_mul c₀),
      ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
    rw [hdg₁]; dsimp [h₁, g₁]; ring
  have hball1_rew :
      (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
          h₁ ‖η‖ * inner ℝ (gradient f η) η) =
        (2 * t₀) * (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
          Laplacian.laplacian (K t₀) η * f η) +
        (N : ℝ) * c₀ * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), f η := by
    have ht₀_ne : t₀ ≠ 0 := ht₀.1.ne'
    rw [hball1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_ΔKf.const_mul (2 * t₀)) (hint_f.const_mul ((N : ℝ) * c₀)),
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
    rw [hdh₁]; dsimp [h₁, g₁, K]
    rw [TauCeti.laplacian_heatKernel, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    field_simp
    ring
  have hgreen2_rew :
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
        g₂ (‖η‖ ^ 2) * Laplacian.laplacian f η =
      -(1 / (2 * t₀)) *
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), inner ℝ (gradient f η) η := by
    rw [hgreen2, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
    rw [hdg₂]; ring
  have hsplit_main :
      (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H_t t₀ η) =
        (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            Laplacian.laplacian (K t₀) η * f η) +
          (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            (c₀ * (-‖η‖ ^ 2 / (4 * t₀ ^ 2) + (N : ℝ) / (2 * t₀))) * f η) -
          (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            g₁ (‖η‖ ^ 2) * Laplacian.laplacian f η) -
          c₀ * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            g₂ (‖η‖ ^ 2) * Laplacian.laplacian f η := by
    have hcongr : (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H_t t₀ η) =
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
          ((Laplacian.laplacian (K t₀) η * f η +
              (c₀ * (-‖η‖ ^ 2 / (4 * t₀ ^ 2) + (N : ℝ) / (2 * t₀))) * f η) -
            g₁ (‖η‖ ^ 2) * Laplacian.laplacian f η) -
          c₀ * (g₂ (‖η‖ ^ 2) * Laplacian.laplacian f η) := by
      refine setIntegral_congr_fun measurableSet_ball fun η hη ↦ ?_
      dsimp [H_t, g₁, g₂, K, φ, piniWatsonLogKernel]
      rw [hf_heat η hη, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      ring
    rw [hcongr, integral_sub, integral_sub, integral_add, integral_const_mul]
    · exact hint_ΔKf
    · exact hint_φdt_f
    · exact hint_ΔKf.add hint_φdt_f
    · exact hint_g1Δf
    · exact (hint_ΔKf.add hint_φdt_f).sub hint_g1Δf
    · exact hint_g2Δf.const_mul c₀
  have hsplit_φdt :
      (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
          (c₀ * (-‖η‖ ^ 2 / (4 * t₀ ^ 2) + (N : ℝ) / (2 * t₀))) * f η) =
        (-c₀) * (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀),
            f η * ((1 / 4) * (‖η‖ / t₀) ^ 2)) +
          (c₀ * ((N : ℝ) / (2 * t₀))) *
            ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), f η := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_W_f.const_mul (-c₀)) (hint_f.const_mul (c₀ * ((N : ℝ) / (2 * t₀))))]
    refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
    ring
  have ht₀_ne : t₀ ≠ 0 := ht₀.1.ne'
  have hderiv_eq : (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R t₀), H_t t₀ η) =
      piniWatsonAuxDeriv N w t₀ := by
    rw [hsplit_main, hsplit_φdt, hgreen1_rew, hball1_rew, hgreen2_rew, piniWatsonAuxDeriv_apply]
    dsimp [f, c₀]
    field_simp
    ring
  rwa [hF_deriv_eq_Ht, hderiv_eq] at hF_deriv_unit

end Papers.arxiv_2106_10475

end

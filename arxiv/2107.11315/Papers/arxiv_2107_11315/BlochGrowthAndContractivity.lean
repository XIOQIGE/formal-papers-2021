/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Papers.arxiv_2107_11315.WeightedBergman
public import Papers.arxiv_2107_11315.BlochCompactness
public import Papers.arxiv_2107_11315.BlochLowerBound

import PaperLib.Analysis.Complex.DiskSpace.WeightedHardyStein
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Growth Order of Bloch-to-Bergman Inclusions ($\mathscr{B} \hookrightarrow A_\alpha^p$)

Formalizes the radial derivative bound and linear growth-order theorems of Section 3 of Llinares
(`arXiv:2107.11315`, compiled source lines 385--432 and 491) under standard Lean axioms:

1. **Radial derivative of integral $p$-means** (`deriv_diskIntegralMeanLp_rpow_le`):
   for $1 < p$ and holomorphic $f$ on $\mathbb{D}$, $r \mapsto M_p^p(r, f)$ is differentiable on
   $(0, 1)$ with $\frac{d}{dr} M_p^p(r, f) \le p M_p^{p-1}(r, f) M_p(r, f')$.
2. **Sharp zero-value upper bound and inclusion norm estimates**:
   `bergmanNorm_le_eulerBeta_mul_seminorm`,
   `diskIntegralMeanLp_rpow_chebyshev_eq_of_bergmanNorm_eq`,
   `blochBergmanNormZero_le_eulerBeta_mul`, and `blochBergmanNorm_le_max_eulerBeta_mul`.
3. **Exact linear growth order** (`growth_order_blochBergmanNorm`,
   `growth_order_blochBergmanNormZero`): $C_\alpha(p) \asymp p$ and $\tilde{C}_\alpha(p) \asymp p$
   for $p \ge 1$ and $\alpha > -1$.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`, lines 385--432 and 491):
  - Eq. (3.3): `deriv_diskIntegralMeanLp_rpow_le`.
  - Theorem 3.2 and remark on $\tilde{C}_\alpha(p)$:
    `bergmanNorm_le_eulerBeta_mul_seminorm`,
    `diskIntegralMeanLp_rpow_chebyshev_eq_of_bergmanNorm_eq`,
    `blochBergmanNormZero_le_eulerBeta_mul`, `blochBergmanNorm_le_max_eulerBeta_mul`,
    `growth_order_blochBergmanNorm`, `growth_order_blochBergmanNormZero`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate Interval

namespace Papers.arxiv_2107_11315

/-! ### 1. Derivative of the Integral $p$-Mean ($1 < p$) -/

section DerivIntegralMean

private lemma hasDerivAt_norm_rpow_comp {p : ℝ} (hp : 1 < p) {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ ‖g y‖ ^ p)
      (if g x = 0 then 0 else p * ‖g x‖ ^ (p - 2) * (star (g x) * g').re) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hgx : g x = 0
  · simp only [hgx, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hpow0 : ‖g x‖ ^ p = 0 := by simp [hgx, hp0.ne']
    have hbig : ∀ᶠ y in 𝓝[≠] x, ‖g y‖ ≤ (‖g'‖ + 1) * ‖y - x‖ := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).eventually
        (Metric.ball_mem_nhds g' zero_lt_one)
      filter_upwards [h1, self_mem_nhdsWithin] with y hy hyne
      have hy0 : y - x ≠ 0 := sub_ne_zero.mpr hyne
      have hbd : ‖slope g x y‖ ≤ ‖g'‖ + 1 := by
        have hdist : ‖slope g x y - g'‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        linarith [norm_sub_norm_le (slope g x y) g']
      have hsl : slope g x y = (y - x)⁻¹ • g y := by
        simp [slope, vsub_eq_sub, hgx]
      rw [hsl, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hy0), mul_comm] at hbd
      exact hbd
    have hbound : ∀ᶠ y in 𝓝[≠] x,
        ‖slope (fun z ↦ ‖g z‖ ^ p) x y‖ ≤ (‖g'‖ + 1) ^ p * ‖y - x‖ ^ (p - 1) := by
      filter_upwards [hbig, self_mem_nhdsWithin] with y hy hyne
      have hy0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
      rw [slope_def_field, hpow0, sub_zero, norm_div, Real.norm_of_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _), div_eq_inv_mul]
      calc ‖y - x‖⁻¹ * ‖g y‖ ^ p
          ≤ ‖y - x‖⁻¹ * ((‖g'‖ + 1) * ‖y - x‖) ^ p :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hy hp0.le) (inv_nonneg.mpr hy0.le)
        _ = (‖g'‖ + 1) ^ p * ‖y - x‖ ^ (p - 1) := by
            rw [Real.mul_rpow (by positivity) hy0.le, ← mul_assoc, mul_comm (‖y - x‖⁻¹),
              mul_assoc, Real.rpow_sub hy0, Real.rpow_one, div_eq_mul_inv]; ring
    have hlim : Tendsto (fun y : ℝ ↦ (‖g'‖ + 1) ^ p * ‖y - x‖ ^ (p - 1)) (𝓝[≠] x) (𝓝 0) := by
      have h0 : ContinuousAt (fun y : ℝ ↦ (‖g'‖ + 1) ^ p * ‖y - x‖ ^ (p - 1)) x :=
        continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.rpow_const
          (Or.inr hp1.le))
      have hval : (‖g'‖ + 1) ^ p * ‖x - x‖ ^ (p - 1) = 0 := by
        simp [Real.zero_rpow hp1.ne']
      exact hval ▸ h0.continuousWithinAt.tendsto
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  · simp only [hgx, ↓reduceIte]
    have hre : HasDerivAt (fun y ↦ (g y).re) g'.re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg
    have him : HasDerivAt (fun y ↦ (g y).im) g'.im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg
    have hsq_reim : HasDerivAt (fun y ↦ (g y).re ^ 2 + (g y).im ^ 2)
        (2 * (g x).re * g'.re + 2 * (g x).im * g'.im) x := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] using
        (hre.fun_pow 2).fun_add (him.fun_pow 2)
    have hsq : HasDerivAt (fun y ↦ ‖g y‖ ^ 2) (2 * (star (g x) * g').re) x := by
      have hfn : (fun y ↦ (g y).re ^ 2 + (g y).im ^ 2) = fun y ↦ ‖g y‖ ^ 2 := by
        ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [hfn] at hsq_reim
      refine hsq_reim.congr_deriv ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
    have hsq_pos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have hrpow := hsq.rpow_const (p := p / 2) (Or.inl hsq_pos.ne')
    have hfn2 : (fun y ↦ (‖g y‖ ^ 2) ^ (p / 2)) = fun y ↦ ‖g y‖ ^ p := by
      ext y; rw [← Real.rpow_natCast ‖g y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hfn2] at hrpow
    refine hrpow.congr_deriv ?_
    have hpow_eq : (‖g x‖ ^ 2) ^ (p / 2 - 1) = ‖g x‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
    rw [hpow_eq]; ring

private lemma norm_integrand_deriv_le {p : ℝ} (hp : 1 < p) (w v : ℂ) :
    ‖if w = 0 then 0 else p * ‖w‖ ^ (p - 2) * (star w * v).re‖ ≤ p * ‖w‖ ^ (p - 1) * ‖v‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte, norm_zero]
    positivity
  · simp only [hw, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_pos hp0,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
    have hre : |(star w * v).re| ≤ ‖w‖ * ‖v‖ := by
      calc |(star w * v).re| ≤ ‖star w * v‖ := Complex.abs_re_le_norm _
        _ = ‖w‖ * ‖v‖ := by rw [norm_mul, norm_star]
    calc p * ‖w‖ ^ (p - 2) * |(star w * v).re|
        ≤ p * ‖w‖ ^ (p - 2) * (‖w‖ * ‖v‖) := by gcongr
      _ = p * (‖w‖ ^ (p - 2) * ‖w‖) * ‖v‖ := by ring
      _ = p * ‖w‖ ^ (p - 1) * ‖v‖ := by
          rw [← Real.rpow_add_one (norm_pos_iff.mpr hw).ne', show p - 2 + 1 = p - 1 by ring]

private lemma integrable_interval_circle {p r : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  have hcont : Continuous (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) := by
    have hmap : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hc : Continuous (fun θ : ℝ ↦ g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      hg.comp_continuous (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))) hmap
    exact hc.norm.rpow_const fun _ ↦ Or.inr hp.le
  exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Derivative bound for the `p`-th power of the integral $p$-mean ($1 < p$):
`r ↦ Complex.diskIntegralMeanLp p r f ^ p` is differentiable on `(0, 1)` with derivative bounded by
`p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * Complex.diskIntegralMeanLp p r (deriv f)`. -/
theorem deriv_diskIntegralMeanLp_rpow_le {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r ∧
      deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r ≤
        p * Complex.diskIntegralMeanLp p r f ^ (p - 1) *
          Complex.diskIntegralMeanLp p r (deriv f) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  have hdf_cont : ContinuousOn (deriv f) (ball (0 : ℂ) 1) := hf_an.deriv.continuousOn
  set δ : ℝ := min r (1 - r) / 2
  have hδ : 0 < δ := half_pos (lt_min hr.1 (sub_pos.mpr hr.2))
  have hδ1 : δ ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ2 : δ ≤ (1 - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hrδ_pos : 0 < r - δ := by linarith [hr.1]
  have hrδ_lt1 : r + δ < 1 := by linarith [hr.2]
  have hcb_sub : closedBall (0 : ℂ) (r + δ) ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hrδ_lt1
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (r + δ)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hcb_sub)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) (r + δ)).exists_bound_of_continuousOn
    (hdf_cont.mono hcb_sub)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (f 0)).trans
    (hM₀ 0 (mem_closedBall_self (by linarith [hr.1])))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (deriv f 0)).trans
    (hM₁ 0 (mem_closedBall_self (by linarith [hr.1])))
  let φ : ℝ → ℝ → ℂ := fun x θ ↦ (x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hφ_mem : ∀ x ∈ ball r δ, ∀ θ : ℝ, φ x θ ∈ closedBall (0 : ℂ) (r + δ) := fun x hx θ ↦ by
    have hx_norm : |x| < r + δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact abs_lt.mpr ⟨by linarith [hr.1], by linarith⟩
    dsimp only [φ]
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hx_norm.le
  let F : ℝ → ℝ → ℝ := fun x θ ↦ ‖f (φ x θ)‖ ^ p
  let F' : ℝ → ℝ → ℝ := fun x θ ↦
    if f (φ x θ) = 0 then 0
    else p * ‖f (φ x θ)‖ ^ (p - 2) * (star (f (φ x θ)) * (deriv f (φ x θ) *
      Complex.exp (Complex.I * (θ : ℂ)))).re
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hF_meas : ∀ᶠ x in 𝓝 r, AEStronglyMeasurable (F x) μ := by
    filter_upwards [ball_mem_nhds r hδ] with x hx
    have hc : Continuous (fun θ : ℝ ↦ F x θ) :=
      ((hf.continuousOn.comp_continuous (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        fun θ ↦ hcb_sub (hφ_mem x hx θ)).norm).rpow_const fun _ ↦ Or.inr hp0.le
    exact hc.aestronglyMeasurable
  have hF_int : Integrable (F r) μ := integrable_interval_circle hp0 hf.continuousOn hr.1 hr.2
  have hF'_meas : AEStronglyMeasurable (F' r) μ := by
    have hcont_f : Continuous (fun θ : ℝ ↦ f (φ r θ)) :=
      hf.continuousOn.comp_continuous (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        fun θ ↦ hcb_sub (hφ_mem r (mem_ball_self hδ) θ)
    have hcont_df : Continuous (fun θ : ℝ ↦ deriv f (φ r θ)) :=
      hdf_cont.comp_continuous (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        fun θ ↦ hcb_sub (hφ_mem r (mem_ball_self hδ) θ)
    have hcont_e : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hm_set : MeasurableSet {θ : ℝ | f (φ r θ) = 0} :=
      (isClosed_singleton.preimage hcont_f).measurableSet
    have hm_val : Measurable (fun θ : ℝ ↦
        p * ‖f (φ r θ)‖ ^ (p - 2) *
          (star (f (φ r θ)) * (deriv f (φ r θ) * Complex.exp (Complex.I * (θ : ℂ)))).re) :=
      ((measurable_const.mul (hcont_f.norm.measurable.pow_const (p - 2))).mul
        (Complex.continuous_re.comp (hcont_f.star.mul (hcont_df.mul hcont_e))).measurable)
    exact (Measurable.ite hm_set measurable_const hm_val).aestronglyMeasurable
  have hbound_le : ∀ᵐ θ ∂μ, ∀ x ∈ ball r δ, ‖F' x θ‖ ≤ p * M₀ ^ (p - 1) * M₁ :=
    Eventually.of_forall fun θ x hx ↦ by
      have hmem := hφ_mem x hx θ
      have h1 : ‖F' x θ‖ ≤ p * ‖f (φ x θ)‖ ^ (p - 1) *
          ‖deriv f (φ x θ) * Complex.exp (Complex.I * (θ : ℂ))‖ :=
        norm_integrand_deriv_le hp (f (φ x θ))
          (deriv f (φ x θ) * Complex.exp (Complex.I * (θ : ℂ)))
      have he1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he1, mul_one] at h1
      refine h1.trans ?_
      have hf_le : ‖f (φ x θ)‖ ^ (p - 1) ≤ M₀ ^ (p - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) (hM₀ _ hmem) hp1.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le hp0.le) (hM₁ _ hmem)
        (norm_nonneg _) (mul_nonneg hp0.le (Real.rpow_nonneg hM₀_nn _))
  have hbound_int : Integrable (fun _ : ℝ ↦ p * M₀ ^ (p - 1) * M₁) μ :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hdiff : ∀ᵐ θ ∂μ, ∀ x ∈ ball r δ, HasDerivAt (F · θ) (F' x θ) x :=
    Eventually.of_forall fun θ x hx ↦ by
      have hmem : φ x θ ∈ ball (0 : ℂ) 1 := hcb_sub (hφ_mem x hx θ)
      have hφ_deriv : HasDerivAt (fun y : ℝ ↦ φ y θ) (Complex.exp (Complex.I * (θ : ℂ))) x := by
        simpa [φ] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (hasDerivAt_id x)).mul_const (Complex.exp (Complex.I * (θ : ℂ)))
      have hf_at : DifferentiableAt ℂ f (φ x θ) := hf.differentiableAt (isOpen_ball.mem_nhds hmem)
      have hcomp := (hf_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hφ_deriv
      have hcomp' : HasDerivAt (fun y : ℝ ↦ f (φ y θ))
          (deriv f (φ x θ) * Complex.exp (Complex.I * (θ : ℂ))) x := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          mul_comm (Complex.exp _)] using hcomp
      exact hasDerivAt_norm_rpow_comp hp hcomp'
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds r hδ) hF_meas hF_int hF'_meas hbound_le hbound_int hdiff
  have hfn_eq : (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) =
      fun s ↦ (2 * Real.pi)⁻¹ * ∫ θ, F s θ ∂μ := by
    ext s
    rw [diskIntegralMeanLp_rpow_eq hp0.ne', Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hfn_eq]
  have hderiv_mul : HasDerivAt (fun s ↦ (2 * Real.pi)⁻¹ * ∫ θ, F s θ ∂μ)
      ((2 * Real.pi)⁻¹ * ∫ θ, F' r θ ∂μ) r := hderiv_int.const_mul (2 * Real.pi)⁻¹
  refine ⟨hderiv_mul.differentiableAt, ?_⟩
  rw [hderiv_mul.deriv]
  have hpt : ∀ θ : ℝ, F' r θ ≤ p * ‖f (φ r θ)‖ ^ (p - 1) * ‖deriv f (φ r θ)‖ := fun θ ↦ by
    have h1 : ‖F' r θ‖ ≤ p * ‖f (φ r θ)‖ ^ (p - 1) *
        ‖deriv f (φ r θ) * Complex.exp (Complex.I * (θ : ℂ))‖ :=
      norm_integrand_deriv_le hp _ _
    have he1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he1, mul_one, Real.norm_eq_abs] at h1
    exact (le_abs_self (F' r θ)).trans h1
  have hf_int_p : Integrable (fun θ : ℝ ↦ ‖f (φ r θ)‖ ^ p) μ := hF_int
  have hdf_int_p : Integrable (fun θ : ℝ ↦ ‖deriv f (φ r θ)‖ ^ p) μ :=
    integrable_interval_circle hp0 hdf_cont hr.1 hr.2
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  set q : ℝ := p.conjExponent
  have hq0 : 0 < q := hpq.symm.pos
  have hcont_f : Continuous (fun θ : ℝ ↦ f (φ r θ)) :=
    hf.continuousOn.comp_continuous (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      fun θ ↦ hcb_sub (hφ_mem r (mem_ball_self hδ) θ)
  have hcont_df : Continuous (fun θ : ℝ ↦ deriv f (φ r θ)) :=
    hdf_cont.comp_continuous (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      fun θ ↦ hcb_sub (hφ_mem r (mem_ball_self hδ) θ)
  have hf_memLp : MemLp (fun θ : ℝ ↦ ‖f (φ r θ)‖ ^ (p - 1)) (ENNReal.ofReal q) μ := by
    have hmeas_g1 : AEStronglyMeasurable (fun θ : ℝ ↦ ‖f (φ r θ)‖ ^ (p - 1)) μ :=
      (hcont_f.norm.rpow_const fun _ ↦ Or.inr hp1.le).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas_g1 (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hq0.le]
    refine hf_int_p.congr (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
      hpq.sub_one_mul_conj]
  have hdf_memLp : MemLp (fun θ : ℝ ↦ ‖deriv f (φ r θ)‖) (ENNReal.ofReal p) μ := by
    have hmeas_g2 : AEStronglyMeasurable (fun θ : ℝ ↦ ‖deriv f (φ r θ)‖) μ :=
      hcont_df.norm.aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas_g2 (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    refine hdf_int_p.congr (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hprod_int : Integrable (fun θ : ℝ ↦ ‖deriv f (φ r θ)‖ * ‖f (φ r θ)‖ ^ (p - 1)) μ := by
    have hc := (hcont_df.norm.mul (hcont_f.norm.rpow_const fun _ ↦ Or.inr hp1.le))
    exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hle_int : ∫ θ, F' r θ ∂μ ≤
      p * ∫ θ, ‖deriv f (φ r θ)‖ * ‖f (φ r θ)‖ ^ (p - 1) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hF'_int (hprod_int.const_mul p) fun θ ↦ ?_
    exact (hpt θ).trans_eq (by ring)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hdf_memLp hf_memLp
  have hpow_q : ∫ θ, (‖f (φ r θ)‖ ^ (p - 1)) ^ q ∂μ = ∫ θ, ‖f (φ r θ)‖ ^ p ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  rw [hpow_q] at hholder
  have h2pi_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr Real.two_pi_pos.le
  have hint_f_nn : 0 ≤ ∫ θ, ‖f (φ r θ)‖ ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hint_df_nn : 0 ≤ ∫ θ, ‖deriv f (φ r θ)‖ ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h2pi_split : (2 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ ^ (1 / q) * (2 * Real.pi)⁻¹ ^ (1 / p) := by
    rw [← Real.rpow_add (inv_pos.mpr Real.two_pi_pos), one_div, one_div, add_comm,
      hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hmean_f : Complex.diskIntegralMeanLp p r f ^ (p - 1) =
      ((2 * Real.pi)⁻¹ * ∫ θ, ‖f (φ r θ)‖ ^ p ∂μ) ^ (1 / q) := by
    rw [diskIntegralMeanLp_eq_intervalIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← Real.rpow_mul (mul_nonneg h2pi_nn hint_f_nn)]
    congr 1
    have hq_eq : q = p / (p - 1) := hpq.conjugate_eq
    rw [hq_eq]; field_simp [hp0.ne', hp1.ne']
  have hmean_df : Complex.diskIntegralMeanLp p r (deriv f) =
      ((2 * Real.pi)⁻¹ * ∫ θ, ‖deriv f (φ r θ)‖ ^ p ∂μ) ^ (1 / p) := by
    rw [diskIntegralMeanLp_eq_intervalIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ∫ θ, F' r θ ∂μ
      ≤ (2 * Real.pi)⁻¹ * (p * ∫ θ, ‖deriv f (φ r θ)‖ * ‖f (φ r θ)‖ ^ (p - 1) ∂μ) :=
        mul_le_mul_of_nonneg_left hle_int h2pi_nn
    _ ≤ (2 * Real.pi)⁻¹ *
          (p * ((∫ θ, ‖deriv f (φ r θ)‖ ^ p ∂μ) ^ (1 / p) *
            (∫ θ, ‖f (φ r θ)‖ ^ p ∂μ) ^ (1 / q))) := by
        gcongr
    _ = p * (((2 * Real.pi)⁻¹ ^ (1 / q) * (∫ θ, ‖f (φ r θ)‖ ^ p ∂μ) ^ (1 / q)) *
          ((2 * Real.pi)⁻¹ ^ (1 / p) * (∫ θ, ‖deriv f (φ r θ)‖ ^ p ∂μ) ^ (1 / p))) := by
        conv_lhs => rw [h2pi_split]
        simp only [one_div]; ring
    _ = p * Complex.diskIntegralMeanLp p r f ^ (p - 1) *
          Complex.diskIntegralMeanLp p r (deriv f) := by
        rw [← Real.mul_rpow h2pi_nn hint_f_nn, ← Real.mul_rpow h2pi_nn hint_df_nn,
          ← hmean_f, ← hmean_df, mul_assoc]

end DerivIntegralMean

/-! ### 2. Upper Bounds on Weighted Bergman Norms of Bloch Functions ($1 \le p$, $\alpha > -1$) -/

section BlochUpperBound

private lemma integrableOn_two_mul_r_mul_one_sub_sq_rpow {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume ∧
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α = (α + 1)⁻¹ := by
  have hα1 : 0 < α + 1 := by linarith
  have hmeas : Measurable (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) :=
    (continuous_const.mul continuous_id).measurable.mul
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)
  have hnn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ 2 * r * (1 - r ^ 2) ^ α :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
      mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)
  have hl := Complex.setLIntegral_two_mul_r_mul_one_sub_sq_rpow hα
  have hint : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ r in Ioo (0 : ℝ) 1, ‖2 * r * (1 - r ^ 2) ^ α‖ₑ =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        Real.eNorm_of_nonneg (mul_nonneg (by linarith [hr.1])
          (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α))
    rw [heq, hl]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hl] at hof
  have h_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α :=
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)
  have hto := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal h_nn, ENNReal.toReal_ofReal (inv_nonneg.mpr hα1.le)] at hto

private lemma integrableOn_one_sub_sq_rpow {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ β) (Ioo (0 : ℝ) 1) volume := by
  have hmeas : Measurable (fun r : ℝ ↦ (1 - r ^ 2) ^ β) :=
    (continuous_const.sub (continuous_pow 2)).measurable.pow_const β
  have h1 : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ β) (Ioo (0 : ℝ) (1 / 2)) volume := by
    have hc : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ β) (Icc (0 : ℝ) (1 / 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
        Or.inl (by nlinarith [hr.1, hr.2] : 0 < 1 - r ^ 2).ne'
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h2 : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ β) (Ico (1 / 2 : ℝ) 1) volume := by
    refine ((integrableOn_two_mul_r_mul_one_sub_sq_rpow hβ).1.mono_set
      (Ico_subset_Ioo_left (by norm_num))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hpow_nn : 0 ≤ (1 - r ^ 2) ^ β := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) β
    rw [Real.norm_of_nonneg hpow_nn]
    nlinarith [hr.1]
  have hunion : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) ∪ Ico (1 / 2 : ℝ) 1 := by
    ext r; simp only [mem_Ioo, mem_union, mem_Ico]; constructor <;> intro h
    · by_cases hr : r < 1 / 2
      · exact Or.inl ⟨h.1, hr⟩
      · exact Or.inr ⟨not_lt.mp hr, h.2⟩
    · rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨h1', h2'.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le h1', h2'⟩
  rw [hunion]
  exact h1.union h2

private lemma integral_two_mul_one_sub_sq_rpow_eq_eulerBeta {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun r : ℝ ↦ 2 * (1 - r ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume ∧
      ∫ r in Ioo (0 : ℝ) 1, 2 * (1 - r ^ 2) ^ α = Real.eulerBeta (1 / 2) (α + 1) := by
  refine ⟨(integrableOn_one_sub_sq_rpow hα).const_mul 2, ?_⟩
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ ↦ ((hasDerivAt_pow 2 r).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    dsimp only at h
    have hr_pos : 0 < r₁ + r₂ := add_pos hr₁.1 hr₂.1
    nlinarith
  have him : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩
      rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun t : ℝ ↦ t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ ((α + 1) - 1))
  rw [him, ← eulerBeta_eq_integral (by norm_num) (by linarith)] at hch
  rw [hch]
  refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, _⟩ ↦ ?_
  rw [smul_eq_mul, abs_of_pos (by positivity), show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    show α + 1 - 1 = α by ring, ← Real.rpow_natCast r 2, Nat.cast_ofNat,
    ← Real.rpow_mul hr0.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp [hr0.ne']

private lemma log_one_add_div_one_sub_le_rpow {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.log ((1 + r) / (1 - r)) ≤ (Real.log 4 + δ⁻¹) * (1 - r ^ 2) ^ (-δ) := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1r2_le : 1 - r ^ 2 ≤ 1 := by nlinarith
  have h1 : Real.log ((1 + r) / (1 - r)) ≤ Real.log (4 * (1 - r ^ 2)⁻¹) :=
    Real.log_le_log (div_pos (by linarith) (by linarith)) (by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) h1r2_pos]; nlinarith)
  rw [Real.log_mul (by norm_num) (inv_pos.mpr h1r2_pos).ne'] at h1
  have h2 : Real.log (1 - r ^ 2)⁻¹ = δ⁻¹ * Real.log ((1 - r ^ 2) ^ (-δ)) := by
    rw [Real.rpow_neg h1r2_pos.le, ← Real.inv_rpow h1r2_pos.le,
      Real.log_rpow (inv_pos.mpr h1r2_pos), inv_mul_cancel_left₀ hδ.ne']
  have h3 : Real.log ((1 - r ^ 2) ^ (-δ)) ≤ (1 - r ^ 2) ^ (-δ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1r2_pos _)).trans (sub_le_self _ zero_le_one)
  have hu_ge : 1 ≤ (1 - r ^ 2) ^ (-δ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1r2_pos h1r2_le (neg_nonpos.mpr hδ.le)
  have ha := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)
  have hb := mul_le_mul_of_nonneg_left hu_ge (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  linarith

private lemma integrableOn_one_sub_sq_rpow_mul_log_rpow {α q : ℝ} (hα : -1 < α) (hq : 0 ≤ q) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ α * Real.log ((1 + r) / (1 - r)) ^ q)
      (Ioo (0 : ℝ) 1) volume := by
  set δ : ℝ := (α + 1) / (2 * max q 1)
  have hm : 0 < max q 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ : 0 < δ := div_pos (by linarith) (mul_pos two_pos hm)
  set C : ℝ := Real.log 4 + δ⁻¹
  have hC : 0 < C := add_pos (Real.log_pos (by norm_num)) (inv_pos.mpr hδ)
  have hmeas : Measurable (fun r : ℝ ↦ (1 - r ^ 2) ^ α * Real.log ((1 + r) / (1 - r)) ^ q) :=
    ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α).mul
      ((Real.measurable_log.comp ((continuous_const.add continuous_id).measurable.div
        (continuous_const.sub continuous_id).measurable)).pow_const q)
  refine ((integrableOn_one_sub_sq_rpow (show -1 < (α - 1) / 2 by linarith)).const_mul
    (C ^ q)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, hr1⟩
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hlog_nn : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hqδ : -(α + 1) / 2 ≤ -q * δ := by
    have hq_le : q * δ ≤ (α + 1) / 2 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le).trans_eq
        (by dsimp only [δ]; field_simp [hm.ne'])
    linarith
  have hlog_q : Real.log ((1 + r) / (1 - r)) ^ q ≤ C ^ q * (1 - r ^ 2) ^ (-(α + 1) / 2) := by
    calc Real.log ((1 + r) / (1 - r)) ^ q
        ≤ (C * (1 - r ^ 2) ^ (-δ)) ^ q :=
          Real.rpow_le_rpow hlog_nn (log_one_add_div_one_sub_le_rpow hδ hr0.le hr1) hq
      _ = C ^ q * (1 - r ^ 2) ^ (-q * δ) := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg h1r2_pos.le _),
            ← Real.rpow_mul h1r2_pos.le, mul_comm (-δ) q]
          ring_nf
      _ ≤ C ^ q * (1 - r ^ 2) ^ (-(α + 1) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge h1r2_pos (by nlinarith) hqδ) (by positivity)
  have hnn_prod : 0 ≤ (1 - r ^ 2) ^ α * Real.log ((1 + r) / (1 - r)) ^ q :=
    mul_nonneg (Real.rpow_nonneg h1r2_pos.le _) (Real.rpow_nonneg hlog_nn _)
  rw [Real.norm_of_nonneg hnn_prod]
  exact (mul_le_mul_of_nonneg_left hlog_q (Real.rpow_nonneg h1r2_pos.le _)).trans_eq (by
    rw [mul_left_comm, ← Real.rpow_add h1r2_pos, show α + -(α + 1) / 2 = (α - 1) / 2 by ring])

private lemma tendsto_one_sub_sq_rpow_mul_log_rpow {α p : ℝ} (hα : -1 < α) (hp : 0 < p) :
    Tendsto (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) * Real.log ((1 + r) / (1 - r)) ^ p)
      (𝓝[<] 1) (𝓝 0) := by
  set δ : ℝ := (α + 1) / (2 * p)
  have hδ : 0 < δ := div_pos (by linarith) (mul_pos two_pos hp)
  set C : ℝ := Real.log 4 + δ⁻¹
  have hC : 0 < C := add_pos (Real.log_pos (by norm_num)) (inv_pos.mpr hδ)
  have hbound : ∀ᶠ r in 𝓝[<] 1,
      (1 - r ^ 2) ^ (α + 1) * Real.log ((1 + r) / (1 - r)) ^ p ≤
        C ^ p * (1 - r ^ 2) ^ ((α + 1) / 2) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    have hlog_p : Real.log ((1 + r) / (1 - r)) ^ p ≤ C ^ p * (1 - r ^ 2) ^ (-(α + 1) / 2) := by
      have hexp : -δ * p = -(α + 1) / 2 := by dsimp only [δ]; field_simp [hp.ne']
      calc Real.log ((1 + r) / (1 - r)) ^ p
          ≤ (C * (1 - r ^ 2) ^ (-δ)) ^ p :=
            Real.rpow_le_rpow hlog_nn (log_one_add_div_one_sub_le_rpow hδ hr0.le hr1) hp.le
        _ = C ^ p * (1 - r ^ 2) ^ (-(α + 1) / 2) := by
            rw [Real.mul_rpow hC.le (Real.rpow_nonneg h1r2_pos.le _),
              ← Real.rpow_mul h1r2_pos.le, hexp]
    calc (1 - r ^ 2) ^ (α + 1) * Real.log ((1 + r) / (1 - r)) ^ p
        ≤ (1 - r ^ 2) ^ (α + 1) * (C ^ p * (1 - r ^ 2) ^ (-(α + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hlog_p (Real.rpow_nonneg h1r2_pos.le _)
      _ = C ^ p * (1 - r ^ 2) ^ ((α + 1) / 2) := by
          rw [mul_left_comm, ← Real.rpow_add h1r2_pos,
            show α + 1 + -(α + 1) / 2 = (α + 1) / 2 by ring]
  have hnn : ∀ᶠ r in 𝓝[<] 1,
      0 ≤ (1 - r ^ 2) ^ (α + 1) * Real.log ((1 + r) / (1 - r)) ^ p := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact mul_nonneg (Real.rpow_nonneg (by nlinarith) _)
      (Real.rpow_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))) _)
  have hlim : Tendsto (fun r : ℝ ↦ C ^ p * (1 - r ^ 2) ^ ((α + 1) / 2)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ C ^ p * (1 - r ^ 2) ^ ((α + 1) / 2)) :=
      continuous_const.mul ((continuous_const.sub (continuous_pow 2)).rpow_const
        fun _ ↦ Or.inr (by linarith))
    have hval : C ^ p * (1 - (1 : ℝ) ^ 2) ^ ((α + 1) / 2) = 0 := by
      simp [Real.zero_rpow (by linarith : ((α + 1) / 2 : ℝ) ≠ 0)]
    exact hval ▸ (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnn hbound

private lemma diskIntegralMeanLp_le_of_forall_norm_le {p r C : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r)
    (hC : 0 ≤ C) {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1)) (hr1 : r < 1)
    (hle : ∀ θ : ℝ, ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ C) :
    Complex.diskIntegralMeanLp p r g ≤ C := by
  have hcont : Continuous (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) := by
    have hm : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    exact ((hg.comp_continuous (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        hm).norm).rpow_const fun _ ↦ Or.inr hp.le
  rw [diskIntegralMeanLp_eq_intervalIntegral]
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤ (2 * Real.pi) * C ^ p := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
        ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), C ^ p :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (hle θ) hp.le
      _ = (2 * Real.pi) * C ^ p := by simp [smul_eq_mul]
  have hprod_le : (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤ C ^ p := by
    calc (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
        ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * C ^ p) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = C ^ p := by field_simp [Real.two_pi_pos.ne']
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)
  calc ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) ^ (1 / p)
      ≤ (C ^ p) ^ (1 / p) := Real.rpow_le_rpow hnn hprod_le (one_div_nonneg.mpr hp.le)
    _ = C := by rw [← Real.rpow_mul hC, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma diskIntegralMeanLp_bloch_zero_le {p : ℝ} (hp : 0 < p) {f : Complex.DiskBlochSpace}
    (hf0 : f 0 = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.diskIntegralMeanLp p r f ≤ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * f.seminorm := by
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * f.seminorm :=
    mul_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))) f.seminorm_nonneg
  refine diskIntegralMeanLp_le_of_forall_norm_le hp hr0 hlog_nn f.differentiableOn.continuousOn hr1
    fun θ ↦ ?_
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm]; exact hr1
  have hbd := f.norm_sub_zero_le_log_mul_seminorm hz
  rwa [hf0, sub_zero, hnorm] at hbd

private lemma diskIntegralMeanLp_deriv_bloch_le {p : ℝ} (hp : 0 < p) (f : Complex.DiskBlochSpace)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.diskIntegralMeanLp p r (deriv f) ≤ f.seminorm / (1 - r ^ 2) := by
  have hden : 0 < 1 - r ^ 2 := by nlinarith
  refine diskIntegralMeanLp_le_of_forall_norm_le hp hr0 (div_nonneg f.seminorm_nonneg hden.le)
    f.analyticOnNhd.deriv.continuousOn hr1 fun θ ↦ ?_
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm]; exact hr1
  have hbd := f.one_sub_sq_mul_norm_deriv_le_seminorm hz
  rw [hnorm] at hbd
  exact (le_div_iff₀' hden).mpr hbd

private lemma diskIntegralMeanLp_blochToNormalizedBergman {p α r : ℝ} (hp : 0 < p)
    (hα : -1 < α) (f : Complex.DiskBlochSpace) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.diskIntegralMeanLp p r (blochToNormalizedBergman p α hp hα f) =
      Complex.diskIntegralMeanLp p r f := by
  rw [diskIntegralMeanLp_eq_intervalIntegral, diskIntegralMeanLp_eq_intervalIntegral]
  congr 2
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmem : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  rw [blochToNormalizedBergman_apply_of_mem p α hp hα f hmem]

private lemma deriv_diskIntegralMeanLp_rpow_nonneg {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmono : MonotoneOn (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) (Ioo (0 : ℝ) 1) :=
    fun r₁ hr₁ r₂ hr₂ h12 ↦ Real.rpow_le_rpow (Complex.diskIntegralMeanLp_nonneg p r₁ f)
      (diskIntegralMeanLp_mono hp0 hf hr₁.1.le h12 hr₂.2) hp0.le
  rw [← derivWithin_of_isOpen isOpen_Ioo hr]
  exact hmono.derivWithin_nonneg

private lemma tendsto_setIntegral_Ioo_exhaust_two_sided {G : ℝ → ℝ}
    (hG : IntegrableOn G (Ioo (0 : ℝ) 1) volume) {ε R : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hR_lt : ∀ n, R n < 1)
    (hε_tend : Tendsto ε atTop (𝓝 0)) (hR_tend : Tendsto R atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ ∫ r in Ioo (ε n) (R n), G r) atTop
      (𝓝 (∫ r in Ioo (0 : ℝ) 1, G r)) := by
  simp_rw [← integral_indicator measurableSet_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun r ↦ ‖(Ioo (0 : ℝ) 1).indicator G r‖)
    (fun n ↦ (hG.mono_set (Ioo_subset_Ioo (hε_pos n).le (hR_lt n).le)).integrable_indicator
      measurableSet_Ioo |>.aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_Ioo).mpr hG).norm
    (fun n ↦ Eventually.of_forall fun r ↦ by
      by_cases hr : r ∈ Ioo (ε n) (R n)
      · rw [indicator_of_mem hr, indicator_of_mem (Ioo_subset_Ioo (hε_pos n).le (hR_lt n).le hr)]
      · rw [indicator_of_notMem hr, norm_zero]; exact norm_nonneg _)
    (Eventually.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hε_tend).2 r hr.1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hR_tend).1 r hr.2)
    refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
    have hr' : r ∈ Ioo (ε n) (R n) :=
      ⟨hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)⟩
    rw [indicator_of_mem hr', indicator_of_mem hr]
  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
    have hr' : r ∉ Ioo (ε n) (R n) := fun h ↦ hr (Ioo_subset_Ioo (hε_pos n).le (hR_lt n).le h)
    rw [indicator_of_notMem hr', indicator_of_notMem hr]

private lemma ibp_diskIntegralMeanLp_rpow {p α : ℝ} (hp : 1 < p) (hα : -1 < α)
    {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0) :
    IntegrableOn
      (fun r ↦ (1 - r ^ 2) ^ (α + 1) * deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r)
      (Ioo (0 : ℝ) 1) volume ∧
    (α + 1) *
        ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p =
      ∫ r in Ioo (0 : ℝ) 1,
        (1 - r ^ 2) ^ (α + 1) * deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα1 : 0 < α + 1 := by linarith
  let v : ℝ → ℝ := fun s ↦ Complex.diskIntegralMeanLp p s f ^ p
  let v' : ℝ → ℝ := deriv v
  have hv_le : ∀ r ∈ Ioo (0 : ℝ) 1,
      0 ≤ v r ∧ v r ≤ (f.seminorm / 2) ^ p * Real.log ((1 + r) / (1 - r)) ^ p := fun r hr ↦ by
    refine ⟨Real.rpow_nonneg (Complex.diskIntegralMeanLp_nonneg p r f) p, ?_⟩
    have h1 := Real.rpow_le_rpow (Complex.diskIntegralMeanLp_nonneg p r f)
      (diskIntegralMeanLp_bloch_zero_le hp0 hf0 hr.1.le hr.2) hp0.le
    refine h1.trans_eq ?_
    have hlog_nn : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
      Real.log_nonneg ((one_le_div (by linarith [hr.2])).mpr (by linarith [hr.1]))
    rw [show (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * f.seminorm =
        (f.seminorm / 2) * Real.log ((1 + r) / (1 - r)) by ring,
      Real.mul_rpow (div_nonneg f.seminorm_nonneg zero_le_two) hlog_nn]
  have hv'_le : ∀ r ∈ Ioo (0 : ℝ) 1,
      0 ≤ (1 - r ^ 2) ^ (α + 1) * v' r ∧
      (1 - r ^ 2) ^ (α + 1) * v' r ≤
        p * f.seminorm * (f.seminorm / 2) ^ (p - 1) *
          ((1 - r ^ 2) ^ α * Real.log ((1 + r) / (1 - r)) ^ (p - 1)) := fun r hr ↦ by
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1r_pow_nn : 0 ≤ (1 - r ^ 2) ^ (α + 1) := Real.rpow_nonneg h1r_pos.le _
    have hlog_nn : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
      Real.log_nonneg ((one_le_div (by linarith [hr.2])).mpr (by linarith [hr.1]))
    have hm_f : Complex.diskIntegralMeanLp p r f ^ (p - 1) ≤
        (f.seminorm / 2) ^ (p - 1) * Real.log ((1 + r) / (1 - r)) ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow (Complex.diskIntegralMeanLp_nonneg p r f)
        (diskIntegralMeanLp_bloch_zero_le hp0 hf0 hr.1.le hr.2) hp1.le
      refine h1.trans_eq ?_
      rw [show (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * f.seminorm =
          (f.seminorm / 2) * Real.log ((1 + r) / (1 - r)) by ring,
        Real.mul_rpow (div_nonneg f.seminorm_nonneg zero_le_two) hlog_nn]
    have hprod_nn : 0 ≤ (f.seminorm / 2) ^ (p - 1) * Real.log ((1 + r) / (1 - r)) ^ (p - 1) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg f.seminorm_nonneg zero_le_two) _)
        (Real.rpow_nonneg hlog_nn _)
    have hv'_up : v' r ≤
        p * ((f.seminorm / 2) ^ (p - 1) * Real.log ((1 + r) / (1 - r)) ^ (p - 1)) *
          (f.seminorm / (1 - r ^ 2)) :=
      (deriv_diskIntegralMeanLp_rpow_le hp f.differentiableOn hr).2.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hm_f hp0.le)
          (diskIntegralMeanLp_deriv_bloch_le hp0 f hr.1.le hr.2)
          (Complex.diskIntegralMeanLp_nonneg _ _ _) (mul_nonneg hp0.le hprod_nn))
    refine ⟨mul_nonneg h1r_pow_nn
      (deriv_diskIntegralMeanLp_rpow_nonneg hp f.differentiableOn hr), ?_⟩
    calc (1 - r ^ 2) ^ (α + 1) * v' r
        ≤ (1 - r ^ 2) ^ (α + 1) *
            (p * ((f.seminorm / 2) ^ (p - 1) * Real.log ((1 + r) / (1 - r)) ^ (p - 1)) *
              (f.seminorm / (1 - r ^ 2))) := mul_le_mul_of_nonneg_left hv'_up h1r_pow_nn
      _ = p * f.seminorm * (f.seminorm / 2) ^ (p - 1) *
            (((1 - r ^ 2) ^ (α + 1) / (1 - r ^ 2)) * Real.log ((1 + r) / (1 - r)) ^ (p - 1)) := by
          ring
      _ = p * f.seminorm * (f.seminorm / 2) ^ (p - 1) *
            ((1 - r ^ 2) ^ α * Real.log ((1 + r) / (1 - r)) ^ (p - 1)) := by
          rw [Real.rpow_add_one h1r_pos.ne', mul_div_cancel_right₀ _ h1r_pos.ne']
  have hmeas_rhs : Measurable (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) * v' r) :=
    ((continuous_const.sub (continuous_pow 2)).measurable.pow_const (α + 1)).mul
      (measurable_deriv v)
  have hrhs_int : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) * v' r) (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_one_sub_sq_rpow_mul_log_rpow hα hp1.le).const_mul _).mono'
      hmeas_rhs.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (hv'_le r hr).1]; exact (hv'_le r hr).2)
  have hlhs_int : IntegrableOn (fun r : ℝ ↦ (α + 1) * (2 * r * (1 - r ^ 2) ^ α * v r))
      (Ioo (0 : ℝ) 1) volume := by
    have hf_int : Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.weightedDiskAreaMeasure α) :=
      (integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
        (integrable_norm_rpow_of_bloch hp0 hα f)
    have hrad := Complex.integrableOn_radial_circleAverage_weighted hf_int
    refine IntegrableOn.congr_fun (hrad.const_mul (α + 1)) (fun r _ ↦ ?_) measurableSet_Ioo
    have hca : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = v r := by
      dsimp only [v]
      rw [Real.circleAverage_def, smul_eq_mul, diskIntegralMeanLp_rpow_eq hp0.ne',
        Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [circleMap_zero, mul_comm (θ : ℂ) Complex.I]
    rw [hca]
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let R : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hR_lt : ∀ n, R n < 1 := fun n ↦ by dsimp only [R]; linarith [hε_pos n]
  have hεR : ∀ n, ε n < R n := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ε, R]; linarith
  have hibp : ∀ n : ℕ,
      (α + 1) * ∫ r in Ioo (ε n) (R n), 2 * r * (1 - r ^ 2) ^ α * v r =
        -(1 - (R n) ^ 2) ^ (α + 1) * v (R n) + (1 - (ε n) ^ 2) ^ (α + 1) * v (ε n) +
          ∫ r in Ioo (ε n) (R n), (1 - r ^ 2) ^ (α + 1) * v' r := fun n ↦ by
    let u : ℝ → ℝ := fun r ↦ -(1 - r ^ 2) ^ (α + 1)
    let u' : ℝ → ℝ := fun r ↦ (α + 1) * (2 * r * (1 - r ^ 2) ^ α)
    have hIcc_sub : uIcc (ε n) (R n) ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦ by
      rw [uIcc_of_le (hεR n).le] at hr
      exact ⟨(hε_pos n).trans_le hr.1, hr.2.trans_lt (hR_lt n)⟩
    have hu_deriv : ∀ r ∈ uIcc (ε n) (R n), HasDerivAt u (u' r) r := fun r hr ↦ by
      have hr_mem := hIcc_sub hr
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr_mem.1, hr_mem.2]
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
      refine ((hsub.rpow_const (p := α + 1) (Or.inl h1r.ne')).neg).congr_deriv ?_
      dsimp only [u']; rw [show α + 1 - 1 = α by ring]; ring
    have hu'_int : IntervalIntegrable u' volume (ε n) (R n) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (hεR n).le]
      exact continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).mul
        ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun r hr ↦
          Or.inl (by nlinarith [(hε_pos n).trans_le hr.1, hr.2.trans_lt (hR_lt n)] :
            0 < 1 - r ^ 2).ne'))
    have hv'_int : IntervalIntegrable v' volume (ε n) (R n) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hεR n).le]
      have h1R : 0 < 1 - (R n) ^ 2 := by nlinarith [hε_pos n, hεR n, hR_lt n]
      have hIoc_sub : Ioc (ε n) (R n) ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦
        ⟨(hε_pos n).trans hr.1, hr.2.trans_lt (hR_lt n)⟩
      refine ((hrhs_int.mono_set hIoc_sub).const_mul ((1 - (R n) ^ 2) ^ (-(α + 1)))).mono'
        (measurable_deriv v).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_mem := hIoc_sub hr
      have hle_pow : (1 - (R n) ^ 2) ^ (α + 1) ≤ (1 - r ^ 2) ^ (α + 1) :=
        Real.rpow_le_rpow h1R.le (by nlinarith [hr.1, hr.2, hε_pos n]) hα1.le
      have hmul_ge : 1 ≤ (1 - (R n) ^ 2) ^ (-(α + 1)) * (1 - r ^ 2) ^ (α + 1) := by
        rw [Real.rpow_neg h1R.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos h1R _)]
        exact hle_pow
      rw [Real.norm_of_nonneg (deriv_diskIntegralMeanLp_rpow_nonneg hp f.differentiableOn hr_mem)]
      calc v' r ≤ ((1 - (R n) ^ 2) ^ (-(α + 1)) * (1 - r ^ 2) ^ (α + 1)) * v' r :=
            le_mul_of_one_le_left
              (deriv_diskIntegralMeanLp_rpow_nonneg hp f.differentiableOn hr_mem) hmul_ge
        _ = (1 - (R n) ^ 2) ^ (-(α + 1)) * ((1 - r ^ 2) ^ (α + 1) * v' r) := by ring
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv
      (fun r hr ↦
        (deriv_diskIntegralMeanLp_rpow_le hp f.differentiableOn (hIcc_sub hr)).1.hasDerivAt)
      hu'_int hv'_int
    have h1 : ∫ r in (ε n)..(R n), u' r * v r =
        (α + 1) * ∫ r in Ioo (ε n) (R n), 2 * r * (1 - r ^ 2) ^ α * v r := by
      rw [intervalIntegral.integral_of_le (hεR n).le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_; dsimp only [u']; ring
    have h2 : ∫ r in (ε n)..(R n), u r * v' r =
        -(∫ r in Ioo (ε n) (R n), (1 - r ^ 2) ^ (α + 1) * v' r) := by
      rw [intervalIntegral.integral_of_le (hεR n).le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_; dsimp only [u]; ring
    rw [h1, h2] at hparts
    have hfin : (α + 1) * ∫ r in Ioo (ε n) (R n), 2 * r * (1 - r ^ 2) ^ α * v r =
        u (R n) * v (R n) - u (ε n) * v (ε n) +
          ∫ r in Ioo (ε n) (R n), (1 - r ^ 2) ^ (α + 1) * v' r := by linarith
    rw [hfin]; dsimp only [u]; ring
  have hε_tend : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa [ε] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hR_tend : Tendsto R atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hR_lt⟩
    simpa [ε, R] using (tendsto_const_nhds (x := (1 : ℝ))).sub hε_tend
  have hLHS_tend : Tendsto
      (fun n : ℕ ↦ (α + 1) * ∫ r in Ioo (ε n) (R n), 2 * r * (1 - r ^ 2) ^ α * v r) atTop
      (𝓝 ((α + 1) * ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * v r)) := by
    have ht := tendsto_setIntegral_Ioo_exhaust_two_sided hlhs_int hε_pos hR_lt hε_tend
      (hR_tend.mono_right nhdsWithin_le_nhds)
    simpa only [← integral_const_mul] using ht
  have hRHS_int_tend := tendsto_setIntegral_Ioo_exhaust_two_sided hrhs_int hε_pos hR_lt hε_tend
    (hR_tend.mono_right nhdsWithin_le_nhds)
  have hbnd_R : Tendsto (fun n : ℕ ↦ -(1 - (R n) ^ 2) ^ (α + 1) * v (R n)) atTop (𝓝 0) := by
    have hlog := ((tendsto_one_sub_sq_rpow_mul_log_rpow hα hp0).comp hR_tend).const_mul
      ((f.seminorm / 2) ^ p)
    rw [mul_zero] at hlog
    have hlog_neg : Tendsto
        (fun n : ℕ ↦ -((f.seminorm / 2) ^ p *
          ((1 - (R n) ^ 2) ^ (α + 1) * Real.log ((1 + R n) / (1 - R n)) ^ p))) atTop (𝓝 0) := by
      simpa only [neg_zero, Function.comp_def] using hlog.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlog_neg tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · have hmem : R n ∈ Ioo (0 : ℝ) 1 := ⟨(hε_pos n).trans (hεR n), hR_lt n⟩
      have hup := mul_le_mul_of_nonneg_left (hv_le (R n) hmem).2
        (Real.rpow_nonneg (show 0 ≤ 1 - (R n) ^ 2 by nlinarith [hmem.1, hmem.2]) (α + 1))
      calc -((f.seminorm / 2) ^ p *
            ((1 - (R n) ^ 2) ^ (α + 1) * Real.log ((1 + R n) / (1 - R n)) ^ p))
          = -((1 - (R n) ^ 2) ^ (α + 1) *
              ((f.seminorm / 2) ^ p * Real.log ((1 + R n) / (1 - R n)) ^ p)) := by ring
        _ ≤ -((1 - (R n) ^ 2) ^ (α + 1) * v (R n)) := neg_le_neg hup
        _ = -(1 - (R n) ^ 2) ^ (α + 1) * v (R n) := by ring
    · have hmem : R n ∈ Ioo (0 : ℝ) 1 := ⟨(hε_pos n).trans (hεR n), hR_lt n⟩
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg (by nlinarith [hmem.1, hmem.2]) _)) (hv_le (R n) hmem).1
  have hbnd_ε : Tendsto (fun n : ℕ ↦ (1 - (ε n) ^ 2) ^ (α + 1) * v (ε n)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦
        (1 - x ^ 2) ^ (α + 1) * ((f.seminorm / 2) ^ p * Real.log ((1 + x) / (1 - x)) ^ p)) 0 :=
      (((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inr hα1.le)).mul
        (continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
          ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
            (by norm_num)) |>.rpow_const (Or.inr hp0.le))))
    have hval0 : (1 - (0 : ℝ) ^ 2) ^ (α + 1) *
        ((f.seminorm / 2) ^ p * Real.log ((1 + 0) / (1 - 0)) ^ p) = 0 := by
      simp [Real.zero_rpow hp0.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hval0 ▸ hcont.tendsto.comp hε_tend) (fun n ↦ ?_) (fun n ↦ ?_)
    · have hmem : ε n ∈ Ioo (0 : ℝ) 1 := ⟨hε_pos n, (hεR n).trans (hR_lt n)⟩
      exact mul_nonneg (Real.rpow_nonneg (by nlinarith [hmem.1, hmem.2]) _) (hv_le (ε n) hmem).1
    · have hmem : ε n ∈ Ioo (0 : ℝ) 1 := ⟨hε_pos n, (hεR n).trans (hR_lt n)⟩
      exact mul_le_mul_of_nonneg_left (hv_le (ε n) hmem).2
        (Real.rpow_nonneg (by nlinarith [hmem.1, hmem.2]) _)
  have hRHS_tend := (hbnd_R.add hbnd_ε).add hRHS_int_tend
  rw [zero_add, zero_add] at hRHS_tend
  exact ⟨hrhs_int, tendsto_nhds_unique hLHS_tend (hRHS_tend.congr fun n ↦ (hibp n).symm)⟩

private def weightedIooMeasure (c : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal c •
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (w r)))

private lemma weightedIooMeasure_univ {c : ℝ} (hc : 0 < c) {w : ℝ → ℝ}
    (hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r) (hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume)
    (hw_val : ∫ r in Ioo (0 : ℝ) 1, w r = c⁻¹) :
    weightedIooMeasure c w univ = 1 := by
  rw [weightedIooMeasure, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int ((ae_restrict_mem measurableSet_Ioo).mono hw_nn),
    hw_val, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

private lemma ae_mem_Ioo_weightedIooMeasure (c : ℝ) (w : ℝ → ℝ) :
    ∀ᵐ r ∂weightedIooMeasure c w, r ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff, weightedIooMeasure]
  change ENNReal.ofReal c * ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun r ↦ ENNReal.ofReal (w r))) (Ioo (0 : ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl,
    Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure, mul_zero]

private lemma integrable_weightedIooMeasure_iff {c : ℝ} (hc : 0 < c) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r) (h : ℝ → ℝ) :
    Integrable h (weightedIooMeasure c w) ↔
      IntegrableOn (fun r ↦ w r * h r) (Ioo (0 : ℝ) 1) volume := by
  rw [weightedIooMeasure,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,
    integrable_withDensity_iff_integrable_smul' hw_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hw_nn r hr), smul_eq_mul]

private lemma integral_weightedIooMeasure_eq {c : ℝ} (hc : 0 < c) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r) (h : ℝ → ℝ) :
    ∫ r, h r ∂weightedIooMeasure c w = c * ∫ r in Ioo (0 : ℝ) 1, w r * h r := by
  rw [weightedIooMeasure, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal (hw_nn r hr), smul_eq_mul]

private lemma bergmanNorm_rpow_gap_data {p α : ℝ} (hp : 1 < p) (hα : -1 < α)
    {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0) :
    let B : ℝ := Real.eulerBeta (1 / 2) (α + 1)
    let w₁ : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ α
    let σ : Measure ℝ := weightedIooMeasure (2 / B) w₁
    let gap : ℝ := ∫ r in Ioo (0 : ℝ) 1,
      (1 - r ^ 2) ^ (α + 1) *
        (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) -
          deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r)
    let chebL : ℝ :=
      (∫ r in Ioo (0 : ℝ) 1, (2 * r) ∂σ) *
        (∫ r in Ioo (0 : ℝ) 1, Complex.diskIntegralMeanLp p r f ^ (p - 1) ∂σ)
    let chebR : ℝ :=
      ∫ r in Ioo (0 : ℝ) 1, (2 * r) * Complex.diskIntegralMeanLp p r f ^ (p - 1) ∂σ
    IsProbabilityMeasure σ ∧
      ContinuousOn (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)) (Ioo (0 : ℝ) 1) ∧
      Integrable (fun r : ℝ ↦ 2 * r) σ ∧
      Integrable (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)) σ ∧
      Integrable (fun r : ℝ ↦ (2 * r) * Complex.diskIntegralMeanLp p r f ^ (p - 1)) σ ∧
      chebL ≤ chebR ∧
      ‖blochToNormalizedBergman p α (zero_lt_one.trans hp) hα f‖ ^ p + gap =
        ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) * chebL ∧
      ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) * chebR ≤
        (B / 2 * p * f.seminorm) *
          ‖blochToNormalizedBergman p α (zero_lt_one.trans hp) hα f‖ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα1 : 0 < α + 1 := by linarith
  set B : ℝ := Real.eulerBeta (1 / 2) (α + 1)
  have hB : 0 < B := Real.eulerBeta_pos (by norm_num) hα1
  obtain ⟨hrhs_int, hibp_eq⟩ := ibp_diskIntegralMeanLp_rpow hp hα hf0
  have hberg_rad : ‖blochToNormalizedBergman p α hp0 hα f‖ ^ p =
      ∫ r in Ioo (0 : ℝ) 1,
        (1 - r ^ 2) ^ (α + 1) * deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r := by
    rw [norm_normalizedBergman_rpow_eq_radial_integral hp0 hα, ← hibp_eq]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [diskIntegralMeanLp_blochToNormalizedBergman hp0 hα f hr.1.le hr.2]
  have hm_f_cont :
      ContinuousOn (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)) (Ioo (0 : ℝ) 1) :=
    fun r hr ↦ by
      have hv_cont : ContinuousAt (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r :=
        (deriv_diskIntegralMeanLp_rpow_le hp f.differentiableOn hr).1.continuousAt
      have heq : (fun s ↦ Complex.diskIntegralMeanLp p s f ^ (p - 1)) =
          fun s ↦ (Complex.diskIntegralMeanLp p s f ^ p) ^ ((p - 1) / p) := by
        ext s
        rw [← Real.rpow_mul (Complex.diskIntegralMeanLp_nonneg p s f), mul_div_cancel₀ _ hp0.ne']
      rw [heq]; exact (hv_cont.rpow_const (Or.inr (div_pos hp1 hp0).le)).continuousWithinAt
  have hm_f_int :
      IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1))
        (Ioo (0 : ℝ) 1) volume := by
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ ↦ (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
        Or.inl (by nlinarith [hr.1, hr.2] : 0 < 1 - r ^ 2).ne').aestronglyMeasurable
        measurableSet_Ioo |>.mul (hm_f_cont.aestronglyMeasurable measurableSet_Ioo)
    refine ((integrableOn_one_sub_sq_rpow_mul_log_rpow hα hp1.le).const_mul
      ((f.seminorm / 2) ^ (p - 1))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1r_nn : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α
    have hlog_nn : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
      Real.log_nonneg ((one_le_div (by linarith [hr.2])).mpr (by linarith [hr.1]))
    have hle : Complex.diskIntegralMeanLp p r f ^ (p - 1) ≤
        (f.seminorm / 2) ^ (p - 1) * Real.log ((1 + r) / (1 - r)) ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow (Complex.diskIntegralMeanLp_nonneg p r f)
        (diskIntegralMeanLp_bloch_zero_le hp0 hf0 hr.1.le hr.2) hp1.le
      refine h1.trans_eq ?_
      rw [show (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * f.seminorm =
          (f.seminorm / 2) * Real.log ((1 + r) / (1 - r)) by ring,
        Real.mul_rpow (div_nonneg f.seminorm_nonneg zero_le_two) hlog_nn]
    rw [Real.norm_of_nonneg (mul_nonneg h1r_nn
      (Real.rpow_nonneg (Complex.diskIntegralMeanLp_nonneg _ _ _) _))]
    exact (mul_le_mul_of_nonneg_left hle h1r_nn).trans_eq (by ring)
  have hup_int : IntegrableOn
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) *
        (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2))))
      (Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun (hm_f_int.const_mul (p * f.seminorm)) (fun r hr ↦ ?_)
      measurableSet_Ioo
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    calc p * f.seminorm * ((1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1))
        = (1 - r ^ 2) ^ α * (1 - r ^ 2) * (1 - r ^ 2)⁻¹ *
            (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * f.seminorm) := by
            field_simp [h1r_pos.ne']
      _ = (1 - r ^ 2) ^ (α + 1) *
            (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2))) := by
          rw [← Real.rpow_add_one h1r_pos.ne', div_eq_mul_inv]; ring
  have hsub_int : IntegrableOn
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) *
        (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) -
          deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r)) (Ioo (0 : ℝ) 1) volume :=
    (hup_int.sub hrhs_int).congr_fun (fun r _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioo
  have hadd_eq :
      ‖blochToNormalizedBergman p α hp0 hα f‖ ^ p +
        ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (α + 1) *
          (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) -
            deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r) =
        p * f.seminorm *
          ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1) := by
    rw [hberg_rad, ← integral_add hrhs_int hsub_int]
    have hcongr : ∫ r in Ioo (0 : ℝ) 1,
          ((1 - r ^ 2) ^ (α + 1) * deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r +
            (1 - r ^ 2) ^ (α + 1) *
              (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) -
                deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r)) =
        ∫ r in Ioo (0 : ℝ) 1,
          p * f.seminorm * ((1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      calc (1 - r ^ 2) ^ (α + 1) * deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r +
            (1 - r ^ 2) ^ (α + 1) *
              (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) -
                deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r)
          = ((1 - r ^ 2) ^ (α + 1) / (1 - r ^ 2)) *
              (p * f.seminorm * Complex.diskIntegralMeanLp p r f ^ (p - 1)) := by ring
        _ = p * f.seminorm * ((1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1)) := by
            rw [Real.rpow_add_one h1r_pos.ne', mul_div_cancel_right₀ _ h1r_pos.ne']; ring
    rw [hcongr, integral_const_mul]
  let w₁ : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ α
  have hw₁_meas : Measurable w₁ := (continuous_const.sub (continuous_pow 2)).measurable.pow_const α
  have hw₁_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w₁ r :=
    fun r hr ↦ Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α
  have hw₁_val : ∫ r in Ioo (0 : ℝ) 1, w₁ r = (2 / B)⁻¹ := by
    have h2 := (integral_two_mul_one_sub_sq_rpow_eq_eulerBeta hα).2
    rw [integral_const_mul] at h2
    calc ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ α = B / 2 := by dsimp only [B]; linarith
      _ = (2 / B)⁻¹ := by field_simp [hB.ne']
  let σ : Measure ℝ := weightedIooMeasure (2 / B) w₁
  have hσ_pos : (0 : ℝ) < 2 / B := by positivity
  have hσ_prob : IsProbabilityMeasure σ :=
    ⟨weightedIooMeasure_univ hσ_pos hw₁_nn (integrableOn_one_sub_sq_rpow hα) hw₁_val⟩
  have hσ_supp : ∀ᵐ r ∂σ, r ∈ Ioo (0 : ℝ) 1 := ae_mem_Ioo_weightedIooMeasure (2 / B) w₁
  have hf₁_int : Integrable (fun r : ℝ ↦ 2 * r) σ := by
    rw [integrable_weightedIooMeasure_iff hσ_pos hw₁_meas hw₁_nn]
    exact (integrableOn_two_mul_r_mul_one_sub_sq_rpow hα).1.congr_fun
      (fun r _ ↦ by dsimp only [w₁]; ring) measurableSet_Ioo
  have hg₁_int : Integrable (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)) σ :=
    (integrable_weightedIooMeasure_iff hσ_pos hw₁_meas hw₁_nn _).mpr hm_f_int
  have hfg₁_int : Integrable (fun r : ℝ ↦ (2 * r) * Complex.diskIntegralMeanLp p r f ^ (p - 1)) σ :=
    by
    rw [integrable_weightedIooMeasure_iff hσ_pos hw₁_meas hw₁_nn]
    have hmeas_fg : AEStronglyMeasurable
        (fun r : ℝ ↦ w₁ r * (2 * r * Complex.diskIntegralMeanLp p r f ^ (p - 1)))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
        Or.inl (by nlinarith [hr.1, hr.2] : 0 < 1 - r ^ 2).ne').aestronglyMeasurable
          measurableSet_Ioo).mul
        (((continuous_const.mul continuous_id).continuousOn.aestronglyMeasurable
          measurableSet_Ioo).mul (hm_f_cont.aestronglyMeasurable measurableSet_Ioo))
    refine (hm_f_int.const_mul 2).mono' hmeas_fg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hm_nn : 0 ≤ Complex.diskIntegralMeanLp p r f ^ (p - 1) :=
      Real.rpow_nonneg (Complex.diskIntegralMeanLp_nonneg _ _ _) _
    rw [Real.norm_of_nonneg (mul_nonneg (hw₁_nn r hr) (mul_nonneg (by linarith [hr.1]) hm_nn))]
    calc w₁ r * (2 * r * Complex.diskIntegralMeanLp p r f ^ (p - 1))
        ≤ w₁ r * (2 * 1 * Complex.diskIntegralMeanLp p r f ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2.le zero_le_two) hm_nn)
            (hw₁_nn r hr)
      _ = 2 * ((1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1)) := by
          dsimp only [w₁]; ring
  have hcheb := chebyshev_integral_ineq hσ_supp
    (fun r₁ _ r₂ _ h12 ↦ by linarith : MonotoneOn (fun r : ℝ ↦ 2 * r) (Ioo 0 1))
    (fun r₁ hr₁ r₂ hr₂ h12 ↦ Real.rpow_le_rpow (Complex.diskIntegralMeanLp_nonneg p r₁ f)
      (diskIntegralMeanLp_mono hp0 f.differentiableOn hr₁.1.le h12 hr₂.2) hp1.le)
    hf₁_int hg₁_int hfg₁_int
  have hset_σ : ∀ {h : ℝ → ℝ}, ∫ r in Ioo (0 : ℝ) 1, h r ∂σ = ∫ r, h r ∂σ := fun {h} ↦ by
    rw [← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (hσ_supp.mono fun r hr ↦ indicator_of_mem hr h)
  have hf₁_val : ∫ r in Ioo (0 : ℝ) 1, w₁ r * (2 * r) = (α + 1)⁻¹ := by
    rw [← (integrableOn_two_mul_r_mul_one_sub_sq_rpow hα).2]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by dsimp only [w₁]; ring
  have hL : ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) *
      ((∫ r in Ioo (0 : ℝ) 1, (2 * r) ∂σ) *
        (∫ r in Ioo (0 : ℝ) 1, Complex.diskIntegralMeanLp p r f ^ (p - 1) ∂σ)) =
      p * f.seminorm *
        ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1) := by
    rw [hset_σ, hset_σ, integral_weightedIooMeasure_eq hσ_pos hw₁_meas hw₁_nn,
      integral_weightedIooMeasure_eq hσ_pos hw₁_meas hw₁_nn, hf₁_val]
    dsimp only [w₁]; field_simp [hB.ne', hα1.ne']
  have hR : ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) *
      (∫ r in Ioo (0 : ℝ) 1, (2 * r) * Complex.diskIntegralMeanLp p r f ^ (p - 1) ∂σ) =
      (B / 2 * p * f.seminorm) *
        ((α + 1) * ∫ r in Ioo (0 : ℝ) 1,
          2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1)) := by
    rw [hset_σ, integral_weightedIooMeasure_eq hσ_pos hw₁_meas hw₁_nn]
    have hc : ∫ r in Ioo (0 : ℝ) 1, w₁ r * (2 * r * Complex.diskIntegralMeanLp p r f ^ (p - 1)) =
        ∫ r in Ioo (0 : ℝ) 1,
          2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1) :=
      setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by dsimp only [w₁]; ring
    rw [hc]; field_simp [hB.ne']
  let w₂ : ℝ → ℝ := fun r ↦ 2 * r * (1 - r ^ 2) ^ α
  have hw₂_meas : Measurable w₂ :=
    (continuous_const.mul continuous_id).measurable.mul
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)
  have hw₂_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w₂ r := fun r hr ↦
    mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)
  let ω : Measure ℝ := weightedIooMeasure (α + 1) w₂
  let _ : IsProbabilityMeasure ω :=
    ⟨weightedIooMeasure_univ hα1 hw₂_nn (integrableOn_two_mul_r_mul_one_sub_sq_rpow hα).1
      (integrableOn_two_mul_r_mul_one_sub_sq_rpow hα).2⟩
  set q : ℝ := p / (p - 1)
  have hq1 : 1 ≤ q := (one_le_div hp1).mpr (by linarith)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hω_g1 : Integrable (fun r ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)) ω := by
    rw [integrable_weightedIooMeasure_iff hα1 hw₂_meas hw₂_nn]
    exact ((integrable_weightedIooMeasure_iff hσ_pos hw₁_meas hw₁_nn _).mp hfg₁_int).congr_fun
      (fun r _ ↦ by dsimp only [w₁, w₂]; ring) measurableSet_Ioo
  have hω_gq : Integrable (fun r ↦ (Complex.diskIntegralMeanLp p r f ^ (p - 1)) ^ q) ω := by
    rw [integrable_weightedIooMeasure_iff hα1 hw₂_meas hw₂_nn]
    have hf_int : Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.weightedDiskAreaMeasure α) :=
      (integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
        (integrable_norm_rpow_of_bloch hp0 hα f)
    refine (Complex.integrableOn_radial_circleAverage_weighted hf_int).congr_fun (fun r _ ↦ ?_)
      measurableSet_Ioo
    have hca : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = Complex.diskIntegralMeanLp p r f ^ p :=
      by
      rw [Real.circleAverage_def, smul_eq_mul, diskIntegralMeanLp_rpow_eq hp0.ne',
        Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [circleMap_zero, mul_comm (θ : ℂ) Complex.I]
    have hexp : (p - 1) * q = p := by dsimp only [q]; field_simp [hp1.ne']
    dsimp only [w₂]
    rw [hca, ← Real.rpow_mul (Complex.diskIntegralMeanLp_nonneg p r f), hexp]
  have hjensen := ConvexOn.map_integral_le (convexOn_rpow hq1)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
    (Eventually.of_forall fun r ↦ Real.rpow_nonneg (Complex.diskIntegralMeanLp_nonneg p r f) _)
    hω_g1 hω_gq
  have hω_rhs_eq : ∫ r, (Complex.diskIntegralMeanLp p r f ^ (p - 1)) ^ q ∂ω =
      ‖blochToNormalizedBergman p α hp0 hα f‖ ^ p := by
    rw [integral_weightedIooMeasure_eq hα1 hw₂_meas hw₂_nn,
      norm_normalizedBergman_rpow_eq_radial_integral hp0 hα]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hexp : (p - 1) * q = p := by dsimp only [q]; field_simp [hp1.ne']
    dsimp only [w₂]
    rw [← Real.rpow_mul (Complex.diskIntegralMeanLp_nonneg p r f), hexp,
      diskIntegralMeanLp_blochToNormalizedBergman hp0 hα f hr.1.le hr.2]
  rw [hω_rhs_eq, integral_weightedIooMeasure_eq hα1 hw₂_meas hw₂_nn] at hjensen
  have hω_nn : 0 ≤ (α + 1) * ∫ r in Ioo (0 : ℝ) 1,
      2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1) :=
    mul_nonneg hα1.le (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (hw₂_nn r hr) (Real.rpow_nonneg (Complex.diskIntegralMeanLp_nonneg _ _ _) _))
  have hholder_rad : (α + 1) * ∫ r in Ioo (0 : ℝ) 1,
      2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1) ≤
      ‖blochToNormalizedBergman p α hp0 hα f‖ ^ (p - 1) := by
    have hjensen' : ((α + 1) * ∫ r in Ioo (0 : ℝ) 1,
        2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ (p - 1)) ^ q ≤
        ‖blochToNormalizedBergman p α hp0 hα f‖ ^ p := by
      simpa only [w₂] using hjensen
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hω_nn q) hjensen' (div_nonneg hp1.le hp0.le)
    have hexp1 : q * ((p - 1) / p) = 1 := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']
    have hexp2 : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
    rw [← Real.rpow_mul hω_nn, hexp1, Real.rpow_one,
      ← Real.rpow_mul (blochToNormalizedBergman p α hp0 hα f).norm_nonneg, hexp2] at hpow
    exact hpow
  refine ⟨hσ_prob, hm_f_cont, hf₁_int, hg₁_int, hfg₁_int, hcheb, hadd_eq.trans hL.symm, ?_⟩
  rw [hR]
  exact mul_le_mul_of_nonneg_left hholder_rad
    (mul_nonneg (mul_nonneg (div_nonneg hB.le zero_le_two) hp0.le) f.seminorm_nonneg)

private lemma bergmanNorm_rpow_add_gap_le {p α : ℝ} (hp : 1 < p) (hα : -1 < α)
    {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0) :
    ‖blochToNormalizedBergman p α (zero_lt_one.trans hp) hα f‖ ^ p +
      ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (α + 1) *
        (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) -
          deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r) ≤
      (Real.eulerBeta (1 / 2) (α + 1) / 2 * p * f.seminorm) *
        ‖blochToNormalizedBergman p α (zero_lt_one.trans hp) hα f‖ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  obtain ⟨_, _, _, _, _, hcheb, hadd, hrad⟩ := bergmanNorm_rpow_gap_data hp hα hf0
  have hcoef : 0 ≤ (Real.eulerBeta (1 / 2) (α + 1) / 2) ^ 2 * (α + 1) * p * f.seminorm :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hα1.le) hp0.le) f.seminorm_nonneg
  exact hadd.trans_le ((mul_le_mul_of_nonneg_left hcheb hcoef).trans hrad)

private lemma gap_nonneg {p α : ℝ} (hp : 1 < p) {f : Complex.DiskBlochSpace} :
    0 ≤ ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (α + 1) *
      (p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) -
        deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1 : deriv (fun s ↦ Complex.diskIntegralMeanLp p s f ^ p) r ≤
      p * Complex.diskIntegralMeanLp p r f ^ (p - 1) * (f.seminorm / (1 - r ^ 2)) :=
    (deriv_diskIntegralMeanLp_rpow_le hp f.differentiableOn hr).2.trans
      (mul_le_mul_of_nonneg_left (diskIntegralMeanLp_deriv_bloch_le hp0 f hr.1.le hr.2)
        (mul_nonneg hp0.le (Real.rpow_nonneg (Complex.diskIntegralMeanLp_nonneg _ _ _) _)))
  exact mul_nonneg (Real.rpow_nonneg h1r_pos.le _) (sub_nonneg.mpr h1)

/-- Upper bound on `‖blochToNormalizedBergman p α _ hα f‖` for Bloch functions vanishing at the
origin (`1 ≤ p`, `-1 < α`): bounded by `(Real.eulerBeta (1 / 2) (α + 1) / 2) * p * f.seminorm`. -/
theorem bergmanNorm_le_eulerBeta_mul_seminorm {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α)
    {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0) :
    ‖blochToNormalizedBergman p α (zero_lt_one.trans_le hp) hα f‖ ≤
      (Real.eulerBeta (1 / 2) (α + 1) / 2) * p * f.seminorm := by
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  have h_gt : ∀ {q : ℝ} (hq : 1 < q),
      ‖blochToNormalizedBergman q α (zero_lt_one.trans hq) hα f‖ ≤
        (Real.eulerBeta (1 / 2) (α + 1) / 2) * q * f.seminorm := fun {q} hq ↦ by
    have hq0 : 0 < q := zero_lt_one.trans hq
    set bf := blochToNormalizedBergman q α hq0 hα f
    have hgap := bergmanNorm_rpow_add_gap_le hq hα hf0
    have hgap_nn := gap_nonneg (α := α) hq (f := f)
    have hpow_le : ‖bf‖ ^ q ≤ (Real.eulerBeta (1 / 2) (α + 1) / 2 * q * f.seminorm) *
        ‖bf‖ ^ (q - 1) := by linarith
    rcases bf.norm_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (mul_nonneg (div_nonneg hB.le zero_le_two) hq0.le) f.seminorm_nonneg
    · have hq1_pos : 0 < ‖bf‖ ^ (q - 1) := Real.rpow_pos_of_pos hpos _
      rw [← div_le_iff₀ hq1_pos, ← Real.rpow_sub hpos, show q - (q - 1) = 1 by ring,
        Real.rpow_one] at hpow_le
      exact hpow_le
  rcases hp.eq_or_lt with rfl | hlt
  · let qseq : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
    have hq_gt : ∀ n, 1 < qseq n := fun n ↦ by
      dsimp only [qseq]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    have h_mono : ∀ n, ‖blochToNormalizedBergman 1 α zero_lt_one hα f‖ ≤
        (Real.eulerBeta (1 / 2) (α + 1) / 2) * qseq n * f.seminorm := fun n ↦
      (norm_le_norm_of_le_exponent zero_lt_one (hq_gt n).le hα
        (blochToNormalizedBergman 1 α zero_lt_one hα f)
        (blochToNormalizedBergman (qseq n) α (zero_lt_one.trans (hq_gt n)) hα f)
        (fun z hz ↦ by simp [hz])).trans (h_gt (hq_gt n))
    have hq_tend : Tendsto qseq atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [qseq] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hrhs_tend :
        Tendsto (fun n : ℕ ↦ (Real.eulerBeta (1 / 2) (α + 1) / 2) * qseq n * f.seminorm)
          atTop (𝓝 ((Real.eulerBeta (1 / 2) (α + 1) / 2) * 1 * f.seminorm)) :=
      ((tendsto_const_nhds (x := Real.eulerBeta (1 / 2) (α + 1) / 2)).mul hq_tend).mul
        tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tend h_mono
  · exact h_gt hlt

/-- Chebyshev equality consequence for `bergmanNorm_le_eulerBeta_mul_seminorm` when `1 < p`:
if `f 0 = 0`, `0 < f.seminorm`, and
`‖blochToNormalizedBergman p α _ hα f‖ = (Real.eulerBeta (1 / 2) (α + 1) / 2) * p * f.seminorm`,
then equality holds in Chebyshev's inequality for `r ↦ 2 * r` and
`r ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)` against the normalized radial weight on
`(0, 1)`. -/
theorem diskIntegralMeanLp_rpow_chebyshev_eq_of_bergmanNorm_eq {p α : ℝ} (hp : 1 < p)
    (hα : -1 < α) {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0) (hsem_pos : 0 < f.seminorm)
    (heq : ‖blochToNormalizedBergman p α (zero_lt_one.trans hp) hα f‖ =
      (Real.eulerBeta (1 / 2) (α + 1) / 2) * p * f.seminorm) :
    let σ : Measure ℝ :=
      ENNReal.ofReal (2 / Real.eulerBeta (1 / 2) (α + 1)) •
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
          (fun r ↦ ENNReal.ofReal ((1 - r ^ 2) ^ α)))
    IsProbabilityMeasure σ ∧
      ContinuousOn (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)) (Ioo (0 : ℝ) 1) ∧
      Integrable (fun r : ℝ ↦ 2 * r) σ ∧
      Integrable (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)) σ ∧
      Integrable (fun r : ℝ ↦ (2 * r) * Complex.diskIntegralMeanLp p r f ^ (p - 1)) σ ∧
      (∫ r, (2 * r) ∂σ) * (∫ r, Complex.diskIntegralMeanLp p r f ^ (p - 1) ∂σ) =
        ∫ r, (2 * r) * Complex.diskIntegralMeanLp p r f ^ (p - 1) ∂σ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα1 : 0 < α + 1 := by linarith
  set B : ℝ := Real.eulerBeta (1 / 2) (α + 1)
  have hB : 0 < B := Real.eulerBeta_pos (by norm_num) hα1
  set bf := blochToNormalizedBergman p α hp0 hα f
  have hnorm_pos : 0 < ‖bf‖ := by rw [heq]; positivity
  have hgap_nn := gap_nonneg (α := α) hp (f := f)
  obtain ⟨hσ_prob, hm_f_cont, hf₁_int, hg₁_int, hfg₁_int, hcheb, hadd, hrad⟩ :=
    bergmanNorm_rpow_gap_data hp hα hf0
  let w₁ : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ α
  let σ : Measure ℝ := weightedIooMeasure (2 / B) w₁
  let h : ℝ → ℝ := fun r ↦ Complex.diskIntegralMeanLp p r f ^ (p - 1)
  have hrhs_eq : (B / 2 * p * f.seminorm) * ‖bf‖ ^ (p - 1) = ‖bf‖ ^ p := by
    calc (B / 2 * p * f.seminorm) * ‖bf‖ ^ (p - 1)
        = ‖bf‖ ^ (1 : ℝ) * ‖bf‖ ^ (p - 1) := by rw [Real.rpow_one, ← heq]
      _ = ‖bf‖ ^ p := by rw [← Real.rpow_add hnorm_pos, show (1 : ℝ) + (p - 1) = p by ring]
  have hcoef_pos : 0 < (B / 2) ^ 2 * (α + 1) * p * f.seminorm := by positivity
  have hcheb_eq :
      (∫ r in Ioo (0 : ℝ) 1, (2 * r) ∂σ) * (∫ r in Ioo (0 : ℝ) 1, h r ∂σ) =
        ∫ r in Ioo (0 : ℝ) 1, (2 * r) * h r ∂σ := by
    have hmul_le1 : ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) *
          ((∫ r in Ioo (0 : ℝ) 1, (2 * r) ∂σ) * (∫ r in Ioo (0 : ℝ) 1, h r ∂σ)) ≤
        ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) *
          (∫ r in Ioo (0 : ℝ) 1, (2 * r) * h r ∂σ) :=
      mul_le_mul_of_nonneg_left hcheb hcoef_pos.le
    have hle_back : ‖bf‖ ^ p ≤ ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) *
          ((∫ r in Ioo (0 : ℝ) 1, (2 * r) ∂σ) * (∫ r in Ioo (0 : ℝ) 1, h r ∂σ)) := by
      dsimp only [B, w₁, σ, h, bf] at hadd ⊢
      linarith
    have hle_fwd : ((B / 2) ^ 2 * (α + 1) * p * f.seminorm) *
          (∫ r in Ioo (0 : ℝ) 1, (2 * r) * h r ∂σ) ≤ ‖bf‖ ^ p := by
      dsimp only [B, w₁, σ, h, bf] at hrhs_eq hrad ⊢
      exact hrad.trans_eq hrhs_eq
    exact mul_left_cancel₀ hcoef_pos.ne' (le_antisymm hmul_le1 (hle_fwd.trans hle_back))
  have hσ_supp : ∀ᵐ r ∂σ, r ∈ Ioo (0 : ℝ) 1 := ae_mem_Ioo_weightedIooMeasure (2 / B) w₁
  have hset_σ : ∀ {k : ℝ → ℝ}, ∫ r in Ioo (0 : ℝ) 1, k r ∂σ = ∫ r, k r ∂σ := fun {k} ↦ by
    rw [← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (hσ_supp.mono fun r hr ↦ indicator_of_mem hr k)
  rw [hset_σ, hset_σ, hset_σ] at hcheb_eq
  exact ⟨hσ_prob, hm_f_cont, hf₁_int, hg₁_int, hfg₁_int, hcheb_eq⟩

/-- Upper bound on the restricted inclusion norm `blochBergmanNormZero α p` for `1 ≤ p` and
`-1 < α`: `blochBergmanNormZero α p ≤ (Real.eulerBeta (1 / 2) (α + 1) / 2) * p`. -/
theorem blochBergmanNormZero_le_eulerBeta_mul {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α) :
    blochBergmanNormZero α p ≤ (Real.eulerBeta (1 / 2) (α + 1) / 2) * p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  rw [blochBergmanNormZero_le_iff hp0 hα]
  intro f hf hf0
  have hsem : f.seminorm ≤ 1 := by
    calc f.seminorm ≤ ‖f 0‖ + f.seminorm := le_add_of_nonneg_left (norm_nonneg _)
      _ = ‖f‖ := f.norm_eq_norm_zero_add_seminorm.symm
      _ ≤ 1 := hf
  exact (bergmanNorm_le_eulerBeta_mul_seminorm hp hα hf0).trans
    (mul_le_of_le_one_right (by positivity) hsem)

/-- Upper bound on the inclusion norm `blochBergmanNorm α p` for `1 ≤ p` and `-1 < α`:
`blochBergmanNorm α p ≤ max (Real.eulerBeta (1 / 2) (α + 1) / 2) 1 * p`. -/
theorem blochBergmanNorm_le_max_eulerBeta_mul {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α) :
    blochBergmanNorm α p ≤ max (Real.eulerBeta (1 / 2) (α + 1) / 2) 1 * p := by
  rw [blochBergmanNorm_eq_max_one_blochBergmanNormZero hp hα]
  refine max_le ?_ ?_
  · calc (1 : ℝ) ≤ 1 * p := by linarith
      _ ≤ max (Real.eulerBeta (1 / 2) (α + 1) / 2) 1 * p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hp)
  · exact (blochBergmanNormZero_le_eulerBeta_mul hp hα).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hp))

end BlochUpperBound

/-! ### 3. Linear Growth Order of $C_\alpha(p)$ and $\tilde{C}_\alpha(p)$ ($p \ge 1$) -/

section GrowthOrder

/-- Exact linear growth order of `blochBergmanNorm α p` for `p ≥ 1` and `-1 < α`. -/
theorem growth_order_blochBergmanNorm {α : ℝ} (hα : -1 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : ℝ, 1 ≤ p → c₁ * p ≤ blochBergmanNorm α p ∧ blochBergmanNorm α p ≤ c₂ * p := by
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_mul_le_bergmanNorm_negHalfLogOneSub hα
  refine ⟨c₁, max (Real.eulerBeta (1 / 2) (α + 1) / 2) 1, hc₁, by positivity, fun p hp ↦ ⟨?_, ?_⟩⟩
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    calc c₁ * p ≤ ‖blochToNormalizedBergman p α hp0 hα negHalfLogOneSub‖ := hlow p hp
      _ ≤ blochBergmanNorm α p * ‖negHalfLogOneSub‖ :=
          bergmanNorm_le_blochBergmanNorm_mul hp0 hα negHalfLogOneSub
      _ = blochBergmanNorm α p := by rw [norm_negHalfLogOneSub, mul_one]
  · exact blochBergmanNorm_le_max_eulerBeta_mul hp hα

/-- Exact linear growth order of `blochBergmanNormZero α p` for `p ≥ 1` and `-1 < α`. -/
theorem growth_order_blochBergmanNormZero {α : ℝ} (hα : -1 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : ℝ, 1 ≤ p → c₁ * p ≤ blochBergmanNormZero α p ∧ blochBergmanNormZero α p ≤ c₂ * p := by
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_mul_le_bergmanNorm_negHalfLogOneSub hα
  refine ⟨c₁, Real.eulerBeta (1 / 2) (α + 1) / 2, hc₁, by positivity, fun p hp ↦ ⟨?_, ?_⟩⟩
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    calc c₁ * p ≤ ‖blochToNormalizedBergman p α hp0 hα negHalfLogOneSub‖ := hlow p hp
      _ ≤ blochBergmanNormZero α p * ‖negHalfLogOneSub‖ :=
          bergmanNorm_le_blochBergmanNormZero_mul hp0 hα negHalfLogOneSub negHalfLogOneSub_zero
      _ = blochBergmanNormZero α p := by rw [norm_negHalfLogOneSub, mul_one]
  · exact blochBergmanNormZero_le_eulerBeta_mul hp hα

end GrowthOrder

end Papers.arxiv_2107_11315

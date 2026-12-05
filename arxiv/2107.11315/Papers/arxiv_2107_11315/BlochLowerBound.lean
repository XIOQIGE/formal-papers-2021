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

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Lower Bound for Bloch-to-Bergman Inclusions via Logarithmic Test Function and Stirling

Formalizes $f(z) = -\frac{1}{2}\log(1 - z)$ in `Complex.DiskBlochSpace` ($\|f\|_{\mathscr{B}} = 1$),
evaluates $\int_0^1 r^{\alpha + 1} \log^p(1/r)\,\mathrm{d}r = \Gamma(p + 1) / (\alpha + 2)^{p + 1}$,
proves the polar-coordinate lower bound for $\|f\|_{A_\alpha^p}^p$ ($\alpha > -1$, $p > 0$), and
derives the Stirling limit $\frac{1}{2e(\alpha + 2)}$ and linear bound $c p \le \|f\|_{A_\alpha^p}$.

## Main declarations

* `negHalfLogOneSub`, `negHalfLogOneSub_def`, `negHalfLogOneSub_apply_of_mem`,
  `negHalfLogOneSub_zero`, `seminorm_negHalfLogOneSub`, `norm_negHalfLogOneSub`.
* `lowerBoundConst`, `lowerBoundConst_def`, `lowerBoundConst_pos`,
  `integral_rpow_mul_log_inv_rpow`, `bergmanNorm_negHalfLogOneSub_rpow_ge`.
* `tendsto_gamma_rpow_div`, `tendsto_lowerBound_rpow_div`,
  `exists_pos_mul_le_bergmanNorm_negHalfLogOneSub`.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`, Section 3, Theorem 3.2 lower bound and Corollary 3.8; the normalization
  factor $(\alpha + 1)$ from $\mathrm{d}\mu_\alpha = (\alpha + 1)(1 - |z|^2)^\alpha\,\mathrm{d}A$
  is preserved explicitly).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2107_11315

/-! ### 1. Logarithmic Test Function $f(z) = -\frac{1}{2}\log(1 - z)$ -/

section TestFunction

/-- The logarithmic test function $f(z) = -\frac{1}{2}\log(1 - z)$ in `Complex.DiskBlochSpace`. -/
def negHalfLogOneSub : Complex.DiskBlochSpace :=
  (1 / 2 : ℂ) • Complex.DiskBlochSpace.negLogOneSub

/-- Definitional expansion of `negHalfLogOneSub`. -/
theorem negHalfLogOneSub_def :
    negHalfLogOneSub = (1 / 2 : ℂ) • Complex.DiskBlochSpace.negLogOneSub := by rfl

/-- On `Metric.ball (0 : ℂ) 1`, `negHalfLogOneSub z = -(1 / 2 : ℂ) * Complex.log (1 - z)`. -/
theorem negHalfLogOneSub_apply_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    negHalfLogOneSub z = -(1 / 2 : ℂ) * Complex.log (1 - z) := by
  rw [negHalfLogOneSub_def, Complex.DiskBlochSpace.smul_apply,
    Complex.DiskBlochSpace.negLogOneSub_apply_of_mem hz]
  ring

/-- `negHalfLogOneSub` vanishes at the origin. -/
theorem negHalfLogOneSub_zero : negHalfLogOneSub 0 = 0 := by
  rw [negHalfLogOneSub_apply_of_mem (Metric.mem_ball_self one_pos)]; simp

private lemma deriv_negHalfLogOneSub_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv negHalfLogOneSub z = (1 / 2 : ℂ) * (1 - z)⁻¹ := by
  have hslit : 1 - z ∈ Complex.slitPlane := Or.inl (by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [mem_ball_zero_iff.mp hz, Complex.re_le_norm z])
  have heq : negHalfLogOneSub =ᶠ[𝓝 z] fun w : ℂ ↦ -(1 / 2 : ℂ) * Complex.log (1 - w) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ negHalfLogOneSub_apply_of_mem hw⟩
  rw [heq.deriv_eq]
  simpa [Function.comp_def, div_eq_mul_inv] using
    (((Complex.hasDerivAt_log hslit).comp z
      ((hasDerivAt_id z).const_sub 1)).const_mul (-(1 / 2 : ℂ))).deriv

/-- The Bloch seminorm of `negHalfLogOneSub` is `1`. -/
theorem seminorm_negHalfLogOneSub : negHalfLogOneSub.seminorm = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Complex.DiskBlochSpace.seminorm_le_iff]
    intro z hz
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    have hden_le : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) z
    rw [deriv_negHalfLogOneSub_of_mem hz, norm_mul, norm_inv,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 - ‖z‖ ^ 2) * ((1 / 2 : ℝ) * ‖1 - z‖⁻¹)
        ≤ (1 - ‖z‖ ^ 2) * ((1 / 2 : ℝ) * (1 - ‖z‖)⁻¹) := by gcongr; nlinarith [norm_nonneg z]
      _ = (1 + ‖z‖) / 2 := by field_simp [h1z_pos.ne']; ring
      _ ≤ 1 := by linarith [mem_ball_zero_iff.mp hz]
  · by_contra hlt
    push Not at hlt
    let s : ℝ := negHalfLogOneSub.seminorm
    have hs0 : 0 ≤ s := negHalfLogOneSub.seminorm_nonneg
    have hs_mem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hs0]; exact hlt
    have hle := negHalfLogOneSub.one_sub_sq_mul_norm_deriv_le_seminorm hs_mem
    have hval : (1 - s ^ 2) * ((1 / 2 : ℝ) * (1 - s)⁻¹) = (1 + s) / 2 := by
      have hne : 1 - s ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp; ring
    rw [deriv_negHalfLogOneSub_of_mem hs_mem, norm_mul, norm_inv,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_of_nonneg hs0,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hlt.le), hval] at hle
    change (1 + s) / 2 ≤ s at hle
    linarith

/-- The Bloch norm of `negHalfLogOneSub` is `1`. -/
theorem norm_negHalfLogOneSub : ‖negHalfLogOneSub‖ = 1 := by
  rw [Complex.DiskBlochSpace.norm_eq_norm_zero_add_seminorm, negHalfLogOneSub_zero,
    norm_zero, zero_add, seminorm_negHalfLogOneSub]

end TestFunction

/-! ### 2. Angular Constant and Gamma Radial Integral -/

section AngularAndGamma

/-- Angular lower-bound constant
$M_\alpha = \frac{1}{\pi} \int_{2\pi/3}^{\pi}
\min\big((2|\cos t|)^\alpha, (2|\cos t| - 1)^\alpha\big)\,\mathrm{d}t$. -/
def lowerBoundConst (α : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ t in Set.Ioo (2 * Real.pi / 3) Real.pi,
      min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α)

/-- Definitional expansion of `lowerBoundConst`. -/
theorem lowerBoundConst_def (α : ℝ) :
    lowerBoundConst α =
      (1 / Real.pi) *
        ∫ t in Set.Ioo (2 * Real.pi / 3) Real.pi,
          min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) := by rfl

private lemma cos_bounds_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (2 * Real.pi / 3) Real.pi) :
    -1 < Real.cos t ∧ Real.cos t < -(1 / 2 : ℝ) := by
  have hpi := Real.pi_pos
  have hlt := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1
  have hgt := Real.strictAntiOn_cos ⟨by linarith [ht.1], ht.2.le⟩ ⟨hpi.le, le_rfl⟩ ht.2
  rw [Real.cos_pi] at hgt
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three] at hlt
  exact ⟨hgt, hlt⟩

private lemma cos_bounds_of_mem_union {t : ℝ}
    (ht : t ∈ Set.Ioo (2 * Real.pi / 3) Real.pi ∪ Set.Ioo (-Real.pi) (-2 * Real.pi / 3)) :
    -1 < Real.cos t ∧ Real.cos t < -(1 / 2 : ℝ) := by
  rcases ht with ht1 | ht2
  · exact cos_bounds_of_mem_Ioo ht1
  · have hmt : -t ∈ Set.Ioo (2 * Real.pi / 3) Real.pi := by
      rw [mem_Ioo] at ht2 ⊢; exact ⟨by linarith, by linarith⟩
    simpa [Real.cos_neg] using cos_bounds_of_mem_Ioo hmt

private lemma min_cos_rpow_pos {α t : ℝ} (ht : t ∈ Set.Ioo (2 * Real.pi / 3) Real.pi) :
    0 < min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) := by
  have ⟨_, hlt⟩ := cos_bounds_of_mem_Ioo ht; rw [abs_of_neg (by linarith)]
  exact lt_min (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos (by linarith) α)

private lemma min_cos_rpow_nonneg_of_mem_union {α t : ℝ}
    (ht : t ∈ Set.Ioo (2 * Real.pi / 3) Real.pi ∪ Set.Ioo (-Real.pi) (-2 * Real.pi / 3)) :
    0 ≤ min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) := by
  have ⟨_, hlt⟩ := cos_bounds_of_mem_union ht; rw [abs_of_neg (by linarith)]
  exact le_min (Real.rpow_nonneg (by linarith) α) (Real.rpow_nonneg (by linarith) α)

private lemma measurable_min_cos_rpow (α : ℝ) :
    Measurable (fun t : ℝ ↦ min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α)) :=
  ((continuous_const.mul Real.continuous_cos.abs).measurable.pow_const α).min
    (((continuous_const.mul Real.continuous_cos.abs).sub continuous_const).measurable.pow_const α)

private lemma integrableOn_min_cos_rpow (α : ℝ) :
    IntegrableOn (fun t : ℝ ↦ min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α))
      (Set.Ioo (2 * Real.pi / 3) Real.pi) volume := by
  have hfin : volume (Set.Ioo (2 * Real.pi / 3) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono'
    (measurable_min_cos_rpow α).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (min_cos_rpow_pos ht).le]
  obtain ⟨hgt, hlt⟩ := cos_bounds_of_mem_Ioo ht
  rw [abs_of_neg (by linarith)]
  rcases le_or_gt 0 α with hα | hα
  · exact (min_le_right _ _).trans (Real.rpow_le_one (by linarith) (by linarith) hα)
  · exact (min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hα.le)

/-- Positivity of `lowerBoundConst α`. -/
theorem lowerBoundConst_pos (α : ℝ) : 0 < lowerBoundConst α := by
  rw [lowerBoundConst_def]
  refine mul_pos (one_div_pos.mpr Real.pi_pos) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ (min_cos_rpow_pos ht).le)
    (integrableOn_min_cos_rpow α)]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith [Real.pi_pos])
    (measure_mono fun _ ht ↦ ⟨(min_cos_rpow_pos ht).ne', ht⟩)

/-- Exact Beta/Gamma integral:
$\int_0^1 r^{\alpha + 1} (\log(1/r))^p\,\mathrm{d}r = \Gamma(p + 1) / (\alpha + 2)^{p + 1}$
for $\alpha > -1$ and $p > 0$. -/
theorem integral_rpow_mul_log_inv_rpow {α p : ℝ} (hα : -1 < α) (hp : 0 < p) :
    ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (α + 1) * (Real.log (1 / r)) ^ p =
      Real.Gamma (p + 1) / (α + 2) ^ (p + 1) := by
  have hα2 : 0 < α + 2 := by linarith
  let g : ℝ → ℝ := fun r ↦ if r < 1 then r ^ (α + 1) * (Real.log (1 / r)) ^ p else 0
  have hIoo_eq : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (α + 1) * (Real.log (1 / r)) ^ p =
      ∫ r in Set.Ioi (0 : ℝ), g r := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    congr 1; ext r; by_cases hr0 : 0 < r <;> by_cases hr1 : r < 1 <;> simp [hr0, hr1, g]
  have hexp_eq : (fun x : ℝ ↦ Real.exp x • g (Real.exp x)) =
      (Set.Iio (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp ((α + 2) * x) * (-x) ^ p) := by
    ext x; simp only [smul_eq_mul, indicator_apply, mem_Iio, g]
    by_cases hx : x < 0
    · simp only [hx, Real.exp_lt_one_iff.mpr hx, ↓reduceIte, one_div, Real.log_inv, Real.log_exp]
      rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · simp [hx, show ¬ Real.exp x < 1 by rwa [Real.exp_lt_one_iff]]
  have hneg := integral_comp_neg_Iic (0 : ℝ) (fun u : ℝ ↦ Real.exp (-((α + 2) * u)) * u ^ p)
  simp only [neg_zero, mul_neg, neg_neg] at hneg
  have hint_exp : ∫ r in Set.Ioi (0 : ℝ), g r =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((α + 2) * u)) * u ^ p := by
    rw [← MeasureTheory.integral_comp_exp, hexp_eq, integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_Iic_eq_integral_Iio, ← hneg]
  have hscale : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((α + 2) * u)) * u ^ p =
      (α + 2) ^ (-p) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((α + 2) * u)) * ((α + 2) * u) ^ p := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have h1 : (α + 2) ^ (-p) * (Real.exp (-((α + 2) * u)) * ((α + 2) * u) ^ p) =
        Real.exp (-((α + 2) * u)) * ((α + 2) ^ (-p) * (α + 2) ^ p * u ^ p) := by
      rw [Real.mul_rpow hα2.le (mem_Ioi.mp hu).le]; ring
    rw [← Real.rpow_add hα2, neg_add_cancel, Real.rpow_zero, one_mul] at h1; exact h1.symm
  have hmul : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((α + 2) * u)) * ((α + 2) * u) ^ p =
      (α + 2)⁻¹ * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ p := by
    simpa [smul_eq_mul, mul_zero] using
      MeasureTheory.integral_comp_mul_left_Ioi (fun v : ℝ ↦ Real.exp (-v) * v ^ p) 0 hα2
  have hgamma : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ p = Real.Gamma (p + 1) := by
    simpa [add_sub_cancel_right] using
      (Real.Gamma_eq_integral (by linarith [hp] : (0 : ℝ) < p + 1)).symm
  rw [hIoo_eq, hint_exp, hscale, hmul, hgamma, ← mul_assoc, ← Real.rpow_neg_one,
    ← Real.rpow_add hα2, show -p + -1 = -(p + 1) by ring, Real.rpow_neg hα2.le, inv_mul_eq_div]

end AngularAndGamma

/-! ### 3. Polar-Coordinate Lower Bound for `blochToNormalizedBergman` -/

section PolarLowerBound

private lemma polar_point_mem_ball {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht : t ∈ Set.Ioo (2 * Real.pi / 3) Real.pi ∪ Set.Ioo (-Real.pi) (-2 * Real.pi / 3)) :
    1 + Complex.polarCoord.symm (r, t) ∈ ball (0 : ℂ) 1 ∧
      1 - ‖1 + Complex.polarCoord.symm (r, t)‖ ^ 2 = r * (2 * |Real.cos t| - r) := by
  obtain ⟨_, hlt⟩ := cos_bounds_of_mem_union ht
  have habs : |Real.cos t| = -Real.cos t := abs_of_neg (by linarith)
  have hnorm_sq : ‖1 + Complex.polarCoord.symm (r, t)‖ ^ 2 = 1 + 2 * r * Real.cos t + r ^ 2 := by
    rw [Complex.polarCoord_symm_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_im, Complex.one_im, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h1m : 1 - ‖1 + Complex.polarCoord.symm (r, t)‖ ^ 2 = r * (2 * |Real.cos t| - r) := by
    rw [hnorm_sq, habs]; ring
  have hpos : 0 < 1 - ‖1 + Complex.polarCoord.symm (r, t)‖ ^ 2 := by
    rw [h1m, habs]; exact mul_pos hr0 (by linarith)
  exact ⟨mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg (1 + Complex.polarCoord.symm (r, t))]),
    h1m⟩

private lemma polar_integrand_ge {α p r t : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hr1 : r < 1)
    (ht : t ∈ Set.Ioo (2 * Real.pi / 3) Real.pi ∪ Set.Ioo (-Real.pi) (-2 * Real.pi / 3)) :
    (1 / (2 : ℝ) ^ p) * (r ^ (α + 1) * (Real.log (1 / r)) ^ p) *
        min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) ≤
      r * (‖negHalfLogOneSub (1 + Complex.polarCoord.symm (r, t))‖ ^ p *
        (1 - ‖1 + Complex.polarCoord.symm (r, t)‖ ^ 2) ^ α) := by
  obtain ⟨hmem, h1m⟩ := polar_point_mem_ball hr0 hr1 ht
  have hlog_ge : (1 / 2 : ℝ) * Real.log (1 / r) ≤
      ‖negHalfLogOneSub (1 + Complex.polarCoord.symm (r, t))‖ := by
    rw [negHalfLogOneSub_apply_of_mem hmem, norm_mul,
      show ‖-(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hre : (Complex.log (1 - (1 + Complex.polarCoord.symm (r, t)))).re = Real.log r := by
      rw [sub_add_cancel_left, Complex.log_re, norm_neg, Complex.norm_polarCoord_symm,
        abs_of_pos hr0]
    rw [one_div, Real.log_inv, ← abs_of_neg (Real.log_neg hr0 hr1), ← hre]
    exact Complex.abs_re_le_norm _
  have hlog_nn : 0 ≤ Real.log (1 / r) := (Real.log_pos ((one_lt_div hr0).mpr hr1)).le
  have hnorm_p : (1 / (2 : ℝ) ^ p) * (Real.log (1 / r)) ^ p ≤
      ‖negHalfLogOneSub (1 + Complex.polarCoord.symm (r, t))‖ ^ p := by
    have h1 := Real.rpow_le_rpow (mul_nonneg (by norm_num) hlog_nn) hlog_ge hp.le
    rw [Real.mul_rpow (by norm_num) hlog_nn, one_div, Real.inv_rpow (by norm_num)] at h1
    simpa [one_div] using h1
  have hwt_pos : 0 < 2 * |Real.cos t| - r := by
    have h1p : 0 < 1 - ‖1 + Complex.polarCoord.symm (r, t)‖ ^ 2 := by
      nlinarith [norm_nonneg (1 + Complex.polarCoord.symm (r, t)), mem_ball_zero_iff.mp hmem]
    rw [h1m] at h1p; exact (mul_pos_iff_of_pos_left hr0).mp h1p
  have hmin_le : min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) ≤
      (2 * |Real.cos t| - r) ^ α := by
    obtain ⟨_, hlt⟩ := cos_bounds_of_mem_union ht; rw [abs_of_neg (by linarith)]
    rcases le_or_gt 0 α with hα | hα
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by linarith) (by linarith) hα)
    · exact (min_le_left _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hα.le)
  rw [h1m, Real.mul_rpow hr0.le hwt_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left (mul_le_mul hnorm_p hmin_le
    (min_cos_rpow_nonneg_of_mem_union ht) (Real.rpow_nonneg (norm_nonneg _) p))
    (mul_nonneg hr0.le (Real.rpow_nonneg hr0.le α))
  rw [show r ^ (α + 1) = r * r ^ α by rw [Real.rpow_add_one hr0.ne', mul_comm]]
  exact le_of_eq_of_le (by ring) (hcomb.trans_eq (by ring))

private lemma setIntegral_polar_strip_ge {α p : ℝ} (hα : -1 < α) (hp : 0 < p)
    {T : Set ℝ} (hT_meas : MeasurableSet T)
    (hT_sub : T ⊆ Set.Ioo (2 * Real.pi / 3) Real.pi ∪ Set.Ioo (-Real.pi) (-2 * Real.pi / 3))
    (hpolar_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ q.1 * (ball (0 : ℂ) 1).indicator
        (fun z ↦ ‖negHalfLogOneSub z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α)
        (1 + Complex.polarCoord.symm q))
      (Set.Ioo (0 : ℝ) 1 ×ˢ T) volume) :
    ((1 / (2 : ℝ) ^ p) * (Real.Gamma (p + 1) / (α + 2) ^ (p + 1))) *
        ∫ t in T, min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) ≤
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ T, q.1 * (ball (0 : ℂ) 1).indicator
        (fun z ↦ ‖negHalfLogOneSub z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α)
        (1 + Complex.polarCoord.symm q) := by
  let H₀ : ℝ × ℝ → ℝ := fun q ↦ q.1 * (ball (0 : ℂ) 1).indicator
    (fun z ↦ ‖negHalfLogOneSub z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) (1 + Complex.polarCoord.symm q)
  let g₁ : ℝ → ℝ := fun r ↦ (1 / (2 : ℝ) ^ p) * (r ^ (α + 1) * (Real.log (1 / r)) ^ p)
  let g₂ : ℝ → ℝ := fun t ↦ min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α)
  let K : ℝ × ℝ → ℝ := fun q ↦ g₁ q.1 * g₂ q.2
  have hK_meas : Measurable K :=
    ((measurable_const.mul ((measurable_id.pow_const (α + 1)).mul
      (((measurable_const.div measurable_id).log).pow_const p))).comp measurable_fst).mul
      ((measurable_min_cos_rpow α).comp measurable_snd)
  have hle : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ T, ‖K q‖ ≤ H₀ q ∧ K q ≤ H₀ q := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    have hm := (polar_point_mem_ball hr.1 hr.2 (hT_sub ht)).1
    have hge := polar_integrand_ge (α := α) hp hr.1 hr.2 (hT_sub ht)
    have hnn : 0 ≤ K (r, t) := mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hr.1.le _)
        (Real.rpow_nonneg (Real.log_pos ((one_lt_div hr.1).mpr hr.2)).le _)))
      (min_cos_rpow_nonneg_of_mem_union (hT_sub ht))
    dsimp only [K, H₀, g₁, g₂] at hnn ⊢
    rw [indicator_of_mem hm, Real.norm_of_nonneg hnn]; exact ⟨hge, hge⟩
  have hK_int : IntegrableOn K (Set.Ioo (0 : ℝ) 1 ×ˢ T) volume :=
    hpolar_int.mono' hK_meas.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_Ioo.prod hT_meas)).mono fun q hq ↦ (hle q hq).1)
  have hmono := setIntegral_mono_ae_restrict hK_int hpolar_int
    ((ae_restrict_mem (measurableSet_Ioo.prod hT_meas)).mono fun q hq ↦ (hle q hq).2)
  have hprod : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ T, K q =
      (∫ r in Set.Ioo (0 : ℝ) 1, g₁ r) * ∫ t in T, g₂ t := by
    dsimp only [K]; rw [Measure.volume_eq_prod]; exact MeasureTheory.setIntegral_prod_mul g₁ g₂ _ _
  have hr_int : ∫ r in Set.Ioo (0 : ℝ) 1, g₁ r =
      (1 / (2 : ℝ) ^ p) * (Real.Gamma (p + 1) / (α + 2) ^ (p + 1)) := by
    dsimp only [g₁]; rw [integral_const_mul, integral_rpow_mul_log_inv_rpow hα hp]
  rw [← hr_int, ← hprod]; exact hmono

/-- Weighted Bergman lower bound for `negHalfLogOneSub`:
for all $\alpha > -1$ and $p > 0$,
$\frac{(\alpha + 1) M_\alpha}{2^{p - 1} (\alpha + 2)^{p + 1}} \Gamma(p + 1) \le
\|f\|_{A_\alpha^p}^p$. -/
theorem bergmanNorm_negHalfLogOneSub_rpow_ge {α p : ℝ} (hα : -1 < α) (hp : 0 < p) :
    ((α + 1) * lowerBoundConst α) / ((2 : ℝ) ^ (p - 1) * (α + 2) ^ (p + 1)) *
        Real.Gamma (p + 1) ≤
      ‖blochToNormalizedBergman p α hp hα negHalfLogOneSub‖ ^ p := by
  have hint_ball : IntegrableOn
      (fun z ↦ ‖negHalfLogOneSub z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) (ball (0 : ℂ) 1) volume := by
    have hint_disk : Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖negHalfLogOneSub z‖ ^ p)
        Complex.diskAreaMeasure := by
      simpa [smul_eq_mul] using Complex.integrable_weightedDiskAreaMeasure_iff.mp
        ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
          (integrable_norm_rpow_of_bloch hp hα negHalfLogOneSub))
    exact (Complex.integrable_diskAreaMeasure_iff.mp hint_disk).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_ball
  let F : ℂ → ℝ := fun z ↦ ‖negHalfLogOneSub z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α
  let G : ℂ → ℝ := (ball (0 : ℂ) 1).indicator F
  have hG_int : Integrable G volume := (integrable_indicator_iff measurableSet_ball).mpr hint_ball
  have hberg_eq : ‖blochToNormalizedBergman p α hp hα negHalfLogOneSub‖ ^ p =
      ((α + 1) / Real.pi) * ∫ z in ball (0 : ℂ) 1, F z := by
    have hae : (fun z ↦ ‖blochToNormalizedBergman p α hp hα negHalfLogOneSub z‖ ^ p) =ᵐ[
        Complex.normalizedWeightedDiskAreaMeasure α] fun z ↦ ‖negHalfLogOneSub z‖ ^ p :=
      (ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        dsimp only; rw [blochToNormalizedBergman_apply_of_mem p α hp hα negHalfLogOneSub hz]
    rw [norm_normalizedBergman_rpow_eq_integral hp, integral_congr_ae hae,
      integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul,
      Complex.integral_weightedDiskAreaMeasure_eq, Complex.integral_diskAreaMeasure_eq,
      smul_eq_mul, ← mul_assoc, div_eq_mul_inv]
    congr 1
    exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by simp [smul_eq_mul, F, mul_comm]
  let H : ℝ × ℝ → ℝ := fun q ↦ q.1 * G (1 + Complex.polarCoord.symm q)
  have hpolar_int : IntegrableOn H Complex.polarCoord.target volume := by
    rw [Complex.polarCoord_target]
    simpa [H, smul_eq_mul] using (hG_int.comp_add_left 1).comp_complexPolarCoord_symm
  have hball_eq : ∫ z in ball (0 : ℂ) 1, F z = ∫ q in Complex.polarCoord.target, H q := by
    rw [← integral_indicator measurableSet_ball]; change ∫ z, G z = _
    rw [← integral_add_left_eq_self G 1, ← Complex.integral_comp_polarCoord_symm]; rfl
  let T₁ : Set ℝ := Set.Ioo (2 * Real.pi / 3) Real.pi
  let T₂ : Set ℝ := Set.Ioo (-Real.pi) (-2 * Real.pi / 3)
  let S₁ : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ T₁
  let S₂ : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ T₂
  have hS₁_sub : S₁ ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact Set.prod_mono Ioo_subset_Ioi_self fun _ ht ↦ ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hS₂_sub : S₂ ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact Set.prod_mono Ioo_subset_Ioi_self fun _ ht ↦ ⟨ht.1, by linarith [Real.pi_pos, ht.2]⟩
  have hH_nn : 0 ≤ᵐ[volume.restrict Complex.polarCoord.target] H := by
    refine (ae_restrict_mem (by rw [Complex.polarCoord_target]; measurability)).mono fun q hq ↦ ?_
    rw [Complex.polarCoord_target] at hq
    refine mul_nonneg (mem_Ioi.mp hq.1).le ?_; dsimp only [G]
    by_cases hm : 1 + Complex.polarCoord.symm q ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hm]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg
        (by nlinarith [norm_nonneg (1 + Complex.polarCoord.symm q), mem_ball_zero_iff.mp hm]) α)
    · rw [indicator_of_notMem hm]
  have hS_mono : (∫ q in S₁, H q) + ∫ q in S₂, H q ≤ ∫ q in Complex.polarCoord.target, H q := by
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [Real.pi_pos, h1.2.1, h2.2.2]
    rw [← setIntegral_union hdisj (measurableSet_Ioo.prod measurableSet_Ioo)
      (hpolar_int.mono_set hS₁_sub) (hpolar_int.mono_set hS₂_sub)]
    exact setIntegral_mono_set hpolar_int hH_nn (MeasureTheory.ae_subset.mpr
      (by rw [Set.sdiff_eq_empty.mpr (Set.union_subset hS₁_sub hS₂_sub), measure_empty]))
  have hS₁_ge := setIntegral_polar_strip_ge hα hp measurableSet_Ioo Set.subset_union_left
    (hpolar_int.mono_set hS₁_sub)
  have hS₂_ge := setIntegral_polar_strip_ge hα hp measurableSet_Ioo Set.subset_union_right
    (hpolar_int.mono_set hS₂_sub)
  have hT₂_eq : ∫ t in T₂, min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) =
      ∫ t in T₁, min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) := by
    let g₂ : ℝ → ℝ := fun t ↦ min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α)
    have heq_t : T₂ = Neg.neg ⁻¹' T₁ := by
      ext t; simp only [T₂, T₁, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hcos_neg : ∫ t in T₂, g₂ t = ∫ t in Neg.neg ⁻¹' T₁, g₂ (-t) := by
      rw [← heq_t]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [g₂, Real.cos_neg]
    rw [hcos_neg, (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g₂ T₁]
  have ht_int : ∫ t in T₁, min ((2 * |Real.cos t|) ^ α) ((2 * |Real.cos t| - 1) ^ α) =
      Real.pi * lowerBoundConst α := by
    rw [lowerBoundConst_def, ← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul]
  have hpi_nn : 0 ≤ (α + 1) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  rw [hberg_eq, hball_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hS_mono.trans' (add_le_add hS₁_ge hS₂_ge)) hpi_nn)
  rw [hT₂_eq, ht_int, Real.rpow_sub two_pos, Real.rpow_one]
  refine le_of_eq ?_; field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos two_pos p).ne']; ring

end PolarLowerBound

/-! ### 4. Stirling Asymptotics and Linear Growth Lower Bound -/

section StirlingAsymptotics

private lemma abs_log_Gamma_add_one_sub_stirling_le {p : ℝ} (hp : 0 < p) :
    |Real.log (Real.Gamma (p + 1)) -
      ((p + 1 / 2) * Real.log (p + 1) - (p + 1) + Real.log (2 * Real.pi) / 2)| ≤
      2 / (p + 1) := by
  let s : ℂ := ((p + 1 : ℝ) : ℂ)
  have hp1 : 0 < p + 1 := by linarith
  have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hp1.le, abs_zero]; linarith [Real.pi_pos]
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hs_arg
    (Complex.ofReal_ne_zero.mpr hp1.ne')
  have hG : ‖Complex.Gamma s‖ = Real.Gamma (p + 1) := by
    rw [Complex.Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hp1).le]
  have hnorm : ‖s‖ = p + 1 := Complex.norm_of_nonneg hp1.le
  have him : s.im = 0 := Complex.ofReal_im _
  have hre : s.re = p + 1 := Complex.ofReal_re _
  have hsub : p + 1 - 1 / 2 = p + 1 / 2 := by ring
  rw [hG, hnorm, him, hre, Real.cos_pi_div_two, zero_mul, sub_zero, sub_zero, one_pow,
    one_mul, hsub] at h
  exact h

/-- Stirling's formula in power-root form:
$\Gamma(p + 1)^{1/p} / p \to e^{-1}$ as $p \to \infty$. -/
theorem tendsto_gamma_rpow_div :
    Tendsto (fun p : ℝ ↦ Real.Gamma (p + 1) ^ (1 / p) / p) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have hlog_eq : ∀ᶠ p : ℝ in atTop,
      Real.log (Real.Gamma (p + 1) ^ (1 / p) / p) - (-1) =
        (1 / p) * (Real.log (Real.Gamma (p + 1)) -
          ((p + 1 / 2) * Real.log (p + 1) - (p + 1) + Real.log (2 * Real.pi) / 2)) +
        ((1 / 2) * (Real.log p / p) + (1 + 1 / (2 * p)) * Real.log (1 + 1 / p) - 1 / p +
          Real.log (2 * Real.pi) / (2 * p)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hGp : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hlog_p1 : Real.log (p + 1) = Real.log p + Real.log (1 + 1 / p) := by
      rw [show p + 1 = p * (1 + 1 / p) by field_simp [hp.ne'], Real.log_mul hp.ne' (by positivity)]
    rw [Real.log_div (Real.rpow_pos_of_pos hGp _).ne' hp.ne', Real.log_rpow hGp, hlog_p1]
    field_simp [hp.ne']; ring
  have hid : Tendsto (fun p : ℝ ↦ p) atTop atTop := tendsto_id
  have ht1 : Tendsto (fun p : ℝ ↦ (1 / p) * (Real.log (Real.Gamma (p + 1)) -
      ((p + 1 / 2) * Real.log (p + 1) - (p + 1) + Real.log (2 * Real.pi) / 2))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℝ ↦ (0 : ℝ)) (h := fun p : ℝ ↦ (1 / p) * (2 / (p + 1)))
      tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hid).mul
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (hid.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hp)]
      exact mul_le_mul_of_nonneg_left (abs_log_Gamma_add_one_sub_stirling_le hp)
        (one_div_nonneg.mpr hp.le)
  have hlog_div : Tendsto (fun p : ℝ ↦ Real.log p / p) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).tendsto_div_nhds_zero
  have hlog_1p : Tendsto (fun p : ℝ ↦ Real.log (1 + 1 / p)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun p : ℝ ↦ 1 + 1 / p) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hid)
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
  have ht2 : Tendsto (fun p : ℝ ↦ (1 / 2) * (Real.log p / p) +
      (1 + 1 / (2 * p)) * Real.log (1 + 1 / p) - 1 / p + Real.log (2 * Real.pi) / (2 * p))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hid
    have h2p : Tendsto (fun p : ℝ ↦ 2 * p) atTop atTop := hid.const_mul_atTop two_pos
    simpa using ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog_div).add
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2p)).mul hlog_1p)).sub hinv).add
      ((tendsto_const_nhds (x := Real.log (2 * Real.pi))).div_atTop h2p)
  have hlog_tendsto : Tendsto (fun p : ℝ ↦ Real.log (Real.Gamma (p + 1) ^ (1 / p) / p))
      atTop (𝓝 (-1)) := by
    simpa using ((ht1.add ht2).congr' (hlog_eq.mono fun _ h ↦ h.symm)).add_const (-1 : ℝ)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_tendsto
  dsimp only [Function.comp_def] at hexp; rw [Real.exp_neg] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  exact Real.exp_log (div_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _) hp)

/-- Asymptotic limit of the lower-bound expression:
as $p \to \infty$, it tends to $\frac{1}{2 e (\alpha + 2)}$. -/
theorem tendsto_lowerBound_rpow_div {α : ℝ} (hα : -1 < α) :
    Tendsto
      (fun p : ℝ ↦
        (((α + 1) * lowerBoundConst α) / ((2 : ℝ) ^ (p - 1) * (α + 2) ^ (p + 1)) *
          Real.Gamma (p + 1)) ^ (1 / p) / p)
      atTop (𝓝 (1 / (2 * Real.exp 1 * (α + 2)))) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hM : 0 < lowerBoundConst α := lowerBoundConst_pos α
  let C : ℝ := 2 * ((α + 1) * lowerBoundConst α) / (α + 2)
  have hC : 0 < C := by positivity
  have heq : ∀ᶠ p : ℝ in atTop,
      (((α + 1) * lowerBoundConst α) / ((2 : ℝ) ^ (p - 1) * (α + 2) ^ (p + 1)) *
        Real.Gamma (p + 1)) ^ (1 / p) / p =
      C ^ (1 / p) * (1 / 2) * (1 / (α + 2)) * (Real.Gamma (p + 1) ^ (1 / p) / p) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hGp : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hbase : ((α + 1) * lowerBoundConst α) / ((2 : ℝ) ^ (p - 1) * (α + 2) ^ (p + 1)) *
        Real.Gamma (p + 1) = C * ((2 : ℝ) ^ p)⁻¹ * ((α + 2) ^ p)⁻¹ * Real.Gamma (p + 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_add_one hα2.ne' p]; dsimp only [C]
      field_simp [(Real.rpow_pos_of_pos two_pos p).ne', (Real.rpow_pos_of_pos hα2 p).ne', hα2.ne']
    rw [hbase, Real.mul_rpow (by positivity) hGp.le,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg hα2.le p)),
      Real.mul_rpow hC.le (inv_nonneg.mpr (Real.rpow_nonneg two_pos.le p)),
      Real.inv_rpow (Real.rpow_nonneg two_pos.le p), Real.inv_rpow (Real.rpow_nonneg hα2.le p),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hα2.le,
      mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one]
    ring
  have htC : Tendsto (fun p : ℝ ↦ C ^ (1 / p)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id : Tendsto id atTop atTop)
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC.ne' (b := 0)).tendsto.comp h0
  have hlim := ((htC.mul (tendsto_const_nhds (x := (1 / 2 : ℝ)))).mul
    (tendsto_const_nhds (x := 1 / (α + 2)))).mul tendsto_gamma_rpow_div
  rw [show 1 * (1 / 2) * (1 / (α + 2)) * (Real.exp 1)⁻¹ = 1 / (2 * Real.exp 1 * (α + 2)) by
    field_simp] at hlim
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Linear growth lower bound: for any $\alpha > -1$, there exists $c > 0$ such that
$c p \le \|f\|_{A_\alpha^p}$ for all $p \ge 1$. -/
theorem exists_pos_mul_le_bergmanNorm_negHalfLogOneSub {α : ℝ} (hα : -1 < α) :
    ∃ c > 0, ∀ (p : ℝ) (hp : 1 ≤ p),
      c * p ≤
        ‖blochToNormalizedBergman p α (zero_lt_one.trans_le hp) hα negHalfLogOneSub‖ := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hM : 0 < lowerBoundConst α := lowerBoundConst_pos α
  let c₀ : ℝ := 1 / (4 * Real.exp 1 * (α + 2))
  have hc₀ : 0 < c₀ := by positivity
  have hlt : c₀ < 1 / (2 * Real.exp 1 * (α + 2)) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by have := Real.exp_pos 1; nlinarith)
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_lowerBound_rpow_div hα).eventually (Ioi_mem_nhds hlt))
  let P : ℝ := max 1 P₀
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_left 1 P₀)
  let b₁ := blochToNormalizedBergman 1 α zero_lt_one hα negHalfLogOneSub
  have hm_pos : 0 < ‖b₁‖ := by
    have hge1 := bergmanNorm_negHalfLogOneSub_rpow_ge hα zero_lt_one
    rw [Real.rpow_one] at hge1
    refine lt_of_lt_of_le ?_ hge1
    have hG2 : 0 < Real.Gamma (1 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  refine ⟨min c₀ (‖b₁‖ / P), lt_min hc₀ (div_pos hm_pos hP_pos), ?_⟩
  intro p hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases le_or_gt P p with hPp | hpP
  · have hc₀_le := (hP₀ p ((le_max_right 1 P₀).trans hPp)).le
    have hrpow := Real.rpow_le_rpow (by positivity)
      (bergmanNorm_negHalfLogOneSub_rpow_ge hα hp_pos) (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul (blochToNormalizedBergman p α hp_pos hα negHalfLogOneSub).norm_nonneg,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
    have hmul : c₀ * p ≤ (((α + 1) * lowerBoundConst α) /
        ((2 : ℝ) ^ (p - 1) * (α + 2) ^ (p + 1)) * Real.Gamma (p + 1)) ^ (1 / p) :=
      (mul_le_mul_of_nonneg_right hc₀_le hp_pos.le).trans_eq (by field_simp [hp_pos.ne'])
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp_pos.le).trans (hmul.trans hrpow)
  · calc min c₀ (‖b₁‖ / P) * p
        ≤ (‖b₁‖ / P) * p := mul_le_mul_of_nonneg_right (min_le_right _ _) hp_pos.le
      _ ≤ (‖b₁‖ / P) * P := mul_le_mul_of_nonneg_left hpP.le (div_nonneg hm_pos.le hP_pos.le)
      _ = ‖b₁‖ := by field_simp [hP_pos.ne']
      _ ≤ ‖blochToNormalizedBergman p α (zero_lt_one.trans_le hp) hα negHalfLogOneSub‖ :=
          norm_le_norm_of_le_exponent zero_lt_one hp hα b₁
            (blochToNormalizedBergman p α (zero_lt_one.trans_le hp) hα negHalfLogOneSub)
            (fun z hz ↦ by simp [b₁, hz])

end StirlingAsymptotics

end Papers.arxiv_2107_11315

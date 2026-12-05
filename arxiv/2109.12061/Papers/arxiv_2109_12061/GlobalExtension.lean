module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Computing the Barnes
   $G$-function and the gamma function in the entire complex plane", arXiv:2109.12061,
   https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Kuznetsov, "Computing the Barnes G-function and the gamma function in the entire complex
plane", arXiv:2109.12061 (v2), https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021
Alexey Kuznetsov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.Analysis.SpecialFunctions.DebyeFunction
public import PaperLib.Analysis.SpecialFunctions.LogBarnesG
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.GammaBinet
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Complex Binet Representations, Global Slit-Plane Extensions, and Dilogarithm Evaluation

This module formalizes the analytic continuation, strip shifts, reflection formulas, Appendix A
dilogarithm algorithm, and global error bounds from Section 2 and Appendix A of Alexey Kuznetsov,
*Computing the Barnes $G$-function and the gamma function in the entire complex plane*
(`arXiv:2109.12061v2`, `Barnes_G_function_revision2.tex`,
lines 157–332 and 802–836).

## Main declarations

* `integrableOn_binetKernel_mul_cexp`, `integrableOn_binetKernelRem_mul_cexp`,
  `integrableOn_binetKernelRem_div_mul_cexp`: half-line integrability of the complex Laplace
  integrands on $\mathrm{Re}(z) > 0$.
* `logGamma_eq_binet_integral`, `logGamma_eq_binetRem_integral`,
  `digamma_eq_log_sub_binet_integral`, `logBarnesG_eq_binet_integral`,
  `logBarnesG_eq_logGamma_add_integral`: complex Binet and Barnes-$G$ integral representations on
  the open right half-plane $\mathrm{Re}(z) > 0$.
* `logGamma_strip_eq`, `logBarnesG_strip_eq`, `logGamma_reflection_conj`,
  `logBarnesG_reflection_conj`, `logGamma_reflection_of_im_neg`, `logBarnesG_reflection_of_im_neg`:
  strip shift identities and lower-half-plane reflection identities on `Complex.slitPlane`.
* `debyeApprox`, `polylogTwoApprox`, `norm_polylog_two_sub_polylogTwoApprox_le`,
  `tendsto_polylogTwoApprox`: two-branch Debye-series dilogarithm algorithm on the closed unit disk
  $\|z\| \le 1$ with explicit $(\pi^3 / 315) \cdot 6^{-2N}$ error bound.
* `extendLogGamma`, `extendLogBarnesG`, `extendLogGamma_eq_self`, `error_extendLogGamma_le`,
  `error_extendLogBarnesG_right_le`, `error_extendLogBarnesG_strip_le`,
  `error_extendLogBarnesG_refl_le`, `error_extendLogBarnesG_le`, `tendsto_extendLogBarnesG`,
  `globalExtension_witness`: full-plane global extension combinators on `Complex.slitPlane` and
  uniform error bounds.

## Source correspondence

`Barnes_G_function_revision2.tex`:
* `` (lines 157–194), ``, ``:
  `logGamma_eq_binet_integral`, `logGamma_eq_binetRem_integral`,
  `digamma_eq_log_sub_binet_integral`, `logBarnesG_eq_binet_integral`,
  `logBarnesG_eq_logGamma_add_integral`.
* `` strip recurrences (lines 276–289): `logGamma_strip_eq`, `logBarnesG_strip_eq`.
* ``, `` (lines 291–328):
  `logGamma_reflection_conj`, `logBarnesG_reflection_conj`, `logGamma_reflection_of_im_neg`,
  `logBarnesG_reflection_of_im_neg`.
* ``, ``, `` (lines 802–836):
  `debyeApprox`, `polylogTwoApprox`, `norm_polylog_two_sub_polylogTwoApprox_le`,
  `tendsto_polylogTwoApprox`.
* Full-plane extension algorithm (Section 2 + Appendix A): `extendLogGamma`, `extendLogBarnesG`,
  `error_extendLogGamma_le`, `error_extendLogBarnesG_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2109_12061

/-! ### 1. Complex Binet and Barnes-$G$ integral representations on `0 < z.re` -/

private lemma measurable_binetKernel : Measurable Real.binetKernel := by
  rw [show Real.binetKernel = fun t : ℝ ↦ (1 / 2 - 1 / t + 1 / (Real.exp t - 1)) / t from
    funext Real.binetKernel_def]
  fun_prop

private lemma measurable_binetKernelRem_one : Measurable (Real.binetKernelRem 1) := by
  have hfn : Real.binetKernelRem 1 = fun t : ℝ ↦ Real.binetKernel t - 1 / 12 := by
    funext t
    rw [Real.binetKernelRem_succ, Real.binetKernelRem_zero, mul_zero, zero_add,
      bernoulli_two, Nat.factorial_two]
    norm_num
  rw [hfn]
  exact measurable_binetKernel.sub measurable_const

private lemma binetKernelRem_one_eq {t : ℝ} :
    Real.binetKernelRem 1 t = Real.binetKernel t - 1 / 12 := by
  rw [Real.binetKernelRem_succ, Real.binetKernelRem_zero, mul_zero, zero_add,
    bernoulli_two, Nat.factorial_two]
  norm_num

private lemma abs_binetKernel_le {x : ℝ} (hx : 0 < x) :
    |Real.binetKernel x| ≤ (1 / 12 : ℝ) * x ^ 0 := by
  rw [pow_zero, mul_one, abs_of_pos (Real.binetKernel_pos hx)]
  exact Real.binetKernel_le hx

private lemma abs_binetKernelRem_one_le {x : ℝ} (hx : 0 < x) :
    |Real.binetKernelRem 1 x| ≤ (1 / 720 : ℝ) * x ^ 2 := by
  have hpos := Real.neg_one_pow_mul_binetKernelRem_pos 1 hx
  have hle := Real.neg_one_pow_mul_binetKernelRem_le 1 hx
  rw [pow_one, neg_one_mul, neg_pos] at hpos
  rw [pow_one, neg_one_mul] at hle
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  simp only [Nat.reduceAdd, Nat.reduceMul] at hle
  rw [hb4] at hle
  norm_num at hle
  rw [abs_of_neg hpos]
  exact hle.trans_eq (by ring)

private lemma abs_binetKernelRem_one_div_le {x : ℝ} (hx : 0 < x) :
    |Real.binetKernelRem 1 x / x| ≤ (1 / 720 : ℝ) * x ^ 1 := by
  rw [abs_div, abs_of_pos hx, pow_one, div_le_iff₀ hx]
  exact (abs_binetKernelRem_one_le hx).trans_eq (by ring)

private lemma integrableOn_pow_mul_cexp_bound {g : ℝ → ℂ} {k : ℕ} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bd : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ M * x ^ k) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ g x * Complex.exp (-z * (x : ℂ))) (Set.Ioi 0) := by
  have hdom := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hz).const_mul M
  refine hdom.mono' (hg_meas.mul (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (-z * (x : ℂ))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  calc ‖g x‖ * Real.exp (-z.re * x)
      ≤ (M * x ^ k) * Real.exp (-(z.re * x)) := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_right (hg_bd x hx) (Real.exp_pos _).le
    _ = M * (x ^ k * Real.exp (-(z.re * x))) := by ring

private lemma hasDerivAt_laplace_Ioi {g : ℝ → ℂ} {k : ℕ} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bd : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ M * x ^ k) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (fun z : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), g x * Complex.exp (-z * (x : ℂ)))
      (-∫ x in Set.Ioi (0 : ℝ), (x : ℂ) * g x * Complex.exp (-z₀ * (x : ℂ))) z₀ := by
  let s : Set ℂ := {z : ℂ | z₀.re / 2 < z.re}
  have hs_open : IsOpen s := isOpen_lt continuous_const Complex.continuous_re
  have hs_nhds : s ∈ 𝓝 z₀ := hs_open.mem_nhds (half_lt_self hz₀)
  let F : ℂ → ℝ → ℂ := fun z x ↦ g x * Complex.exp (-z * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z x ↦ -(x : ℂ) * g x * Complex.exp (-z * (x : ℂ))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun z ↦ hg_meas.mul (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-z * (x : ℂ))).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_pow_mul_cexp_bound hg_meas hg_bd hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 0)) :=
    ((continuous_neg.comp Complex.continuous_ofReal).aestronglyMeasurable.mul hg_meas).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z₀ * (x : ℂ))).aestronglyMeasurable
  have hbound : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ s,
      ‖F' z x‖ ≤ M * (x ^ (k + 1) * Real.exp (-(z₀.re / 2 * x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z (hz : z₀.re / 2 < z.re)
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    have hexp : Real.exp (-z.re * x) ≤ Real.exp (-(z₀.re / 2 * x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc x * ‖g x‖ * Real.exp (-z.re * x)
        ≤ x * (M * x ^ k) * Real.exp (-(z₀.re / 2 * x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg_bd x hx) hx.le) hexp
            (Real.exp_pos _).le (by have := (norm_nonneg (g x)).trans (hg_bd x hx); positivity)
      _ = M * (x ^ (k + 1) * Real.exp (-(z₀.re / 2 * x))) := by
          rw [pow_succ]; ring
  have hbound_int : Integrable (fun x : ℝ ↦ M * (x ^ (k + 1) * Real.exp (-(z₀.re / 2 * x))))
      (volume.restrict (Set.Ioi 0)) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 1) (half_pos hz₀)).const_mul M
  have hderiv : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ s,
      HasDerivAt (fun w : ℂ ↦ F w x) (F' z x) z := by
    filter_upwards with x z _
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (x : ℂ)))
        (Complex.exp (-z * (x : ℂ)) * -(x : ℂ)) z := by
      simpa using ((hasDerivAt_id' z).neg.mul_const (x : ℂ)).cexp
    simpa only [F, F', mul_assoc] using (hd.const_mul (g x)).congr_deriv (by ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas hbound hbound_int hderiv).2
  refine hmain.congr_deriv ?_
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [F']; ring

private lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  Complex.slitPlane_ne_zero (mem_slitPlane_of_re_pos hz)

private lemma frequently_ofReal_pos_nhdsNE_one {P : ℂ → Prop}
    (hreal : ∀ {x : ℝ}, 0 < x → P (x : ℂ)) :
    ∃ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), P z := by
  rw [Filter.frequently_iff]
  intro s hs
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.mp hs
  let t : ℝ := 1 + min r 1 / 2
  have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
  have ht_pos : 0 < t := by positivity
  have ht_ne : (t : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re, t] at hre
    linarith
  have ht_ball : (t : ℂ) ∈ Metric.ball (1 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show (t : ℂ) - 1 = ((min r 1 / 2 : ℝ) : ℂ) by simp [t],
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [min_le_left r 1]
  exact ⟨(t : ℂ), hrs ⟨ht_ball, ht_ne⟩, hreal ht_pos⟩

private lemma integral_one_twelfth_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Set.Ioi (0 : ℝ), ((1 / 12 : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)) = 1 / (12 * z) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have h0 := integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq] at h0
  rw [integral_const_mul, show ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) = z⁻¹ by
    simpa [neg_mul] using h0]
  push_cast
  field_simp [hz0]

/-- Half-line integrability of `x ↦ (Real.binetKernel x : ℂ) * Complex.exp (-z * x)` for
`0 < z.re`. -/
theorem integrableOn_binetKernel_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (Real.binetKernel x : ℂ) * Complex.exp (-z * (x : ℂ)))
      (Set.Ioi 0) :=
  integrableOn_pow_mul_cexp_bound
    (Complex.continuous_ofReal.measurable.comp measurable_binetKernel).aestronglyMeasurable
    (fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_binetKernel_le hx)
    hz

/-- Half-line integrability of `x ↦ (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-z * x)` for
`0 < z.re`. -/
theorem integrableOn_binetKernelRem_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-z * (x : ℂ)))
      (Set.Ioi 0) :=
  integrableOn_pow_mul_cexp_bound
    (Complex.continuous_ofReal.measurable.comp measurable_binetKernelRem_one).aestronglyMeasurable
    (fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_binetKernelRem_one_le hx)
    hz

/-- Half-line integrability of `x ↦ (Real.binetKernelRem 1 x / x : ℂ) * Complex.exp (-z * x)` for
`0 < z.re`. -/
theorem integrableOn_binetKernelRem_div_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun x : ℝ ↦ ((Real.binetKernelRem 1 x / x : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)))
      (Set.Ioi 0) :=
  integrableOn_pow_mul_cexp_bound
    (Complex.continuous_ofReal.measurable.comp
      (measurable_binetKernelRem_one.div measurable_id)).aestronglyMeasurable
    (fun x hx ↦ by
      dsimp only [Function.comp_apply, Pi.div_apply, id_eq]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_binetKernelRem_one_div_le hx)
    hz

/-- **Binet's first integral formula** on the open right half-plane `0 < z.re`:
$\log\Gamma(z) = (z - 1 / 2)\log z - z + \frac{\log(2\pi)}{2} +
\int_0^\infty \mathrm{binetKernel}(x) e^{-zx}\,dx$. -/
theorem logGamma_eq_binet_integral {z : ℂ} (hz : 0 < z.re) :
    TauCeti.logGamma z =
      (z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℂ) +
        ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernel x : ℂ) * Complex.exp (-z * (x : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let L : ℂ → ℂ := TauCeti.logGamma
  let R : ℂ → ℂ := fun w ↦
    (w - 1 / 2) * Complex.log w - w + (Real.log (2 * Real.pi) / 2 : ℂ) +
      ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hL_an : AnalyticOnNhd ℂ L U :=
    TauCeti.analyticOnNhd_logGamma.mono fun _ hw ↦ mem_slitPlane_of_re_pos hw
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU_open
    have hw_slit : w ∈ Complex.slitPlane := mem_slitPlane_of_re_pos hw
    have hd_log : HasDerivAt (fun u : ℂ ↦ (u - 1 / 2) * Complex.log u - u +
        (Real.log (2 * Real.pi) / 2 : ℂ))
        (Complex.log w + (w - 1 / 2) * w⁻¹ - 1) w := by
      have h1 := ((hasDerivAt_id' w).sub_const (1 / 2 : ℂ)).mul (Complex.hasDerivAt_log hw_slit)
      simpa using (h1.sub (hasDerivAt_id' w)).add_const (Real.log (2 * Real.pi) / 2 : ℂ)
    have hd_int := hasDerivAt_laplace_Ioi
      (Complex.continuous_ofReal.measurable.comp measurable_binetKernel).aestronglyMeasurable
      (fun x hx ↦ by
        dsimp only [Function.comp_apply]
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_binetKernel_le hx) hw
    exact (hd_log.add hd_int).differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), L w = R w := by
    refine frequently_ofReal_pos_nhdsNE_one fun {x} hx ↦ ?_
    have hbin := Real.log_Gamma_eq_binetMu hx
    have hmu : (Real.binetMu x : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), (Real.binetKernel t : ℂ) * Complex.exp (-(x : ℂ) * (t : ℂ)) := by
      rw [Real.binetMu_def, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm (Real.integrableOn_binetKernel_mul_exp hx)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg]
    dsimp only [L, R]
    rw [TauCeti.logGamma_ofReal hx, hbin, ← Complex.ofReal_log hx.le, ← hmu]
    push_cast
    ring
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_pre (by norm_num [U]) hfreq hz

/-- Remainder representation of `TauCeti.logGamma z` on `0 < z.re` via
`Real.binetKernelRem 1`:
$\log\Gamma(z) = (z - 1 / 2)\log z - z + \frac{\log(2\pi)}{2} + \frac{1}{12z} +
\int_0^\infty \mathrm{binetKernelRem}(1, x) e^{-zx}\,dx$. -/
theorem logGamma_eq_binetRem_integral {z : ℂ} (hz : 0 < z.re) :
    TauCeti.logGamma z =
      (z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℂ) +
        1 / (12 * z) +
        ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-z * (x : ℂ)) := by
  have hint_const : IntegrableOn
      (fun x : ℝ ↦ ((1 / 12 : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) (Set.Ioi 0) :=
    (integrableOn_binetKernel_mul_cexp hz).sub (integrableOn_binetKernelRem_mul_cexp hz)
      |>.congr_fun (fun x _ ↦ by
        dsimp only [Pi.sub_apply]
        rw [binetKernelRem_one_eq]; push_cast; ring) measurableSet_Ioi
  have hsplit :
      ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernel x : ℂ) * Complex.exp (-z * (x : ℂ)) =
        1 / (12 * z) +
          ∫ x in Set.Ioi (0 : ℝ),
            (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-z * (x : ℂ)) := by
    rw [← integral_one_twelfth_mul_cexp hz, ← integral_add hint_const
      (integrableOn_binetKernelRem_mul_cexp hz)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [binetKernelRem_one_eq]
    push_cast
    ring
  rw [logGamma_eq_binet_integral hz, hsplit]
  ring

/-- Complex Binet integral representation for `Complex.digamma z` on `0 < z.re`:
$\psi(z) = \log z - \frac{1}{2z} - \int_0^\infty x\,\mathrm{binetKernel}(x) e^{-zx}\,dx$. -/
theorem digamma_eq_log_sub_binet_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z =
      Complex.log z - 1 / (2 * z) -
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-z * (x : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let R : ℂ → ℂ := fun w ↦
    (w - 1 / 2) * Complex.log w - w + (Real.log (2 * Real.pi) / 2 : ℂ) +
      ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))
  have heq : TauCeti.logGamma =ᶠ[𝓝 z] R := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact logGamma_eq_binet_integral hw
  have hL : HasDerivAt TauCeti.logGamma (Complex.digamma z) z := by
    rw [← TauCeti.deriv_logGamma (mem_slitPlane_of_re_pos hz)]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds (mem_slitPlane_of_re_pos hz))).hasDerivAt
  have hR : HasDerivAt R
      (Complex.log z + (z - 1 / 2) * z⁻¹ - 1 -
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-z * (x : ℂ))) z := by
    have hd_log : HasDerivAt (fun u : ℂ ↦ (u - 1 / 2) * Complex.log u - u +
        (Real.log (2 * Real.pi) / 2 : ℂ))
        (Complex.log z + (z - 1 / 2) * z⁻¹ - 1) z := by
      have h1 := ((hasDerivAt_id' z).sub_const (1 / 2 : ℂ)).mul
        (Complex.hasDerivAt_log (mem_slitPlane_of_re_pos hz))
      simpa using (h1.sub (hasDerivAt_id' z)).add_const (Real.log (2 * Real.pi) / 2 : ℂ)
    have hd_int := hasDerivAt_laplace_Ioi (g := fun x : ℝ ↦ (Real.binetKernel x : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_binetKernel).aestronglyMeasurable
      (fun x hx ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_binetKernel_le hx) hz
    dsimp only [R]
    exact (hd_log.add hd_int).congr_deriv (by ring)
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hderiv_eq : Complex.digamma z =
      Complex.log z + (z - 1 / 2) * z⁻¹ - 1 -
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-z * (x : ℂ)) :=
    (hL.congr_of_eventuallyEq heq.symm).unique hR
  rw [hderiv_eq]
  set J : ℂ := ∫ x in Set.Ioi (0 : ℝ),
    (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-z * (x : ℂ))
  field_simp [hz0]
  ring

/-- Complex Binet-remainder integral representation of `Complex.logBarnesG z` on `0 < z.re`:
$\log G(z) = \left(\frac{z^2}{2} - z + \frac{5}{12}\right)\log z - \frac{3}{4}z^2 +
\frac{\log(2\pi)}{2}(z - 1) + z + \frac{1}{12} - \log A - \frac{1}{12z} +
\int_0^\infty \frac{\mathrm{binetKernelRem}(1, x)}{x} e^{-zx}\,dx +
(z - 1)\int_0^\infty \mathrm{binetKernelRem}(1, x) e^{-zx}\,dx$. -/
theorem logBarnesG_eq_binet_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.logBarnesG z =
      (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - (3 / 4 : ℂ) * z ^ 2 +
        (Real.log (2 * Real.pi) / 2 : ℂ) * (z - 1) + z + 1 / 12 -
        (Real.glaisherKinkelinLog : ℂ) - 1 / (12 * z) +
        (∫ x in Set.Ioi (0 : ℝ),
          ((Real.binetKernelRem 1 x / x : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) +
        (z - 1) * (∫ x in Set.Ioi (0 : ℝ),
          (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-z * (x : ℂ))) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let P : ℂ → ℂ := fun w ↦
    (w ^ 2 / 2 - w + 5 / 12) * Complex.log w - (3 / 4 : ℂ) * w ^ 2 +
      (Real.log (2 * Real.pi) / 2 : ℂ) * (w - 1) + w + 1 / 12 -
      (Real.glaisherKinkelinLog : ℂ)
  let R₀ : ℂ → ℂ := fun w ↦
    ∫ x in Set.Ioi (0 : ℝ),
      ((Real.binetKernelRem 1 x / x : ℝ) : ℂ) * Complex.exp (-w * (x : ℂ))
  let R₁ : ℂ → ℂ := fun w ↦
    ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-w * (x : ℂ))
  let M₀ : ℂ → ℂ := fun w ↦
    ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))
  let D : ℂ → ℂ := fun w ↦
    Complex.logBarnesG w - P w - (-1 / (12 * w) + R₀ w + (w - 1) * R₁ w)
  have hD_deriv : ∀ w ∈ U, HasDerivAt D 0 w := by
    intro w (hw : 0 < w.re)
    have hw_slit : w ∈ Complex.slitPlane := mem_slitPlane_of_re_pos hw
    have hw0 : w ≠ 0 := ne_zero_of_re_pos hw
    have hd_G := Complex.hasDerivAt_logBarnesG hw_slit
    have hd_P : HasDerivAt P
        ((w - 1) * Complex.log w - w + 5 / (12 * w) + (Real.log (2 * Real.pi) / 2 : ℂ)) w := by
      have hpoly : HasDerivAt (fun u : ℂ ↦ u ^ 2 / 2 - u + 5 / 12) (w - 1) w := by
        simpa using
          (((hasDerivAt_pow 2 w).div_const 2).sub (hasDerivAt_id' w)).add_const (5 / 12 : ℂ)
      have h1 := hpoly.mul (Complex.hasDerivAt_log hw_slit)
      have h2 : HasDerivAt (fun u : ℂ ↦ (3 / 4 : ℂ) * u ^ 2) ((3 / 2 : ℂ) * w) w := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 w).const_mul (3 / 4 : ℂ)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun u : ℂ ↦ (Real.log (2 * Real.pi) / 2 : ℂ) * (u - 1))
          (Real.log (2 * Real.pi) / 2 : ℂ) w := by
        simpa using ((hasDerivAt_id' w).sub_const (1 : ℂ)).const_mul _
      have htot := ((((h1.sub h2).add h3).add (hasDerivAt_id' w)).add_const (1 / 12 : ℂ)).sub_const
        (Real.glaisherKinkelinLog : ℂ)
      refine htot.congr_deriv ?_
      field_simp [hw0]
      ring
    have hd_R₀ : HasDerivAt R₀ (-R₁ w) w := by
      have hd := hasDerivAt_laplace_Ioi
        (Complex.continuous_ofReal.measurable.comp
          (measurable_binetKernelRem_one.div measurable_id)).aestronglyMeasurable
        (fun x hx ↦ by
          dsimp only [Function.comp_apply, Pi.div_apply, id_eq]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_binetKernelRem_one_div_le hx) hw
      refine hd.congr_deriv ?_
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      dsimp only [Function.comp_apply, Pi.div_apply, id_eq]
      push_cast
      field_simp [hxC]
    have hd_M₀ : HasDerivAt M₀
        (-∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))) w :=
      hasDerivAt_laplace_Ioi
        (Complex.continuous_ofReal.measurable.comp measurable_binetKernel).aestronglyMeasurable
        (fun x hx ↦ by
          dsimp only [Function.comp_apply]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_binetKernel_le hx) hw
    have hR₁_eq : R₁ =ᶠ[𝓝 w] fun u ↦ M₀ u - 1 / (12 * u) := by
      filter_upwards [hU_open.mem_nhds hw] with u hu
      have hint_const : IntegrableOn
          (fun x : ℝ ↦ ((1 / 12 : ℝ) : ℂ) * Complex.exp (-u * (x : ℂ))) (Set.Ioi 0) :=
        (integrableOn_binetKernel_mul_cexp hu).sub (integrableOn_binetKernelRem_mul_cexp hu)
          |>.congr_fun (fun x _ ↦ by
            dsimp only [Pi.sub_apply]
            rw [binetKernelRem_one_eq]; push_cast; ring) measurableSet_Ioi
      have hsplit : M₀ u = 1 / (12 * u) + R₁ u := by
        dsimp only [M₀, R₁]
        rw [← integral_one_twelfth_mul_cexp hu, ← integral_add hint_const
          (integrableOn_binetKernelRem_mul_cexp hu)]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [binetKernelRem_one_eq]; push_cast; ring
      linear_combination -hsplit
    have hd_inv : HasDerivAt (fun u : ℂ ↦ 1 / (12 * u)) (-1 / (12 * w ^ 2)) w := by
      have hmul : HasDerivAt (fun u : ℂ ↦ 12 * u) 12 w := by
        simpa using (hasDerivAt_id' w).const_mul (12 : ℂ)
      have hinv := hmul.fun_inv (mul_ne_zero (by norm_num) hw0)
      simpa only [one_div] using hinv.congr_deriv (by field_simp [hw0])
    have hd_R₁ : HasDerivAt R₁
        (-(∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))) +
          1 / (12 * w ^ 2)) w := by
      have hd := (hd_M₀.sub hd_inv).congr_of_eventuallyEq hR₁_eq
      exact hd.congr_deriv (by ring)
    have hd_prod : HasDerivAt (fun u : ℂ ↦ (u - 1) * R₁ u)
        (1 * R₁ w + (w - 1) * (-(∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))) +
          1 / (12 * w ^ 2))) w :=
      ((hasDerivAt_id' w).sub_const (1 : ℂ)).mul hd_R₁
    have hd_rhs : HasDerivAt (fun u : ℂ ↦ -1 / (12 * u) + R₀ u + (u - 1) * R₁ u)
        (1 / (12 * w ^ 2) + -R₁ w + (1 * R₁ w + (w - 1) *
          (-(∫ x in Set.Ioi (0 : ℝ),
              (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))) +
            1 / (12 * w ^ 2)))) w := by
      have hd_neg_inv : HasDerivAt (fun u : ℂ ↦ -1 / (12 * u)) (1 / (12 * w ^ 2)) w := by
        have h1 : HasDerivAt (fun u : ℂ ↦ -(1 / (12 * u))) (-(-1 / (12 * w ^ 2))) w :=
          hd_inv.fun_neg
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)).congr_deriv
          (by ring)
      exact (hd_neg_inv.add hd_R₀).add hd_prod
    refine ((hd_G.sub hd_P).sub hd_rhs).congr_deriv ?_
    set J : ℂ := ∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) * (Real.binetKernel x : ℂ) * Complex.exp (-w * (x : ℂ))
    rw [digamma_eq_log_sub_binet_integral hw]
    change Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - (w - 1) +
        (w - 1) * (Complex.log w - 1 / (2 * w) - J) -
      ((w - 1) * Complex.log w - w + 5 / (12 * w) + (Real.log (2 * Real.pi) / 2 : ℂ)) -
      (1 / (12 * w ^ 2) + -R₁ w + (1 * R₁ w + (w - 1) * (-J + 1 / (12 * w ^ 2)))) = 0
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2pi_pos.le]
    field_simp [hw0]
    ring
  have hconst : ∀ w ∈ U, D w = D 1 := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero hU_pre
      (fun u hu ↦ (hD_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hD_deriv u hu).deriv) hw (by norm_num [U])
  have hG_lim : Tendsto (fun x : ℝ ↦ Complex.logBarnesG (x : ℂ) - P (x : ℂ)) atTop (𝓝 0) := by
    have hO := Real.isBigO_log_barnesG_add_sub (0 : ℝ)
    have ht0 : Tendsto (fun x : ℝ ↦ Real.log (Real.barnesG (x + 0)) -
        (x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2 +
          ((0 - 1) * Real.log x - (0 - 1) + Real.log (2 * Real.pi) / 2) * x +
          ((0 - 1) ^ 2 / 2 - 1 / 12) * Real.log x +
          (Real.zetaPrimeNegOne + (0 - 1) * Real.log (2 * Real.pi) / 2))) atTop (𝓝 0) :=
      hO.trans_tendsto tendsto_inv_atTop_zero
    have htC : Tendsto (fun x : ℝ ↦ ((Real.log (Real.barnesG (x + 0)) -
        (x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2 +
          ((0 - 1) * Real.log x - (0 - 1) + Real.log (2 * Real.pi) / 2) * x +
          ((0 - 1) ^ 2 / 2 - 1 / 12) * Real.log x +
          (Real.zetaPrimeNegOne + (0 - 1) * Real.log (2 * Real.pi) / 2)) : ℝ) : ℂ))
        atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp ht0).congr fun _ ↦ rfl
    refine htC.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [P]
    rw [add_zero, Complex.logBarnesG_ofReal hx, ← Complex.ofReal_log hx.le,
      Real.glaisherKinkelinLog_def]
    push_cast
    ring
  have hR₀_lim : Tendsto (fun x : ℝ ↦ R₀ (x : ℂ)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun x : ℝ ↦ (1 / 720 : ℝ) / x ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [R₀]
    have hint_dom : IntegrableOn (fun t : ℝ ↦ (1 / 720 : ℝ) * (t ^ 1 * Real.exp (-(x * t))))
        (Set.Ioi 0) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hx).const_mul (1 / 720 : ℝ)
    have hle : ‖∫ t in Set.Ioi (0 : ℝ),
        ((Real.binetKernelRem 1 t / t : ℝ) : ℂ) * Complex.exp (-(x : ℂ) * (t : ℂ))‖ ≤
        ∫ t in Set.Ioi (0 : ℝ), (1 / 720 : ℝ) * (t ^ 1 * Real.exp (-(x * t))) := by
      refine norm_integral_le_of_norm_le hint_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re, neg_mul]
      calc |Real.binetKernelRem 1 t / t| * Real.exp (-(x * t))
          ≤ ((1 / 720 : ℝ) * t ^ 1) * Real.exp (-(x * t)) :=
            mul_le_mul_of_nonneg_right (abs_binetKernelRem_one_div_le ht) (Real.exp_pos _).le
        _ = (1 / 720 : ℝ) * (t ^ 1 * Real.exp (-(x * t))) := by ring
    refine hle.trans_eq ?_
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hx]
    norm_num
    ring
  have hR₁_lim : Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * R₁ (x : ℂ)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun x : ℝ ↦ (1 / 360 : ℝ) * ((x - 1) / x ^ 3)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ ↦ 1 / x ^ 2 - 1 / x ^ 3) atTop (𝓝 (0 - 0)) :=
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0)))
      rw [sub_zero] at hdiv
      have hmul : Tendsto (fun x : ℝ ↦ (1 / 360 : ℝ) * (1 / x ^ 2 - 1 / x ^ 3)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hdiv.const_mul (1 / 360 : ℝ)
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx : 0 < x := by linarith
    dsimp only [R₁]
    have hint_dom : IntegrableOn (fun t : ℝ ↦ (1 / 720 : ℝ) * (t ^ 2 * Real.exp (-(x * t))))
        (Set.Ioi 0) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 hx).const_mul (1 / 720 : ℝ)
    have hle : ‖∫ t in Set.Ioi (0 : ℝ),
        (Real.binetKernelRem 1 t : ℂ) * Complex.exp (-(x : ℂ) * (t : ℂ))‖ ≤
        ∫ t in Set.Ioi (0 : ℝ), (1 / 720 : ℝ) * (t ^ 2 * Real.exp (-(x * t))) := by
      refine norm_integral_le_of_norm_le hint_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re, neg_mul]
      calc |Real.binetKernelRem 1 t| * Real.exp (-(x * t))
          ≤ ((1 / 720 : ℝ) * t ^ 2) * Real.exp (-(x * t)) :=
            mul_le_mul_of_nonneg_right (abs_binetKernelRem_one_le ht) (Real.exp_pos _).le
        _ = (1 / 720 : ℝ) * (t ^ 2 * Real.exp (-(x * t))) := by ring
    have hval : ∫ t in Set.Ioi (0 : ℝ), (1 / 720 : ℝ) * (t ^ 2 * Real.exp (-(x * t))) =
        1 / (360 * x ^ 3) := by
      rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 hx]
      norm_num [Nat.factorial_succ]
      ring
    rw [hval] at hle
    rw [norm_mul, show ((x : ℂ) - 1) = (((x - 1 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx1)]
    calc (x - 1) * ‖∫ t in Set.Ioi (0 : ℝ),
          (Real.binetKernelRem 1 t : ℂ) * Complex.exp (-(x : ℂ) * (t : ℂ))‖
        ≤ (x - 1) * (1 / (360 * x ^ 3)) := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hx1)
      _ = (1 / 360 : ℝ) * ((x - 1) / x ^ 3) := by ring
  have hinv_lim : Tendsto (fun x : ℝ ↦ (-1 : ℂ) / (12 * (x : ℂ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (-1 / 12 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hC := (Complex.continuous_ofReal.tendsto 0).comp h0
    refine hC.congr fun x ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hD_lim : Tendsto (fun x : ℝ ↦ D (x : ℂ)) atTop (𝓝 0) := by
    have htot := hG_lim.sub ((hinv_lim.add hR₀_lim).add hR₁_lim)
    simpa only [sub_zero, add_zero] using htot.congr fun x ↦ by dsimp only [D]
  have hD_const : (fun x : ℝ ↦ D (x : ℂ)) =ᶠ[atTop] fun _ ↦ D 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hconst (x : ℂ) (show 0 < (x : ℂ).re by simpa using hx)
  have hD1 : D 1 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hD_const.symm) hD_lim
  have hDz : D z = 0 := (hconst z hz).trans hD1
  have hDz_eq : Complex.logBarnesG z = P z + (-1 / (12 * z) + R₀ z + (z - 1) * R₁ z) := by
    dsimp only [D] at hDz
    linear_combination hDz
  rw [hDz_eq]
  dsimp only [P, R₀, R₁]
  ring

/-- Relationship between `Complex.logBarnesG` and `TauCeti.logGamma` on `0 < z.re` via
`Real.binetKernelRem 1`:
$\log G(z) = (z - 1)\log\Gamma(z) - \frac{1}{2}\left(z^2 - z + \frac{1}{6}\right)\log z +
\frac{z^2}{4} - \log A +
\int_0^\infty \frac{\mathrm{binetKernelRem}(1, x)}{x} e^{-zx}\,dx$. -/
theorem logBarnesG_eq_logGamma_add_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.logBarnesG z =
      (z - 1) * TauCeti.logGamma z - (1 / 2 : ℂ) * (z ^ 2 - z + 1 / 6) * Complex.log z +
        z ^ 2 / 4 - (Real.glaisherKinkelinLog : ℂ) +
        ∫ x in Set.Ioi (0 : ℝ),
          ((Real.binetKernelRem 1 x / x : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  set I₁ : ℂ := ∫ x in Set.Ioi (0 : ℝ),
    (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-z * (x : ℂ))
  set I₀ : ℂ := ∫ x in Set.Ioi (0 : ℝ),
    ((Real.binetKernelRem 1 x / x : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))
  rw [logBarnesG_eq_binet_integral hz, logGamma_eq_binetRem_integral hz]
  change (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - (3 / 4 : ℂ) * z ^ 2 +
      (Real.log (2 * Real.pi) / 2 : ℂ) * (z - 1) + z + 1 / 12 -
      (Real.glaisherKinkelinLog : ℂ) - 1 / (12 * z) + I₀ + (z - 1) * I₁ =
    (z - 1) * ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℂ) +
      1 / (12 * z) + I₁) - (1 / 2 : ℂ) * (z ^ 2 - z + 1 / 6) * Complex.log z +
      z ^ 2 / 4 - (Real.glaisherKinkelinLog : ℂ) + I₀
  field_simp [hz0]
  ring

/-! ### 2. Strip shift identities and reflection formulas on `Complex.slitPlane` -/

/-- Functional equation for `TauCeti.logGamma` on the right half-plane `0 < z.re`:
$\log\Gamma(z) = \log\Gamma(z + 1) - \log z$. -/
theorem logGamma_strip_eq {z : ℂ} (hz : 0 < z.re) :
    TauCeti.logGamma z = TauCeti.logGamma (z + 1) - Complex.log z := by
  rw [Complex.logGamma_add_one hz]
  ring

/-- Functional equation for `Complex.logBarnesG` on the right half-plane `0 < z.re`:
$\log G(z) = \log G(z + 1) - \log\Gamma(z)$. -/
theorem logBarnesG_strip_eq {z : ℂ} (hz : 0 < z.re) :
    Complex.logBarnesG z = Complex.logBarnesG (z + 1) - TauCeti.logGamma z := by
  rw [Complex.logBarnesG_add_one (mem_slitPlane_of_re_pos hz)]
  ring

/-- Conjugate reflection formula for `TauCeti.logGamma` on the lower half-plane `z.im < 0`,
reducing evaluation via Schwarz reflection to the upper-half-plane reflection formula at
`starRingEnd ℂ z`. -/
theorem logGamma_reflection_conj {z : ℂ} (hz : z.im < 0) :
    TauCeti.logGamma z =
      starRingEnd ℂ
        (-TauCeti.logGamma (1 - starRingEnd ℂ z) + Complex.log (2 * Real.pi) -
          Real.pi * Complex.I / 2 + Real.pi * Complex.I * starRingEnd ℂ z -
          Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) := by
  have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne)
  have hwc_im : 0 < (starRingEnd ℂ z).im := by simpa using hz
  rw [← Complex.logGamma_reflection_of_im_pos hwc_im, Complex.logGamma_conj hz_slit]
  simp

/-- Conjugate reflection formula for `Complex.logBarnesG` on the lower half-plane `z.im < 0`,
reducing evaluation via Schwarz reflection to the upper-half-plane reflection formula at
`starRingEnd ℂ z`. -/
theorem logBarnesG_reflection_conj {z : ℂ} (hz : z.im < 0) :
    Complex.logBarnesG z =
      starRingEnd ℂ
        (Complex.logBarnesG (2 - starRingEnd ℂ z) +
          (starRingEnd ℂ z - 1) * Complex.log (2 * Real.pi) +
          (Real.pi * Complex.I / 2) * (starRingEnd ℂ z ^ 2 - 2 * starRingEnd ℂ z + 5 / 6) -
          (starRingEnd ℂ z - 1) *
            Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z)) -
          (1 / (2 * Real.pi * Complex.I)) *
            TauCeti.Polylog.polylog 2
              (Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) := by
  have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne)
  have hwc_im : 0 < (starRingEnd ℂ z).im := by simpa using hz
  rw [← Complex.logBarnesG_reflection_of_im_pos hwc_im, Complex.logBarnesG_conj hz_slit]
  simp

private lemma one_sub_cexp_neg_two_pi_I_mul_mem_slitPlane {z : ℂ} (hz : z.im < 0) :
    1 - Complex.exp (-2 * Real.pi * Complex.I * z) ∈ Complex.slitPlane := by
  have hnorm_lt : ‖Complex.exp (-2 * Real.pi * Complex.I * z)‖ < 1 := by
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * z).re = 2 * Real.pi * z.im := by
      simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z)).re ≤
      ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z)‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma conj_cexp_two_pi_I_mul_conj {z : ℂ} :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z)) =
      Complex.exp (-2 * Real.pi * Complex.I * z) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
  ring

private lemma conj_log_two_pi :
    starRingEnd ℂ (Complex.log (2 * Real.pi)) = Complex.log (2 * Real.pi) := by
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hpos, Complex.conj_ofReal]

/-- Explicit reflection formula for `TauCeti.logGamma` on the lower half-plane `z.im < 0`. -/
theorem logGamma_reflection_of_im_neg {z : ℂ} (hz : z.im < 0) :
    TauCeti.logGamma z =
      -TauCeti.logGamma (1 - z) + Complex.log (2 * Real.pi) + Real.pi * Complex.I / 2 -
        Real.pi * Complex.I * z -
        Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) := by
  have h1z_slit : 1 - z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne]))
  have hcexp_slit : 1 - Complex.exp (-2 * Real.pi * Complex.I * z) ∈ Complex.slitPlane :=
    one_sub_cexp_neg_two_pi_I_mul_mem_slitPlane hz
  have hlg : starRingEnd ℂ (TauCeti.logGamma (1 - starRingEnd ℂ z)) = TauCeti.logGamma (1 - z) := by
    rw [show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp, Complex.logGamma_conj h1z_slit]
    simp
  have hclog : starRingEnd ℂ
      (Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) =
      Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) := by
    have harg : 1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z) =
        starRingEnd ℂ (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) := by
      rw [map_sub, map_one, ← conj_cexp_two_pi_I_mul_conj]
      simp
    rw [harg, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hcexp_slit)]
    simp
  rw [logGamma_reflection_conj hz]
  simp only [map_sub, map_add, map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, hlg, conj_log_two_pi, hclog]
  simp only [Complex.conj_conj, mul_neg, neg_mul]
  ring

/-- Explicit reflection formula for `Complex.logBarnesG` on the lower half-plane `z.im < 0`. -/
theorem logBarnesG_reflection_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.logBarnesG z =
      Complex.logBarnesG (2 - z) + (z - 1) * Complex.log (2 * Real.pi) -
        (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
        (z - 1) * Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) +
        (1 / (2 * Real.pi * Complex.I)) *
          TauCeti.Polylog.polylog 2 (Complex.exp (-2 * Real.pi * Complex.I * z)) := by
  have h2z_slit : 2 - z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne]))
  have hcexp_slit : 1 - Complex.exp (-2 * Real.pi * Complex.I * z) ∈ Complex.slitPlane :=
    one_sub_cexp_neg_two_pi_I_mul_mem_slitPlane hz
  have hlG : starRingEnd ℂ (Complex.logBarnesG (2 - starRingEnd ℂ z)) =
      Complex.logBarnesG (2 - z) := by
    rw [show 2 - starRingEnd ℂ z = starRingEnd ℂ (2 - z) by simp only [map_sub, map_ofNat],
      Complex.logBarnesG_conj h2z_slit]
    simp
  have hclog : starRingEnd ℂ
      (Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) =
      Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) := by
    have harg : 1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z) =
        starRingEnd ℂ (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) := by
      rw [map_sub, map_one, ← conj_cexp_two_pi_I_mul_conj]
      simp
    rw [harg, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hcexp_slit)]
    simp
  have hli2 : starRingEnd ℂ
      (TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) =
      TauCeti.Polylog.polylog 2 (Complex.exp (-2 * Real.pi * Complex.I * z)) := by
    have harg : Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z) =
        starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * z)) := by
      rw [← conj_cexp_two_pi_I_mul_conj]
      simp
    rw [harg, TauCeti.Polylog.polylog_two_conj (Or.inl hcexp_slit)]
    simp
  rw [logBarnesG_reflection_conj hz]
  simp only [map_sub, map_add, map_div₀, map_mul, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, hlG, conj_log_two_pi, hclog, hli2]
  simp only [Complex.conj_conj]
  ring

/-! ### 3. Appendix A: Debye-series dilogarithm algorithm on the closed unit disk -/

/-- The `N`-term even-Bernoulli Taylor truncation of the complex Debye function `Complex.debye`:
$D_N(w) = w - \frac{w^2}{4} + \sum_{n=0}^{N-1} \frac{B_{2(n+1)}}{(2n + 3)!} w^{2n + 3}$. -/
noncomputable def debyeApprox (N : ℕ) (w : ℂ) : ℂ :=
  w - w ^ 2 / 4 +
    ∑ n ∈ Finset.range N,
      (bernoulli (2 * (n + 1)) : ℂ) * w ^ (2 * (n + 1) + 1) /
        (((2 * (n + 1) + 1).factorial : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2109_12061.debyeApprox`. -/
theorem debyeApprox_def (N : ℕ) (w : ℂ) :
    debyeApprox N w =
      w - w ^ 2 / 4 +
        ∑ n ∈ Finset.range N,
          (bernoulli (2 * (n + 1)) : ℂ) * w ^ (2 * (n + 1) + 1) /
            (((2 * (n + 1) + 1).factorial : ℝ) : ℂ) :=
  rfl

/-- Value of `Papers.arxiv_2109_12061.debyeApprox` at `0`. -/
@[simp, grind =]
theorem debyeApprox_zero (N : ℕ) : debyeApprox N 0 = 0 := by
  simp [debyeApprox_def]

/-- Two-branch Debye-series algorithm for the complex dilogarithm `TauCeti.Polylog.polylog 2 z` on
the closed unit disk $\|z\| \le 1$:
* on $\Omega_1 = \{z : \|z\| \le 1,\ \mathrm{Re}(z) \le 1/2\}$, evaluate $D_N(-\log(1 - z))$;
* at $z = 1$, return $\pi^2 / 6$;
* on $\Omega_2 \setminus \{1\} = \{z : \|z\| \le 1,\ \mathrm{Re}(z) > 1/2,\ z \ne 1\}$, apply the
  reflection reduction $-D_N(-\log z) + \pi^2 / 6 - \log(1 - z)\log z$. -/
noncomputable def polylogTwoApprox (N : ℕ) (z : ℂ) : ℂ :=
  if z.re ≤ 1 / 2 then
    debyeApprox N (-Complex.log (1 - z))
  else if z = 1 then
    (Real.pi ^ 2 / 6 : ℂ)
  else
    -debyeApprox N (-Complex.log z) + (Real.pi ^ 2 / 6 : ℂ) - Complex.log (1 - z) * Complex.log z

/-- Definitional unfolding of `Papers.arxiv_2109_12061.polylogTwoApprox`. -/
theorem polylogTwoApprox_def (N : ℕ) (z : ℂ) :
    polylogTwoApprox N z =
      if z.re ≤ 1 / 2 then
        debyeApprox N (-Complex.log (1 - z))
      else if z = 1 then
        (Real.pi ^ 2 / 6 : ℂ)
      else
        -debyeApprox N (-Complex.log z) + (Real.pi ^ 2 / 6 : ℂ) -
          Complex.log (1 - z) * Complex.log z :=
  rfl

/-- Value of `Papers.arxiv_2109_12061.polylogTwoApprox` at `0`. -/
@[simp, grind =]
theorem polylogTwoApprox_zero (N : ℕ) : polylogTwoApprox N 0 = 0 := by
  rw [polylogTwoApprox_def, ite_eq_left (by norm_num)]
  simp

/-- Value of `Papers.arxiv_2109_12061.polylogTwoApprox` at `1`. -/
@[simp, grind =]
theorem polylogTwoApprox_one (N : ℕ) : polylogTwoApprox N 1 = (Real.pi ^ 2 / 6 : ℂ) := by
  rw [polylogTwoApprox_def, ite_eq_right (by norm_num), ite_eq_left rfl]

/-- Evaluation of `Papers.arxiv_2109_12061.polylogTwoApprox` on the branch `z.re ≤ 1 / 2`. -/
theorem polylogTwoApprox_of_re_le_half (N : ℕ) {z : ℂ} (hz : z.re ≤ 1 / 2) :
    polylogTwoApprox N z = debyeApprox N (-Complex.log (1 - z)) := by
  rw [polylogTwoApprox_def, ite_eq_left hz]

/-- Evaluation of `Papers.arxiv_2109_12061.polylogTwoApprox` on the branch `1 / 2 < z.re` with
`z ≠ 1`. -/
theorem polylogTwoApprox_of_half_lt_re_of_ne_one (N : ℕ) {z : ℂ} (hz : 1 / 2 < z.re)
    (hz1 : z ≠ 1) :
    polylogTwoApprox N z =
      -debyeApprox N (-Complex.log z) + (Real.pi ^ 2 / 6 : ℂ) -
        Complex.log (1 - z) * Complex.log z := by
  rw [polylogTwoApprox_def, ite_eq_right (not_le.mpr hz), ite_eq_right hz1]

private lemma norm_debye_sub_debyeApprox_le_on_omega1 (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hre : z.re ≤ 1 / 2) :
    ‖Complex.debye (-Complex.log (1 - z)) - debyeApprox N (-Complex.log (1 - z))‖ ≤
      (Real.pi ^ 3 / 315) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by
  let w : ℂ := -Complex.log (1 - z)
  let a : ℕ → ℂ := fun n ↦
    (bernoulli (2 * (n + 1)) : ℂ) * w ^ (2 * (n + 1) + 1) /
      (((2 * (n + 1) + 1).factorial : ℝ) : ℂ)
  have hw_norm : ‖w‖ < 2 * Real.pi := by
    have hlog := Complex.norm_log_one_sub_le_pi_div_three hz hre
    rw [show ‖w‖ = ‖Complex.log (1 - z)‖ by simp [w]]
    linarith [Real.pi_pos]
  have hs := Complex.hasSum_debye hw_norm
  have hsplit := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at hsplit
  have hdiff : Complex.debye w - debyeApprox N w = ∑' k : ℕ, a (k + N) := by
    rw [debyeApprox_def]
    change Complex.debye w - (w - w ^ 2 / 4 + ∑ n ∈ Finset.range N, a n) = ∑' k : ℕ, a (k + N)
    linear_combination -hsplit
  rw [hdiff]
  let c : ℝ := (Real.pi ^ 3 / 9) / (6 : ℝ) ^ (2 * (N + 1))
  have hgeom : Summable fun k : ℕ ↦ c * (1 / 36 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have hterm_le (k : ℕ) : ‖a (k + N)‖ ≤ c * (1 / 36 : ℝ) ^ k := by
    have hle := Complex.norm_debye_term_le_on_omega1 hz hre (k + N)
    refine hle.trans_eq ?_
    have hpow : (6 : ℝ) ^ (2 * (k + N + 1)) = (6 : ℝ) ^ (2 * (N + 1)) * (36 : ℝ) ^ k := by
      rw [show 2 * (k + N + 1) = 2 * (N + 1) + 2 * k by omega, pow_add, pow_mul 6 2 k]
      norm_num
    rw [hpow, one_div_pow]
    dsimp only [c]
    ring
  have hs_norm : Summable fun k : ℕ ↦ ‖a (k + N)‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  calc ‖∑' k : ℕ, a (k + N)‖
      ≤ ∑' k : ℕ, ‖a (k + N)‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, c * (1 / 36 : ℝ) ^ k := hs_norm.tsum_le_tsum hterm_le hgeom
    _ = c * (1 - 1 / 36 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (Real.pi ^ 3 / 315) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by
        have hzpow : (6 : ℝ) ^ (-(2 * (N : ℤ))) = ((6 : ℝ) ^ (2 * N))⁻¹ := by
          rw [show -(2 * (N : ℤ)) = -((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
        have hpowN : (6 : ℝ) ^ (2 * (N + 1)) = 36 * (6 : ℝ) ^ (2 * N) := by
          rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]
          norm_num
          ring
        have h6 : (6 : ℝ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (by norm_num)
        dsimp only [c]
        rw [hzpow, hpowN]
        field_simp [h6]
        ring

/-- Uniform geometric error bound for `Papers.arxiv_2109_12061.polylogTwoApprox` on the closed
unit disk
`‖z‖ ≤ 1`:
$\|\mathrm{Li}_2(z) - \mathrm{polylogTwoApprox}(N, z)\| \le \frac{\pi^3}{315} \cdot 6^{-2N}$. -/
theorem norm_polylog_two_sub_polylogTwoApprox_le (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖TauCeti.Polylog.polylog 2 z - polylogTwoApprox N z‖ ≤
      (Real.pi ^ 3 / 315) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by
  by_cases hre : z.re ≤ 1 / 2
  · rw [polylogTwoApprox_of_re_le_half N hre, Complex.polylog_two_eq_debye_on_omega1 hz hre]
    exact norm_debye_sub_debyeApprox_le_on_omega1 N hz hre
  · have hre_gt : 1 / 2 < z.re := lt_of_not_ge hre
    by_cases hz1 : z = 1
    · subst hz1
      rw [polylogTwoApprox_one, TauCeti.Polylog.polylog_two_one, sub_self, norm_zero]
      positivity
    · have hrefl_mem := Complex.omega2_reflection_mem_omega1 hz hre_gt
      have hli := Complex.polylog_two_eq_debye_on_omega1 hrefl_mem.1 hrefl_mem.2
      rw [show 1 - (1 - z) = z by ring] at hli
      rw [Complex.polylog_two_reflection_on_omega2 hz hre_gt hz1,
        polylogTwoApprox_of_half_lt_re_of_ne_one N hre_gt hz1, hli]
      have hsub :
          (-Complex.debye (-Complex.log z) + (Real.pi ^ 2 / 6 : ℂ) -
              Complex.log (1 - z) * Complex.log z) -
            (-debyeApprox N (-Complex.log z) + (Real.pi ^ 2 / 6 : ℂ) -
              Complex.log (1 - z) * Complex.log z) =
            -(Complex.debye (-Complex.log z) - debyeApprox N (-Complex.log z)) := by
        ring
      rw [hsub, norm_neg]
      simpa only [show 1 - (1 - z) = z by ring] using
        norm_debye_sub_debyeApprox_le_on_omega1 N hrefl_mem.1 hrefl_mem.2

/-- Convergence of `Papers.arxiv_2109_12061.polylogTwoApprox N z` to `TauCeti.Polylog.polylog 2
z` as
`N → ∞` for every `‖z‖ ≤ 1`. -/
theorem tendsto_polylogTwoApprox {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ polylogTwoApprox N z) Filter.atTop
      (𝓝 (TauCeti.Polylog.polylog 2 z)) := by
  have hzero : Filter.Tendsto (fun N : ℕ ↦ (Real.pi ^ 3 / 315) * (6 : ℝ) ^ (-(2 * (N : ℤ))))
      Filter.atTop (𝓝 0) := by
    have hgeom : Filter.Tendsto (fun N : ℕ ↦ (1 / 36 : ℝ) ^ N) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := hgeom.const_mul (Real.pi ^ 3 / 315)
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [show -(2 * (N : ℤ)) = -((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
      pow_mul, one_div_pow, inv_eq_one_div]
    norm_num
  have hlim : Filter.Tendsto (fun N : ℕ ↦ TauCeti.Polylog.polylog 2 z - polylogTwoApprox N z)
      Filter.atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ norm_polylog_two_sub_polylogTwoApprox_le N hz) hzero
  have hsub := tendsto_const_nhds (x := TauCeti.Polylog.polylog 2 z) |>.sub hlim
  rw [sub_zero] at hsub
  exact hsub.congr fun N ↦ by ring

/-! ### 4. Full-plane global extension combinators and uniform error bounds -/

/-- Full-plane extension of a right-half-plane (`3 / 2 ≤ z.re`) approximation `logGammaBase` for
`TauCeti.logGamma` to all of `Complex.slitPlane`:
* `3 / 2 ≤ z.re`: direct evaluation `logGammaBase z`;
* `1 / 2 ≤ z.re < 3 / 2`: unit shift `logGammaBase (z + 1) - Complex.log z`;
* `z.re < 1 / 2`, `0 ≤ z.im`: upper-half-plane / `(0, 1)` reflection formula using the right
  half-plane extension at `1 - z`;
* `z.re < 1 / 2`, `z.im < 0`: Schwarz reflection from `starRingEnd ℂ z`. -/
noncomputable def extendLogGamma (logGammaBase : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 3 / 2 ≤ z.re then
    logGammaBase z
  else if 1 / 2 ≤ z.re then
    logGammaBase (z + 1) - Complex.log z
  else
    let refl : ℂ → ℂ := fun w ↦
      -(if 3 / 2 ≤ (1 - w).re then logGammaBase (1 - w)
        else logGammaBase ((1 - w) + 1) - Complex.log (1 - w)) +
        Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 + Real.pi * Complex.I * w -
        Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w))
    if 0 ≤ z.im then refl z else starRingEnd ℂ (refl (starRingEnd ℂ z))

/-- Definitional unfolding of `Papers.arxiv_2109_12061.extendLogGamma`. -/
theorem extendLogGamma_def (logGammaBase : ℂ → ℂ) (z : ℂ) :
    extendLogGamma logGammaBase z =
      if 3 / 2 ≤ z.re then
        logGammaBase z
      else if 1 / 2 ≤ z.re then
        logGammaBase (z + 1) - Complex.log z
      else
        let refl : ℂ → ℂ := fun w ↦
          -(if 3 / 2 ≤ (1 - w).re then logGammaBase (1 - w)
            else logGammaBase ((1 - w) + 1) - Complex.log (1 - w)) +
            Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 + Real.pi * Complex.I * w -
            Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w))
        if 0 ≤ z.im then refl z else starRingEnd ℂ (refl (starRingEnd ℂ z)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2109_12061.extendLogGamma` on the base domain `3 / 2 ≤ z.re`. -/
theorem extendLogGamma_of_three_halves_le_re (logGammaBase : ℂ → ℂ) {z : ℂ}
    (hz : 3 / 2 ≤ z.re) :
    extendLogGamma logGammaBase z = logGammaBase z := by
  rw [extendLogGamma_def, ite_eq_left hz]

/-- Evaluation of `Papers.arxiv_2109_12061.extendLogGamma` on the strip `1 / 2 ≤ z.re < 3 / 2`. -/
theorem extendLogGamma_of_half_le_re_of_lt (logGammaBase : ℂ → ℂ) {z : ℂ}
    (hz1 : 1 / 2 ≤ z.re) (hz2 : z.re < 3 / 2) :
    extendLogGamma logGammaBase z = logGammaBase (z + 1) - Complex.log z := by
  rw [extendLogGamma_def, ite_eq_right (not_le.mpr hz2), ite_eq_left hz1]

/-- Evaluation of `Papers.arxiv_2109_12061.extendLogGamma` on `1 / 2 ≤ w.re` in terms of
`extendLogGamma`. -/
private lemma extendLogGamma_one_sub_eq {logGammaBase : ℂ → ℂ} {w : ℂ} (hw : w.re < 1 / 2) :
    (if 3 / 2 ≤ (1 - w).re then logGammaBase (1 - w)
      else logGammaBase ((1 - w) + 1) - Complex.log (1 - w)) =
      extendLogGamma logGammaBase (1 - w) := by
  have h1w_re : 1 / 2 ≤ (1 - w).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  rw [extendLogGamma_def]
  by_cases h32 : 3 / 2 ≤ (1 - w).re
  · rw [ite_eq_left h32, ite_eq_left h32]
  · rw [ite_eq_right h32, ite_eq_right h32, ite_eq_left h1w_re]

/-- Full-plane extension of right-half-plane (`3 / 2 ≤ z.re`) approximations
`(logGammaBase, logBarnesGBase)` for `(TauCeti.logGamma, Complex.logBarnesG)` to all of
`Complex.slitPlane`, using `N` terms of the Appendix A Debye-series dilogarithm in the
reflection region `z.re < 1 / 2`:
* `3 / 2 ≤ z.re`: direct evaluation `logBarnesGBase z`;
* `1 / 2 ≤ z.re < 3 / 2`: unit shift `logBarnesGBase (z + 1) - extendLogGamma logGammaBase z`;
* `z.re < 1 / 2`, `0 ≤ z.im`: upper-half-plane / `(0, 1)` reflection formula with
  `polylogTwoApprox N`;
* `z.re < 1 / 2`, `z.im < 0`: Schwarz reflection from `starRingEnd ℂ z`. -/
noncomputable def extendLogBarnesG (logGammaBase logBarnesGBase : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  if 3 / 2 ≤ z.re then
    logBarnesGBase z
  else if 1 / 2 ≤ z.re then
    logBarnesGBase (z + 1) - extendLogGamma logGammaBase z
  else
    let refl : ℂ → ℂ := fun w ↦
      logBarnesGBase (2 - w) + (w - 1) * Complex.log (2 * Real.pi) +
        (Real.pi * Complex.I / 2) * (w ^ 2 - 2 * w + 5 / 6) -
        (w - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w)) -
        (1 / (2 * Real.pi * Complex.I)) *
          polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * w))
    if 0 ≤ z.im then refl z else starRingEnd ℂ (refl (starRingEnd ℂ z))

/-- Definitional unfolding of `Papers.arxiv_2109_12061.extendLogBarnesG`. -/
theorem extendLogBarnesG_def (logGammaBase logBarnesGBase : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    extendLogBarnesG logGammaBase logBarnesGBase N z =
      if 3 / 2 ≤ z.re then
        logBarnesGBase z
      else if 1 / 2 ≤ z.re then
        logBarnesGBase (z + 1) - extendLogGamma logGammaBase z
      else
        let refl : ℂ → ℂ := fun w ↦
          logBarnesGBase (2 - w) + (w - 1) * Complex.log (2 * Real.pi) +
            (Real.pi * Complex.I / 2) * (w ^ 2 - 2 * w + 5 / 6) -
            (w - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w)) -
            (1 / (2 * Real.pi * Complex.I)) *
              polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * w))
        if 0 ≤ z.im then refl z else starRingEnd ℂ (refl (starRingEnd ℂ z)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2109_12061.extendLogBarnesG` on the base domain `3 / 2 ≤ z.re`. -/
theorem extendLogBarnesG_of_three_halves_le_re (logGammaBase logBarnesGBase : ℂ → ℂ) (N : ℕ)
    {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    extendLogBarnesG logGammaBase logBarnesGBase N z = logBarnesGBase z := by
  rw [extendLogBarnesG_def, ite_eq_left hz]

/-- Evaluation of `Papers.arxiv_2109_12061.extendLogBarnesG` on the strip `1 / 2 ≤ z.re < 3 /
2`. -/
theorem extendLogBarnesG_of_half_le_re_of_lt (logGammaBase logBarnesGBase : ℂ → ℂ) (N : ℕ)
    {z : ℂ} (hz1 : 1 / 2 ≤ z.re) (hz2 : z.re < 3 / 2) :
    extendLogBarnesG logGammaBase logBarnesGBase N z =
      logBarnesGBase (z + 1) - extendLogGamma logGammaBase z := by
  rw [extendLogBarnesG_def, ite_eq_right (not_le.mpr hz2), ite_eq_left hz1]

private lemma norm_logGamma_sub_extendLogGamma_of_half_le_re {logGammaBase : ℂ → ℂ} {ε₁ : ℝ}
    (hε₁ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖TauCeti.logGamma w - logGammaBase w‖ ≤ ε₁)
    {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖TauCeti.logGamma z - extendLogGamma logGammaBase z‖ ≤ ε₁ := by
  by_cases hz32 : 3 / 2 ≤ z.re
  · rw [extendLogGamma_of_three_halves_le_re logGammaBase hz32]
    exact hε₁ z hz32
  · have hz_lt : z.re < 3 / 2 := lt_of_not_ge hz32
    have hz_pos : 0 < z.re := by linarith
    have hz1_re : 3 / 2 ≤ (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    rw [extendLogGamma_of_half_le_re_of_lt logGammaBase hz hz_lt, logGamma_strip_eq hz_pos,
      show (TauCeti.logGamma (z + 1) - Complex.log z) -
          (logGammaBase (z + 1) - Complex.log z) =
        TauCeti.logGamma (z + 1) - logGammaBase (z + 1) by ring]
    exact hε₁ (z + 1) hz1_re

private lemma logGamma_reflection_of_slitPlane_of_re_lt_half_of_im_nonneg {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hre : z.re < 1 / 2) (him : 0 ≤ z.im) :
    TauCeti.logGamma z =
      -TauCeti.logGamma (1 - z) + Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 +
        Real.pi * Complex.I * z - Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rcases eq_or_lt_of_le him with him0 | him_pos
  · have hre_pos : 0 < z.re := by
      rcases Complex.mem_slitPlane_iff.mp hz with h | h
      · exact h
      · exact absurd him0.symm h
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him0.symm
    conv_lhs => rw [hz_eq]
    conv_rhs => rw [hz_eq]
    exact Complex.logGamma_reflection_of_Ioo hre_pos (by linarith)
  · exact Complex.logGamma_reflection_of_im_pos him_pos

private lemma logBarnesG_reflection_of_slitPlane_of_re_lt_half_of_im_nonneg {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hre : z.re < 1 / 2) (him : 0 ≤ z.im) :
    Complex.logBarnesG z =
      Complex.logBarnesG (2 - z) + (z - 1) * Complex.log (2 * Real.pi) +
        (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
        (z - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) -
        (1 / (2 * Real.pi * Complex.I)) *
          TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rcases eq_or_lt_of_le him with him0 | him_pos
  · have hre_pos : 0 < z.re := by
      rcases Complex.mem_slitPlane_iff.mp hz with h | h
      · exact h
      · exact absurd him0.symm h
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him0.symm
    conv_lhs => rw [hz_eq]
    conv_rhs => rw [hz_eq]
    exact Complex.logBarnesG_reflection_of_Ioo hre_pos (by linarith)
  · exact Complex.logBarnesG_reflection_of_im_pos him_pos

private lemma norm_cexp_two_pi_I_mul_le_one_of_im_nonneg {z : ℂ} (him : 0 ≤ z.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ ≤ 1 := by
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -2 * Real.pi * z.im := by
    simp [mul_assoc]
  rw [Complex.norm_exp, hre, Real.exp_le_one_iff]
  nlinarith [Real.pi_pos]

/-- **Global error bound for `Papers.arxiv_2109_12061.extendLogGamma`**: if `logGammaBase`
approximates
`TauCeti.logGamma` within `ε₁` on `3 / 2 ≤ w.re`, then `extendLogGamma logGammaBase` approximates
`TauCeti.logGamma` within `ε₁` on the entire slit plane `Complex.slitPlane`. -/
theorem error_extendLogGamma_le {logGammaBase : ℂ → ℂ} {ε₁ : ℝ}
    (hε₁ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖TauCeti.logGamma w - logGammaBase w‖ ≤ ε₁)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖TauCeti.logGamma z - extendLogGamma logGammaBase z‖ ≤ ε₁ := by
  by_cases hz12 : 1 / 2 ≤ z.re
  · exact norm_logGamma_sub_extendLogGamma_of_half_le_re hε₁ hz12
  · have hz_lt : z.re < 1 / 2 := lt_of_not_ge hz12
    have hnot32 : ¬ (3 / 2 ≤ z.re) := by linarith
    have h1z_re : 1 / 2 ≤ (1 - z).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    by_cases him : 0 ≤ z.im
    · have hext : extendLogGamma logGammaBase z =
          -extendLogGamma logGammaBase (1 - z) + Complex.log (2 * Real.pi) -
            Real.pi * Complex.I / 2 + Real.pi * Complex.I * z -
            Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) := by
        rw [extendLogGamma_def, ite_eq_right hnot32, ite_eq_right hz12]
        dsimp only
        rw [ite_eq_left him, extendLogGamma_one_sub_eq hz_lt]
      rw [hext, logGamma_reflection_of_slitPlane_of_re_lt_half_of_im_nonneg hz hz_lt him]
      have hdiff :
          (-TauCeti.logGamma (1 - z) + Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 +
              Real.pi * Complex.I * z -
              Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z))) -
            (-extendLogGamma logGammaBase (1 - z) + Complex.log (2 * Real.pi) -
              Real.pi * Complex.I / 2 + Real.pi * Complex.I * z -
              Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z))) =
            -(TauCeti.logGamma (1 - z) - extendLogGamma logGammaBase (1 - z)) := by
        ring
      rw [hdiff, norm_neg]
      exact norm_logGamma_sub_extendLogGamma_of_half_le_re hε₁ h1z_re
    · have him_neg : z.im < 0 := lt_of_not_ge him
      have hwc_re : (starRingEnd ℂ z).re < 1 / 2 := by simpa using hz_lt
      have h1wc_re : 1 / 2 ≤ (1 - starRingEnd ℂ z).re := by
        simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
      have hext : extendLogGamma logGammaBase z =
          starRingEnd ℂ
            (-extendLogGamma logGammaBase (1 - starRingEnd ℂ z) + Complex.log (2 * Real.pi) -
              Real.pi * Complex.I / 2 + Real.pi * Complex.I * starRingEnd ℂ z -
              Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) := by
        rw [extendLogGamma_def, ite_eq_right hnot32, ite_eq_right hz12]
        dsimp only
        rw [ite_eq_right him, extendLogGamma_one_sub_eq hwc_re]
      rw [hext, logGamma_reflection_conj him_neg, ← map_sub, Complex.norm_conj]
      have hdiff :
          (-TauCeti.logGamma (1 - starRingEnd ℂ z) + Complex.log (2 * Real.pi) -
              Real.pi * Complex.I / 2 + Real.pi * Complex.I * starRingEnd ℂ z -
              Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) -
            (-extendLogGamma logGammaBase (1 - starRingEnd ℂ z) + Complex.log (2 * Real.pi) -
              Real.pi * Complex.I / 2 + Real.pi * Complex.I * starRingEnd ℂ z -
              Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) =
            -(TauCeti.logGamma (1 - starRingEnd ℂ z) -
              extendLogGamma logGammaBase (1 - starRingEnd ℂ z)) := by
        ring
      rw [hdiff, norm_neg]
      exact norm_logGamma_sub_extendLogGamma_of_half_le_re hε₁ h1wc_re

/-- Exactness of `Papers.arxiv_2109_12061.extendLogGamma` on all of `Complex.slitPlane` when
`logGammaBase` agrees with `TauCeti.logGamma` on `3 / 2 ≤ w.re`. -/
theorem extendLogGamma_eq_self {logGammaBase : ℂ → ℂ}
    (hbase : ∀ w : ℂ, 3 / 2 ≤ w.re → logGammaBase w = TauCeti.logGamma w)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    extendLogGamma logGammaBase z = TauCeti.logGamma z := by
  have h0 : ‖TauCeti.logGamma z - extendLogGamma logGammaBase z‖ ≤ 0 :=
    error_extendLogGamma_le (ε₁ := 0)
      (fun w hw ↦ by rw [hbase w hw, sub_self, norm_zero]) hz
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm

/-- Error bound for `Papers.arxiv_2109_12061.extendLogBarnesG` in the base half-plane `3 / 2 ≤
z.re`. -/
theorem error_extendLogBarnesG_right_le {logGammaBase logBarnesGBase : ℂ → ℂ} {ε₂ : ℝ}
    (hε₂ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖Complex.logBarnesG w - logBarnesGBase w‖ ≤ ε₂)
    (N : ℕ) {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖Complex.logBarnesG z - extendLogBarnesG logGammaBase logBarnesGBase N z‖ ≤ ε₂ := by
  rw [extendLogBarnesG_of_three_halves_le_re _ _ _ hz]
  exact hε₂ z hz

/-- Error bound for `Papers.arxiv_2109_12061.extendLogBarnesG` in the vertical strip `1 / 2 ≤
z.re < 3 / 2`.
-/
theorem error_extendLogBarnesG_strip_le {logGammaBase logBarnesGBase : ℂ → ℂ} {ε₁ ε₂ : ℝ}
    (hε₁ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖TauCeti.logGamma w - logGammaBase w‖ ≤ ε₁)
    (hε₂ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖Complex.logBarnesG w - logBarnesGBase w‖ ≤ ε₂)
    (N : ℕ) {z : ℂ} (hz1 : 1 / 2 ≤ z.re) (hz2 : z.re < 3 / 2) :
    ‖Complex.logBarnesG z - extendLogBarnesG logGammaBase logBarnesGBase N z‖ ≤ ε₂ + ε₁ := by
  have hz_pos : 0 < z.re := by linarith
  have hz1_re : 3 / 2 ≤ (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  rw [extendLogBarnesG_of_half_le_re_of_lt _ _ _ hz1 hz2, logBarnesG_strip_eq hz_pos]
  have hsplit :
      (Complex.logBarnesG (z + 1) - TauCeti.logGamma z) -
          (logBarnesGBase (z + 1) - extendLogGamma logGammaBase z) =
        (Complex.logBarnesG (z + 1) - logBarnesGBase (z + 1)) -
          (TauCeti.logGamma z - extendLogGamma logGammaBase z) := by
    ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans
    (add_le_add (hε₂ (z + 1) hz1_re)
      (norm_logGamma_sub_extendLogGamma_of_half_le_re hε₁ hz1))

private lemma error_extendLogBarnesG_refl_im_nonneg {logBarnesGBase : ℂ → ℂ}
    {ε₂ : ℝ} (hε₂ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖Complex.logBarnesG w - logBarnesGBase w‖ ≤ ε₂)
    (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) (hre : z.re < 1 / 2) (him : 0 ≤ z.im) :
    ‖Complex.logBarnesG z -
        (logBarnesGBase (2 - z) + (z - 1) * Complex.log (2 * Real.pi) +
          (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
          (z - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) -
          (1 / (2 * Real.pi * Complex.I)) *
            polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * z)))‖ ≤
      ε₂ + (Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by
  have h2z_re : 3 / 2 ≤ (2 - z).re := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  have hw_ball : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ ≤ 1 :=
    norm_cexp_two_pi_I_mul_le_one_of_im_nonneg him
  rw [logBarnesG_reflection_of_slitPlane_of_re_lt_half_of_im_nonneg hz hre him]
  have hsplit :
      (Complex.logBarnesG (2 - z) + (z - 1) * Complex.log (2 * Real.pi) +
          (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
          (z - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) -
          (1 / (2 * Real.pi * Complex.I)) *
            TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * z))) -
        (logBarnesGBase (2 - z) + (z - 1) * Complex.log (2 * Real.pi) +
          (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
          (z - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) -
          (1 / (2 * Real.pi * Complex.I)) *
            polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * z))) =
        (Complex.logBarnesG (2 - z) - logBarnesGBase (2 - z)) -
          (1 / (2 * Real.pi * Complex.I)) *
            (TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * z)) -
              polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * z))) := by
    ring
  have hcoeff_norm : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hli_err := norm_polylog_two_sub_polylogTwoApprox_le N hw_ball
  have hmul_err :
      ‖(1 / (2 * Real.pi * Complex.I)) *
          (TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * z)) -
            polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * z)))‖ ≤
        (Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by
    rw [norm_mul, hcoeff_norm]
    calc (1 / (2 * Real.pi)) *
          ‖TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * z)) -
            polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * z))‖
        ≤ (1 / (2 * Real.pi)) * ((Real.pi ^ 3 / 315) * (6 : ℝ) ^ (-(2 * (N : ℤ)))) :=
          mul_le_mul_of_nonneg_left hli_err (by positivity)
      _ = (Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by
          field_simp [Real.pi_ne_zero]; ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add (hε₂ (2 - z) h2z_re) hmul_err)

/-- Error bound for `Papers.arxiv_2109_12061.extendLogBarnesG` in the reflection half-plane
`z.re < 1 / 2`.
-/
theorem error_extendLogBarnesG_refl_le {logGammaBase logBarnesGBase : ℂ → ℂ} {ε₂ : ℝ}
    (hε₂ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖Complex.logBarnesG w - logBarnesGBase w‖ ≤ ε₂)
    (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) (hre : z.re < 1 / 2) :
    ‖Complex.logBarnesG z - extendLogBarnesG logGammaBase logBarnesGBase N z‖ ≤
      ε₂ + (Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by
  have hnot32 : ¬ (3 / 2 ≤ z.re) := by linarith
  have hnot12 : ¬ (1 / 2 ≤ z.re) := by linarith
  by_cases him : 0 ≤ z.im
  · have hext : extendLogBarnesG logGammaBase logBarnesGBase N z =
        logBarnesGBase (2 - z) + (z - 1) * Complex.log (2 * Real.pi) +
          (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
          (z - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) -
          (1 / (2 * Real.pi * Complex.I)) *
            polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * z)) := by
      rw [extendLogBarnesG_def, ite_eq_right hnot32, ite_eq_right hnot12]
      dsimp only
      rw [ite_eq_left him]
    rw [hext]
    exact error_extendLogBarnesG_refl_im_nonneg hε₂ N hz hre him
  · have him_neg : z.im < 0 := lt_of_not_ge him
    have hwc_im : 0 < (starRingEnd ℂ z).im := by simpa using him_neg
    have hwc_slit : starRingEnd ℂ z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr hwc_im.ne')
    have hwc_re : (starRingEnd ℂ z).re < 1 / 2 := by simpa using hre
    have hext : extendLogBarnesG logGammaBase logBarnesGBase N z =
        starRingEnd ℂ
          (logBarnesGBase (2 - starRingEnd ℂ z) +
            (starRingEnd ℂ z - 1) * Complex.log (2 * Real.pi) +
            (Real.pi * Complex.I / 2) * (starRingEnd ℂ z ^ 2 - 2 * starRingEnd ℂ z + 5 / 6) -
            (starRingEnd ℂ z - 1) *
              Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z)) -
            (1 / (2 * Real.pi * Complex.I)) *
              polylogTwoApprox N (Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z))) := by
      rw [extendLogBarnesG_def, ite_eq_right hnot32, ite_eq_right hnot12]
      dsimp only
      rw [ite_eq_right him]
    have hconj : Complex.logBarnesG z = starRingEnd ℂ (Complex.logBarnesG (starRingEnd ℂ z)) := by
      rw [Complex.logBarnesG_conj hz]
      simp
    rw [hext, hconj, ← map_sub, Complex.norm_conj]
    exact error_extendLogBarnesG_refl_im_nonneg hε₂ N hwc_slit hwc_re hwc_im.le

/-- **Global error bound for `Papers.arxiv_2109_12061.extendLogBarnesG`**: if `logGammaBase`
approximates
`TauCeti.logGamma` within `ε₁` on `3 / 2 ≤ w.re` and `logBarnesGBase` approximates
`Complex.logBarnesG` within `ε₂` on `3 / 2 ≤ w.re`, then `extendLogBarnesG` approximates
`Complex.logBarnesG` on the entire slit plane `Complex.slitPlane` with error at most
$\varepsilon_2 + \max\left(\varepsilon_1,\ \frac{\pi^2}{630} \cdot 6^{-2N}\right)$. -/
theorem error_extendLogBarnesG_le {logGammaBase logBarnesGBase : ℂ → ℂ} {ε₁ ε₂ : ℝ}
    (hε₁ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖TauCeti.logGamma w - logGammaBase w‖ ≤ ε₁)
    (hε₂ : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖Complex.logBarnesG w - logBarnesGBase w‖ ≤ ε₂)
    (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖Complex.logBarnesG z - extendLogBarnesG logGammaBase logBarnesGBase N z‖ ≤
      ε₂ + max ε₁ ((Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ)))) := by
  have hdebye_nonneg : 0 ≤ (Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by positivity
  by_cases hz32 : 3 / 2 ≤ z.re
  · exact (error_extendLogBarnesG_right_le hε₂ N hz32).trans
      (le_add_of_nonneg_right (hdebye_nonneg.trans (le_max_right _ _)))
  · by_cases hz12 : 1 / 2 ≤ z.re
    · exact (error_extendLogBarnesG_strip_le hε₁ hε₂ N hz12 (lt_of_not_ge hz32)).trans
        (add_le_add le_rfl (le_max_left _ _))
    · exact (error_extendLogBarnesG_refl_le hε₂ N hz (lt_of_not_ge hz12)).trans
        (add_le_add le_rfl (le_max_right _ _))

/-- Convergence of `Papers.arxiv_2109_12061.extendLogBarnesG` to `Complex.logBarnesG z` as `N →
∞` on all
of `Complex.slitPlane` when the base approximators are exact on `3 / 2 ≤ w.re`. -/
theorem tendsto_extendLogBarnesG {logGammaBase logBarnesGBase : ℂ → ℂ}
    (h₁ : ∀ w : ℂ, 3 / 2 ≤ w.re → logGammaBase w = TauCeti.logGamma w)
    (h₂ : ∀ w : ℂ, 3 / 2 ≤ w.re → logBarnesGBase w = Complex.logBarnesG w)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Filter.Tendsto (fun N : ℕ ↦ extendLogBarnesG logGammaBase logBarnesGBase N z) Filter.atTop
      (𝓝 (Complex.logBarnesG z)) := by
  have hzero : Filter.Tendsto (fun N : ℕ ↦ (Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ))))
      Filter.atTop (𝓝 0) := by
    have hgeom : Filter.Tendsto (fun N : ℕ ↦ (1 / 36 : ℝ) ^ N) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := hgeom.const_mul (Real.pi ^ 2 / 630)
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [show -(2 * (N : ℤ)) = -((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
      pow_mul, one_div_pow, inv_eq_one_div]
    norm_num
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ Complex.logBarnesG z - extendLogBarnesG logGammaBase logBarnesGBase N z)
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) hzero
    have hle := error_extendLogBarnesG_le (logGammaBase := logGammaBase)
      (logBarnesGBase := logBarnesGBase) (ε₁ := 0) (ε₂ := 0)
      (fun w hw ↦ by rw [h₁ w hw, sub_self, norm_zero])
      (fun w hw ↦ by rw [h₂ w hw, sub_self, norm_zero]) N hz
    have hpos : 0 ≤ (Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ))) := by positivity
    simpa only [zero_add, max_eq_right hpos] using hle
  have hsub := tendsto_const_nhds (x := Complex.logBarnesG z) |>.sub hlim
  rw [sub_zero] at hsub
  exact hsub.congr fun N ↦ by ring

/-- Non-vacuity witness on all four slit-plane regions (`z = 2`, `z = 1`, `z = -1 + I`,
`z = -1 - I`) verifying that `Papers.arxiv_2109_12061.extendLogGamma`,
`Papers.arxiv_2109_12061.extendLogBarnesG`,
and `Papers.arxiv_2109_12061.polylogTwoApprox` satisfy the global error hypotheses jointly and
non-trivially
with explicit tolerances `ε₁ = 1`, `ε₂ = 1`, `N = 2`. -/
theorem globalExtension_witness :
    let logGammaBase : ℂ → ℂ := fun w ↦ TauCeti.logGamma w + (1 / 2 : ℂ)
    let logBarnesGBase : ℂ → ℂ := fun w ↦ Complex.logBarnesG w + (1 / 2 : ℂ)
    let ε₁ : ℝ := 1
    let ε₂ : ℝ := 1
    (∀ w : ℂ, 3 / 2 ≤ w.re → ‖TauCeti.logGamma w - logGammaBase w‖ ≤ ε₁) ∧
      (∀ w : ℂ, 3 / 2 ≤ w.re → ‖Complex.logBarnesG w - logBarnesGBase w‖ ≤ ε₂) ∧
      (∀ z ∈ Complex.slitPlane, ‖TauCeti.logGamma z - extendLogGamma logGammaBase z‖ ≤ ε₁) ∧
      (∀ z ∈ Complex.slitPlane,
        ‖Complex.logBarnesG z - extendLogBarnesG logGammaBase logBarnesGBase 2 z‖ ≤
          ε₂ + max ε₁ ((Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * ((2 : ℕ) : ℤ))))) ∧
      ((2 : ℂ) ∈ Complex.slitPlane ∧ (1 : ℂ) ∈ Complex.slitPlane ∧
        (-1 + Complex.I : ℂ) ∈ Complex.slitPlane ∧ (-1 - Complex.I : ℂ) ∈ Complex.slitPlane) := by
  intro logGammaBase logBarnesGBase ε₁ ε₂
  have h1 : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖TauCeti.logGamma w - logGammaBase w‖ ≤ ε₁ := fun w _ ↦ by
    dsimp only [logGammaBase, ε₁]
    rw [show TauCeti.logGamma w - (TauCeti.logGamma w + (1 / 2 : ℂ)) = -(1 / 2 : ℂ) by ring,
      norm_neg]
    norm_num
  have h2 : ∀ w : ℂ, 3 / 2 ≤ w.re → ‖Complex.logBarnesG w - logBarnesGBase w‖ ≤ ε₂ :=
    fun w _ ↦ by
      dsimp only [logBarnesGBase, ε₂]
      rw [show Complex.logBarnesG w - (Complex.logBarnesG w + (1 / 2 : ℂ)) = -(1 / 2 : ℂ) by ring,
        norm_neg]
      norm_num
  refine ⟨h1, h2, fun _ hz ↦ error_extendLogGamma_le h1 hz,
    fun _ hz ↦ error_extendLogBarnesG_le h1 h2 2 hz, ?_⟩
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)),
    Complex.one_mem_slitPlane,
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp)),
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))⟩

end Papers.arxiv_2109_12061

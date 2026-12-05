module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Gamma Logarithmic Moments and Power-Exponential Substitution Integrals

This module develops the Gamma logarithmic-moment identities and power-exponential
change-of-variable evaluations used in Appendix C of Mehmet Niyazi Çankaya, *On the estimating
equations and objective functions for parameters of exponential power distribution: Application for
disorder* (`arXiv:2102.03262v1`, lines 487–562).

Specifically, we prove under standard Lean axioms:
1. **First and second logarithmic moments of $\Gamma(s)$ for $s > 0$**:
   `integral_rpow_mul_log_mul_exp_neg_Ioi` and `integral_rpow_mul_log_sq_mul_exp_neg_Ioi`, giving
   $\int_0^\infty t^{s-1} \log t \, e^{-t} \,\mathrm{d}t = \Gamma(s)\psi(s)$ and
   $\int_0^\infty t^{s-1} (\log t)^2 e^{-t} \,\mathrm{d}t =
   \Gamma(s)\bigl(\psi(s)^2 + \psi^{(1)}(s)\bigr)$, along with genuine Lebesgue integrability on
   $(0, \infty)$.
2. **Ray and bounded-interval power-exponential substitutions**: closed-form evaluations and
   integrability on $(\mu + k, \infty)$, $(-\infty, \mu - k)$, $(\mu, \mu + t)$, and
   $(\mu - k, \mu)$ in terms of `Real.upperIncompleteGamma` and `TauCeti.lowerIncompleteGamma`.
3. **Scaled power-exponential moments and full-line even/odd lifts**: closed-form moments of $y^p$,
   $y^p \log y$, and $y^p (\log y)^2$ against $\exp(-c y^\alpha)$ on $(0, \infty)$ for $\alpha > 0$,
   $c > 0$, and $p > -1$, together with full-line even lifts $H(|x - \mu|/\sigma)$ and
   reflection-antisymmetric vanishing around $\mu$.

## Main declarations

* `Papers.«arxiv-2102.03262».integrableOn_rpow_mul_log_mul_exp_neg_Ioi`,
  `Papers.«arxiv-2102.03262».integral_rpow_mul_log_mul_exp_neg_Ioi`,
  `Papers.«arxiv-2102.03262».integrableOn_rpow_mul_log_sq_mul_exp_neg_Ioi`,
  `Papers.«arxiv-2102.03262».integral_rpow_mul_log_sq_mul_exp_neg_Ioi`.
* `Papers.«arxiv-2102.03262».integral_rpow_sub_div_mul_exp_neg_rpow_Ioi`,
  `Papers.«arxiv-2102.03262».integral_abs_sub_div_rpow_mul_exp_neg_rpow_Iio`,
  `Papers.«arxiv-2102.03262».integral_rpow_sub_div_mul_exp_neg_rpow_Ioo`,
  `Papers.«arxiv-2102.03262».integral_abs_sub_div_rpow_mul_exp_neg_rpow_Ioo_left`.
* `Papers.«arxiv-2102.03262».integral_rpow_mul_exp_neg_mul_rpow_Ioi`,
  `Papers.«arxiv-2102.03262».integral_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi`,
  `Papers.«arxiv-2102.03262».integral_rpow_mul_log_sq_mul_exp_neg_mul_rpow_Ioi`,
  `Papers.«arxiv-2102.03262».integral_of_ae_eq_abs_sub_div`,
  `Papers.«arxiv-2102.03262».integral_eq_zero_of_odd_two_mu`.

## Source correspondence

All references are to `EEq.tex` (`arXiv:2102.03262v1`):
* Appendix C.1 (`\label{musigmaalphaFS}`, line 487 Gamma reparametrization on rays and bounded
  intervals): `integral_rpow_sub_div_mul_exp_neg_rpow_Ioi`,
  `integral_abs_sub_div_rpow_mul_exp_neg_rpow_Iio`, `integral_rpow_sub_div_mul_exp_neg_rpow_Ioo`,
  `integral_abs_sub_div_rpow_mul_exp_neg_rpow_Ioo_left`.
* Appendix C.2 (`\label{musigmaalphaFlogq}`, lines 519–562 Gamma, digamma, and trigamma moment
  evaluations): `integral_rpow_mul_log_mul_exp_neg_Ioi`,
  `integral_rpow_mul_log_sq_mul_exp_neg_Ioi`, `integral_rpow_mul_exp_neg_mul_rpow_Ioi`,
  `integral_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi`,
  `integral_rpow_mul_log_sq_mul_exp_neg_mul_rpow_Ioi`, `integral_of_ae_eq_abs_sub_div`,
  `integral_eq_zero_of_odd_two_mu`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2102_03262

/-! ### 1. First and Second Logarithmic Moments of the Gamma Function -/

section GammaLogMoments

private lemma isBigO_exp_neg_top (a : ℝ) :
    (fun t : ℝ ↦ Real.exp (-t)) =O[atTop] (· ^ (-a)) := by
  simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-a)).isBigO

private lemma isBigO_exp_neg_zero :
    (fun t : ℝ ↦ Real.exp (-t)) =O[𝓝[>] (0 : ℝ)] (· ^ (-(0 : ℝ))) := by
  simp_rw [neg_zero, Real.rpow_zero]
  refine isBigO_const_of_tendsto (y := (1 : ℝ)) ?_ one_ne_zero
  rw [show (1 : ℝ) = Real.exp (-0) by simp]
  exact (Real.continuous_exp.comp continuous_neg).continuousWithinAt

private lemma continuousOn_log_mul_exp_neg :
    ContinuousOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 0) :=
  (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma continuousOn_log_sq_mul_exp_neg :
    ContinuousOn (fun t : ℝ ↦ Real.log t ^ 2 * Real.exp (-t)) (Ioi 0) :=
  ((Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).pow 2).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

/-- Integrability of the first Gamma logarithmic-moment integrand $t^{s-1} \log t \, e^{-t}$ on
$(0, \infty)$ for $s > 0$. -/
theorem integrableOn_rpow_mul_log_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * (Real.log t * Real.exp (-t))) (Ioi 0) := by
  have htop : (fun t : ℝ ↦ Real.log t • Real.exp (-t)) =O[atTop] (· ^ (-(s + 1))) :=
    isBigO_rpow_top_log_smul (by linarith : s + 1 < s + 2) (isBigO_exp_neg_top (s + 2))
  have hbot : (fun t : ℝ ↦ Real.log t • Real.exp (-t)) =O[𝓝[>] (0 : ℝ)] (· ^ (-(s / 2))) :=
    isBigO_rpow_zero_log_smul (by positivity : (0 : ℝ) < s / 2) isBigO_exp_neg_zero
  exact mellin_convergent_of_isBigO_scalar
    (continuousOn_log_mul_exp_neg.locallyIntegrableOn measurableSet_Ioi)
    (by simpa only [smul_eq_mul] using htop) (by linarith)
    (by simpa only [smul_eq_mul] using hbot) (by linarith)

/-- First logarithmic moment of the Gamma integral on $(0, \infty)$: for $s > 0$,
$\int_0^\infty t^{s-1} \log t \, e^{-t} \, \mathrm{d}t = \Gamma(s)\psi(s)$. -/
theorem integral_rpow_mul_log_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * (Real.log t * Real.exp (-t)) =
      Real.Gamma s * Real.digamma s := by
  have hderiv := (Real.hasDerivAt_Gamma_of_pos hs).deriv
  have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  rw [← hderiv, Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hG]

/-- Integrability of the second Gamma logarithmic-moment integrand $t^{s-1} (\log t)^2 e^{-t}$ on
$(0, \infty)$ for $s > 0$. -/
theorem integrableOn_rpow_mul_log_sq_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * (Real.log t ^ 2 * Real.exp (-t))) (Ioi 0) := by
  have htop1 : (fun t : ℝ ↦ Real.log t • Real.exp (-t)) =O[atTop] (· ^ (-(s + 2))) :=
    isBigO_rpow_top_log_smul (by linarith : s + 2 < s + 3) (isBigO_exp_neg_top (s + 3))
  have htop2 :
      (fun t : ℝ ↦ Real.log t • (Real.log t • Real.exp (-t))) =O[atTop] (· ^ (-(s + 1))) :=
    isBigO_rpow_top_log_smul (by linarith : s + 1 < s + 2) htop1
  have hbot1 : (fun t : ℝ ↦ Real.log t • Real.exp (-t)) =O[𝓝[>] (0 : ℝ)] (· ^ (-(s / 3))) :=
    isBigO_rpow_zero_log_smul (by positivity : (0 : ℝ) < s / 3) isBigO_exp_neg_zero
  have hbot2 :
      (fun t : ℝ ↦ Real.log t • (Real.log t • Real.exp (-t))) =O[𝓝[>] (0 : ℝ)]
        (· ^ (-(2 * s / 3))) :=
    isBigO_rpow_zero_log_smul (by linarith : s / 3 < 2 * s / 3) hbot1
  have hfun : ∀ t : ℝ, Real.log t ^ 2 * Real.exp (-t) =
      Real.log t • (Real.log t • Real.exp (-t)) := fun t ↦ by
    simp only [smul_eq_mul]; ring
  have hloc : LocallyIntegrableOn
      (fun t : ℝ ↦ Real.log t • (Real.log t • Real.exp (-t))) (Ioi 0) := by
    simp_rw [← hfun]
    exact continuousOn_log_sq_mul_exp_neg.locallyIntegrableOn measurableSet_Ioi
  have hint := mellin_convergent_of_isBigO_scalar (s := s) hloc htop2 (by linarith) hbot2
    (by linarith)
  exact hint.congr_fun (fun t _ ↦ by dsimp only; simp only [smul_eq_mul]; ring) measurableSet_Ioi

/-- Second logarithmic moment of the Gamma integral on $(0, \infty)$: for $s > 0$,
$\int_0^\infty t^{s-1} (\log t)^2 e^{-t} \, \mathrm{d}t =
\Gamma(s)\bigl(\psi(s)^2 + \psi^{(1)}(s)\bigr)$. -/
theorem integral_rpow_mul_log_sq_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * (Real.log t ^ 2 * Real.exp (-t)) =
      Real.Gamma s * (Real.digamma s ^ 2 + Real.polygamma 1 s) := by
  let gR : ℝ → ℝ := fun t ↦ Real.log t * Real.exp (-t)
  let gC : ℝ → ℂ := fun t ↦ (gR t : ℂ)
  have hloc : LocallyIntegrableOn gC (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn
      continuousOn_log_mul_exp_neg).locallyIntegrableOn measurableSet_Ioi
  have htopR : gR =O[atTop] (· ^ (-(s + 1))) := by
    simpa only [smul_eq_mul] using
      isBigO_rpow_top_log_smul (by linarith : s + 1 < s + 2) (isBigO_exp_neg_top (s + 2))
  have hbotR : gR =O[𝓝[>] (0 : ℝ)] (· ^ (-(s / 2))) := by
    simpa only [smul_eq_mul] using
      isBigO_rpow_zero_log_smul (by positivity : (0 : ℝ) < s / 2) isBigO_exp_neg_zero
  have htopC : gC =O[atTop] (· ^ (-(s + 1))) := by
    rw [← isBigO_norm_left]; simpa [gC] using htopR.norm_left
  have hbotC : gC =O[𝓝[>] (0 : ℝ)] (· ^ (-(s / 2))) := by
    rw [← isBigO_norm_left]; simpa [gC] using hbotR.norm_left
  have hmellin := (mellin_hasDerivAt_of_isBigO_rpow hloc htopC
    (by simp : (s : ℂ).re < s + 1) hbotC
    (by simp; linarith : s / 2 < (s : ℂ).re)).2.real_of_complex
  have hmellin_val : (mellin (fun t : ℝ ↦ Real.log t • gC t) (s : ℂ)).re =
      ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * (Real.log t ^ 2 * Real.exp (-t)) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s : ℂ) - 1) • (Real.log t • gC t) =
        ((∫ t in Ioi (0 : ℝ), t ^ (s - 1) * (Real.log t ^ 2 * Real.exp (-t)) : ℝ) : ℂ) := by
      calc
        _ = ∫ t in Ioi (0 : ℝ),
              ((t ^ (s - 1) * (Real.log t ^ 2 * Real.exp (-t)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
          simp only [gC, gR, Complex.real_smul, smul_eq_mul]
          rw_mod_cast [← Complex.ofReal_cpow ht0]
          push_cast
          ring
        _ = _ := by norm_cast
    rw [mellin, hcongr, Complex.ofReal_re]
  have hev : (fun u : ℝ ↦ (mellin gC (u : ℂ)).re) =ᶠ[𝓝 s]
      fun u : ℝ ↦ Real.Gamma u * Real.digamma u := by
    filter_upwards [eventually_gt_nhds hs] with u hu
    have hc : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((u : ℂ) - 1) • gC t =
        ((∫ t in Ioi (0 : ℝ), t ^ (u - 1) * (Real.log t * Real.exp (-t)) : ℝ) : ℂ) := by
      calc
        _ = ∫ t in Ioi (0 : ℝ), ((t ^ (u - 1) * (Real.log t * Real.exp (-t)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
          simp only [gC, gR, smul_eq_mul]
          rw_mod_cast [← Complex.ofReal_cpow ht0]
          push_cast
          ring
        _ = _ := by norm_cast
    rw [mellin, hc, Complex.ofReal_re, integral_rpow_mul_log_mul_exp_neg_Ioi hu]
  have hGamma_d : HasDerivAt Real.Gamma (Real.Gamma s * Real.digamma s) s := by
    rw [← integral_rpow_mul_log_mul_exp_neg_Ioi hs]
    exact Real.hasDerivAt_Gamma_of_pos hs
  have hdigamma_d : HasDerivAt Real.digamma (Real.polygamma 1 s) s := by
    rw [Real.polygamma_one]
    have hdiff := Real.differentiableAt_polygamma 0 (x := s) fun k ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa only [funext Real.polygamma_zero] using hdiff.hasDerivAt
  have hprod : HasDerivAt (fun u : ℝ ↦ Real.Gamma u * Real.digamma u)
      (Real.Gamma s * (Real.digamma s ^ 2 + Real.polygamma 1 s)) s := by
    convert hGamma_d.mul hdigamma_d using 1
    ring
  rw [← hmellin_val]
  exact (hmellin.congr_of_eventuallyEq hev.symm).unique hprod

end GammaLogMoments

/-! ### 2. Ray and Bounded-Interval Power-Exponential Substitutions -/

section PowerExpChangeOfVariables

private lemma rpow_jacobian_identity {α c y : ℝ} (hα : 0 < α) (hc : 0 < c) (hy : 0 < y)
    (p : ℝ) (Φ : ℝ → ℝ) :
    y ^ p * Φ (c * y ^ α) =
      (1 / α) * c ^ (-((p + 1) / α)) *
        ((α * c * y ^ (α - 1)) * ((c * y ^ α) ^ ((p + 1) / α - 1) * Φ (c * y ^ α))) := by
  set s : ℝ := (p + 1) / α
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hy.le α), ← Real.rpow_mul hy.le]
  have hexp1 : α * (s - 1) = p + 1 - α := by dsimp [s]; field_simp [hα.ne']
  rw [hexp1]
  have hc1 : c * c ^ (s - 1) = c ^ s := by
    conv_rhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add hc, Real.rpow_one]
  have hc_comb : c ^ (-s) * (c * c ^ (s - 1)) = 1 := by
    rw [hc1, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  have hy_comb : y ^ (α - 1) * y ^ (p + 1 - α) = y ^ p := by
    rw [← Real.rpow_add hy, show α - 1 + (p + 1 - α) = p by ring]
  calc
    y ^ p * Φ (c * y ^ α) = 1 * 1 * y ^ p * Φ (c * y ^ α) := by ring
    _ = ((1 / α) * α) * (c ^ (-s) * (c * c ^ (s - 1))) *
          (y ^ (α - 1) * y ^ (p + 1 - α)) * Φ (c * y ^ α) := by
        rw [one_div_mul_cancel hα.ne', hc_comb, hy_comb]
    _ = (1 / α) * c ^ (-s) *
          ((α * c * y ^ (α - 1)) * (c ^ (s - 1) * y ^ (p + 1 - α) * Φ (c * y ^ α))) := by ring

private lemma integrableOn_Ioi_rpow_mul_comp_scaled_rpow {α c p : ℝ} (hα : 0 < α) (hc : 0 < c)
    {Φ : ℝ → ℝ} (hΦ : IntegrableOn (fun u : ℝ ↦ u ^ ((p + 1) / α - 1) * Φ u) (Ioi 0)) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * Φ (c * y ^ α)) (Ioi 0) := by
  set g : ℝ → ℝ := fun u ↦ u ^ ((p + 1) / α - 1) * Φ u
  have h1 : IntegrableOn (fun w : ℝ ↦ g (c * w)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 hc).mpr (by simpa only [mul_zero] using hΦ)
  have h2 : IntegrableOn (fun y : ℝ ↦ y ^ (α - 1) * g (c * y ^ α)) (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff' (fun w : ℝ ↦ g (c * w)) hα.ne').mpr h1
  have h3 : IntegrableOn
      (fun y : ℝ ↦ ((1 / α) * c ^ (-((p + 1) / α)) * (α * c)) * (y ^ (α - 1) * g (c * y ^ α)))
      (Ioi 0) := h2.const_mul _
  refine h3.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  rw [rpow_jacobian_identity hα hc hy p Φ]
  dsimp [g]
  ring

private lemma integral_Ioi_rpow_mul_comp_scaled_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (p : ℝ) (Φ : ℝ → ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ p * Φ (c * y ^ α) =
      (1 / α) * c ^ (-((p + 1) / α)) *
        ∫ u in Ioi (0 : ℝ), u ^ ((p + 1) / α - 1) * Φ u := by
  set g : ℝ → ℝ := fun u ↦ u ^ ((p + 1) / α - 1) * Φ u
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ p * Φ (c * y ^ α) =
      ∫ y in Ioi (0 : ℝ),
        (1 / α) * c ^ (-((p + 1) / α)) * c * ((α * y ^ (α - 1)) * g (c * y ^ α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [rpow_jacobian_identity hα hc hy p Φ]
    dsimp [g]
    ring
  rw [hcongr, integral_const_mul]
  have hrpow := integral_comp_rpow_Ioi_of_pos (g := fun w : ℝ ↦ g (c * w)) hα
  simp only [smul_eq_mul] at hrpow
  rw [hrpow, integral_comp_mul_left_Ioi g 0 hc, mul_zero, smul_eq_mul]
  field_simp [hc.ne']

private lemma integrableOn_rpow_mul_exp_neg_rpow_Ioi_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (p : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * Real.exp (-(y ^ α))) (Ioi r) := by
  set s : ℝ := (p + 1) / α
  set g : ℝ → ℝ := fun u ↦ u ^ (s - 1) * Real.exp (-u)
  have himg : (fun y : ℝ ↦ y ^ α) '' Ioi r = Ioi (r ^ α) := by
    rw [(Real.continuous_rpow_const hα.le).continuousOn.image_Ioi_of_strictMonoOn
      ((Real.strictMonoOn_rpow_Ici_of_exponent_pos hα).mono (Ici_subset_Ici.mpr hr.le))
      (tendsto_rpow_atTop hα)]
  have hg : IntegrableOn g ((fun y : ℝ ↦ y ^ α) '' Ioi r) := by
    rw [himg]
    exact Real.integrableOn_rpow_mul_exp_neg_Ioi (Real.rpow_pos_of_pos hr α)
  have hjac : IntegrableOn (fun y : ℝ ↦ |α * y ^ (α - 1)| • g (y ^ α)) (Ioi r) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y hy ↦ (Real.hasDerivAt_rpow_const (Or.inl (hr.trans hy).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn hα.ne').mono (Ioi_subset_Ici hr.le)) g).mp hg
  have hmul : IntegrableOn (fun y : ℝ ↦ (1 / α) * (|α * y ^ (α - 1)| • g (y ^ α))) (Ioi r) :=
    hjac.const_mul (1 / α)
  refine hmul.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : 0 < y := hr.trans hy
  have habs : |α * y ^ (α - 1)| = α * y ^ (α - 1) :=
    abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos hy0 _))
  simp only [g, smul_eq_mul, habs]
  have hid := rpow_jacobian_identity hα zero_lt_one hy0 p (fun u ↦ Real.exp (-u))
  simpa only [s, one_mul, mul_one, Real.one_rpow] using hid.symm

private lemma integral_rpow_mul_exp_neg_rpow_Ioi_nonneg {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (p : ℝ) :
    ∫ y in Ioi r, y ^ p * Real.exp (-(y ^ α)) =
      (1 / α) * Real.upperIncompleteGamma ((p + 1) / α) (r ^ α) := by
  set s : ℝ := (p + 1) / α
  set g : ℝ → ℝ := fun u ↦ u ^ (s - 1) * Real.exp (-u)
  have hrα : 0 ≤ r ^ α := Real.rpow_nonneg hr α
  have hbase : (r ^ α) ^ α⁻¹ = r := by
    rw [← Real.rpow_mul hr, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  have hcongr : ∫ y in Ioi r, y ^ p * Real.exp (-(y ^ α)) =
      ∫ y in Ioi ((r ^ α) ^ α⁻¹), (1 / α) * ((α * y ^ (α - 1)) • g (y ^ α)) := by
    rw [hbase]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hr.trans_lt hy
    have hid := rpow_jacobian_identity hα zero_lt_one hy0 p (fun u ↦ Real.exp (-u))
    simpa only [g, s, one_mul, mul_one, Real.one_rpow, smul_eq_mul] using hid
  rw [hcongr, integral_const_mul, integral_comp_rpow_Ioi_of_pos' hα hrα,
    ← Real.upperIncompleteGamma_eq_integral hrα]

private lemma integrableOn_rpow_mul_exp_neg_rpow_Ioo_pos {α p : ℝ} (hα : 0 < α) (r : ℝ)
    (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * Real.exp (-(y ^ α))) (Ioo 0 r) := by
  have hs : 0 < (p + 1) / α := div_pos (by linarith) hα
  have hfull : IntegrableOn (fun y : ℝ ↦ y ^ p * Real.exp (-(y ^ α))) (Ioi 0) := by
    simpa only [one_mul] using integrableOn_Ioi_rpow_mul_comp_scaled_rpow hα zero_lt_one
      (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl)
  exact hfull.mono_set Ioo_subset_Ioi_self

private lemma integral_rpow_mul_exp_neg_rpow_Ioo_pos {α r p : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hp : -1 < p) :
    ∫ y in Ioo 0 r, y ^ p * Real.exp (-(y ^ α)) =
      (1 / α) * TauCeti.lowerIncompleteGamma ((p + 1) / α) (r ^ α) := by
  set s : ℝ := (p + 1) / α
  have hs : 0 < s := div_pos (by linarith) hα
  have hfull_int : IntegrableOn (fun y : ℝ ↦ y ^ p * Real.exp (-(y ^ α))) (Ioi 0) := by
    simpa only [one_mul] using integrableOn_Ioi_rpow_mul_comp_scaled_rpow hα zero_lt_one
      (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl)
  have hfull_val : ∫ y in Ioi (0 : ℝ), y ^ p * Real.exp (-(y ^ α)) = (1 / α) * Real.Gamma s := by
    rw [integral_rpow_mul_exp_neg_rpow_Ioi_nonneg hα le_rfl p,
      Real.zero_rpow hα.ne', Real.upperIncompleteGamma_zero_right hs]
  have htail_val := integral_rpow_mul_exp_neg_rpow_Ioi_nonneg hα hr.le p
  have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hfull_int.mono_set Ioc_subset_Ioi_self) (hfull_int.mono_set (Ioi_subset_Ioi hr.le))
  rw [Ioc_union_Ioi_eq_Ioi hr.le, hfull_val, htail_val, integral_Ioc_eq_integral_Ioo] at hunion
  have hcomp := Real.lowerIncompleteGamma_add_upperIncompleteGamma hs (r ^ α)
  have hmul : (1 / α) * TauCeti.lowerIncompleteGamma s (r ^ α) +
      (1 / α) * Real.upperIncompleteGamma s (r ^ α) = (1 / α) * Real.Gamma s := by
    rw [← mul_add, hcomp]
  linarith

private lemma setIntegral_shift_scale {μ σ : ℝ} (hσ : 0 < σ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hmem : ∀ x, x ∈ T ↔ (x - μ) / σ ∈ S)
    (f : ℝ → ℝ) :
    ∫ x in T, f ((x - μ) / σ) = σ * ∫ y in S, f y := by
  have hind : T.indicator (fun x : ℝ ↦ f ((x - μ) / σ)) =
      fun x : ℝ ↦ S.indicator f ((x - μ) / σ) := by
    ext x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).mp hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hmem x).mpr hx)]
  rw [← integral_indicator hT, hind, integral_sub_right_eq_self (fun z ↦ S.indicator f (z / σ)) μ,
    Measure.integral_comp_div (S.indicator f) σ, abs_of_pos hσ, smul_eq_mul, integral_indicator hS]

private lemma integrableOn_shift_scale {μ σ : ℝ} (hσ : 0 < σ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hmem : ∀ x, x ∈ T ↔ (x - μ) / σ ∈ S)
    {f : ℝ → ℝ} (hf : IntegrableOn f S) :
    IntegrableOn (fun x : ℝ ↦ f ((x - μ) / σ)) T := by
  have hind : T.indicator (fun x : ℝ ↦ f ((x - μ) / σ)) =
      fun x : ℝ ↦ S.indicator f ((x - μ) / σ) := by
    ext x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).mp hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hmem x).mpr hx)]
  rw [← integrable_indicator_iff hT, hind]
  rw [← integrable_indicator_iff hS] at hf
  exact (hf.comp_div hσ.ne').comp_sub_right μ

private lemma setIntegral_reflect_two_mu (μ : ℝ) {L R : Set ℝ}
    (hL : MeasurableSet L) (hR : MeasurableSet R) (hmem : ∀ x, x ∈ L ↔ 2 * μ - x ∈ R)
    (g : ℝ → ℝ) :
    ∫ x in L, g x = ∫ u in R, g (2 * μ - u) := by
  have hind : L.indicator g =
      fun x : ℝ ↦ R.indicator (fun u : ℝ ↦ g (2 * μ - u)) (2 * μ - x) := by
    ext x
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).mp hx)]; ring_nf
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hmem x).mpr hx)]
  rw [← integral_indicator hL, hind, integral_sub_left_eq_self, integral_indicator hR]

private lemma integrableOn_reflect_two_mu {μ : ℝ} {L R : Set ℝ}
    (hL : MeasurableSet L) (hR : MeasurableSet R) (hmem : ∀ x, x ∈ L ↔ 2 * μ - x ∈ R)
    {g : ℝ → ℝ} (hg : IntegrableOn (fun u : ℝ ↦ g (2 * μ - u)) R) :
    IntegrableOn g L := by
  have hind : L.indicator g =
      fun x : ℝ ↦ R.indicator (fun u : ℝ ↦ g (2 * μ - u)) (2 * μ - x) := by
    ext x
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).mp hx)]; ring_nf
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hmem x).mpr hx)]
  rw [← integrable_indicator_iff hL, hind]
  rw [← integrable_indicator_iff hR] at hg
  exact hg.comp_sub_left (2 * μ)

private lemma mem_Ioi_add_iff_div {μ σ k : ℝ} (hσ : 0 < σ) (x : ℝ) :
    x ∈ Ioi (μ + k) ↔ (x - μ) / σ ∈ Ioi (k / σ) := by
  simp only [mem_Ioi, div_lt_div_iff_of_pos_right hσ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mem_Ioo_add_iff_div {μ σ t : ℝ} (hσ : 0 < σ) (x : ℝ) :
    x ∈ Ioo μ (μ + t) ↔ (x - μ) / σ ∈ Ioo 0 (t / σ) := by
  simp only [mem_Ioo, div_pos_iff_of_pos_right hσ, div_lt_div_iff_of_pos_right hσ]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- Right-ray integrability of $((x - \mu)/\sigma)^p \exp(-((x - \mu)/\sigma)^{\alpha_2})$ on
$(\mu + k, \infty)$ for $\sigma > 0$, $\alpha_2 > 0$, $k > 0$, and arbitrary $p \in \mathbb{R}$. -/
theorem integrableOn_rpow_sub_div_mul_exp_neg_rpow_Ioi {μ σ α₂ k : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (hk : 0 < k) (p : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ((x - μ) / σ) ^ p * Real.exp (-((x - μ) / σ) ^ α₂))
      (Ioi (μ + k)) :=
  integrableOn_shift_scale hσ measurableSet_Ioi measurableSet_Ioi (mem_Ioi_add_iff_div hσ)
    (integrableOn_rpow_mul_exp_neg_rpow_Ioi_pos hα₂ (div_pos hk hσ) p)

/-- Right-ray power-exponential integral on $(\mu + k, \infty)$: for $\sigma > 0$,
$\alpha_2 > 0$, $k > 0$, and arbitrary $p \in \mathbb{R}$,
$\int_{\mu + k}^\infty ((x - \mu)/\sigma)^p \exp(-((x - \mu)/\sigma)^{\alpha_2})\,\mathrm{d}x =
(\sigma / \alpha_2) \Gamma((p + 1)/\alpha_2, (k / \sigma)^{\alpha_2})$. -/
theorem integral_rpow_sub_div_mul_exp_neg_rpow_Ioi {μ σ α₂ k : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (hk : 0 < k) (p : ℝ) :
    ∫ x in Ioi (μ + k), ((x - μ) / σ) ^ p * Real.exp (-((x - μ) / σ) ^ α₂) =
      (σ / α₂) * Real.upperIncompleteGamma ((p + 1) / α₂) ((k / σ) ^ α₂) := by
  rw [setIntegral_shift_scale hσ measurableSet_Ioi measurableSet_Ioi (mem_Ioi_add_iff_div hσ)
    (fun y ↦ y ^ p * Real.exp (-(y ^ α₂))),
    integral_rpow_mul_exp_neg_rpow_Ioi_nonneg hα₂ (div_pos hk hσ).le p]
  ring

/-- Left-ray integrability of $(|x - \mu|/\sigma)^p \exp(-(|x - \mu|/\sigma)^{\alpha_2})$ on
$(-\infty, \mu - k)$ for $\sigma > 0$, $\alpha_2 > 0$, $k > 0$, and arbitrary
$p \in \mathbb{R}$. -/
theorem integrableOn_abs_sub_div_rpow_mul_exp_neg_rpow_Iio {μ σ α₂ k : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (hk : 0 < k) (p : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (|x - μ| / σ) ^ p * Real.exp (-(|x - μ| / σ) ^ α₂))
      (Iio (μ - k)) := by
  refine integrableOn_reflect_two_mu (μ := μ) (L := Iio (μ - k)) (R := Ioi (μ + k))
    measurableSet_Iio measurableSet_Ioi
    (fun x ↦ ⟨fun hx ↦ by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith,
      fun hx ↦ by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith⟩) ?_
  refine (integrableOn_rpow_sub_div_mul_exp_neg_rpow_Ioi hσ hα₂ hk p).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hpos : 0 < x - μ := by linarith [mem_Ioi.mp hx]
  rw [show 2 * μ - x - μ = -(x - μ) by ring, abs_neg, abs_of_pos hpos]

/-- Left-ray power-exponential integral on $(-\infty, \mu - k)$: for $\sigma > 0$,
$\alpha_2 > 0$, $k > 0$, and arbitrary $p \in \mathbb{R}$,
$\int_{-\infty}^{\mu - k} (|x - \mu|/\sigma)^p \exp(-(|x - \mu|/\sigma)^{\alpha_2})\,\mathrm{d}x =
(\sigma / \alpha_2) \Gamma((p + 1)/\alpha_2, (k / \sigma)^{\alpha_2})$. -/
theorem integral_abs_sub_div_rpow_mul_exp_neg_rpow_Iio {μ σ α₂ k : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (hk : 0 < k) (p : ℝ) :
    ∫ x in Iio (μ - k), (|x - μ| / σ) ^ p * Real.exp (-(|x - μ| / σ) ^ α₂) =
      (σ / α₂) * Real.upperIncompleteGamma ((p + 1) / α₂) ((k / σ) ^ α₂) := by
  rw [setIntegral_reflect_two_mu μ (L := Iio (μ - k)) (R := Ioi (μ + k))
    measurableSet_Iio measurableSet_Ioi
    (fun x ↦ ⟨fun hx ↦ by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith,
      fun hx ↦ by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith⟩)]
  have hcongr : ∫ x in Ioi (μ + k),
      (|2 * μ - x - μ| / σ) ^ p * Real.exp (-(|2 * μ - x - μ| / σ) ^ α₂) =
      ∫ x in Ioi (μ + k), ((x - μ) / σ) ^ p * Real.exp (-((x - μ) / σ) ^ α₂) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hpos : 0 < x - μ := by linarith [mem_Ioi.mp hx]
    rw [show 2 * μ - x - μ = -(x - μ) by ring, abs_neg, abs_of_pos hpos]
  rw [hcongr, integral_rpow_sub_div_mul_exp_neg_rpow_Ioi hσ hα₂ hk p]

/-- Bounded right-interval integrability of
$((x - \mu)/\sigma)^p \exp(-((x - \mu)/\sigma)^{\alpha_2})$ on $(\mu, \mu + t)$ for $\sigma > 0$,
$\alpha_2 > 0$, $t \in \mathbb{R}$, and $p > -1$. -/
theorem integrableOn_rpow_sub_div_mul_exp_neg_rpow_Ioo {μ σ α₂ p : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (t : ℝ) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ ((x - μ) / σ) ^ p * Real.exp (-((x - μ) / σ) ^ α₂))
      (Ioo μ (μ + t)) :=
  integrableOn_shift_scale hσ measurableSet_Ioo measurableSet_Ioo (mem_Ioo_add_iff_div hσ)
    (integrableOn_rpow_mul_exp_neg_rpow_Ioo_pos hα₂ (t / σ) hp)

/-- Bounded right-interval power-exponential integral on $(\mu, \mu + t)$: for $\sigma > 0$,
$\alpha_2 > 0$, $t > 0$, and $p > -1$,
$\int_\mu^{\mu + t} ((x - \mu)/\sigma)^p \exp(-((x - \mu)/\sigma)^{\alpha_2})\,\mathrm{d}x =
(\sigma / \alpha_2) \gamma((p + 1)/\alpha_2, (t / \sigma)^{\alpha_2})$. -/
theorem integral_rpow_sub_div_mul_exp_neg_rpow_Ioo {μ σ α₂ t p : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (ht : 0 < t) (hp : -1 < p) :
    ∫ x in Ioo μ (μ + t), ((x - μ) / σ) ^ p * Real.exp (-((x - μ) / σ) ^ α₂) =
      (σ / α₂) * TauCeti.lowerIncompleteGamma ((p + 1) / α₂) ((t / σ) ^ α₂) := by
  rw [setIntegral_shift_scale hσ measurableSet_Ioo measurableSet_Ioo (mem_Ioo_add_iff_div hσ)
    (fun y ↦ y ^ p * Real.exp (-(y ^ α₂))),
    integral_rpow_mul_exp_neg_rpow_Ioo_pos hα₂ (div_pos ht hσ) hp]
  ring

/-- Bounded left-interval integrability of
$(|x - \mu|/\sigma)^p \exp(-(|x - \mu|/\sigma)^{\alpha_2})$ on $(\mu - k, \mu)$ for $\sigma > 0$,
$\alpha_2 > 0$, $k \in \mathbb{R}$, and $p > -1$. -/
theorem integrableOn_abs_sub_div_rpow_mul_exp_neg_rpow_Ioo_left {μ σ α₂ p : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (k : ℝ) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ (|x - μ| / σ) ^ p * Real.exp (-(|x - μ| / σ) ^ α₂))
      (Ioo (μ - k) μ) := by
  refine integrableOn_reflect_two_mu (μ := μ) (L := Ioo (μ - k) μ) (R := Ioo μ (μ + k))
    measurableSet_Ioo measurableSet_Ioo
    (fun x ↦ ⟨fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩) ?_
  refine (integrableOn_rpow_sub_div_mul_exp_neg_rpow_Ioo hσ hα₂ k hp).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioo
  have hpos : 0 < x - μ := sub_pos.mpr hx.1
  rw [show 2 * μ - x - μ = -(x - μ) by ring, abs_neg, abs_of_pos hpos]

/-- Bounded left-interval power-exponential integral on $(\mu - k, \mu)$: for $\sigma > 0$,
$\alpha_2 > 0$, $k > 0$, and $p > -1$,
$\int_{\mu - k}^\mu (|x - \mu|/\sigma)^p \exp(-(|x - \mu|/\sigma)^{\alpha_2})\,\mathrm{d}x =
(\sigma / \alpha_2) \gamma((p + 1)/\alpha_2, (k / \sigma)^{\alpha_2})$. -/
theorem integral_abs_sub_div_rpow_mul_exp_neg_rpow_Ioo_left {μ σ α₂ k p : ℝ}
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (hk : 0 < k) (hp : -1 < p) :
    ∫ x in Ioo (μ - k) μ, (|x - μ| / σ) ^ p * Real.exp (-(|x - μ| / σ) ^ α₂) =
      (σ / α₂) * TauCeti.lowerIncompleteGamma ((p + 1) / α₂) ((k / σ) ^ α₂) := by
  rw [setIntegral_reflect_two_mu μ (L := Ioo (μ - k) μ) (R := Ioo μ (μ + k))
    measurableSet_Ioo measurableSet_Ioo
    (fun x ↦ ⟨fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩)]
  have hcongr : ∫ x in Ioo μ (μ + k),
      (|2 * μ - x - μ| / σ) ^ p * Real.exp (-(|2 * μ - x - μ| / σ) ^ α₂) =
      ∫ x in Ioo μ (μ + k), ((x - μ) / σ) ^ p * Real.exp (-((x - μ) / σ) ^ α₂) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hpos : 0 < x - μ := sub_pos.mpr hx.1
    rw [show 2 * μ - x - μ = -(x - μ) by ring, abs_neg, abs_of_pos hpos]
  rw [hcongr, integral_rpow_sub_div_mul_exp_neg_rpow_Ioo hσ hα₂ hk hp]

/-! ### 3. Scaled Power-Exponential Log-Moments and Full-Line Even/Odd Lifts -/

/-- Integrability of $y^p \exp(-c y^\alpha)$ on $(0, \infty)$ for $\alpha > 0$, $c > 0$, and
$p > -1$. -/
theorem integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi {α c p : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * Real.exp (-(c * y ^ α))) (Ioi 0) :=
  integrableOn_Ioi_rpow_mul_comp_scaled_rpow hα hc
    (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos (div_pos (by linarith) hα) le_rfl)

/-- Scaled power-exponential moment on $(0, \infty)$: for $\alpha > 0$, $c > 0$, and $p > -1$,
$\int_0^\infty y^p \exp(-c y^\alpha)\,\mathrm{d}y =
\alpha^{-1} c^{-(p + 1)/\alpha} \Gamma((p + 1)/\alpha)$. -/
theorem integral_rpow_mul_exp_neg_mul_rpow_Ioi {α c p : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hp : -1 < p) :
    ∫ y in Ioi (0 : ℝ), y ^ p * Real.exp (-(c * y ^ α)) =
      (1 / α) * c ^ (-((p + 1) / α)) * Real.Gamma ((p + 1) / α) := by
  have hs : 0 < (p + 1) / α := div_pos (by linarith) hα
  rw [integral_Ioi_rpow_mul_comp_scaled_rpow hα hc p (fun u ↦ Real.exp (-u))]
  have hG : ∫ u in Ioi (0 : ℝ), u ^ ((p + 1) / α - 1) * Real.exp (-u) =
      Real.Gamma ((p + 1) / α) := by
    rw [← Real.upperIncompleteGamma_eq_integral le_rfl, Real.upperIncompleteGamma_zero_right hs]
  rw [hG]

private lemma log_eq_of_scaled_rpow {α c y : ℝ} (hα : 0 < α) (hc : 0 < c) (hy : 0 < y) :
    Real.log y = (1 / α) * (Real.log (c * y ^ α) - Real.log c) := by
  have hyα : 0 < y ^ α := Real.rpow_pos_of_pos hy α
  rw [Real.log_mul hc.ne' hyα.ne', add_sub_cancel_left, Real.log_rpow hy]
  field_simp [hα.ne']

/-- Integrability of $y^p \log y \, \exp(-c y^\alpha)$ on $(0, \infty)$ for $\alpha > 0$,
$c > 0$, and $p > -1$. -/
theorem integrableOn_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi {α c p : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * Real.log y * Real.exp (-(c * y ^ α))) (Ioi 0) := by
  set s : ℝ := (p + 1) / α
  have hs : 0 < s := div_pos (by linarith) hα
  let Φ : ℝ → ℝ := fun u ↦ (1 / α) * (Real.log u - Real.log c) * Real.exp (-u)
  have hΦ : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Φ u) (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ (1 / α) * (u ^ (s - 1) * (Real.log u * Real.exp (-u))))
        (Ioi 0) := (integrableOn_rpow_mul_log_mul_exp_neg_Ioi hs).const_mul (1 / α)
    have h2 : IntegrableOn
        (fun u : ℝ ↦ ((1 / α) * Real.log c) * (u ^ (s - 1) * Real.exp (-u))) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl).const_mul ((1 / α) * Real.log c)
    exact (IntegrableOn.sub h1 h2).congr_fun (fun u _ ↦ by dsimp [Φ]; ring) measurableSet_Ioi
  refine (integrableOn_Ioi_rpow_mul_comp_scaled_rpow hα hc hΦ).congr_fun
    (fun y hy ↦ ?_) measurableSet_Ioi
  rw [log_eq_of_scaled_rpow hα hc hy]
  dsimp [Φ]
  ring

/-- Scaled first logarithmic power-exponential moment on $(0, \infty)$: for $\alpha > 0$,
$c > 0$, and $p > -1$,
$\int_0^\infty y^p \log y \, \exp(-c y^\alpha)\,\mathrm{d}y =
\alpha^{-2} c^{-(p + 1)/\alpha} \Gamma((p + 1)/\alpha)
\bigl(\psi((p + 1)/\alpha) - \log c\bigr)$. -/
theorem integral_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi {α c p : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hp : -1 < p) :
    ∫ y in Ioi (0 : ℝ), y ^ p * Real.log y * Real.exp (-(c * y ^ α)) =
      (1 / α ^ 2) * c ^ (-((p + 1) / α)) * Real.Gamma ((p + 1) / α) *
        (Real.digamma ((p + 1) / α) - Real.log c) := by
  set s : ℝ := (p + 1) / α
  have hs : 0 < s := div_pos (by linarith) hα
  let Φ : ℝ → ℝ := fun u ↦ (1 / α) * (Real.log u - Real.log c) * Real.exp (-u)
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ p * Real.log y * Real.exp (-(c * y ^ α)) =
      ∫ y in Ioi (0 : ℝ), y ^ p * Φ (c * y ^ α) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [log_eq_of_scaled_rpow hα hc hy]; dsimp [Φ]; ring
  rw [hcongr, integral_Ioi_rpow_mul_comp_scaled_rpow hα hc p Φ]
  have hsplit : (fun u : ℝ ↦ u ^ (s - 1) * Φ u) = fun u : ℝ ↦
      (1 / α) * (u ^ (s - 1) * (Real.log u * Real.exp (-u))) -
        ((1 / α) * Real.log c) * (u ^ (s - 1) * Real.exp (-u)) := by
    ext u; dsimp [Φ]; ring
  have hint1 := (integrableOn_rpow_mul_log_mul_exp_neg_Ioi hs).const_mul (1 / α)
  have hint0 := (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl).const_mul
    ((1 / α) * Real.log c)
  have hG0 : ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-u) = Real.Gamma s := by
    rw [← Real.upperIncompleteGamma_eq_integral le_rfl, Real.upperIncompleteGamma_zero_right hs]
  rw [hsplit, integral_sub hint1 hint0, integral_const_mul, integral_const_mul,
    integral_rpow_mul_log_mul_exp_neg_Ioi hs, hG0]
  ring

/-- Integrability of $y^p (\log y)^2 \exp(-c y^\alpha)$ on $(0, \infty)$ for $\alpha > 0$,
$c > 0$, and $p > -1$. -/
theorem integrableOn_rpow_mul_log_sq_mul_exp_neg_mul_rpow_Ioi {α c p : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * Real.log y ^ 2 * Real.exp (-(c * y ^ α))) (Ioi 0) := by
  set s : ℝ := (p + 1) / α
  have hs : 0 < s := div_pos (by linarith) hα
  let Φ : ℝ → ℝ := fun u ↦ (1 / α ^ 2) * (Real.log u - Real.log c) ^ 2 * Real.exp (-u)
  have hΦ : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Φ u) (Ioi 0) := by
    have h2 : IntegrableOn
        (fun u : ℝ ↦ (1 / α ^ 2) * (u ^ (s - 1) * (Real.log u ^ 2 * Real.exp (-u)))) (Ioi 0) :=
      (integrableOn_rpow_mul_log_sq_mul_exp_neg_Ioi hs).const_mul (1 / α ^ 2)
    have h1 : IntegrableOn
        (fun u : ℝ ↦ (2 * (1 / α ^ 2) * Real.log c) * (u ^ (s - 1) * (Real.log u * Real.exp (-u))))
        (Ioi 0) :=
      (integrableOn_rpow_mul_log_mul_exp_neg_Ioi hs).const_mul (2 * (1 / α ^ 2) * Real.log c)
    have h0 : IntegrableOn
        (fun u : ℝ ↦ ((1 / α ^ 2) * Real.log c ^ 2) * (u ^ (s - 1) * Real.exp (-u))) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl).const_mul
        ((1 / α ^ 2) * Real.log c ^ 2)
    exact (IntegrableOn.add (IntegrableOn.sub h2 h1) h0).congr_fun
      (fun u _ ↦ by dsimp [Φ]; ring) measurableSet_Ioi
  refine (integrableOn_Ioi_rpow_mul_comp_scaled_rpow hα hc hΦ).congr_fun
    (fun y hy ↦ ?_) measurableSet_Ioi
  rw [log_eq_of_scaled_rpow hα hc hy]
  dsimp [Φ]
  ring

/-- Scaled second logarithmic power-exponential moment on $(0, \infty)$: for $\alpha > 0$,
$c > 0$, and $p > -1$,
$\int_0^\infty y^p (\log y)^2 \exp(-c y^\alpha)\,\mathrm{d}y =
\alpha^{-3} c^{-(p + 1)/\alpha} \Gamma((p + 1)/\alpha)
\bigl((\psi((p + 1)/\alpha) - \log c)^2 + \psi^{(1)}((p + 1)/\alpha)\bigr)$. -/
theorem integral_rpow_mul_log_sq_mul_exp_neg_mul_rpow_Ioi {α c p : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hp : -1 < p) :
    ∫ y in Ioi (0 : ℝ), y ^ p * Real.log y ^ 2 * Real.exp (-(c * y ^ α)) =
      (1 / α ^ 3) * c ^ (-((p + 1) / α)) * Real.Gamma ((p + 1) / α) *
        ((Real.digamma ((p + 1) / α) - Real.log c) ^ 2 + Real.polygamma 1 ((p + 1) / α)) := by
  set s : ℝ := (p + 1) / α
  have hs : 0 < s := div_pos (by linarith) hα
  let Φ : ℝ → ℝ := fun u ↦ (1 / α ^ 2) * (Real.log u - Real.log c) ^ 2 * Real.exp (-u)
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ p * Real.log y ^ 2 * Real.exp (-(c * y ^ α)) =
      ∫ y in Ioi (0 : ℝ), y ^ p * Φ (c * y ^ α) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [log_eq_of_scaled_rpow hα hc hy]; dsimp [Φ]; ring
  rw [hcongr, integral_Ioi_rpow_mul_comp_scaled_rpow hα hc p Φ]
  have hsplit : (fun u : ℝ ↦ u ^ (s - 1) * Φ u) = fun u : ℝ ↦
      ((1 / α ^ 2) * (u ^ (s - 1) * (Real.log u ^ 2 * Real.exp (-u))) -
        (2 * (1 / α ^ 2) * Real.log c) * (u ^ (s - 1) * (Real.log u * Real.exp (-u)))) +
        ((1 / α ^ 2) * Real.log c ^ 2) * (u ^ (s - 1) * Real.exp (-u)) := by
    ext u; dsimp [Φ]; ring
  have hint2 : IntegrableOn
      (fun u : ℝ ↦ (1 / α ^ 2) * (u ^ (s - 1) * (Real.log u ^ 2 * Real.exp (-u)))) (Ioi 0) :=
    (integrableOn_rpow_mul_log_sq_mul_exp_neg_Ioi hs).const_mul (1 / α ^ 2)
  have hint1 : IntegrableOn
      (fun u : ℝ ↦ (2 * (1 / α ^ 2) * Real.log c) * (u ^ (s - 1) * (Real.log u * Real.exp (-u))))
      (Ioi 0) :=
    (integrableOn_rpow_mul_log_mul_exp_neg_Ioi hs).const_mul (2 * (1 / α ^ 2) * Real.log c)
  have hint0 : IntegrableOn
      (fun u : ℝ ↦ ((1 / α ^ 2) * Real.log c ^ 2) * (u ^ (s - 1) * Real.exp (-u))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl).const_mul
      ((1 / α ^ 2) * Real.log c ^ 2)
  have hint21 : IntegrableOn
      (fun u : ℝ ↦ (1 / α ^ 2) * (u ^ (s - 1) * (Real.log u ^ 2 * Real.exp (-u))) -
        (2 * (1 / α ^ 2) * Real.log c) * (u ^ (s - 1) * (Real.log u * Real.exp (-u)))) (Ioi 0) :=
    hint2.sub hint1
  have hG0 : ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-u) = Real.Gamma s := by
    rw [← Real.upperIncompleteGamma_eq_integral le_rfl, Real.upperIncompleteGamma_zero_right hs]
  rw [hsplit, integral_add hint21 hint0, integral_sub hint2 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_rpow_mul_log_sq_mul_exp_neg_Ioi hs, integral_rpow_mul_log_mul_exp_neg_Ioi hs, hG0]
  ring

private lemma ae_ne_const (μ : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ μ := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬x ≠ μ} = ({μ} : Set ℝ) := by ext x; simp
  rw [hset]
  exact measure_singleton μ

private lemma integrable_comp_abs_sub_div {μ σ : ℝ} (hσ : 0 < σ) {H : ℝ → ℝ}
    (hH : IntegrableOn H (Ioi 0)) :
    Integrable (fun x : ℝ ↦ H (|x - μ| / σ)) := by
  have hneg : IntegrableOn (fun w : ℝ ↦ H |w|) (Iio 0) := by
    refine integrableOn_reflect_two_mu (μ := 0) (L := Iio 0) (R := Ioi 0)
      measurableSet_Iio measurableSet_Ioi
      (fun w ↦ ⟨fun hw ↦ by simp only [mem_Iio, mem_Ioi] at hw ⊢; linarith,
        fun hw ↦ by simp only [mem_Iio, mem_Ioi] at hw ⊢; linarith⟩) ?_
    exact hH.congr_fun (fun u hu ↦ by simp [abs_of_pos hu]) measurableSet_Ioi
  have hpos : IntegrableOn (fun w : ℝ ↦ H |w|) (Ioi 0) :=
    hH.congr_fun (fun u hu ↦ by simp [abs_of_pos hu]) measurableSet_Ioi
  have hic : IntegrableOn (fun w : ℝ ↦ H |w|) (Iic 0) :=
    (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp hneg
  have huniv : Integrable (fun w : ℝ ↦ H |w|) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hic.union hpos
  have hdiv : Integrable (fun z : ℝ ↦ H (|z| / σ)) := by
    simpa only [abs_div, abs_of_pos hσ] using huniv.comp_div hσ.ne'
  exact hdiv.comp_sub_right μ

/-- Full-line integrability of an integrand agreeing away from $x = \mu$ with $H(|x - \mu|/\sigma)$
for an `IntegrableOn` function $H$ on $(0, \infty)$. -/
theorem integrable_of_ae_eq_abs_sub_div {μ σ : ℝ} (hσ : 0 < σ) {G H : ℝ → ℝ}
    (hH : IntegrableOn H (Ioi 0)) (hG : ∀ x : ℝ, x ≠ μ → G x = H (|x - μ| / σ)) :
    Integrable G :=
  (integrable_comp_abs_sub_div hσ hH).congr
    ((ae_ne_const μ).mono fun x hx ↦ (hG x hx).symm)

/-- Full-line integral evaluation of an integrand agreeing away from $x = \mu$ with
$H(|x - \mu|/\sigma)$: for $\sigma > 0$,
$\int_{-\infty}^\infty G(x)\,\mathrm{d}x = 2\sigma \int_0^\infty H(y)\,\mathrm{d}y$. -/
theorem integral_of_ae_eq_abs_sub_div {μ σ : ℝ} (hσ : 0 < σ) {G H : ℝ → ℝ}
    (hG : ∀ x : ℝ, x ≠ μ → G x = H (|x - μ| / σ)) :
    ∫ x : ℝ, G x = 2 * σ * ∫ y in Ioi (0 : ℝ), H y := by
  have hae : G =ᵐ[volume] fun x : ℝ ↦ H (|x - μ| / σ) :=
    (ae_ne_const μ).mono fun x hx ↦ hG x hx
  rw [integral_congr_ae hae, integral_sub_right_eq_self (fun z : ℝ ↦ H (|z| / σ)) μ]
  have hdiv : (fun z : ℝ ↦ H (|z| / σ)) = fun z : ℝ ↦ H |z / σ| := by
    ext z; rw [abs_div, abs_of_pos hσ]
  rw [hdiv, Measure.integral_comp_div (fun w : ℝ ↦ H |w|) σ, abs_of_pos hσ, smul_eq_mul,
    integral_comp_abs]
  ring

private lemma measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  obtain h | h | h := Real.sign_apply_eq r <;> simp [h]

/-- Full-line integrability of a signed integrand agreeing away from $x = \mu$ with
$K(|x - \mu|/\sigma)\,\mathrm{sign}(x - \mu)$ for an `IntegrableOn` function $K$ on
$(0, \infty)$. -/
theorem integrable_of_ae_eq_abs_sub_div_mul_sign {μ σ : ℝ} (hσ : 0 < σ) {G K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0))
    (hG : ∀ x : ℝ, x ≠ μ → G x = K (|x - μ| / σ) * Real.sign (x - μ)) :
    Integrable G := by
  have heven : Integrable (fun x : ℝ ↦ K (|x - μ| / σ)) := integrable_comp_abs_sub_div hσ hK
  have hmeas_sign : AEStronglyMeasurable (fun x : ℝ ↦ Real.sign (x - μ)) volume :=
    (measurable_real_sign.comp (measurable_id.sub_const μ)).aestronglyMeasurable
  have hprod : Integrable (fun x : ℝ ↦ K (|x - μ| / σ) * Real.sign (x - μ)) := by
    refine heven.mono (heven.aestronglyMeasurable.mul hmeas_sign)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_real_sign_le_one (x - μ))
  exact hprod.congr ((ae_ne_const μ).mono fun x hx ↦ (hG x hx).symm)

/-- Vanishing of the full-line integral of any function antisymmetric under reflection
$x \mapsto 2\mu - x$ around $\mu$. -/
theorem integral_eq_zero_of_odd_two_mu {μ : ℝ} {G : ℝ → ℝ}
    (hodd : ∀ x : ℝ, G (2 * μ - x) = -G x) :
    ∫ x : ℝ, G x = 0 := by
  have hrefl : ∫ x : ℝ, G (2 * μ - x) = ∫ x : ℝ, G x := integral_sub_left_eq_self G volume (2 * μ)
  simp_rw [hodd, integral_neg] at hrefl
  linarith

end PowerExpChangeOfVariables

end Papers.arxiv_2102_03262

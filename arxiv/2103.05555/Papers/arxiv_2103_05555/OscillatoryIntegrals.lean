module

/- Source paper attribution (adapted work):
Title: $L^p$ maximal estimates for quadratic Weyl sums
Authors: Roger Baker
Source: arXiv:2103.05555 (v1), https://arxiv.org/abs/2103.05555
Copyright: Copyright (c) 2021 Roger Baker
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2103_05555.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Quadratic Oscillatory Integral Estimates (`arXiv:2103.05555v1`)

This module formalizes the quadratic Fresnel-type asymptotic formula and the van der Corput upper
and lower bounds for `Papers.arxiv_2103_05555.quadOscIntegral`:

- `Papers.arxiv_2103_05555.integral_stdExp_sq_eq`: asymptotic evaluation of $\int_{-Y}^Y
  e(x^2)\,dx$ with
  main term $(1 + i)/2$ and error bounded by $\frac{7}{12 Y}$ for $Y > 0$.
- `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq`: rescaled asymptotic evaluation of
  $\int_{-X}^X e(A\gamma^2)\,d\gamma$ with main term $(1 + i)/(2\sqrt{A})$ and error bounded by
  $\frac{7}{12 A X}$ for $A, X > 0$.
- `Papers.arxiv_2103_05555.norm_quadOscIntegral_le`: uniform van der Corput decay bound
  $|I(\beta_1, \beta_2)| \le 8 N (1 + |\beta_1| N + |\beta_2| N^2)^{-1/2}$.
- `Papers.arxiv_2103_05555.norm_quadOscIntegral_sub_sq_ge`: lower bound $|I(\beta_1, -\beta_1/N)|
  \ge N / 11$
  for $N \ge 1$ and $15/N \le \beta_1 \le 16/N$.

## Main declarations

- `Papers.arxiv_2103_05555.integral_stdExp_sq_eq`,
  `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq`,
  `Papers.arxiv_2103_05555.norm_quadOscIntegral_le`,
  `Papers.arxiv_2103_05555.norm_quadOscIntegral_sub_sq_ge`.

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`):
  - Lemma 4 (`main.tex:224-249`, repaired): `Papers.arxiv_2103_05555.integral_stdExp_sq_eq`,
    `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq`.
  - Lemma 5 (`main.tex:251-258`): `Papers.arxiv_2103_05555.norm_quadOscIntegral_le`.
  - Section 4, Eq. (1.6) (`main.tex:173, 418-427`):
    `Papers.arxiv_2103_05555.norm_quadOscIntegral_sub_sq_ge`.

## Formalization Notes

- In Lemma 4 (`main.tex:224-229`, `arXiv:2103.05555v1`), the main term of
  $\int_{-X}^X e(A\gamma^2)\,d\gamma$ is stated as $1/(2\sqrt{A})$ instead of
  $(1+i)/(2\sqrt{A})$, because doubling $\int_0^Y e(x^2)\,dx$ adds two copies of $e(1/8)$ rather
  than $e(1/8) + e(-1/8)$. The error constant $7/12$ remains valid, and the Section 4 lower bound
  Eq. (1.6) continues to hold because $|(1+i)/2| = 1/\sqrt{2} > 1/2$.
-/

public section

namespace Papers.arxiv_2103_05555

/-! ### Fresnel asymptotic via Fubini and Gaussian tail bounds -/

private noncomputable def sectorF (θ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) *
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ)))

private noncomputable def sectorG (θ r : ℝ) : ℂ :=
  Complex.I * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ)))

private noncomputable def sectorH (θ r : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
    (1 + 4 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ))) *
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ)))

private lemma hasDerivAt_ofReal_mul_I_exp (c : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
    simpa only [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  simpa only [mul_comm (Complex.exp _) c] using h1.cexp

private lemma hasDerivAt_sectorF (θ r : ℝ) :
    HasDerivAt (fun t ↦ sectorF t r) (sectorH θ r) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ :=
    hasDerivAt_ofReal_mul_I_exp Complex.I θ
  have h2a : HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Complex.I * (t : ℂ)))
      (2 * Complex.I * Complex.exp (2 * Complex.I * (θ : ℂ))) θ :=
    hasDerivAt_ofReal_mul_I_exp (2 * Complex.I) θ
  have h2b : HasDerivAt
      (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 *
        Complex.exp (2 * Complex.I * (t : ℂ)))
      (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 *
        (2 * Complex.I * Complex.exp (2 * Complex.I * (θ : ℂ))))
      θ := h2a.const_mul _
  have h2 := h2b.cexp
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [sectorH]
  ring_nf

private lemma hasDerivAt_sectorG (θ r : ℝ) :
    HasDerivAt (fun t ↦ sectorG θ t) (sectorH θ r) r := by
  have hr : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r :=
    (Complex.ofRealCLM.hasDerivAt (x := r)).congr_deriv (by simp)
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      (Complex.I * 1 * Complex.exp (Complex.I * (θ : ℂ))) r :=
    (hr.const_mul Complex.I).mul_const _
  have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (r : ℂ) ^ (2 - 1) * 1) r :=
    hr.pow 2
  have h2a : HasDerivAt
      (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) ^ 2 *
        Complex.exp (2 * Complex.I * (θ : ℂ)))
      (2 * (Real.pi : ℂ) * Complex.I * (2 * (r : ℂ) ^ 1 * 1) *
        Complex.exp (2 * Complex.I * (θ : ℂ)))
      r := ((hsq.const_mul (2 * (Real.pi : ℂ) * Complex.I)).mul_const _)
  have h2 := h2a.cexp
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [sectorH]
  ring

private lemma sectorF_pi_div_four (r : ℝ) :
    sectorF (Real.pi / 4) r =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * (Real.exp (-(2 * Real.pi) * r ^ 2) : ℂ) := by
  have hexp1 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
      push_cast; rfl
    have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
      push_cast; rfl
    rw [hcos, hsin]
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    field_simp [hsq2]
    linear_combination (1 + Complex.I) * hsq
  have hexp2 : Complex.exp (2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [show (2 : ℂ) * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 * Complex.I =
      ((-(2 * Real.pi) * r ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * (r : ℂ) ^ 2 * Complex.I_sq
  dsimp [sectorF]
  rw [hexp1, hexp2, harg, Complex.ofReal_exp]

private lemma sectorF_zero (r : ℝ) : sectorF 0 r = CircleMethod.stdExp (r ^ 2) := by
  simp [sectorF, CircleMethod.stdExp_def]

private lemma integral_stdExp_sq_zero_to (Y : ℝ) :
    ∫ x in (0 : ℝ)..Y, CircleMethod.stdExp (x ^ 2) =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) *
          ((∫ r in (0 : ℝ)..Y, Real.exp (-(2 * Real.pi) * r ^ 2) : ℝ) : ℂ) -
        ∫ θ in (0 : ℝ)..(Real.pi / 4), sectorG θ Y := by
  have hH_cont : Continuous (Function.uncurry sectorH) := by
    change Continuous fun p : ℝ × ℝ ↦ sectorH p.1 p.2
    dsimp [sectorH]
    fun_prop
  have hH_int : MeasureTheory.IntegrableOn (Function.uncurry sectorH)
      (Set.uIoc 0 (Real.pi / 4) ×ˢ Set.uIoc 0 Y) :=
    (hH_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hH_int
  have hL : ∫ θ in (0 : ℝ)..(Real.pi / 4), ∫ r in (0 : ℝ)..Y, sectorH θ r =
      ∫ θ in (0 : ℝ)..(Real.pi / 4), sectorG θ Y := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hint : IntervalIntegrable (fun r ↦ sectorH θ r) MeasureTheory.volume 0 Y :=
      (Continuous.comp hH_cont (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Y
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_sectorG θ r) hint
    simpa [sectorG] using hftc
  have hR : ∫ r in (0 : ℝ)..Y, ∫ θ in (0 : ℝ)..(Real.pi / 4), sectorH θ r =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) *
          ((∫ r in (0 : ℝ)..Y, Real.exp (-(2 * Real.pi) * r ^ 2) : ℝ) : ℂ) -
        ∫ r in (0 : ℝ)..Y, CircleMethod.stdExp (r ^ 2) := by
    have hinner : ∫ r in (0 : ℝ)..Y, ∫ θ in (0 : ℝ)..(Real.pi / 4), sectorH θ r =
        ∫ r in (0 : ℝ)..Y, (sectorF (Real.pi / 4) r - sectorF 0 r) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hint : IntervalIntegrable (fun θ ↦ sectorH θ r) MeasureTheory.volume 0 (Real.pi / 4) :=
        (Continuous.comp hH_cont (continuous_id.prodMk continuous_const)).intervalIntegrable 0
          (Real.pi / 4)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hasDerivAt_sectorF θ r) hint
    rw [hinner]
    have hsub : ∫ r in (0 : ℝ)..Y, (sectorF (Real.pi / 4) r - sectorF 0 r) =
        (∫ r in (0 : ℝ)..Y, sectorF (Real.pi / 4) r) -
          ∫ r in (0 : ℝ)..Y, sectorF 0 r := by
      refine intervalIntegral.integral_sub ?_ ?_
      · refine Continuous.intervalIntegrable ?_ 0 Y
        change Continuous fun r ↦ sectorF (Real.pi / 4) r
        dsimp [sectorF]; fun_prop
      · refine Continuous.intervalIntegrable ?_ 0 Y
        change Continuous fun r ↦ sectorF 0 r
        dsimp [sectorF]; fun_prop
    rw [hsub]
    simp_rw [sectorF_pi_div_four, sectorF_zero]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [hL, hR] at hswap
  rw [hswap]
  ring

private lemma integral_gaussian_two_pi_Ioi :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(2 * Real.pi) * r ^ 2) = 1 / (2 * Real.sqrt 2) := by
  rw [integral_gaussian_Ioi (2 * Real.pi)]
  rw [show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div, mul_comm (Real.sqrt 2) 2]

private lemma tail_gaussian_two_pi_le {Y : ℝ} (hY : 0 < Y) :
    0 ≤ ∫ r in Set.Ioi Y, Real.exp (-(2 * Real.pi) * r ^ 2) ∧
      ∫ r in Set.Ioi Y, Real.exp (-(2 * Real.pi) * r ^ 2) ≤ 1 / (2 * Real.pi * Y) := by
  refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun r _ ↦ (Real.exp_pos _).le, ?_⟩
  have h_int_exp : MeasureTheory.IntegrableOn (fun r : ℝ ↦ Real.exp (-(2 * Real.pi) * r ^ 2))
      (Set.Ioi Y) := (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi)).integrableOn
  have h_int_inv : MeasureTheory.IntegrableOn (fun r : ℝ ↦ (1 / (2 * Real.pi)) * r ^ (-2 : ℝ))
      (Set.Ioi Y) :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hY).const_mul (1 / (2 * Real.pi))
  have h_mono : ∀ r ∈ Set.Ioi Y,
      Real.exp (-(2 * Real.pi) * r ^ 2) ≤ (1 / (2 * Real.pi)) * r ^ (-2 : ℝ) := by
    intro r hrY
    have hr : 0 < r := hY.trans hrY
    have hexp : 2 * Real.pi * r ^ 2 ≤ Real.exp (2 * Real.pi * r ^ 2) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * r ^ 2)]
    have hinv : (Real.exp (2 * Real.pi * r ^ 2))⁻¹ ≤ (2 * Real.pi * r ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hexp
    rw [neg_mul, Real.exp_neg]
    refine hinv.trans_eq ?_
    rw [Real.rpow_neg hr.le, show (r ^ (2 : ℝ)) = r ^ (2 : ℕ) from Real.rpow_two r]
    ring
  calc ∫ r in Set.Ioi Y, Real.exp (-(2 * Real.pi) * r ^ 2)
      ≤ ∫ r in Set.Ioi Y, (1 / (2 * Real.pi)) * r ^ (-2 : ℝ) :=
        MeasureTheory.setIntegral_mono_on h_int_exp h_int_inv measurableSet_Ioi h_mono
    _ = (1 / (2 * Real.pi)) * ∫ r in Set.Ioi Y, r ^ (-2 : ℝ) :=
        MeasureTheory.integral_const_mul _ _
    _ = 1 / (2 * Real.pi * Y) := by
        rw [integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hY]
        norm_num
        rw [Real.rpow_neg_one]
        ring

private lemma norm_arc_sectorG_le {Y : ℝ} (hY : 0 < Y) :
    ‖∫ θ in (0 : ℝ)..(Real.pi / 4), sectorG θ Y‖ ≤ 1 / (8 * Y) := by
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have h_pt : ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 4),
      ‖sectorG θ Y‖ ≤ Y * Real.exp (-8 * Y ^ 2 * θ) := by
    intro θ hθ
    have hre :
        (2 * (Real.pi : ℂ) * Complex.I * (Y : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ))).re =
          -(2 * Real.pi * Y ^ 2 * Real.sin (2 * θ)) := by
      have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
          (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
        rw [show (2 : ℂ) * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hfac : 2 * (Real.pi : ℂ) * Complex.I * (Y : ℂ) ^ 2 =
          ((2 * Real.pi * Y ^ 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, hfac]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hnorm : ‖sectorG θ Y‖ = Y * Real.exp (-(2 * Real.pi * Y ^ 2 * Real.sin (2 * θ))) := by
      dsimp [sectorG]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hY.le,
        show Complex.I * (θ : ℂ) = ((θ : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, hre]
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hY.le
    have hsin : 2 / Real.pi * (2 * θ) ≤ Real.sin (2 * θ) :=
      Real.mul_le_sin (by linarith [hθ.1]) (by linarith [hθ.2])
    have hmul : 2 * Real.pi * Y ^ 2 * (2 / Real.pi * (2 * θ)) ≤
        2 * Real.pi * Y ^ 2 * Real.sin (2 * θ) :=
      mul_le_mul_of_nonneg_left hsin (by positivity)
    have hleft : 2 * Real.pi * Y ^ 2 * (2 / Real.pi * (2 * θ)) = 8 * Y ^ 2 * θ := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hint_g : IntervalIntegrable (fun θ ↦ Y * Real.exp (-8 * Y ^ 2 * θ))
      MeasureTheory.volume 0 (Real.pi / 4) := by
    refine Continuous.intervalIntegrable ?_ 0 (Real.pi / 4)
    fun_prop
  have h_norm_int := intervalIntegral.norm_integral_le_of_norm_le hpi4
    (MeasureTheory.ae_of_all _ h_pt) hint_g
  refine h_norm_int.trans ?_
  have h_deriv : ∀ θ, HasDerivAt (fun t : ℝ ↦ -(8 * Y)⁻¹ * Real.exp (-8 * Y ^ 2 * t))
      (Y * Real.exp (-8 * Y ^ 2 * θ)) θ := fun θ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -8 * Y ^ 2 * t) (-8 * Y ^ 2) θ := by
      simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (-8 * Y ^ 2)
    convert (hlin.exp).const_mul (-(8 * Y)⁻¹) using 1
    field_simp [hY.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ h_deriv θ) hint_g]
  simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  have hexp_pos : 0 < (8 * Y)⁻¹ * Real.exp (-8 * Y ^ 2 * (Real.pi / 4)) := by positivity
  linarith [show (8 * Y)⁻¹ = 1 / (8 * Y) from (one_div (8 * Y)).symm]

private lemma norm_one_add_I_div_sqrt_two :
    ‖(1 + Complex.I) / (Real.sqrt 2 : ℂ)‖ = 1 := by
  have h1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    congr 1
    simpa using (Complex.normSq_add_mul_I 1 1).trans (by norm_num)
  rw [norm_div, h1I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    div_self (Real.sqrt_ne_zero'.mpr two_pos)]

/-- Asymptotic evaluation of $\int_{-Y}^Y e(x^2)\,dx$ with main term $(1 + i)/2$ and error
bounded by $7/(12 Y)$ for $Y > 0$. -/
theorem integral_stdExp_sq_eq {Y : ℝ} (hY : 0 < Y) :
    ∃ lam : ℂ, ‖lam‖ ≤ 7 / 12 ∧
      ∫ x in (-Y)..Y, CircleMethod.stdExp (x ^ 2) = (1 + Complex.I) / 2 + lam / (Y : ℂ) := by
  have h_even : ∫ x in (-Y)..Y, CircleMethod.stdExp (x ^ 2) =
      2 * ∫ x in (0 : ℝ)..Y, CircleMethod.stdExp (x ^ 2) := by
    have hcont : Continuous fun x : ℝ ↦ CircleMethod.stdExp (x ^ 2) := by fun_prop
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Y) 0 (μ := MeasureTheory.volume))
      (hcont.intervalIntegrable 0 Y (μ := MeasureTheory.volume))).symm
    have hneg : ∫ x in (-Y)..0, CircleMethod.stdExp (x ^ 2) =
        ∫ x in (0 : ℝ)..Y, CircleMethod.stdExp (x ^ 2) := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Y)
        (fun x ↦ CircleMethod.stdExp (x ^ 2))
      simp only [neg_zero, neg_sq] at hc
      exact hc.symm
    rw [hsplit, hneg, two_mul]
  let f : ℝ → ℝ := fun r ↦ Real.exp (-(2 * Real.pi) * r ^ 2)
  have hf_int0 : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi)).integrableOn
  have hf_intY : MeasureTheory.IntegrableOn f (Set.Ioi Y) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi)).integrableOn
  have hgauss_split := intervalIntegral.integral_interval_add_Ioi hf_int0 hf_intY
  have hgauss_eq : ∫ r in (0 : ℝ)..Y, f r =
      1 / (2 * Real.sqrt 2) - ∫ r in Set.Ioi Y, f r := by
    have h0 : ∫ r in Set.Ioi (0 : ℝ), f r = 1 / (2 * Real.sqrt 2) :=
      integral_gaussian_two_pi_Ioi
    linarith [hgauss_split]
  let c : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hc_norm : ‖c‖ = 1 := norm_one_add_I_div_sqrt_two
  have hc_main : c * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) = (1 + Complex.I) / 4 := by
    dsimp [c]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    push_cast
    rw [div_mul_div_comm, mul_comm 2 (Real.sqrt 2 : ℂ), ← mul_assoc, hsq]
    ring
  let err0 : ℂ := -c * ((∫ r in Set.Ioi Y, f r : ℝ) : ℂ) -
    ∫ θ in (0 : ℝ)..(Real.pi / 4), sectorG θ Y
  have hI0 : ∫ x in (0 : ℝ)..Y, CircleMethod.stdExp (x ^ 2) =
      (1 + Complex.I) / 4 + err0 := by
    rw [integral_stdExp_sq_zero_to Y]
    change c * ((∫ r in (0 : ℝ)..Y, f r : ℝ) : ℂ) - _ = _
    rw [hgauss_eq, Complex.ofReal_sub, mul_sub, hc_main]
    dsimp [err0]
    ring
  let lam : ℂ := (Y : ℂ) * (2 * err0)
  have h_eq : ∫ x in (-Y)..Y, CircleMethod.stdExp (x ^ 2) =
      (1 + Complex.I) / 2 + lam / (Y : ℂ) := by
    rw [h_even, hI0]
    have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    dsimp [lam]
    field_simp [hYC]
    ring
  obtain ⟨htail_nonneg, htail_le⟩ := tail_gaussian_two_pi_le hY
  have harc_le := norm_arc_sectorG_le hY
  have herr0_le : ‖err0‖ ≤ 1 / (2 * Real.pi * Y) + 1 / (8 * Y) := by
    dsimp [err0]
    refine (norm_sub_le _ _).trans (add_le_add ?_ harc_le)
    rw [norm_mul, norm_neg, hc_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg htail_nonneg]
    exact htail_le
  have hlam_le : ‖lam‖ ≤ 7 / 12 := by
    dsimp [lam]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : Y * (2 * ‖err0‖) ≤ Y * (2 * (1 / (2 * Real.pi * Y) + 1 / (8 * Y))) := by
      gcongr
    have h2 : Y * (2 * (1 / (2 * Real.pi * Y) + 1 / (8 * Y))) = 1 / Real.pi + 1 / 4 := by
      field_simp [hY.ne', Real.pi_ne_zero]; ring
    have hpi : 1 / Real.pi ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
    linarith
  exact ⟨lam, hlam_le, h_eq⟩

/-- Rescaled asymptotic evaluation of $\int_{-X}^X e(A\gamma^2)\,d\gamma$ with main term
$(1 + i)/(2\sqrt{A})$ and error bounded by $7/(12 A X)$ for $A, X > 0$. -/
theorem integral_stdExp_mul_sq_eq {A X : ℝ} (hA : 0 < A) (hX : 0 < X) :
    ∃ lam : ℂ, ‖lam‖ ≤ 7 / 12 ∧
      ∫ γ in (-X)..X, CircleMethod.stdExp (A * γ ^ 2) =
        (1 + Complex.I) / (2 * (Real.sqrt A : ℂ)) + lam / ((A : ℂ) * (X : ℂ)) := by
  have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hY_pos : 0 < Real.sqrt A * X := mul_pos hsqA_pos hX
  obtain ⟨lam, hlam, hsq⟩ := integral_stdExp_sq_eq hY_pos
  have hcongr : ∫ γ in (-X)..X, CircleMethod.stdExp (A * γ ^ 2) =
      ∫ γ in (-X)..X, CircleMethod.stdExp ((Real.sqrt A * γ) ^ 2) := by
    refine intervalIntegral.integral_congr fun γ _ ↦ ?_
    congr 1
    rw [mul_pow, Real.sq_sqrt hA.le]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := -X) (b := X)
    (fun x : ℝ ↦ CircleMethod.stdExp (x ^ 2)) hsqA_pos.ne'
  rw [mul_neg] at hcomp
  rw [hcongr, hcomp, Complex.real_smul, Complex.ofReal_inv, hsq]
  refine ⟨lam, hlam, ?_⟩
  have hsqAC : (Real.sqrt A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqA_pos.ne'
  have hXC : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hsq_eq : (Real.sqrt A : ℂ) * (Real.sqrt A : ℂ) = (A : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hA.le]
  push_cast
  rw [← hsq_eq]
  field_simp [hsqAC, hXC]

/-! ### Van der Corput upper bound for `Papers.arxiv_2103_05555.quadOscIntegral` -/

private lemma abs_inv_sub_inv_le_of_same_sign {u v L : ℝ} (hL : 0 < L)
    (hu : L ≤ |u|) (hv : L ≤ |v|) (hsgn : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0)) :
    |u⁻¹ - v⁻¹| ≤ 1 / L := by
  rcases hsgn with ⟨hu_pos, hv_pos⟩ | ⟨hu_neg, hv_neg⟩
  · have hu' : L ≤ u := (abs_of_pos hu_pos) ▸ hu
    have hv' : L ≤ v := (abs_of_pos hv_pos) ▸ hv
    have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
    have hv_inv_pos : 0 < v⁻¹ := inv_pos.mpr hv_pos
    have hu_inv_le : u⁻¹ ≤ 1 / L := (one_div L).symm ▸ inv_anti₀ hL hu'
    have hv_inv_le : v⁻¹ ≤ 1 / L := (one_div L).symm ▸ inv_anti₀ hL hv'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hu' : L ≤ -u := (abs_of_neg hu_neg) ▸ hu
    have hv' : L ≤ -v := (abs_of_neg hv_neg) ▸ hv
    have hu_inv_pos : 0 < (-u)⁻¹ := inv_pos.mpr (neg_pos.mpr hu_neg)
    have hv_inv_pos : 0 < (-v)⁻¹ := inv_pos.mpr (neg_pos.mpr hv_neg)
    have hu_inv_le : (-u)⁻¹ ≤ 1 / L := (one_div L).symm ▸ inv_anti₀ hL hu'
    have hv_inv_le : (-v)⁻¹ ≤ 1 / L := (one_div L).symm ▸ inv_anti₀ hL hv'
    rw [show |u⁻¹ - v⁻¹| = |(-v)⁻¹ - (-u)⁻¹| by simp [inv_neg]; ring_nf]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma deriv_same_sign_of_abs_ge {a b L β₁ β₂ : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hderiv : ∀ γ ∈ Set.Icc a b, L ≤ |β₁ + 2 * β₂ * γ|) :
    (0 < β₁ + 2 * β₂ * a ∧ 0 < β₁ + 2 * β₂ * b) ∨
      (β₁ + 2 * β₂ * a < 0 ∧ β₁ + 2 * β₂ * b < 0) := by
  let φ' : ℝ → ℝ := fun γ ↦ β₁ + 2 * β₂ * γ
  have hcont : ContinuousOn φ' (Set.Icc a b) := (by fun_prop : Continuous φ').continuousOn
  have ha_ne : φ' a ≠ 0 := fun h ↦ by
    have := hderiv a (Set.left_mem_Icc.mpr hab)
    rw [show β₁ + 2 * β₂ * a = φ' a from rfl, h, abs_zero] at this
    linarith
  have hb_ne : φ' b ≠ 0 := fun h ↦ by
    have := hderiv b (Set.right_mem_Icc.mpr hab)
    rw [show β₁ + 2 * β₂ * b = φ' b from rfl, h, abs_zero] at this
    linarith
  rcases ha_ne.lt_or_gt with ha_neg | ha_pos <;> rcases hb_ne.lt_or_gt with hb_neg | hb_pos
  · exact Or.inr ⟨ha_neg, hb_neg⟩
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hcont ⟨ha_neg.le, hb_pos.le⟩
    have := hderiv c hc
    rw [show β₁ + 2 * β₂ * c = φ' c from rfl, hfc, abs_zero] at this
    linarith
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab hcont ⟨hb_neg.le, ha_pos.le⟩
    have := hderiv c hc
    rw [show β₁ + 2 * β₂ * c = φ' c from rfl, hfc, abs_zero] at this
    linarith
  · exact Or.inl ⟨ha_pos, hb_pos⟩

private lemma norm_integral_stdExp_quad_le_of_deriv_ge {a b L β₁ β₂ : ℝ} (hab : a ≤ b)
    (hL : 0 < L) (hderiv : ∀ γ ∈ Set.Icc a b, L ≤ |β₁ + 2 * β₂ * γ|) :
    ‖∫ γ in a..b, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖ ≤ 1 / L := by
  let φ : ℝ → ℝ := fun γ ↦ β₁ * γ + β₂ * γ ^ 2
  let φ' : ℝ → ℝ := fun γ ↦ β₁ + 2 * β₂ * γ
  have hφ'_ne : ∀ γ ∈ Set.Icc a b, φ' γ ≠ 0 := fun γ hγ h0 ↦ by
    have := hderiv γ hγ
    rw [show β₁ + 2 * β₂ * γ = φ' γ from rfl, h0, abs_zero] at this
    linarith
  let F : ℝ → ℂ := fun γ ↦
    CircleMethod.stdExp (φ γ) / (2 * (Real.pi : ℂ) * Complex.I * (φ' γ : ℂ))
  let G : ℝ → ℂ := fun γ ↦
    -((β₂ : ℂ) / ((Real.pi : ℂ) * Complex.I * (φ' γ : ℂ) ^ 2)) * CircleMethod.stdExp (φ γ)
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun γ hγ ↦ ?_
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpiC) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (hφ'_ne γ hγ))
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    refine ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.div continuousOn_const (by fun_prop)
      fun γ hγ ↦ ?_)) (by fun_prop)
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hφ'_ne γ hγ)))
  have hF_deriv : ∀ γ ∈ Set.Ioo a b, HasDerivAt F (G γ + CircleMethod.stdExp (φ γ)) γ := by
    intro γ hγ
    have hγ_ne : φ' γ ≠ 0 := hφ'_ne γ (Set.Ioo_subset_Icc_self hγ)
    have hγC_ne : (φ' γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_ne
    have hφ_deriv : HasDerivAt φ (φ' γ) γ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ β₁ * t) (β₁ * 1) γ := (hasDerivAt_id γ).const_mul β₁
      have h2 : HasDerivAt (fun t : ℝ ↦ β₂ * t ^ 2) (β₂ * (2 * γ ^ (2 - 1) * 1)) γ :=
        ((hasDerivAt_id γ).pow 2).const_mul β₂
      convert h1.add h2 using 1
      dsimp [φ']; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp (φ t))
        ((φ' γ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp (φ γ))) γ := by
      simpa only [Function.comp_def, Complex.real_smul] using
        (CircleMethod.hasDerivAt_stdExp (φ γ)).scomp γ hφ_deriv
    have hφ'C : HasDerivAt (fun t : ℝ ↦ (φ' t : ℂ)) (2 * (β₂ : ℂ)) γ := by
      have hreal : HasDerivAt φ' (2 * β₂) γ := by
        simpa only [zero_add, mul_one] using
          ((hasDerivAt_id' γ).const_mul (2 * β₂)).const_add β₁
      have hcomp := (Complex.ofRealCLM.hasDerivAt (x := φ' γ)).scomp γ hreal
      simpa only [Function.comp_def, Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one,
        mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using hcomp
    have hinv : HasDerivAt (fun t : ℝ ↦ (φ' t : ℂ)⁻¹) (-(2 * (β₂ : ℂ)) / (φ' γ : ℂ) ^ 2) γ :=
      hφ'C.inv hγC_ne
    have hmul := (hinv.mul hexp).const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)
    have hFeq : (fun y ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (((fun t ↦ (φ' t : ℂ)⁻¹) * (fun t ↦ CircleMethod.stdExp (φ t))) y)) = F := by
      ext t; dsimp [F]; ring
    rw [hFeq] at hmul
    refine hmul.congr_deriv ?_
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp [G]
    field_simp [hpiC, Complex.I_ne_zero, hγC_ne]
  have hG_int : IntervalIntegrable G MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hG_cont.integrableOn_Icc
  have hexp_int : IntervalIntegrable (fun γ ↦ CircleMethod.stdExp (φ γ))
      MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun γ ↦ CircleMethod.stdExp (φ γ)).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
    (hG_int.add hexp_int)
  rw [intervalIntegral.integral_add hG_int hexp_int] at hFTC
  have heq : ∫ γ in a..b, CircleMethod.stdExp (φ γ) = F b - F a - ∫ γ in a..b, G γ := by
    linear_combination hFTC
  have hF_bound : ∀ γ ∈ Set.Icc a b, ‖F γ‖ ≤ 1 / (2 * Real.pi * L) := fun γ hγ ↦ by
    dsimp [F]
    rw [norm_div, CircleMethod.norm_stdExp, norm_mul, norm_mul, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hmul_le : 2 * Real.pi * L ≤ 2 * Real.pi * |φ' γ| :=
      mul_le_mul_of_nonneg_left (hderiv γ hγ) (by positivity)
    exact (one_div_le_one_div_of_le (by positivity) hmul_le).trans_eq' (by ring)
  have hFb_Fa : ‖F b - F a‖ ≤ 1 / (Real.pi * L) := by
    have h1 := hF_bound b (Set.right_mem_Icc.mpr hab)
    have h2 := hF_bound a (Set.left_mem_Icc.mpr hab)
    refine (norm_sub_le _ _).trans ?_
    linarith [show 1 / (2 * Real.pi * L) + 1 / (2 * Real.pi * L) = 1 / (Real.pi * L) by ring]
  have hG_bound : ‖∫ γ in a..b, G γ‖ ≤ 1 / (2 * Real.pi * L) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hG_norm : ∀ γ ∈ Set.Icc a b, ‖G γ‖ = |β₂| / (Real.pi * (φ' γ) ^ 2) := fun γ _ ↦ by
      dsimp [G]
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one, norm_neg, norm_div, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcongr : ∫ γ in a..b, ‖G γ‖ = ∫ γ in a..b, |β₂| / (Real.pi * (φ' γ) ^ 2) := by
      refine intervalIntegral.integral_congr fun γ hγ ↦ ?_
      rw [Set.uIcc_of_le hab] at hγ
      exact hG_norm γ hγ
    rw [hcongr]
    by_cases hβ₂ : β₂ = 0
    · simp only [hβ₂, abs_zero, zero_div, intervalIntegral.integral_zero]
      positivity
    · have hsgn := deriv_same_sign_of_abs_ge hab hL hderiv
      have hinv_diff := abs_inv_sub_inv_le_of_same_sign hL
        (hderiv a (Set.left_mem_Icc.mpr hab)) (hderiv b (Set.right_mem_Icc.mpr hab)) hsgn
      let H : ℝ → ℝ := fun γ ↦ -(φ' γ)⁻¹
      have hH_cont : ContinuousOn H (Set.Icc a b) :=
        (continuousOn_inv₀.comp (by fun_prop : Continuous φ').continuousOn fun γ hγ ↦
          hφ'_ne γ hγ).neg
      have hH_deriv : ∀ γ ∈ Set.Ioo a b, HasDerivAt H (2 * β₂ / (φ' γ) ^ 2) γ := by
        intro γ hγ
        have hγ_ne : φ' γ ≠ 0 := hφ'_ne γ (Set.Ioo_subset_Icc_self hγ)
        have hreal : HasDerivAt φ' (2 * β₂) γ := by
          simpa only [zero_add, mul_one] using ((hasDerivAt_id' γ).const_mul (2 * β₂)).const_add β₁
        convert (hreal.inv hγ_ne).neg using 1
        ring
      have h_int_deriv : IntervalIntegrable (fun γ ↦ 2 * β₂ / (φ' γ) ^ 2)
          MeasureTheory.volume a b := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
        refine ContinuousOn.integrableOn_Icc (ContinuousOn.div continuousOn_const (by fun_prop)
          fun γ hγ ↦ pow_ne_zero 2 (hφ'_ne γ hγ))
      have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hH_cont hH_deriv
        h_int_deriv
      have hscale : (fun γ : ℝ ↦ |β₂| / (Real.pi * (φ' γ) ^ 2)) =
          fun γ : ℝ ↦ (|β₂| / (2 * Real.pi * β₂)) * (2 * β₂ / (φ' γ) ^ 2) := by
        ext γ
        field_simp [Real.pi_ne_zero, hβ₂]
      rw [hscale, intervalIntegral.integral_const_mul, hFTC2]
      have hcoeff : |(|β₂| / (2 * Real.pi * β₂))| = 1 / (2 * Real.pi) := by
        rw [abs_div, abs_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        field_simp [abs_ne_zero.mpr hβ₂, Real.pi_ne_zero]
      have hnonneg_int : 0 ≤ (|β₂| / (2 * Real.pi * β₂)) * (H b - H a) := by
        rw [← hFTC2, ← intervalIntegral.integral_const_mul, ← hscale]
        exact intervalIntegral.integral_nonneg hab fun γ _ ↦ by positivity
      calc (|β₂| / (2 * Real.pi * β₂)) * (H b - H a)
          = |(|β₂| / (2 * Real.pi * β₂)) * (H b - H a)| := (abs_of_nonneg hnonneg_int).symm
        _ = |(|β₂| / (2 * Real.pi * β₂))| * |H b - H a| := abs_mul _ _
        _ = (1 / (2 * Real.pi)) * |(φ' a)⁻¹ - (φ' b)⁻¹| := by
            rw [hcoeff]; congr 1; dsimp [H]; ring_nf
        _ ≤ (1 / (2 * Real.pi)) * (1 / L) :=
            mul_le_mul_of_nonneg_left hinv_diff (by positivity)
        _ = 1 / (2 * Real.pi * L) := by ring
  rw [heq]
  refine ((norm_sub_le _ _).trans (add_le_add hFb_Fa hG_bound)).trans ?_
  have hsum : 1 / (Real.pi * L) + 1 / (2 * Real.pi * L) = 3 / (2 * Real.pi * L) := by ring
  rw [hsum, div_le_div_iff₀ (by positivity) hL]
  nlinarith [Real.pi_gt_three]

private lemma norm_quadOscIntegral_le_case_small {N : ℕ} {β₁ β₂ : ℝ}
    (hM : |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2 ≤ 16) :
    ‖quadOscIntegral N β₁ β₂‖ ≤
      8 * (N : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have htriv := norm_quadOscIntegral_le_nat N β₁ β₂
  set M : ℝ := |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2
  have hM0 : 0 ≤ M := by positivity
  have h1M_pos : 0 < 1 + M := by linarith
  have hsqrt_le : Real.sqrt (1 + M) ≤ 8 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hrpow : (1 + M) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + M))⁻¹ := by
    rw [Real.rpow_neg h1M_pos.le, Real.sqrt_eq_rpow, one_div]
  rw [show 1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2 = 1 + M by ring, hrpow]
  have h1 : (1 : ℝ) ≤ 8 * (Real.sqrt (1 + M))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr h1M_pos)]
    exact hsqrt_le
  have h2 : (N : ℝ) ≤ 8 * (N : ℝ) * (Real.sqrt (1 + M))⁻¹ := by
    calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (8 * (Real.sqrt (1 + M))⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ = 8 * (N : ℝ) * (Real.sqrt (1 + M))⁻¹ := by ring
  exact htriv.trans h2

private lemma norm_quadOscIntegral_le_case_linear {N : ℕ} {β₁ β₂ : ℝ}
    (hM : 16 < |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2)
    (hdom : |β₂| * (N : ℝ) ^ 2 ≤ (1 / 4) * (|β₁| * (N : ℝ))) :
    ‖quadOscIntegral N β₁ β₂‖ ≤
      8 * (N : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  set M : ℝ := |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2
  have hM_le : M ≤ (5 / 4) * (|β₁| * (N : ℝ)) := by dsimp [M]; linarith
  have hβ₁N_gt : 64 / 5 < |β₁| * (N : ℝ) := by linarith
  have hβ₁N_pos : 0 < |β₁| * (N : ℝ) := by linarith
  have hN_pos : 0 < (N : ℝ) := by
    by_contra! hN0
    have : (N : ℝ) = 0 := le_antisymm hN0 (Nat.cast_nonneg N)
    rw [this, mul_zero] at hβ₁N_pos
    exact lt_irrefl 0 hβ₁N_pos
  have hβ₁_pos : 0 < |β₁| := by
    by_contra! h0
    have : |β₁| = 0 := le_antisymm h0 (abs_nonneg β₁)
    rw [this, zero_mul] at hβ₁N_pos
    exact lt_irrefl 0 hβ₁N_pos
  have hβ₂N_le : |β₂| * (N : ℝ) ≤ (1 / 4) * |β₁| := by
    nlinarith [show |β₂| * (N : ℝ) ^ 2 = (|β₂| * (N : ℝ)) * (N : ℝ) by ring]
  have hderiv : ∀ γ ∈ Set.Icc (0 : ℝ) (N : ℝ), |β₁| / 2 ≤ |β₁ + 2 * β₂ * γ| := by
    intro γ hγ
    have h2β₂γ : |2 * β₂ * γ| ≤ |β₁| / 2 := by
      calc |2 * β₂ * γ| = 2 * |β₂| * |γ| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ = 2 * |β₂| * γ := by rw [abs_of_nonneg hγ.1]
        _ ≤ 2 * |β₂| * (N : ℝ) := mul_le_mul_of_nonneg_left hγ.2 (by positivity)
        _ = 2 * (|β₂| * (N : ℝ)) := by ring
        _ ≤ 2 * ((1 / 4) * |β₁|) := by linarith
        _ = |β₁| / 2 := by ring
    have htri : |β₁| ≤ |β₁ + 2 * β₂ * γ| + |2 * β₂ * γ| := by
      calc |β₁| = |(β₁ + 2 * β₂ * γ) - 2 * β₂ * γ| := by ring_nf
        _ ≤ |β₁ + 2 * β₂ * γ| + |2 * β₂ * γ| := abs_sub _ _
    linarith
  have hibp := norm_integral_stdExp_quad_le_of_deriv_ge (Nat.cast_nonneg N)
    (half_pos hβ₁_pos) hderiv
  rw [show 1 / (|β₁| / 2) = 2 / |β₁| by ring, ← quadOscIntegral_def] at hibp
  have h1M_pos : 0 < 1 + M := by linarith
  have h1M_le : 1 + M ≤ 2 * (|β₁| * (N : ℝ)) := by linarith
  have h1M_sq : 1 + M ≤ 16 * (|β₁| * (N : ℝ)) ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 + M) ≤ 4 * (|β₁| * (N : ℝ)) := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith [show (4 * (|β₁| * (N : ℝ))) ^ 2 = 16 * (|β₁| * (N : ℝ)) ^ 2 by ring]
  have hrpow : (1 + M) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + M))⁻¹ := by
    rw [Real.rpow_neg h1M_pos.le, Real.sqrt_eq_rpow, one_div]
  rw [show 1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2 = 1 + M by ring, hrpow]
  refine hibp.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hβ₁_pos (Real.sqrt_pos.mpr h1M_pos)]
  linarith [show 2 * Real.sqrt (1 + M) ≤ 8 * (|β₁| * (N : ℝ)) by linarith,
    show 8 * (N : ℝ) * |β₁| = 8 * (|β₁| * (N : ℝ)) by ring]

private lemma min_max_sub_le {a b N : ℝ} (hab : a ≤ b) :
    min N (max 0 b) - min N (max 0 a) ≤ b - a := by
  have hmax : max 0 b - max 0 a ≤ b - a := by
    have h : max 0 b + a ≤ b + max 0 a := by
      rw [← max_add_add_right]
      exact max_le (by linarith [le_max_left 0 a]) (by linarith [le_max_right 0 a])
    linarith
  have hmin : min N (max 0 b) + max 0 a ≤ max 0 b + min N (max 0 a) := by
    rw [← min_add_add_right, ← min_add_add_left]
    exact min_le_min (by linarith [max_le_max (le_refl (0 : ℝ)) hab]) le_rfl
  linarith

private lemma norm_quadOscIntegral_le_case_quad {N : ℕ} {β₁ β₂ : ℝ}
    (hM : 16 < |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2)
    (hdom : (1 / 4) * (|β₁| * (N : ℝ)) < |β₂| * (N : ℝ) ^ 2) :
    ‖quadOscIntegral N β₁ β₂‖ ≤
      8 * (N : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  set M : ℝ := |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2
  have hβ₂N2_pos : 0 < |β₂| * (N : ℝ) ^ 2 := lt_of_le_of_lt (by positivity) hdom
  have hβ₂_pos : 0 < |β₂| := by
    by_contra! h0
    have : |β₂| = 0 := le_antisymm h0 (abs_nonneg β₂)
    rw [this, zero_mul] at hβ₂N2_pos
    exact lt_irrefl 0 hβ₂N2_pos
  have hβ₂_ne : β₂ ≠ 0 := abs_pos.mp hβ₂_pos
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let δ : ℝ := |β₂| ^ (-(1 / 2 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hβ₂_pos _
  have hδ_eq : δ = (Real.sqrt |β₂|)⁻¹ := by
    dsimp [δ]; rw [Real.rpow_neg (abs_nonneg β₂), Real.sqrt_eq_rpow]
  have h_inv_2β₂δ : 1 / (2 * |β₂| * δ) = δ / 2 := by
    have hsq : Real.sqrt |β₂| * Real.sqrt |β₂| = |β₂| := Real.mul_self_sqrt (abs_nonneg β₂)
    rw [hδ_eq]
    have hsq_ne : Real.sqrt |β₂| ≠ 0 := (Real.sqrt_pos.mpr hβ₂_pos).ne'
    field_simp [hsq_ne, hβ₂_pos.ne']
    linarith
  let γ₀ : ℝ := -β₁ / (2 * β₂)
  let c₁ : ℝ := min (N : ℝ) (max 0 (γ₀ - δ))
  let c₂ : ℝ := min (N : ℝ) (max 0 (γ₀ + δ))
  have hc₁_nonneg : 0 ≤ c₁ := le_min hN0 (le_max_left 0 _)
  have hc₁_le_c₂ : c₁ ≤ c₂ :=
    min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have hc₂_le_N : c₂ ≤ N := min_le_left _ _
  have hcont : Continuous fun γ : ℝ ↦ CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2) := by fun_prop
  rw [quadOscIntegral_def]
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c₁ (μ := MeasureTheory.volume))
    (hcont.intervalIntegrable c₁ N (μ := MeasureTheory.volume))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable c₁ c₂ (μ := MeasureTheory.volume))
    (hcont.intervalIntegrable c₂ N (μ := MeasureTheory.volume))).symm
  rw [hsplit1, hsplit2]
  have hderiv_eq : ∀ γ : ℝ, |β₁ + 2 * β₂ * γ| = 2 * |β₂| * |γ - γ₀| := fun γ ↦ by
    have heq : β₁ + 2 * β₂ * γ = 2 * β₂ * (γ - γ₀) := by
      dsimp [γ₀]
      field_simp [hβ₂_ne]
      ring
    rw [heq, abs_mul, abs_mul, abs_of_pos two_pos]
  have hL_pos : 0 < 2 * |β₂| * δ := by positivity
  have hleft : ‖∫ γ in (0 : ℝ)..c₁, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖ ≤ δ / 2 := by
    rcases hc₁_nonneg.eq_or_lt with hc₁_zero | hc₁_pos
    · rw [← hc₁_zero, intervalIntegral.integral_same, norm_zero]
      positivity
    · have hmax_pos : 0 < max 0 (γ₀ - δ) := lt_of_lt_of_le hc₁_pos (min_le_right _ _)
      have hmax_eq : max 0 (γ₀ - δ) = γ₀ - δ := by
        rcases le_or_gt (γ₀ - δ) 0 with h | h
        · rw [max_eq_left h] at hmax_pos; exact False.elim (lt_irrefl 0 hmax_pos)
        · exact max_eq_right h.le
      have hc₁_le : c₁ ≤ γ₀ - δ := (min_le_right _ _).trans_eq hmax_eq
      have hbd : ∀ γ ∈ Set.Icc (0 : ℝ) c₁, 2 * |β₂| * δ ≤ |β₁ + 2 * β₂ * γ| := fun γ hγ ↦ by
        rw [hderiv_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hγ_le : γ ≤ γ₀ - δ := hγ.2.trans hc₁_le
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact (norm_integral_stdExp_quad_le_of_deriv_ge hc₁_nonneg hL_pos hbd).trans_eq h_inv_2β₂δ
  have hmid : ‖∫ γ in c₁..c₂, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖ ≤ 2 * δ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₁) (b := c₂) (C := 1)
      (f := fun γ ↦ CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2))
      fun γ _ ↦ (CircleMethod.norm_stdExp _).le
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hc₁_le_c₂)] at h1
    refine h1.trans ?_
    exact (min_max_sub_le (by linarith)).trans_eq (by ring)
  have hright : ‖∫ γ in c₂..N, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖ ≤ δ / 2 := by
    rcases hc₂_le_N.eq_or_lt with hc₂_eq | hc₂_lt
    · rw [hc₂_eq, intervalIntegral.integral_same, norm_zero]
      positivity
    · have hmax_le_N : max 0 (γ₀ + δ) ≤ N := by
        by_contra! hgt
        have hc₂_N : c₂ = N := min_eq_left hgt.le
        exact hc₂_lt.ne hc₂_N
      have hc₂_eq_max : c₂ = max 0 (γ₀ + δ) := min_eq_right hmax_le_N
      have hc₂_ge : γ₀ + δ ≤ c₂ := hc₂_eq_max ▸ le_max_right 0 (γ₀ + δ)
      have hbd : ∀ γ ∈ Set.Icc c₂ (N : ℝ), 2 * |β₂| * δ ≤ |β₁ + 2 * β₂ * γ| := fun γ hγ ↦ by
        rw [hderiv_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hγ_ge : γ₀ + δ ≤ γ := hc₂_ge.trans hγ.1
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact (norm_integral_stdExp_quad_le_of_deriv_ge hc₂_le_N hL_pos hbd).trans_eq h_inv_2β₂δ
  have htotal : ‖(∫ γ in (0 : ℝ)..c₁, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)) +
      ((∫ γ in c₁..c₂, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)) +
        ∫ γ in c₂..N, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2))‖ ≤ 3 * δ := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hleft ((norm_add_le _ _).trans (add_le_add hmid hright))).trans_eq ?_
    ring
  have h1M_pos : 0 < 1 + M := by linarith
  have hM_lt : M < 5 * (|β₂| * (N : ℝ) ^ 2) := by dsimp [M]; linarith
  have h1M_le : 1 + M ≤ 6 * (|β₂| * (N : ℝ) ^ 2) := by linarith
  have hδ_sq : δ ^ 2 = |β₂|⁻¹ := by
    rw [hδ_eq, inv_pow, Real.sq_sqrt (abs_nonneg β₂)]
  have hbound_sq : (3 * δ * Real.sqrt (1 + M)) ^ 2 ≤ (8 * (N : ℝ)) ^ 2 := by
    calc (3 * δ * Real.sqrt (1 + M)) ^ 2
        = 9 * δ ^ 2 * (Real.sqrt (1 + M)) ^ 2 := by ring
      _ = 9 * |β₂|⁻¹ * (1 + M) := by rw [hδ_sq, Real.sq_sqrt h1M_pos.le]
      _ ≤ 9 * |β₂|⁻¹ * (6 * (|β₂| * (N : ℝ) ^ 2)) := by gcongr
      _ = 54 * (N : ℝ) ^ 2 := by field_simp [hβ₂_pos.ne']; ring
      _ ≤ 64 * (N : ℝ) ^ 2 := by nlinarith
      _ = (8 * (N : ℝ)) ^ 2 := by ring
  have hbound : 3 * δ ≤ 8 * (N : ℝ) * (1 + M) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg h1M_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr h1M_pos)]
    exact le_of_sq_le_sq hbound_sq (by positivity)
  exact htotal.trans (by simpa [M, add_assoc] using hbound)

/-- Uniform van der Corput upper bound
$|I(\beta_1, \beta_2)| \le 8 N (1 + |\beta_1| N + |\beta_2| N^2)^{-1/2}$
for the quadratic oscillatory integral `Papers.arxiv_2103_05555.quadOscIntegral`. -/
theorem norm_quadOscIntegral_le (N : ℕ) (β₁ β₂ : ℝ) :
    ‖quadOscIntegral N β₁ β₂‖ ≤
      8 * (N : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  set M : ℝ := |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2
  by_cases hM : M ≤ 16
  · exact norm_quadOscIntegral_le_case_small hM
  · push Not at hM
    by_cases hdom : |β₂| * (N : ℝ) ^ 2 ≤ (1 / 4) * (|β₁| * (N : ℝ))
    · exact norm_quadOscIntegral_le_case_linear hM hdom
    · push Not at hdom
      exact norm_quadOscIntegral_le_case_quad hM hdom

/-! ### Section 4 quadratic oscillatory integral lower bound -/

/-- Lower bound $|I(\beta_1, -\beta_1/N)| \ge N / 11$ for $N \ge 1$ and
$15/N \le \beta_1 \le 16/N$. -/
theorem norm_quadOscIntegral_sub_sq_ge {N : ℕ} (hN : 1 ≤ N) {β₁ : ℝ}
    (hlo : 15 / (N : ℝ) ≤ β₁) (hhi : β₁ ≤ 16 / (N : ℝ)) :
    (1 / 11 : ℝ) * (N : ℝ) ≤ ‖quadOscIntegral N β₁ (-β₁ / (N : ℝ))‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le (by positivity) hlo
  let A : ℝ := β₁ / (N : ℝ)
  let X : ℝ := (N : ℝ) / 2
  have hA_pos : 0 < A := div_pos hβ₁_pos hN_pos
  have hX_pos : 0 < X := half_pos hN_pos
  have hshift : quadOscIntegral N β₁ (-β₁ / (N : ℝ)) =
      CircleMethod.stdExp (β₁ * (N : ℝ) / 4) *
        ∫ u in (-X)..X, CircleMethod.stdExp (-(A * u ^ 2)) := by
    rw [quadOscIntegral_def]
    have hcomp := (intervalIntegral.integral_comp_add_right (a := -X) (b := X)
      (fun γ ↦ CircleMethod.stdExp (β₁ * γ + -β₁ / (N : ℝ) * γ ^ 2)) X).symm
    have ha : -X + X = 0 := by dsimp [X]; ring
    have hb : X + X = (N : ℝ) := by dsimp [X]; ring
    rw [ha, hb] at hcomp
    rw [hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← CircleMethod.stdExp_add]
    congr 1
    dsimp [A, X]
    field_simp [hN_pos.ne']
    ring
  have hconj : star (∫ u in (-X)..X, CircleMethod.stdExp (-(A * u ^ 2))) =
      ∫ u in (-X)..X, CircleMethod.stdExp (A * u ^ 2) := by
    rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Complex.star_def, CircleMethod.star_stdExp, neg_neg]
  have hnorm_eq : ‖quadOscIntegral N β₁ (-β₁ / (N : ℝ))‖ =
      ‖∫ u in (-X)..X, CircleMethod.stdExp (A * u ^ 2)‖ := by
    rw [hshift, norm_mul, CircleMethod.norm_stdExp, one_mul, ← norm_star, hconj]
  rw [hnorm_eq]
  obtain ⟨lam, hlam, heq⟩ := integral_stdExp_mul_sq_eq hA_pos hX_pos
  rw [heq]
  have hmain_ge : (N : ℝ) / (4 * Real.sqrt 2) ≤
      ‖(1 + Complex.I) / (2 * (Real.sqrt A : ℂ))‖ := by
    have h1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_def]
      congr 1
      simpa using (Complex.normSq_add_mul_I 1 1).trans (by norm_num)
    have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
    rw [norm_div, h1I, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg hsqA_pos.le]
    have hA_le : A ≤ (4 / (N : ℝ)) ^ 2 := by
      dsimp [A]
      rw [div_pow]
      exact (div_le_div_of_nonneg_right hhi hN_pos.le).trans_eq (by ring)
    have hsqA_le : Real.sqrt A ≤ 4 / (N : ℝ) :=
      (Real.sqrt_le_sqrt hA_le).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : Real.sqrt 2 / (2 * (4 / (N : ℝ))) ≤ Real.sqrt 2 / (2 * Real.sqrt A) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (by positivity) (by linarith)
    refine le_trans ?_ h1
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hN_pos.ne', hsq2_ne]
    linarith
  have herr_le : ‖lam / ((A : ℂ) * (X : ℂ))‖ ≤ (7 / 90 : ℝ) * (N : ℝ) := by
    have hAX_real : A * X = β₁ / 2 := by
      dsimp [A, X]
      field_simp [hN_pos.ne']
    have hAX : (A : ℂ) * (X : ℂ) = ((β₁ / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hAX_real]
    rw [hAX, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ β₁ / 2)]
    have hlo2 : 15 / (2 * (N : ℝ)) ≤ β₁ / 2 := by
      linarith [show 15 / (2 * (N : ℝ)) = (15 / (N : ℝ)) / 2 by ring]
    have h1 : ‖lam‖ / (β₁ / 2) ≤ (7 / 12) / (15 / (2 * (N : ℝ))) :=
      div_le_div₀ (by positivity) hlam (by positivity) hlo2
    refine h1.trans_eq ?_
    field_simp [hN_pos.ne']
    norm_num
  have hrev : ‖(1 + Complex.I) / (2 * (Real.sqrt A : ℂ))‖ - ‖lam / ((A : ℂ) * (X : ℂ))‖ ≤
      ‖(1 + Complex.I) / (2 * (Real.sqrt A : ℂ)) + lam / ((A : ℂ) * (X : ℂ))‖ := by
    have htri := norm_add_le
      ((1 + Complex.I) / (2 * (Real.sqrt A : ℂ)) + lam / ((A : ℂ) * (X : ℂ)))
      (- (lam / ((A : ℂ) * (X : ℂ))))
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  have hnum : (1 / 11 : ℝ) ≤ 1 / (4 * Real.sqrt 2) - 7 / 90 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h334 : 334 * Real.sqrt 2 ≤ 495 := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  calc (1 / 11 : ℝ) * (N : ℝ)
      ≤ (1 / (4 * Real.sqrt 2) - 7 / 90) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hnum hN_pos.le
    _ = (N : ℝ) / (4 * Real.sqrt 2) - (7 / 90 : ℝ) * (N : ℝ) := by ring
    _ ≤ ‖(1 + Complex.I) / (2 * (Real.sqrt A : ℂ))‖ - ‖lam / ((A : ℂ) * (X : ℂ))‖ := by
        linarith
    _ ≤ ‖(1 + Complex.I) / (2 * (Real.sqrt A : ℂ)) + lam / ((A : ℂ) * (X : ℂ))‖ := hrev

end Papers.arxiv_2103_05555

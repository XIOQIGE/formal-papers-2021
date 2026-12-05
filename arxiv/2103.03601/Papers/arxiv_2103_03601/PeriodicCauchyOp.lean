module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import PaperLib.Analysis.Complex.PeriodicCauchy.RHP
public import Papers.arxiv_2103_03601.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Weighted Periodic Cauchy Operator and Trigonometric Fourier Orthogonality Bridges

Formalization of the weighted `2π`-periodic Cauchy-type integral operator `(2.8)` and its Fourier
peel-off / orthogonality bridges used in Theorem 2.1 of *The Strong Asymptotic Analysis of the
first kind Orthogonal Trigonometric Polynomial* (`main.tex`,
`arXiv:2103.03601`):

1. **Weighted periodic Cauchy operator `otpCauchyOp` (`(2.8)`)**: periodicity, holomorphy off `ℝ`,
   vertical `±∞ i` limits, Fourier `HasSum` expansions `(2.20)` on `{0 < Im z}` and
   `{Im z < 0}`, and analytic continuation across `ℝ` for analytic periodic weights.
2. **Fourier peel-off identities (`lines 439-545`)**: relating `exp(∓ i m z) * C[g](z)` limits
   as `Im z → ±∞` to weighted exponential moments when lower moments vanish.
3. **Orthogonality bridges**: translating between `trigPolySpaceReal` / `trigPolySpaceComplex`
   orthogonality and complex exponential / `sin` / `cos` moments for `ϖ_{2n}` and `ϖ_{2n-1}`.

## Main declarations

* `Papers.«arxiv-2103.03601».otpCauchyOp`, `Papers.«arxiv-2103.03601».otpCauchyOp_def`,
  `Papers.«arxiv-2103.03601».hasSum_exp_neg_I_mul_otpCauchyOp_of_im_pos`,
  `Papers.«arxiv-2103.03601».hasSum_exp_neg_I_mul_otpCauchyOp_of_im_neg`,
  `Papers.«arxiv-2103.03601».otpCauchyOp_analytic_extension`,
  `Papers.«arxiv-2103.03601».exists_boundaryLimits_otpCauchyOp`.
* `Papers.«arxiv-2103.03601».tendsto_exp_neg_I_mul_periodicCauchyTransform_of_ortho`,
  `Papers.«arxiv-2103.03601».integral_exp_neg_I_mul_eq_of_tendsto`,
  `Papers.«arxiv-2103.03601».tendsto_exp_I_mul_periodicCauchyTransform_of_ortho`,
  `Papers.«arxiv-2103.03601».integral_exp_I_mul_eq_of_tendsto`.
* `Papers.«arxiv-2103.03601».firstKindMonicOTP_exp_ortho`,
  `Papers.«arxiv-2103.03601».secondKindMonicOTP_exp_ortho_and_top`,
  `Papers.«arxiv-2103.03601».integral_complex_mul_ofReal_weight_eq_zero_of_exp_ortho`.

## Source correspondence

* Eq. `(2.8)` (`lines 357-359`) & `(2.20)` (`lines 431-438`): `otpCauchyOp`,
  `hasSum_exp_neg_I_mul_otpCauchyOp_of_im_pos`, `hasSum_exp_neg_I_mul_otpCauchyOp_of_im_neg`.
* Eq. `(2.16)`--`(2.34)` (`lines 401-545`): Fourier peel-off and trigonometric orthogonality
  bridges.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Weighted Periodic Cauchy Operator -/

/-- The weighted `2π`-periodic Cauchy-type integral operator `C_w[f](z)`. -/
@[expose] noncomputable def otpCauchyOp (w : ℝ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.periodicCauchyTransform (fun t : ℝ ↦ f t * (w t : ℂ)) z

/-- Definitional formula for `otpCauchyOp`. -/
theorem otpCauchyOp_def (w : ℝ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    otpCauchyOp w f z = Complex.periodicCauchyTransform (fun t : ℝ ↦ f t * (w t : ℂ)) z := rfl

/-- Integrability of `t ↦ f t * (w t : ℂ)` on `[a, b]` for continuous `f` and weight `w`. -/
theorem IsPeriodicWeight.intervalIntegrable_ofReal_mul {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ f t * (w t : ℂ)) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  have hwC : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (w t : ℂ)) (Set.uIcc a b)
      MeasureTheory.volume :=
    ContinuousLinearMap.integrable_comp Complex.ofRealCLM
      (hw.locallyIntegrable.integrableOn_isCompact isCompact_uIcc)
  exact (hwC.continuousOn_mul hf.continuousOn isCompact_uIcc).mono_set Set.Ioc_subset_Icc_self

private lemma intervalIntegrable_mul_ofReal_weight {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun t : ℝ ↦ f t * g t * (w t : ℂ)) MeasureTheory.volume 0 (2 * Real.pi) :=
  hw.intervalIntegrable_ofReal_mul (hf.mul hg : Continuous fun t : ℝ ↦ f t * g t) 0 (2 * Real.pi)

private lemma real_inv_four_pi_smul (c : ℂ) :
    (4 * Real.pi)⁻¹ • c = (4 * Real.pi : ℂ)⁻¹ * c := by
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma complex_inv_two_pi_smul (c : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ • c = (2 * Real.pi : ℂ)⁻¹ * c := smul_eq_mul _ _

/-- Right `2π`-periodicity of `otpCauchyOp`. -/
@[simp, grind =] theorem otpCauchyOp_add_two_pi (w : ℝ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    otpCauchyOp w f (z + 2 * Real.pi) = otpCauchyOp w f z :=
  Complex.periodicCauchyTransform_add_two_pi _ z

/-- Right `-2π`-periodicity of `otpCauchyOp`. -/
@[simp, grind =] theorem otpCauchyOp_sub_two_pi (w : ℝ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    otpCauchyOp w f (z - 2 * Real.pi) = otpCauchyOp w f z :=
  Complex.periodicCauchyTransform_sub_two_pi _ z

/-- `2π`-periodicity of `otpCauchyOp w f`. -/
theorem periodic_otpCauchyOp (w : ℝ → ℝ) (f : ℂ → ℂ) :
    Function.Periodic (otpCauchyOp w f) (2 * Real.pi) :=
  Complex.periodic_periodicCauchyTransform _

/-- Complex scalar homogeneity of `otpCauchyOp`. -/
theorem otpCauchyOp_smul (w : ℝ → ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    otpCauchyOp w (fun u ↦ c * f u) z = c * otpCauchyOp w f z := by
  simpa [otpCauchyOp_def, mul_assoc] using
    Complex.periodicCauchyTransform_smul c (fun t : ℝ ↦ f t * (w t : ℂ)) z

/-- Additivity of `otpCauchyOp` off `ℝ`. -/
theorem otpCauchyOp_add {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : Continuous fun t : ℝ ↦ f₁ t) (hf₂ : Continuous fun t : ℝ ↦ f₂ t)
    {z : ℂ} (hz : z.im ≠ 0) :
    otpCauchyOp w (fun u ↦ f₁ u + f₂ u) z = otpCauchyOp w f₁ z + otpCauchyOp w f₂ z := by
  simpa [otpCauchyOp_def, add_mul] using Complex.periodicCauchyTransform_add
    (hw.intervalIntegrable_ofReal_mul hf₁ 0 (2 * Real.pi))
    (hw.intervalIntegrable_ofReal_mul hf₂ 0 (2 * Real.pi)) hz

/-- Subtractivity of `otpCauchyOp` off `ℝ`. -/
theorem otpCauchyOp_sub {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : Continuous fun t : ℝ ↦ f₁ t) (hf₂ : Continuous fun t : ℝ ↦ f₂ t)
    {z : ℂ} (hz : z.im ≠ 0) :
    otpCauchyOp w (fun u ↦ f₁ u - f₂ u) z = otpCauchyOp w f₁ z - otpCauchyOp w f₂ z := by
  simpa [otpCauchyOp_def, sub_mul] using Complex.periodicCauchyTransform_sub
    (hw.intervalIntegrable_ofReal_mul hf₁ 0 (2 * Real.pi))
    (hw.intervalIntegrable_ofReal_mul hf₂ 0 (2 * Real.pi)) hz

/-- Complex differentiability of `otpCauchyOp w f` on `{z | z.im ≠ 0}`. -/
theorem differentiableOn_otpCauchyOp {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f : ℂ → ℂ}
    (hf : Continuous fun t : ℝ ↦ f t) :
    DifferentiableOn ℂ (otpCauchyOp w f) {z : ℂ | z.im ≠ 0} :=
  Complex.differentiableOn_periodicCauchyTransform
    (hw.intervalIntegrable_ofReal_mul hf 0 (2 * Real.pi))

/-- Complex analyticity of `otpCauchyOp w f` on `{z | z.im ≠ 0}`. -/
theorem analyticOnNhd_otpCauchyOp {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f : ℂ → ℂ}
    (hf : Continuous fun t : ℝ ↦ f t) :
    AnalyticOnNhd ℂ (otpCauchyOp w f) {z : ℂ | z.im ≠ 0} :=
  Complex.analyticOnNhd_periodicCauchyTransform
    (hw.intervalIntegrable_ofReal_mul hf 0 (2 * Real.pi))

/-- Upper vertical limit of `otpCauchyOp w f z` as `z.im → +∞`. -/
theorem tendsto_otpCauchyOp_im_atTop {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f : ℂ → ℂ}
    (hf : Continuous fun t : ℝ ↦ f t) :
    Tendsto (otpCauchyOp w f) (Filter.comap Complex.im Filter.atTop)
      (𝓝 ((4 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t * (w t : ℂ))) := by
  have h := Complex.tendsto_periodicCauchyTransform_im_atTop
    (hw.intervalIntegrable_ofReal_mul hf 0 (2 * Real.pi))
  rwa [real_inv_four_pi_smul] at h

/-- Lower vertical limit of `otpCauchyOp w f z` as `z.im → -∞`. -/
theorem tendsto_otpCauchyOp_im_atBot {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f : ℂ → ℂ}
    (hf : Continuous fun t : ℝ ↦ f t) :
    Tendsto (otpCauchyOp w f) (Filter.comap Complex.im Filter.atBot)
      (𝓝 (-(4 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t * (w t : ℂ))) := by
  have h := Complex.tendsto_periodicCauchyTransform_im_atBot
    (hw.intervalIntegrable_ofReal_mul hf 0 (2 * Real.pi))
  rwa [neg_smul, real_inv_four_pi_smul, ← neg_mul] at h

/-- Upper-half-plane Fourier `HasSum` expansion of `exp(-I * n * z) * otpCauchyOp w f z`. -/
theorem hasSum_exp_neg_I_mul_otpCauchyOp_of_im_pos {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {f : ℂ → ℂ} (hf : Continuous fun t : ℝ ↦ f t) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then
          ((4 * Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ * (w τ : ℂ)) *
            Complex.exp (-Complex.I * (n : ℂ) * z)
        else
          ((2 * Real.pi : ℂ)⁻¹ *
            ∫ τ in (0 : ℝ)..(2 * Real.pi),
              f τ * Complex.exp (-Complex.I * (k : ℂ) * τ) * (w τ : ℂ)) *
            Complex.exp (-Complex.I * ((n : ℂ) - (k : ℂ)) * z))
      (Complex.exp (-Complex.I * (n : ℂ) * z) * otpCauchyOp w f z) := by
  have hs := (Complex.hasSum_periodicCauchyTransform_of_im_pos
    (hw.intervalIntegrable_ofReal_mul hf 0 (2 * Real.pi)) hz).mul_left
    (Complex.exp (-Complex.I * (n : ℂ) * z))
  refine hs.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp; ring
  · simp only [hk, ↓reduceIte, smul_eq_mul]
    have hmul : Complex.exp (-Complex.I * (n : ℂ) * z) *
        Complex.exp (Complex.I * (k : ℂ) * z) =
        Complex.exp (-Complex.I * ((n : ℂ) - (k : ℂ)) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hint : (∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (k : ℂ) * τ) * (f τ * (w τ : ℂ))) =
        ∫ τ in (0 : ℝ)..(2 * Real.pi),
          f τ * Complex.exp (-Complex.I * (k : ℂ) * τ) * (w τ : ℂ) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hint]; linear_combination (norm := ring)
      -((2 * Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi),
        f τ * Complex.exp (-Complex.I * (k : ℂ) * τ) * (w τ : ℂ)) * hmul

/-- Lower-half-plane Fourier `HasSum` expansion of `exp(-I * n * z) * otpCauchyOp w f z`. -/
theorem hasSum_exp_neg_I_mul_otpCauchyOp_of_im_neg {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {f : ℂ → ℂ} (hf : Continuous fun t : ℝ ↦ f t) (n : ℕ) {z : ℂ} (hz : z.im < 0) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then
          -(((4 * Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ * (w τ : ℂ)) *
            Complex.exp (-Complex.I * (n : ℂ) * z))
        else
          -(((2 * Real.pi : ℂ)⁻¹ *
            ∫ τ in (0 : ℝ)..(2 * Real.pi),
              f τ * Complex.exp (Complex.I * (k : ℂ) * τ) * (w τ : ℂ)) *
            Complex.exp (-Complex.I * ((n : ℂ) + (k : ℂ)) * z)))
      (Complex.exp (-Complex.I * (n : ℂ) * z) * otpCauchyOp w f z) := by
  have hs := (Complex.hasSum_periodicCauchyTransform_of_im_neg
    (hw.intervalIntegrable_ofReal_mul hf 0 (2 * Real.pi)) hz).mul_left
    (Complex.exp (-Complex.I * (n : ℂ) * z))
  refine hs.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp; ring
  · simp only [hk, ↓reduceIte, smul_eq_mul]
    have hmul : Complex.exp (-Complex.I * (n : ℂ) * z) *
        Complex.exp (-Complex.I * (k : ℂ) * z) =
        Complex.exp (-Complex.I * ((n : ℂ) + (k : ℂ)) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hint : (∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (k : ℂ) * τ) * (f τ * (w τ : ℂ))) =
        ∫ τ in (0 : ℝ)..(2 * Real.pi),
          f τ * Complex.exp (Complex.I * (k : ℂ) * τ) * (w τ : ℂ) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hint]; linear_combination (norm := ring)
      ((2 * Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi),
        f τ * Complex.exp (Complex.I * (k : ℂ) * τ) * (w τ : ℂ)) * hmul

/-- Analytic continuation and jump across `ℝ` for `otpCauchyOp` with an analytic weight. -/
theorem otpCauchyOp_analytic_extension {w : ℂ → ℂ} {ρ r : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    (hr : 0 < r) (hrρ : r < ρ) {f : ℂ → ℂ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < ρ}) :
    AnalyticOnNhd ℂ
        (Complex.periodicLineCauchyTransform (-r)
          (fun x : ℝ ↦ f ((x : ℂ) - r * Complex.I) * w ((x : ℂ) - r * Complex.I)))
        {z : ℂ | -r < z.im} ∧
      AnalyticOnNhd ℂ
        (Complex.periodicLineCauchyTransform r
          (fun x : ℝ ↦ f ((x : ℂ) + r * Complex.I) * w ((x : ℂ) + r * Complex.I)))
        {z : ℂ | z.im < r} ∧
      (∀ z : ℂ, 0 < z.im →
        otpCauchyOp (fun t : ℝ ↦ (w t).re) f z =
          Complex.periodicLineCauchyTransform (-r)
            (fun x : ℝ ↦ f ((x : ℂ) - r * Complex.I) * w ((x : ℂ) - r * Complex.I)) z) ∧
      (∀ z : ℂ, z.im < 0 →
        otpCauchyOp (fun t : ℝ ↦ (w t).re) f z =
          Complex.periodicLineCauchyTransform r
            (fun x : ℝ ↦ f ((x : ℂ) + r * Complex.I) * w ((x : ℂ) + r * Complex.I)) z) ∧
      (∀ z : ℂ, |z.im| < r →
        Complex.periodicLineCauchyTransform (-r)
            (fun x : ℝ ↦ f ((x : ℂ) - r * Complex.I) * w ((x : ℂ) - r * Complex.I)) z -
          Complex.periodicLineCauchyTransform r
            (fun x : ℝ ↦ f ((x : ℂ) + r * Complex.I) * w ((x : ℂ) + r * Complex.I)) z =
          f z * w z) := by
  have heq_fun : (fun x : ℝ ↦ f x * (((w x).re : ℝ) : ℂ)) =
      fun x : ℝ ↦ f x * w x := funext fun x ↦ by
    congr 1; exact Complex.ext rfl (by simp [hw.im_eq_zero x])
  simpa [otpCauchyOp_def, heq_fun] using
    Complex.periodicCauchyTransform_analytic_extension hr hrρ
      (hf_per.mul hw.periodic) (hf_diff.mul hw.differentiableOn)

/-- Continuous upper and lower boundary limits on `ℝ` for `otpCauchyOp` with an analytic weight. -/
theorem exists_boundaryLimits_otpCauchyOp {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    {f : ℂ → ℂ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < ρ}) :
    ∃ CPlus CMinus : ℝ → ℂ, Continuous CPlus ∧ Continuous CMinus ∧
      (∀ x : ℝ, Tendsto (otpCauchyOp (fun t : ℝ ↦ (w t).re) f)
        (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (CPlus x))) ∧
      (∀ x : ℝ, Tendsto (otpCauchyOp (fun t : ℝ ↦ (w t).re) f)
        (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (CMinus x))) ∧
      ∀ x : ℝ, CPlus x - CMinus x = f x * ((w x).re : ℂ) := by
  let r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hw.rho_pos
  have hrρ : r < ρ := half_lt_self hw.rho_pos
  obtain ⟨hAnP, hAnM, hEqP, hEqM, hJump⟩ := otpCauchyOp_analytic_extension hw hr hrρ hf_per hf_diff
  let EP := Complex.periodicLineCauchyTransform (-r)
    (fun t : ℝ ↦ f ((t : ℂ) - r * Complex.I) * w ((t : ℂ) - r * Complex.I))
  let EM := Complex.periodicLineCauchyTransform r
    (fun t : ℝ ↦ f ((t : ℂ) + r * Complex.I) * w ((t : ℂ) + r * Complex.I))
  refine ⟨fun x : ℝ ↦ EP (x : ℂ), fun x : ℝ ↦ EM (x : ℂ),
    (hAnP.continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦ by simp [hr]),
    (hAnM.continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦ by simp [hr]),
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (((hAnP _ (by simp [hr])).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono self_mem_nhdsWithin fun z hz ↦ (hEqP z hz).symm)
  · exact (((hAnM _ (by simp [hr])).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono self_mem_nhdsWithin fun z hz ↦ (hEqM z hz).symm)
  · have hj := hJump (x : ℂ) (by simp [hr])
    rw [hj]; congr 1; exact Complex.ext rfl (by simp [hw.im_eq_zero x])

/-! ### 2. Fourier Peel-Off Identities and Orthogonality Bridges -/

private lemma neBot_comap_im_atTop' : Filter.NeBot (Filter.comap Complex.im Filter.atTop) :=
  Filter.comap_neBot fun _ hs ↦ let ⟨r, hr⟩ := Filter.mem_atTop_sets.mp hs
    ⟨(r : ℂ) * Complex.I, by simpa using hr r le_rfl⟩

private lemma neBot_comap_im_atBot' : Filter.NeBot (Filter.comap Complex.im Filter.atBot) :=
  Filter.comap_neBot fun _ hs ↦ let ⟨r, hr⟩ := Filter.mem_atBot_sets.mp hs
    ⟨(r : ℂ) * Complex.I, by simpa using hr r le_rfl⟩

private lemma intervalIntegrable_exp_mul {m : ℤ} {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun τ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * g τ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  hg.continuousOn_mul (by fun_prop : Continuous fun τ : ℝ ↦
    Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ))).continuousOn

private lemma exp_neg_I_mul_periodicCauchyTransform_step_pos {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi))
    (h0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ = 0) {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (-Complex.I * z) * Complex.periodicCauchyTransform g z =
      (4 * Real.pi : ℂ)⁻¹ *
          (∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (τ : ℂ)) * g τ) +
        Complex.periodicCauchyTransform
          (fun τ : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ)) * g τ) z := by
  let g₁ : ℝ → ℂ := fun τ ↦ Complex.exp (-Complex.I * (τ : ℂ)) * g τ
  have hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa [g₁] using intervalIntegrable_exp_mul (m := -1) hg
  have hs0 := Complex.hasSum_periodicCauchyTransform_sub_of_im_pos hg hz
  rw [h0, smul_zero, sub_zero] at hs0
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hs0
  have hs1 : HasSum
      (fun k : ℕ ↦ Complex.exp (Complex.I * (k + 1 : ℕ) * z) •
        ((2 * Real.pi : ℂ)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (k + 1 : ℕ) * (τ : ℂ)) • g₁ τ))
      (Complex.exp (-Complex.I * z) * (Complex.periodicCauchyTransform g z -
        Complex.exp (Complex.I * (0 + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (0 + 1 : ℕ) * (τ : ℂ)) • g τ))) := by
    refine (hs0.mul_left (Complex.exp (-Complex.I * z))).congr_fun fun j ↦ ?_
    simp only [smul_eq_mul]
    have hexp : Complex.exp (-Complex.I * z) *
        Complex.exp (Complex.I * (j + 1 + 1 : ℕ) * z) =
        Complex.exp (Complex.I * (j + 1 : ℕ) * z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hint : (∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (j + 1 + 1 : ℕ) * (τ : ℂ)) * g τ) =
        ∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (j + 1 : ℕ) * (τ : ℂ)) * g₁ τ :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        dsimp only [g₁]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hint, ← mul_assoc (Complex.exp (-Complex.I * z)), hexp, mul_assoc]
  have hs2 := Complex.hasSum_periodicCauchyTransform_sub_of_im_pos hg₁ hz
  have heq := hs1.unique hs2
  have hexp0 : Complex.exp (-Complex.I * z) * Complex.exp (Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [smul_eq_mul, zero_add, Nat.cast_one, mul_one] at heq
  rw [mul_sub, ← mul_assoc (Complex.exp (-Complex.I * z)), hexp0, one_mul,
    real_inv_four_pi_smul] at heq
  have hhalf : (2 * Real.pi : ℂ)⁻¹ = (4 * Real.pi : ℂ)⁻¹ + (4 * Real.pi : ℂ)⁻¹ := by
    field_simp [Real.pi_ne_zero]; ring
  linear_combination (norm := ring) heq +
    hhalf * (∫ τ in (0 : ℝ)..(2 * Real.pi), g₁ τ)

private lemma exp_neg_I_mul_periodicCauchyTransform_eq_of_ortho {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m)
    (hortho : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0)
    {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (-Complex.I * (m : ℂ) * z) * Complex.periodicCauchyTransform g z =
      (4 * Real.pi : ℂ)⁻¹ *
          (∫ τ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * g τ) +
        Complex.periodicCauchyTransform
          (fun τ : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * g τ) z := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa using exp_neg_I_mul_periodicCauchyTransform_step_pos hg
      (by simpa using hortho 0 (by omega)) hz
  | succ k hk ih =>
    let gk : ℝ → ℂ := fun τ ↦ Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * g τ
    have hgk_int : IntervalIntegrable gk MeasureTheory.volume 0 (2 * Real.pi) := by
      simpa [gk] using intervalIntegrable_exp_mul (m := -(k : ℤ)) hg
    have hgk_zero : ∫ τ in (0 : ℝ)..(2 * Real.pi), gk τ = 0 := hortho k (by omega)
    have hih := ih (fun j hj ↦ hortho j (by omega))
    rw [hgk_zero, mul_zero, zero_add] at hih
    have hstep := exp_neg_I_mul_periodicCauchyTransform_step_pos hgk_int hgk_zero hz
    have hexp_z : Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * z) =
        Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * (k : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hfun : (fun τ : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ)) * gk τ) =
        fun τ : ℝ ↦ Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * (τ : ℂ)) * g τ :=
      funext fun τ ↦ by dsimp [gk]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hexp_z, mul_assoc, hih, hstep, hfun]

/-- Upper vertical limit of `exp(-I m z) C[g](z)` when lower negative Fourier moments vanish. -/
theorem tendsto_exp_neg_I_mul_periodicCauchyTransform_of_ortho {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m)
    (hortho : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0) :
    Tendsto (fun z : ℂ ↦ Complex.exp (-Complex.I * (m : ℂ) * z) *
        Complex.periodicCauchyTransform g z)
      (Filter.comap Complex.im Filter.atTop)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * g τ)) := by
  let gm : ℝ → ℂ := fun τ ↦ Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * g τ
  have hgm_int : IntervalIntegrable gm MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa [gm] using intervalIntegrable_exp_mul (m := -(m : ℤ)) hg
  have hlim := (tendsto_const_nhds (x := (4 * Real.pi : ℂ)⁻¹ *
    ∫ τ in (0 : ℝ)..(2 * Real.pi), gm τ)).add
    (Complex.tendsto_periodicCauchyTransform_im_atTop hgm_int)
  rw [real_inv_four_pi_smul, ← two_mul, ← mul_assoc,
    show (2 : ℂ) * (4 * Real.pi : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ by
      field_simp [Real.pi_ne_zero]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
  exact (exp_neg_I_mul_periodicCauchyTransform_eq_of_ortho hg hm hortho hz).symm

/-- Extraction of the `m`-th negative exponential moment from an upper vertical limit. -/
theorem integral_exp_neg_I_mul_eq_of_tendsto {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m)
    (hortho : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0)
    {L : ℂ}
    (hlim : Tendsto (fun z : ℂ ↦ Complex.exp (-Complex.I * (m : ℂ) * z) *
        Complex.periodicCauchyTransform g z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 L)) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * g τ =
      2 * Real.pi * L := by
  have : Filter.NeBot (Filter.comap Complex.im Filter.atTop) := neBot_comap_im_atTop'
  have heq := tendsto_nhds_unique
    (tendsto_exp_neg_I_mul_periodicCauchyTransform_of_ortho hg hm hortho) hlim
  rw [← heq]; field_simp [Real.pi_ne_zero]

private lemma exp_I_mul_periodicCauchyTransform_step_neg {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi))
    (h0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ = 0) {z : ℂ} (hz : z.im < 0) :
    Complex.exp (Complex.I * z) * Complex.periodicCauchyTransform g z =
      -(4 * Real.pi : ℂ)⁻¹ *
          (∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (τ : ℂ)) * g τ) +
        Complex.periodicCauchyTransform
          (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) * g τ) z := by
  let g₁ : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (τ : ℂ)) * g τ
  have hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa [g₁] using intervalIntegrable_exp_mul (m := 1) hg
  have hs0 := Complex.hasSum_periodicCauchyTransform_add_of_im_neg hg hz
  rw [h0, smul_zero, add_zero] at hs0
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hs0
  have hs1 : HasSum
      (fun k : ℕ ↦ -(Complex.exp (-Complex.I * (k + 1 : ℕ) * z) •
        ((2 * Real.pi : ℂ)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (k + 1 : ℕ) * (τ : ℂ)) • g₁ τ)))
      (Complex.exp (Complex.I * z) * (Complex.periodicCauchyTransform g z -
        -(Complex.exp (-Complex.I * (0 + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (0 + 1 : ℕ) * (τ : ℂ)) • g τ)))) := by
    refine (hs0.mul_left (Complex.exp (Complex.I * z))).congr_fun fun j ↦ ?_
    simp only [smul_eq_mul]
    have hexp : Complex.exp (Complex.I * z) *
        Complex.exp (-Complex.I * (j + 1 + 1 : ℕ) * z) =
        Complex.exp (-Complex.I * (j + 1 : ℕ) * z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hint : (∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (j + 1 + 1 : ℕ) * (τ : ℂ)) * g τ) =
        ∫ τ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (j + 1 : ℕ) * (τ : ℂ)) * g₁ τ :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        dsimp only [g₁]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hint, mul_neg, ← mul_assoc (Complex.exp (Complex.I * z)), hexp, mul_assoc]
  have hs2 := Complex.hasSum_periodicCauchyTransform_add_of_im_neg hg₁ hz
  have heq := hs1.unique hs2
  have hexp0 : Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [smul_eq_mul, zero_add, Nat.cast_one, mul_one] at heq
  rw [mul_sub, mul_neg, ← mul_assoc (Complex.exp (Complex.I * z)), hexp0, one_mul,
    real_inv_four_pi_smul] at heq
  have hhalf : (2 * Real.pi : ℂ)⁻¹ = (4 * Real.pi : ℂ)⁻¹ + (4 * Real.pi : ℂ)⁻¹ := by
    field_simp [Real.pi_ne_zero]; ring
  linear_combination (norm := ring) heq -
    hhalf * (∫ τ in (0 : ℝ)..(2 * Real.pi), g₁ τ)

private lemma exp_I_mul_periodicCauchyTransform_eq_of_ortho {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m)
    (hortho : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0)
    {z : ℂ} (hz : z.im < 0) :
    Complex.exp (Complex.I * (m : ℂ) * z) * Complex.periodicCauchyTransform g z =
      -(4 * Real.pi : ℂ)⁻¹ *
          (∫ τ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * g τ) +
        Complex.periodicCauchyTransform
          (fun τ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * g τ) z := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa using exp_I_mul_periodicCauchyTransform_step_neg hg
      (by simpa using hortho 0 (by omega)) hz
  | succ k hk ih =>
    let gk : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * g τ
    have hgk_int : IntervalIntegrable gk MeasureTheory.volume 0 (2 * Real.pi) := by
      simpa [gk] using intervalIntegrable_exp_mul (m := (k : ℤ)) hg
    have hgk_zero : ∫ τ in (0 : ℝ)..(2 * Real.pi), gk τ = 0 := hortho k (by omega)
    have hih := ih (fun j hj ↦ hortho j (by omega))
    rw [hgk_zero, mul_zero, zero_add] at hih
    have hstep := exp_I_mul_periodicCauchyTransform_step_neg hgk_int hgk_zero hz
    have hexp_z : Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * z) =
        Complex.exp (Complex.I * z) * Complex.exp (Complex.I * (k : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hfun : (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) * gk τ) =
        fun τ : ℝ ↦ Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (τ : ℂ)) * g τ :=
      funext fun τ ↦ by dsimp [gk]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hexp_z, mul_assoc, hih, hstep, hfun]

/-- Lower vertical limit of `exp(I m z) C[g](z)` when lower positive Fourier moments vanish. -/
theorem tendsto_exp_I_mul_periodicCauchyTransform_of_ortho {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m)
    (hortho : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0) :
    Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * (m : ℂ) * z) *
        Complex.periodicCauchyTransform g z)
      (Filter.comap Complex.im Filter.atBot)
      (𝓝 (-(2 * Real.pi : ℂ)⁻¹ *
        ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * g τ)) := by
  let gm : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * g τ
  have hgm_int : IntervalIntegrable gm MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa [gm] using intervalIntegrable_exp_mul (m := (m : ℤ)) hg
  have hlim := (tendsto_const_nhds (x := -(4 * Real.pi : ℂ)⁻¹ *
    ∫ τ in (0 : ℝ)..(2 * Real.pi), gm τ)).add
    (Complex.tendsto_periodicCauchyTransform_im_atBot hgm_int)
  rw [neg_smul, real_inv_four_pi_smul, ← neg_mul, ← two_mul, ← mul_assoc,
    show (2 : ℂ) * (-(4 * Real.pi : ℂ)⁻¹) = -(2 * Real.pi : ℂ)⁻¹ by
      field_simp [Real.pi_ne_zero]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
  exact (exp_I_mul_periodicCauchyTransform_eq_of_ortho hg hm hortho hz).symm

/-- Extraction of the `m`-th positive exponential moment from a lower vertical limit. -/
theorem integral_exp_I_mul_eq_of_tendsto {g : ℝ → ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m)
    (hortho : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0)
    {L : ℂ}
    (hlim : Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * (m : ℂ) * z) *
        Complex.periodicCauchyTransform g z)
      (Filter.comap Complex.im Filter.atBot) (𝓝 L)) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * g τ =
      -(2 * Real.pi) * L := by
  have : Filter.NeBot (Filter.comap Complex.im Filter.atBot) := neBot_comap_im_atBot'
  have heq := tendsto_nhds_unique
    (tendsto_exp_I_mul_periodicCauchyTransform_of_ortho hg hm hortho) hlim
  rw [← heq]; field_simp [Real.pi_ne_zero]

private lemma exp_I_mul_ofReal_eq_cos_add_I_sin (k : ℕ) (τ : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) =
      ((Real.cos ((k : ℕ) * τ) : ℝ) : ℂ) +
        Complex.I * ((Real.sin ((k : ℕ) * τ) : ℝ) : ℂ) := by
  have heq : Complex.I * (k : ℂ) * (τ : ℂ) = (((k : ℕ) * τ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma exp_neg_I_mul_ofReal_eq_cos_sub_I_sin (k : ℕ) (τ : ℝ) :
    Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) =
      ((Real.cos ((k : ℕ) * τ) : ℝ) : ℂ) -
        Complex.I * ((Real.sin ((k : ℕ) * τ) : ℝ) : ℂ) := by
  have heq : -Complex.I * (k : ℂ) * (τ : ℂ) = (-(((k : ℕ) * τ : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]; ring

private lemma ofReal_cos_eq_exp_add (k : ℕ) (τ : ℝ) :
    ((Real.cos ((k : ℕ) * τ) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) +
        Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) / 2 := by
  rw [exp_I_mul_ofReal_eq_cos_add_I_sin, exp_neg_I_mul_ofReal_eq_cos_sub_I_sin]; ring

private lemma ofReal_sin_eq_exp_sub (k : ℕ) (τ : ℝ) :
    ((Real.sin ((k : ℕ) * τ) : ℝ) : ℂ) =
      (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) * Complex.I / 2 := by
  rw [exp_I_mul_ofReal_eq_cos_add_I_sin, exp_neg_I_mul_ofReal_eq_cos_sub_I_sin]
  calc ((Real.sin ((k : ℕ) * τ) : ℝ) : ℂ)
      = (-Complex.I ^ 2) * ((Real.sin ((k : ℕ) * τ) : ℝ) : ℂ) := by rw [Complex.I_sq]; ring
    _ = _ := by ring

/-- Expressing a weighted `cos(kx)` moment via `exp(±i k x)` moments. -/
theorem integral_mul_ofReal_cos_eq {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {F : ℂ → ℂ} (hF : Continuous fun x : ℝ ↦ F x) (k : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        F x * ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)) =
      (1 / 2 : ℂ) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        F x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ)) +
      (1 / 2 : ℂ) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        F x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ)) := by
  have hp := intervalIntegrable_mul_ofReal_weight hw hF
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
  have hn := intervalIntegrable_mul_ofReal_weight hw hF
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
  calc (∫ x in (0 : ℝ)..(2 * Real.pi),
          F x * ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ))
      = ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((1 / 2 : ℂ) * (F x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ)) +
           (1 / 2 : ℂ) * (F x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ))) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [ofReal_cos_eq_exp_add]; ring
    _ = _ := by
        rw [intervalIntegral.integral_add (hp.const_mul _) (hn.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Expressing a weighted `sin(kx)` moment via `exp(±i k x)` moments. -/
theorem integral_mul_ofReal_sin_eq {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {F : ℂ → ℂ} (hF : Continuous fun x : ℝ ↦ F x) (k : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        F x * ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)) =
      (Complex.I / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        F x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ)) +
      (-Complex.I / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        F x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ)) := by
  have hp := intervalIntegrable_mul_ofReal_weight hw hF
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
  have hn := intervalIntegrable_mul_ofReal_weight hw hF
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
  calc (∫ x in (0 : ℝ)..(2 * Real.pi),
          F x * ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ))
      = ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((Complex.I / 2) *
              (F x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ)) +
           (-Complex.I / 2) *
              (F x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (w x : ℂ))) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [ofReal_sin_eq_exp_sub]; ring
    _ = _ := by
        rw [intervalIntegral.integral_add (hn.const_mul _) (hp.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Orthogonality against `T_{2m-1}(ℝ)` deduced from vanishing complex exponential moments. -/
theorem integral_complex_mul_ofReal_weight_eq_zero_of_exp_ortho {w : ℝ → ℝ}
    (hw : IsPeriodicWeight w) {m : ℕ} (hm : 1 ≤ m) {F : ℂ → ℂ}
    (hF_cont : Continuous fun x : ℝ ↦ F x)
    (hneg : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
        F τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ) = 0)
    (hpos : ∀ k < m,
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
        F τ * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ) = 0) :
    ∀ g ∈ trigPolySpaceReal (2 * m - 1),
      ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * w x : ℝ) : ℂ) = 0 := by
  intro g hg
  rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
    mem_trigPolySpaceReal_two_mul_add_one_iff] at hg
  obtain ⟨a, b, hg_eq⟩ := hg
  rw [show m - 1 + 1 = m by omega] at hg_eq
  have hint (k : ℕ) : IntervalIntegrable
      (fun x : ℝ ↦ (a k : ℂ) * (F x * ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)) +
        (b k : ℂ) * (F x * ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((intervalIntegrable_mul_ofReal_weight hw hF_cont (by fun_prop : Continuous fun x : ℝ ↦
        ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ))).const_mul _).add
      ((intervalIntegrable_mul_ofReal_weight hw hF_cont (by fun_prop : Continuous fun x : ℝ ↦
        ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ))).const_mul _)
  calc (∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * w x : ℝ) : ℂ))
      = ∫ x in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.range m,
          ((a k : ℂ) * (F x * ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)) +
           (b k : ℂ) * (F x * ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ))) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [hg_eq x]; push_cast
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range m, ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((a k : ℂ) * (F x * ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)) +
           (b k : ℂ) * (F x * ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ))) :=
        intervalIntegral.integral_finsetSum fun k _ ↦ hint k
    _ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have hci := intervalIntegrable_mul_ofReal_weight hw hF_cont
          (by fun_prop : Continuous fun x : ℝ ↦ ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ))
        have hsi := intervalIntegrable_mul_ofReal_weight hw hF_cont
          (by fun_prop : Continuous fun x : ℝ ↦ ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ))
        rw [intervalIntegral.integral_add (hci.const_mul _) (hsi.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_mul_ofReal_cos_eq hw hF_cont k, integral_mul_ofReal_sin_eq hw hF_cont k,
          hpos k hk', hneg k hk']; ring

private lemma exp_ortho_of_integral_trigPolySpaceReal_eq_zero {w : ℝ → ℝ}
    (hw : IsPeriodicWeight w) {m : ℕ} (hm : 1 ≤ m) {F : ℂ → ℂ}
    (hF_cont : Continuous fun x : ℝ ↦ F x)
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * m - 1),
      ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * w x : ℝ) : ℂ) = 0) {k : ℕ} (hk : k < m) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi),
        F τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ) = 0) ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        F τ * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ) = 0) := by
  have hcos_mem : (fun x : ℝ ↦ Real.cos ((k : ℕ) * x)) ∈ trigPolySpaceReal (2 * m - 1) := by
    rcases k with _ | j
    · rw [show (fun x : ℝ ↦ Real.cos ((0 : ℕ) * x)) = trigBasisFun 0 by ext x; simp]
      exact trigBasisFun_mem_trigPolySpaceReal (by omega)
    · rw [show (fun x : ℝ ↦ Real.cos ((j + 1 : ℕ) * x)) = trigBasisFun (2 * j + 1) by
        ext x; rw [trigBasisFun_two_mul_add_one]]
      exact trigBasisFun_mem_trigPolySpaceReal (by omega)
  have hsin_mem : (fun x : ℝ ↦ Real.sin ((k : ℕ) * x)) ∈ trigPolySpaceReal (2 * m - 1) := by
    rcases k with _ | j
    · rw [show (fun x : ℝ ↦ Real.sin ((0 : ℕ) * x)) = 0 by ext x; simp]
      exact (trigPolySpaceReal (2 * m - 1)).zero_mem
    · rw [show (fun x : ℝ ↦ Real.sin ((j + 1 : ℕ) * x)) = trigBasisFun (2 * j + 2) by
        ext x; rw [trigBasisFun_two_mul_add_two]]
      exact trigBasisFun_mem_trigPolySpaceReal (by omega)
  have hcos_int : ∫ x in (0 : ℝ)..(2 * Real.pi),
      F x * ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ) = 0 := by
    simpa [mul_assoc] using hortho _ hcos_mem
  have hsin_int : ∫ x in (0 : ℝ)..(2 * Real.pi),
      F x * ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ) = 0 := by
    simpa [mul_assoc] using hortho _ hsin_mem
  have hci := intervalIntegrable_mul_ofReal_weight hw hF_cont
    (by fun_prop : Continuous fun x : ℝ ↦ ((Real.cos ((k : ℕ) * x) : ℝ) : ℂ))
  have hsi := intervalIntegrable_mul_ofReal_weight hw hF_cont
    (by fun_prop : Continuous fun x : ℝ ↦ ((Real.sin ((k : ℕ) * x) : ℝ) : ℂ))
  refine ⟨?_, ?_⟩
  · calc (∫ τ in (0 : ℝ)..(2 * Real.pi),
            F τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ))
        = ∫ τ in (0 : ℝ)..(2 * Real.pi),
            (F τ * ((Real.cos ((k : ℕ) * τ) : ℝ) : ℂ) * (w τ : ℂ) -
             Complex.I * (F τ * ((Real.sin ((k : ℕ) * τ) : ℝ) : ℂ) * (w τ : ℂ))) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [exp_neg_I_mul_ofReal_eq_cos_sub_I_sin]; ring
      _ = 0 := by
          rw [intervalIntegral.integral_sub hci (hsi.const_mul _),
            intervalIntegral.integral_const_mul, hcos_int, hsin_int]; ring
  · calc (∫ τ in (0 : ℝ)..(2 * Real.pi),
            F τ * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ))
        = ∫ τ in (0 : ℝ)..(2 * Real.pi),
            (F τ * ((Real.cos ((k : ℕ) * τ) : ℝ) : ℂ) * (w τ : ℂ) +
             Complex.I * (F τ * ((Real.sin ((k : ℕ) * τ) : ℝ) : ℂ) * (w τ : ℂ))) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [exp_I_mul_ofReal_eq_cos_add_I_sin]; ring
      _ = 0 := by
          rw [intervalIntegral.integral_add hci (hsi.const_mul _),
            intervalIntegral.integral_const_mul, hcos_int, hsin_int]; ring

/-- Vanishing complex exponential moments of `ϖ_{2n}` for `k < n` (`n ≥ 1`). -/
theorem firstKindMonicOTP_exp_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    (hn : 1 ≤ n) {k : ℕ} (hk : k < n) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi),
        firstKindMonicOTP w n τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ) = 0) ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        firstKindMonicOTP w n τ * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * (w τ : ℂ) = 0) := by
  have hF_cont : Continuous fun x : ℝ ↦ firstKindMonicOTP w n x :=
    (differentiable_of_mem_trigPolySpaceComplex
      (firstKindMonicOTP_mem_trigPolySpaceComplex w hn)).continuous.comp Complex.continuous_ofReal
  refine exp_ortho_of_integral_trigPolySpaceReal_eq_zero hw hn hF_cont (fun g hg ↦ ?_) hk
  have hreal : ∀ x : ℝ, firstKindMonicOTP w n (x : ℂ) =
      ((trigGramSchmidt w (2 * n - 1) x : ℝ) : ℂ) := fun x ↦ by
    rw [firstKindMonicOTP_def, show max 1 (2 * n) = 2 * n by omega]
    exact complexifyTrigPoly_ofReal (by
      rw [show 2 * n = (2 * n - 1) + 1 by omega]; exact trigGramSchmidt_mem w _) x
  have hortho := hw.otpInner_trigGramSchmidt_mem hg
  rw [otpInner_def] at hortho
  calc (∫ x in (0 : ℝ)..(2 * Real.pi), firstKindMonicOTP w n x * ((g x * w x : ℝ) : ℂ))
      = ∫ x in (0 : ℝ)..(2 * Real.pi), (((trigGramSchmidt w (2 * n - 1) x * g x * w x : ℝ)) : ℂ) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hreal x]; push_cast; ring
    _ = 0 := by rw [intervalIntegral.integral_ofReal, hortho, Complex.ofReal_zero]

private lemma secondKindMonicOTP_sub_sin_mem_real (w : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ trigGramSchmidt w (2 * m) x - Real.sin ((m : ℕ) * x)) ∈
      trigPolySpaceReal (2 * m) := by
  rw [show (fun x : ℝ ↦ trigGramSchmidt w (2 * m) x - Real.sin ((m : ℕ) * x)) =
      -(trigBasisFun (2 * m) - trigGramSchmidt w (2 * m)) by ext x; simp [trigBasisFun_two_mul hm]]
  exact Submodule.neg_mem _ (trigBasisFun_sub_trigGramSchmidt_mem w (2 * m))

/-- Replacing `ϖ_{2m+1}` by `sin(mx)` inside weighted integrals against functions orthogonal to
`T_{2m}(ℝ)`. -/
theorem integral_mul_secondKindMonicOTP_eq_sin {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {m : ℕ} (hm : 1 ≤ m) {F : ℂ → ℂ} (hF_cont : Continuous fun x : ℝ ↦ F x)
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * m),
      ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * w x : ℝ) : ℂ) = 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), F x * secondKindMonicOTP w m x * (w x : ℂ)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        F x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ) := by
  have h0 := hortho _ (secondKindMonicOTP_sub_sin_mem_real w hm)
  have hP2_real : ∀ x : ℝ, secondKindMonicOTP w m x =
      ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) := fun x ↦
    complexifyTrigPoly_ofReal (trigGramSchmidt_mem w (2 * m)) x
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ F x * secondKindMonicOTP w m x * (w x : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_mul_ofReal_weight hw hF_cont
      ((differentiable_of_mem_trigPolySpaceComplex
        (secondKindMonicOTP_mem_trigPolySpaceComplex w m)).continuous.comp
        Complex.continuous_ofReal)
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ F x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_mul_ofReal_weight hw hF_cont
      (by fun_prop : Continuous fun x : ℝ ↦ ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ))
  have hsub : (∫ x in (0 : ℝ)..(2 * Real.pi), F x * secondKindMonicOTP w m x * (w x : ℂ)) -
      ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ) = 0 := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc (∫ x in (0 : ℝ)..(2 * Real.pi),
            (F x * secondKindMonicOTP w m x * (w x : ℂ) -
             F x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)))
        = ∫ x in (0 : ℝ)..(2 * Real.pi),
            F x * (((trigGramSchmidt w (2 * m) x - Real.sin ((m : ℕ) * x)) * w x : ℝ) : ℂ) :=
          intervalIntegral.integral_congr fun x _ ↦ by rw [hP2_real x]; push_cast; ring
      _ = 0 := h0
  exact sub_eq_zero.mp hsub

/-- Complex orthogonality of `ϖ_{2m+1}` against `T_{2m}(ℂ)`. -/
theorem integral_trigPoly_mul_secondKindMonicOTP_eq_zero {w : ℝ → ℝ}
    (hw : IsPeriodicWeight w) (m : ℕ) {R : ℂ → ℂ} (hR : R ∈ trigPolySpaceComplex (2 * m)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), R x * secondKindMonicOTP w m x * (w x : ℂ) = 0 := by
  obtain ⟨hRe_mem, hIm_mem⟩ := re_im_mem_trigPolySpaceReal_of_mem hR
  have hP2_real : ∀ x : ℝ, secondKindMonicOTP w m x =
      ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) := fun x ↦
    complexifyTrigPoly_ofReal (trigGramSchmidt_mem w (2 * m)) x
  have hre0 := hw.otpInner_trigGramSchmidt_mem hRe_mem
  have him0 := hw.otpInner_trigGramSchmidt_mem hIm_mem
  rw [otpInner_def] at hre0 him0
  have hR_cont : Continuous fun x : ℝ ↦ R x :=
    (differentiable_of_mem_trigPolySpaceComplex hR).continuous.comp Complex.continuous_ofReal
  have hr_int : IntervalIntegrable
      (fun x : ℝ ↦ (((R x).re : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_mul_ofReal_weight hw
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hR_cont))
      (Complex.continuous_ofReal.comp (continuous_trigGramSchmidt w (2 * m)))
  have hi_int : IntervalIntegrable
      (fun x : ℝ ↦ (((R x).im : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_mul_ofReal_weight hw
      (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hR_cont))
      (Complex.continuous_ofReal.comp (continuous_trigGramSchmidt w (2 * m)))
  have hre_c : ∫ x in (0 : ℝ)..(2 * Real.pi),
      (((R x).re : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ) = 0 := by
    calc (∫ x in (0 : ℝ)..(2 * Real.pi),
            (((R x).re : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ))
        = ∫ x in (0 : ℝ)..(2 * Real.pi),
            ((trigGramSchmidt w (2 * m) x * (R x).re * w x : ℝ) : ℂ) :=
          intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring
      _ = 0 := by rw [intervalIntegral.integral_ofReal, hre0, Complex.ofReal_zero]
  have him_c : ∫ x in (0 : ℝ)..(2 * Real.pi),
      (((R x).im : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ) = 0 := by
    calc (∫ x in (0 : ℝ)..(2 * Real.pi),
            (((R x).im : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ))
        = ∫ x in (0 : ℝ)..(2 * Real.pi),
            ((trigGramSchmidt w (2 * m) x * (R x).im * w x : ℝ) : ℂ) :=
          intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring
      _ = 0 := by rw [intervalIntegral.integral_ofReal, him0, Complex.ofReal_zero]
  calc (∫ x in (0 : ℝ)..(2 * Real.pi), R x * secondKindMonicOTP w m x * (w x : ℂ))
      = ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((((R x).re : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ) +
           Complex.I *
             ((((R x).im : ℝ) : ℂ) * ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) * (w x : ℂ))) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          rw [hP2_real x]
          conv_lhs => rw [← Complex.re_add_im (R x)]
          ring
    _ = 0 := by
        rw [intervalIntegral.integral_add hr_int (hi_int.const_mul Complex.I),
          intervalIntegral.integral_const_mul, hre_c, him_c, mul_zero, add_zero]

/-- Value of `∫₀^{2π} ϖ_{2m+1}(x) sin(mx) w(x) dx = β_m⁻²` (`m ≥ 1`). -/
theorem secondKindMonicOTP_integral_sin {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        secondKindMonicOTP w m x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ)) =
      ((secondKindLeadingCoeff w m : ℝ) : ℂ)⁻¹ ^ 2 := by
  have hP2_real : ∀ x : ℝ, secondKindMonicOTP w m x =
      ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) := fun x ↦
    complexifyTrigPoly_ofReal (trigGramSchmidt_mem w (2 * m)) x
  have hzero := hw.otpInner_trigGramSchmidt_mem (secondKindMonicOTP_sub_sin_mem_real w hm)
  have hnorm := secondKindLeadingCoeff_sq_mul_otpNormSq_monic hw m
  have hre_eq : (fun x : ℝ ↦ (secondKindMonicOTP w m (x : ℂ)).re) =
      trigGramSchmidt w (2 * m) := funext fun x ↦ by rw [hP2_real x]; simp
  rw [hre_eq, otpNormSq_eq_otpInner] at hnorm
  have hinner_sin : otpInner w (trigGramSchmidt w (2 * m)) (fun x ↦ Real.sin ((m : ℕ) * x)) =
      (secondKindLeadingCoeff w m)⁻¹ ^ 2 := by
    have hsub_eq : (fun x : ℝ ↦ trigGramSchmidt w (2 * m) x - Real.sin ((m : ℕ) * x)) =
        trigGramSchmidt w (2 * m) - fun x : ℝ ↦ Real.sin ((m : ℕ) * x) := rfl
    rw [hsub_eq, hw.otpInner_sub_right (continuous_trigGramSchmidt w (2 * m))
      (continuous_trigGramSchmidt w (2 * m)) (by fun_prop)] at hzero
    have hsq : otpInner w (trigGramSchmidt w (2 * m)) (trigGramSchmidt w (2 * m)) =
        (secondKindLeadingCoeff w m)⁻¹ ^ 2 := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hnorm)
    linarith
  calc (∫ x in (0 : ℝ)..(2 * Real.pi),
          secondKindMonicOTP w m x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ))
      = ∫ x in (0 : ℝ)..(2 * Real.pi),
          (((trigGramSchmidt w (2 * m) x * Real.sin ((m : ℕ) * x) * w x : ℝ)) : ℂ) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hP2_real x]; push_cast; ring
    _ = ((secondKindLeadingCoeff w m : ℝ) : ℂ)⁻¹ ^ 2 := by
        rw [intervalIntegral.integral_ofReal, ← otpInner_def, hinner_sin]; push_cast; rfl

/-- Complex exponential orthogonality (`k < n - 1`) and top moments (`k = n - 1`) of `ϖ_{2n-1}`
(`n ≥ 2`). -/
theorem secondKindMonicOTP_exp_ortho_and_top {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    (hn : 2 ≤ n) :
    (∀ k < n - 1,
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
          secondKindMonicOTP w (n - 1) τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) *
            (w τ : ℂ) = 0) ∧
        (∫ τ in (0 : ℝ)..(2 * Real.pi),
          secondKindMonicOTP w (n - 1) τ * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) *
            (w τ : ℂ) = 0)) ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        secondKindMonicOTP w (n - 1) τ * Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) *
          (w τ : ℂ) = -Complex.I * ((secondKindLeadingCoeff w (n - 1) : ℝ) : ℂ)⁻¹ ^ 2) ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        secondKindMonicOTP w (n - 1) τ * Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) *
          (w τ : ℂ) = Complex.I * ((secondKindLeadingCoeff w (n - 1) : ℝ) : ℂ)⁻¹ ^ 2) := by
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hF_cont : Continuous fun x : ℝ ↦ secondKindMonicOTP w m x :=
    (differentiable_of_mem_trigPolySpaceComplex
      (secondKindMonicOTP_mem_trigPolySpaceComplex w m)).continuous.comp Complex.continuous_ofReal
  have hortho_mem : ∀ g ∈ trigPolySpaceReal (2 * m),
      ∫ x in (0 : ℝ)..(2 * Real.pi), secondKindMonicOTP w m x * ((g x * w x : ℝ) : ℂ) = 0 := by
    intro g hg
    have ho := hw.otpInner_trigGramSchmidt_mem hg
    rw [otpInner_def] at ho
    have hreal : ∀ x : ℝ, secondKindMonicOTP w m (x : ℂ) =
        ((trigGramSchmidt w (2 * m) x : ℝ) : ℂ) := fun x ↦
      complexifyTrigPoly_ofReal (trigGramSchmidt_mem w (2 * m)) x
    calc (∫ x in (0 : ℝ)..(2 * Real.pi), secondKindMonicOTP w m x * ((g x * w x : ℝ) : ℂ))
        = ∫ x in (0 : ℝ)..(2 * Real.pi), (((trigGramSchmidt w (2 * m) x * g x * w x : ℝ)) : ℂ) :=
          intervalIntegral.integral_congr fun x _ ↦ by rw [hreal x]; push_cast; ring
      _ = 0 := by rw [intervalIntegral.integral_ofReal, ho, Complex.ofReal_zero]
  have hcos_top : ∫ x in (0 : ℝ)..(2 * Real.pi),
      secondKindMonicOTP w m x * ((Real.cos ((m : ℕ) * x) : ℝ) : ℂ) * (w x : ℂ) = 0 := by
    have hmem : (fun x : ℝ ↦ Real.cos ((m : ℕ) * x)) ∈ trigPolySpaceReal (2 * m) := by
      rw [show (fun x : ℝ ↦ Real.cos ((m : ℕ) * x)) = trigBasisFun (2 * m - 1) by
        ext x; rw [trigBasisFun_two_mul_sub_one hm]]
      exact trigBasisFun_mem_trigPolySpaceReal (by omega)
    simpa [mul_assoc] using hortho_mem _ hmem
  have hsin_top := secondKindMonicOTP_integral_sin hw hm
  have hci := intervalIntegrable_mul_ofReal_weight hw hF_cont
    (by fun_prop : Continuous fun x : ℝ ↦ ((Real.cos ((m : ℕ) * x) : ℝ) : ℂ))
  have hsi := intervalIntegrable_mul_ofReal_weight hw hF_cont
    (by fun_prop : Continuous fun x : ℝ ↦ ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ))
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · exact exp_ortho_of_integral_trigPolySpaceReal_eq_zero hw hm hF_cont
      (fun g hg ↦ hortho_mem g (trigPolySpaceReal_mono (by omega) hg)) hk
  · calc (∫ τ in (0 : ℝ)..(2 * Real.pi),
            secondKindMonicOTP w m τ * Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * (w τ : ℂ))
        = ∫ τ in (0 : ℝ)..(2 * Real.pi),
            (secondKindMonicOTP w m τ * ((Real.cos ((m : ℕ) * τ) : ℝ) : ℂ) * (w τ : ℂ) -
             Complex.I * (secondKindMonicOTP w m τ * ((Real.sin ((m : ℕ) * τ) : ℝ) : ℂ) *
               (w τ : ℂ))) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [exp_neg_I_mul_ofReal_eq_cos_sub_I_sin]; ring
      _ = -Complex.I * ((secondKindLeadingCoeff w m : ℝ) : ℂ)⁻¹ ^ 2 := by
          rw [intervalIntegral.integral_sub hci (hsi.const_mul _),
            intervalIntegral.integral_const_mul, hcos_top, hsin_top]; ring
  · calc (∫ τ in (0 : ℝ)..(2 * Real.pi),
            secondKindMonicOTP w m τ * Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * (w τ : ℂ))
        = ∫ τ in (0 : ℝ)..(2 * Real.pi),
            (secondKindMonicOTP w m τ * ((Real.cos ((m : ℕ) * τ) : ℝ) : ℂ) * (w τ : ℂ) +
             Complex.I * (secondKindMonicOTP w m τ * ((Real.sin ((m : ℕ) * τ) : ℝ) : ℂ) *
               (w τ : ℂ))) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [exp_I_mul_ofReal_eq_cos_add_I_sin]; ring
      _ = Complex.I * ((secondKindLeadingCoeff w m : ℝ) : ℂ)⁻¹ ^ 2 := by
          rw [intervalIntegral.integral_add hci (hsi.const_mul _),
            intervalIntegral.integral_const_mul, hcos_top, hsin_top]; ring

/-- Any member of `trigPolySpaceComplex m` is `2π`-periodic on `ℂ`. -/
theorem periodic_of_mem_trigPolySpaceComplex {m : ℕ} {F : ℂ → ℂ}
    (hF : F ∈ trigPolySpaceComplex m) : Function.Periodic F (2 * Real.pi) := by
  rw [mem_trigPolySpaceComplex_iff] at hF
  obtain ⟨c, hc⟩ := hF
  intro z
  rw [hc (z + 2 * Real.pi), hc z]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [periodic_trigBasisFunComplex k z]

/-- `2π`-periodicity of `z ↦ exp(-I n z)`. -/
theorem periodic_exp_neg_I_nat_mul (n : ℕ) :
    Function.Periodic (fun z : ℂ ↦ Complex.exp (-Complex.I * (n : ℂ) * z)) (2 * Real.pi) :=
  fun z ↦ by
    dsimp only
    have heq : -Complex.I * (n : ℂ) * (z + 2 * (Real.pi : ℂ)) =
        (-Complex.I * (n : ℂ) * z) + (((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast; ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Papers.arxiv_2103_03601

end

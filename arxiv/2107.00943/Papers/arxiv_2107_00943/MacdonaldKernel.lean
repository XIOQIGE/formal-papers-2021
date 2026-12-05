module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Macdonald Kernel, Generalized Laguerre Representation, and Weyl Integral

Analytic foundations for Section 1 of Semyon Yakubovich, *Discrete orthogonal polynomials
associated with Macdonald function* (`main.tex`), establishing
properties of $\rho_\mu(t) = 2 t^{\mu / 2} K_\mu(2 \sqrt{t})$, its generalized Laguerre integral
representation, right-sided Weyl fractional integral identities, and differential-difference
recurrence relations.

## Main declarations & source correspondence

- **Macdonald kernel $\rho_\mu(t)$** (Section 1, `line 100` & Eq. `(1.2)`, `lines 103–105`):
  `macdonaldKernel`, `macdonaldKernel_def`, `macdonaldKernel_of_ne_zero`, `macdonaldKernel_of_pos`,
  `integrableOn_macdonaldKernel_integrand_of_pos`, `integrableOn_macdonaldKernel_integrand`,
  `macdonaldKernel_eq_integral_of_pos`, `tendsto_macdonaldKernel_nhdsGT_zero`,
  `macdonaldKernel_zero_right`, `macdonaldKernel_eq_integral`, `macdonaldKernel_le_gamma`,
  `macdonaldKernel_pos_of_pos`, `macdonaldKernel_pos`, `macdonaldKernel_neg_left`,
  `macdonaldKernel_one_half`, `macdonaldKernel_neg_one_half`.
- **Asymptotics & generalized Laguerre representation** (Eqs. `(1.3)`–`(1.5)`, `lines 109–115`):
  `isBigO_macdonaldKernel_nhdsGT_zero`, `isBigO_macdonaldKernel_zero_nhdsGT_zero`,
  `isBigO_macdonaldKernel_atTop`, `genLaguerre`, `genLaguerre_zero`, `genLaguerre_one`,
  `genLaguerre_mul_add_two`, `X_mul_derivative_genLaguerre_succ`,
  `macdonaldKernel_eq_integral_genLaguerre`.
- **Right-sided Weyl fractional integral** (Eqs. `(1.6)`–`(1.8)`, `lines 120–129`):
  `weylRightIntegral`, `weylRightIntegral_def`, `WeylRightIntegrableAt`,
  `weylRightIntegrableAt_def`, `weylRightIntegrableAt_iff`, `weylRightIntegrableAt_macdonaldKernel`,
  `weylRightIntegral_macdonaldKernel`, `macdonaldKernel_eq_weylRightIntegral_zero`,
  `macdonaldKernel_add_eq_weylRightIntegral`, `iterate_smul_weylRightIntegral_one_macdonaldKernel`.
- **Derivatives & recurrences** (Eqs. `(1.9)`–`(1.11)`, `lines 134–142`):
  `hasDerivAt_macdonaldKernel`, `deriv_macdonaldKernel`, `contDiffOn_macdonaldKernel_Ioi`,
  `iteratedDeriv_macdonaldKernel`, `macdonaldKernel_add_one`,
  `macdonaldKernel_add_one_eq_sub_mul_deriv`.

## Formalization notes

None.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory Asymptotics Real Polynomial
open scoped Topology ContDiff Real

namespace Papers.arxiv_2107_00943

/-! ### Macdonald kernel $\rho_\mu(t)$ and integral representation -/

/-- Macdonald kernel $\rho_\mu(t) = 2 t^{\mu / 2} K_\mu(2 \sqrt{t})$ for $t \ne 0$, extended to
$t = 0$ by its right-hand limit along $\mathcal{N}_{>0}(0)$. -/
@[pp_nodot]
def macdonaldKernel (μ t : ℝ) : ℝ :=
  if t = 0 then limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ 2 * s ^ (μ / 2) * besselK μ (2 * √s))
  else 2 * t ^ (μ / 2) * besselK μ (2 * √t)

/-- Unfolds `macdonaldKernel` to its piecewise definition. -/
theorem macdonaldKernel_def (μ t : ℝ) :
    macdonaldKernel μ t =
      if t = 0 then limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ 2 * s ^ (μ / 2) * besselK μ (2 * √s))
      else 2 * t ^ (μ / 2) * besselK μ (2 * √t) := rfl

/-- Evaluation of `macdonaldKernel` at `t ≠ 0`. -/
theorem macdonaldKernel_of_ne_zero (μ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    macdonaldKernel μ t = 2 * t ^ (μ / 2) * besselK μ (2 * √t) := by
  rw [macdonaldKernel_def]; simp [ht]

/-- Evaluation of `macdonaldKernel` on `(0, ∞)`. -/
theorem macdonaldKernel_of_pos (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    macdonaldKernel μ t = 2 * t ^ (μ / 2) * besselK μ (2 * √t) :=
  macdonaldKernel_of_ne_zero μ ht.ne'

private lemma mul_pos_image_Ioi {c : ℝ} (hc : 0 < c) :
    (fun u : ℝ ↦ c * u) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨u, hu, hxu⟩ ↦ hxu ▸ mul_pos hc hu,
    fun hx ↦ ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩

private lemma integrableOn_mul_pos_Ioi {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun u : ℝ ↦ |c| • f (c * u)) (Ioi (0 : ℝ))) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  rw [← mul_pos_image_Ioi hc, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (((hasDerivAt_id' u).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn]
  exact hf

private lemma integral_mul_pos_Ioi {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), f x = ∫ u in Ioi (0 : ℝ), |c| • f (c * u) := by
  conv_lhs => rw [← mul_pos_image_Ioi hc]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (((hasDerivAt_id' u).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn]

private lemma macdonaldKernel_basset_pullback (μ : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    |√t| • (exp (-t / (√t * u) - √t * u) * (√t * u) ^ (μ - 1)) =
      t ^ (μ / 2) * (u ^ (μ - 1) * exp (-(2 * √t / 2) * (u + u⁻¹))) := by
  have hst : 0 < √t := sqrt_pos.mpr ht
  have hpow : √t * (√t * u) ^ (μ - 1) = t ^ (μ / 2) * u ^ (μ - 1) := by
    rw [mul_rpow hst.le hu.le, ← mul_assoc]; congr 1
    have h1 : (√t) ^ μ = √t * (√t) ^ (μ - 1) := by
      conv_lhs => rw [show μ = 1 + (μ - 1) by ring]; rw [rpow_add hst, rpow_one]
    rw [← h1, sqrt_eq_rpow, ← rpow_mul ht.le]; congr 1; ring
  have hexp : -t / (√t * u) - √t * u = -(2 * √t / 2) * (u + u⁻¹) := by
    field_simp [hst.ne', hu.ne']; rw [sq_sqrt ht.le]; ring
  rw [smul_eq_mul, abs_of_pos hst, hexp]; linear_combination exp (-(2 * √t / 2) * (u + u⁻¹)) * hpow

/-- For all `μ : ℝ` and `0 < t`, `x ↦ exp (-t / x - x) * x ^ (μ - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_macdonaldKernel_integrand_of_pos (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ exp (-t / x - x) * x ^ (μ - 1)) (Ioi (0 : ℝ)) :=
  integrableOn_mul_pos_Ioi (sqrt_pos.mpr ht) <| IntegrableOn.congr_fun
    ((integrableOn_bassetMacdonald μ (by positivity : 0 < 2 * √t)).const_mul (t ^ (μ / 2)))
    (fun u hu ↦ (macdonaldKernel_basset_pullback μ ht hu).symm) measurableSet_Ioi

/-- For `0 < μ` and `0 ≤ t`, `x ↦ exp (-t / x - x) * x ^ (μ - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_macdonaldKernel_integrand {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    IntegrableOn (fun x : ℝ ↦ exp (-t / x - x) * x ^ (μ - 1)) (Ioi (0 : ℝ)) := by
  refine (GammaIntegral_convergent hμ).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (rpow_pos_of_pos hx _))]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (rpow_nonneg hx.le _)
  rw [neg_div]; linarith [div_nonneg ht hx.le]

/-- Integral representation of `macdonaldKernel` on `(0, ∞)` for arbitrary real order `μ : ℝ`. -/
theorem macdonaldKernel_eq_integral_of_pos (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    macdonaldKernel μ t = ∫ x in Ioi (0 : ℝ), exp (-t / x - x) * x ^ (μ - 1) := by
  rw [integral_mul_pos_Ioi (sqrt_pos.mpr ht)]
  have hcongr : ∫ u in Ioi (0 : ℝ), |√t| • (exp (-t / (√t * u) - √t * u) * (√t * u) ^ (μ - 1)) =
      t ^ (μ / 2) * ∫ u in Ioi (0 : ℝ), u ^ (μ - 1) * exp (-(2 * √t / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ macdonaldKernel_basset_pullback μ ht hu
  rw [hcongr, macdonaldKernel_of_pos μ ht, besselK_eq_basset_integral μ (by positivity)]; ring

/-- Right-hand limit of `2 * s ^ (μ / 2) * K_μ(2 * √s)` at `0` for `0 < μ`. -/
theorem tendsto_macdonaldKernel_nhdsGT_zero {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun s : ℝ ↦ 2 * s ^ (μ / 2) * besselK μ (2 * √s)) (𝓝[>] 0) (𝓝 (Gamma μ)) := by
  have hev : (fun s : ℝ ↦ ∫ x in Ioi (0 : ℝ), exp (-s / x - x) * x ^ (μ - 1)) =ᶠ[𝓝[>] 0]
      fun s : ℝ ↦ 2 * s ^ (μ / 2) * besselK μ (2 * √s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [← macdonaldKernel_eq_integral_of_pos μ hs, macdonaldKernel_of_pos μ hs]
  refine Tendsto.congr' hev ?_; rw [Gamma_eq_integral hμ]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ exp (-x) * x ^ (μ - 1)) ?_ ?_ (GammaIntegral_convergent hμ) ?_
  · exact Eventually.of_forall fun s ↦ (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (rpow_pos_of_pos hx _))]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (rpow_nonneg hx.le _)
    rw [neg_div]; linarith [div_nonneg hs.le hx.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hcont : Continuous (fun s : ℝ ↦ exp (-s / x - x) * x ^ (μ - 1)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Value of `macdonaldKernel` at `t = 0` for `0 < μ`: `macdonaldKernel μ 0 = Gamma μ`. -/
@[simp, grind =]
theorem macdonaldKernel_zero_right {μ : ℝ} (hμ : 0 < μ) : macdonaldKernel μ 0 = Gamma μ := by
  rw [macdonaldKernel_def]; simp [(tendsto_macdonaldKernel_nhdsGT_zero hμ).limUnder_eq]

/-- Integral representation of `macdonaldKernel` on `[0, ∞)` for `0 < μ`. -/
theorem macdonaldKernel_eq_integral {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    macdonaldKernel μ t = ∫ x in Ioi (0 : ℝ), exp (-t / x - x) * x ^ (μ - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [macdonaldKernel_zero_right hμ, Gamma_eq_integral hμ]
  · exact macdonaldKernel_eq_integral_of_pos μ ht_pos

/-- Upper bound `macdonaldKernel μ t ≤ Gamma μ` for `0 < μ` and `0 ≤ t`. -/
theorem macdonaldKernel_le_gamma {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    macdonaldKernel μ t ≤ Gamma μ := by
  rw [macdonaldKernel_eq_integral hμ ht, Gamma_eq_integral hμ]
  refine setIntegral_mono_on (integrableOn_macdonaldKernel_integrand hμ ht)
    (GammaIntegral_convergent hμ) measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (rpow_nonneg hx.le _)
  rw [neg_div]; linarith [div_nonneg ht hx.le]

/-- Strict positivity of `macdonaldKernel` on `(0, ∞)` for every `μ : ℝ`. -/
theorem macdonaldKernel_pos_of_pos (μ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < macdonaldKernel μ t := by
  rw [macdonaldKernel_of_pos μ ht]
  exact mul_pos (mul_pos two_pos (rpow_pos_of_pos ht _)) (besselK_pos μ (by positivity))

/-- Strict positivity of `macdonaldKernel` on `[0, ∞)` for `0 < μ`. -/
theorem macdonaldKernel_pos {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) : 0 < macdonaldKernel μ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [macdonaldKernel_zero_right hμ]; exact Gamma_pos_of_pos hμ
  · exact macdonaldKernel_pos_of_pos μ ht_pos

/-- Order reflection identity `macdonaldKernel (-μ) t = t ^ (-μ) * macdonaldKernel μ t` for
`0 < t`. -/
theorem macdonaldKernel_neg_left (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    macdonaldKernel (-μ) t = t ^ (-μ) * macdonaldKernel μ t := by
  rw [macdonaldKernel_of_pos (-μ) ht, macdonaldKernel_of_pos μ ht, besselK_neg_left]
  have hpow : t ^ (-μ) * t ^ (μ / 2) = t ^ ((-μ) / 2) := by rw [← rpow_add ht]; congr 1; ring
  linear_combination -2 * besselK μ (2 * √t) * hpow

/-- Closed form of `macdonaldKernel` at `μ = 1 / 2`: `√π * exp (-2 * √t)` for `0 ≤ t`. -/
theorem macdonaldKernel_one_half {t : ℝ} (ht : 0 ≤ t) :
    macdonaldKernel (1 / 2) t = √π * exp (-2 * √t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [macdonaldKernel_zero_right (by norm_num : (0 : ℝ) < 1 / 2), Gamma_one_half_eq]; simp
  · rw [macdonaldKernel_of_pos (1 / 2) ht_pos]
    have hK := sqrt_mul_exp_mul_besselK_one_half (by positivity : 0 < 2 * √t)
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    have hrt : √(2 * (2 * √t) / π) = 2 * t ^ ((1 / 2 : ℝ) / 2) / √π := by
      rw [show 2 * (2 * √t) / π = 4 * √t / π by ring, sqrt_div (by positivity),
        sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, sqrt_eq_rpow t,
        sqrt_eq_rpow (t ^ (1 / 2 : ℝ)), ← rpow_mul ht_pos.le]; congr 2; norm_num
    rw [hrt] at hK
    have hexp : exp (-2 * √t) * exp (2 * √t) = 1 := by rw [← exp_add]; norm_num
    have hmul := congrArg (fun z ↦ √π * exp (-2 * √t) * z) hK
    have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have hsimp : √π * exp (-2 * √t) *
        (2 * t ^ ((1 / 2 : ℝ) / 2) / √π * exp (2 * √t) * besselK (1 / 2) (2 * √t)) =
        2 * t ^ ((1 / 2 : ℝ) / 2) * besselK (1 / 2) (2 * √t) := by
      calc _ = (√π / √π) * (exp (-2 * √t) * exp (2 * √t)) *
              (2 * t ^ ((1 / 2 : ℝ) / 2) * besselK (1 / 2) (2 * √t)) := by ring
        _ = _ := by rw [div_self hpi, hexp, one_mul, one_mul]
    linarith

/-- Closed form of `macdonaldKernel` at `μ = -1 / 2`: `√π / √t * exp (-2 * √t)` for `0 < t`. -/
theorem macdonaldKernel_neg_one_half {t : ℝ} (ht : 0 < t) :
    macdonaldKernel (-1 / 2) t = √π / √t * exp (-2 * √t) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, macdonaldKernel_neg_left (1 / 2) ht,
    macdonaldKernel_one_half ht.le, rpow_neg ht.le, ← sqrt_eq_rpow]; ring

/-! ### Small-argument and large-argument asymptotics -/

/-- Small-argument asymptotic bound for `μ ≠ 0`. -/
theorem isBigO_macdonaldKernel_nhdsGT_zero {μ : ℝ} (hμ : μ ≠ 0) :
    macdonaldKernel μ =O[𝓝[>] 0] (fun t ↦ t ^ ((μ - |μ|) / 2)) := by
  rw [isBigO_iff]
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · refine ⟨Gamma (-μ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hneg_eq : macdonaldKernel μ t = t ^ μ * macdonaldKernel (-μ) t := by
      simpa using macdonaldKernel_neg_left (-μ) ht
    have hexp : (μ - |μ|) / 2 = μ := by rw [abs_of_neg hμ_neg]; ring
    rw [hneg_eq, hexp, norm_eq_abs, norm_eq_abs,
      abs_of_pos (mul_pos (rpow_pos_of_pos ht _) (macdonaldKernel_pos_of_pos (-μ) ht)),
      abs_of_pos (rpow_pos_of_pos ht _), mul_comm (t ^ μ)]
    exact mul_le_mul_of_nonneg_right (macdonaldKernel_le_gamma (neg_pos.mpr hμ_neg) ht.le)
      (rpow_nonneg ht.le _)
  · exact absurd rfl hμ
  · refine ⟨Gamma μ, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hexp : (μ - |μ|) / 2 = 0 := by rw [abs_of_pos hμ_pos]; ring
    rw [hexp, rpow_zero, norm_eq_abs, norm_one, mul_one,
      abs_of_pos (macdonaldKernel_pos_of_pos μ ht)]
    exact macdonaldKernel_le_gamma hμ_pos ht.le

/-- Small-argument logarithmic asymptotic bound at `μ = 0`. -/
theorem isBigO_macdonaldKernel_zero_nhdsGT_zero : macdonaldKernel 0 =O[𝓝[>] 0] Real.log := by
  rw [isBigO_iff]; refine ⟨3, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ⟨ht0, ht4⟩
  have h2st_le : 2 * √t ≤ 2 := by
    have hsq : √t ≤ 1 / 2 := by rw [sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    linarith
  have hk_le := besselK_zero_le_log_two_div_add_exp_neg_one (by positivity : 0 < 2 * √t) h2st_le
  have hlog_div : log (2 / (2 * √t)) = -log t / 2 := by
    rw [show 2 / (2 * √t) = (√t)⁻¹ by field_simp [(sqrt_pos.mpr ht0).ne'],
      log_inv, log_sqrt ht0.le]; ring
  have ht_lt_exp : t < exp (-1) := by
    have hexp_gt : (1 / 4 : ℝ) < exp (-1) := by
      rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
      exact exp_one_lt_three.trans (by norm_num)
    exact ht4.trans hexp_gt
  have hlog_lt : log t < -1 := by have h := log_lt_log ht0 ht_lt_exp; rwa [log_exp] at h
  have hexp_lt : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (macdonaldKernel_pos_of_pos 0 ht0),
    abs_of_neg (by linarith : log t < 0), macdonaldKernel_of_pos 0 ht0, zero_div, rpow_zero,
    mul_one]; linarith

/-- Large-argument asymptotic bound for `macdonaldKernel` as `t → ∞`. -/
theorem isBigO_macdonaldKernel_atTop (μ : ℝ) :
    macdonaldKernel μ =O[atTop] (fun t ↦ t ^ (μ / 2 - 1 / 4) * exp (-2 * √t)) := by
  rw [isBigO_iff]; refine ⟨2 * √π * exp (μ ^ 2 / 4), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hst1 : 1 ≤ √t := one_le_sqrt.mpr ht1
  have hst : 0 < √t := sqrt_pos.mpr ht
  have hK := besselK_le_sqrt_two_mul_pi_div_mul_exp μ (by positivity : 0 < 2 * √t)
  have hrad : √(2 * π / (2 * √t)) = √π * t ^ (-(1 / 4 : ℝ)) := by
    rw [show 2 * π / (2 * √t) = π / √t by field_simp [hst.ne'], sqrt_div pi_pos.le, div_eq_mul_inv,
      sqrt_eq_rpow t, sqrt_eq_rpow (t ^ (1 / 2 : ℝ)), ← rpow_mul ht.le, ← rpow_neg ht.le]
    congr 2; norm_num
  have hexp_le : exp (-(2 * √t) + μ ^ 2 / (2 * (2 * √t))) ≤ exp (μ ^ 2 / 4) * exp (-2 * √t) := by
    rw [← exp_add]; refine exp_le_exp.mpr ?_
    have hdiv : μ ^ 2 / (2 * (2 * √t)) ≤ μ ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg μ) (by norm_num) (by linarith)
    linarith
  have hpow : t ^ (μ / 2) * t ^ (-(1 / 4 : ℝ)) = t ^ (μ / 2 - 1 / 4) := by
    rw [← rpow_add ht, ← sub_eq_add_neg]
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (macdonaldKernel_pos_of_pos μ ht),
    abs_of_pos (mul_pos (rpow_pos_of_pos ht _) (exp_pos _)), macdonaldKernel_of_pos μ ht]
  calc 2 * t ^ (μ / 2) * besselK μ (2 * √t)
      ≤ 2 * t ^ (μ / 2) * (√(2 * π / (2 * √t)) * exp (-(2 * √t) + μ ^ 2 / (2 * (2 * √t)))) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ 2 * t ^ (μ / 2) * ((√π * t ^ (-(1 / 4 : ℝ))) * (exp (μ ^ 2 / 4) * exp (-2 * √t))) := by
        rw [hrad]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
    _ = 2 * √π * exp (μ ^ 2 / 4) * (t ^ (μ / 2 - 1 / 4) * exp (-2 * √t)) := by
        linear_combination 2 * √π * exp (μ ^ 2 / 4) * exp (-2 * √t) * hpow

/-! ### Generalized Laguerre polynomial representation of $\rho_\mu$ -/

/-- Generalized Laguerre polynomial $L_n^{(\alpha)} \in \mathbb{R}[X]$ of degree $n$ and real
parameter $\alpha$, defined recursively by $(n + 2) L_{n+2}^{(\alpha)} =
(2n + 3 + \alpha - X) L_{n+1}^{(\alpha)} - (n + \alpha + 1) L_n^{(\alpha)}$ with
$L_0^{(\alpha)} = 1$ and $L_1^{(\alpha)} = \alpha + 1 - X$. -/
def genLaguerre (α : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (α + 1) - X
  | n + 2 => C (1 / ((n : ℝ) + 2)) *
      ((C (2 * (n : ℝ) + 3 + α) - X) * genLaguerre α (n + 1) -
        C ((n : ℝ) + α + 1) * genLaguerre α n)

/-- The degree-`0` generalized Laguerre polynomial is `1`. -/
@[simp, grind =] theorem genLaguerre_zero (α : ℝ) : genLaguerre α 0 = 1 := by simp [genLaguerre]

/-- The degree-`1` generalized Laguerre polynomial is `C (α + 1) - X`. -/
@[simp, grind =]
theorem genLaguerre_one (α : ℝ) : genLaguerre α 1 = C (α + 1) - X := by simp [genLaguerre]

/-- Three-term recurrence for generalized Laguerre polynomials:
`C (n + 2) * genLaguerre α (n + 2) = (C (2 * n + 3 + α) - X) * genLaguerre α (n + 1) -
C (n + α + 1) * genLaguerre α n`. -/
theorem genLaguerre_mul_add_two (α : ℝ) (n : ℕ) :
    C ((n : ℝ) + 2) * genLaguerre α (n + 2) =
      (C (2 * (n : ℝ) + 3 + α) - X) * genLaguerre α (n + 1) -
        C ((n : ℝ) + α + 1) * genLaguerre α n := by
  simp only [genLaguerre, ← mul_assoc, ← map_mul,
    mul_one_div_cancel (by positivity : (n : ℝ) + 2 ≠ 0), map_one, one_mul]

/-- Weighted derivative identity
`X * derivative (genLaguerre α (n + 1)) = C (n + 1) * genLaguerre α (n + 1) -
C (n + α + 1) * genLaguerre α n`. -/
theorem X_mul_derivative_genLaguerre_succ (α : ℝ) (n : ℕ) :
    X * derivative (genLaguerre α (n + 1)) =
      C ((n : ℝ) + 1) * genLaguerre α (n + 1) - C ((n : ℝ) + α + 1) * genLaguerre α n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [genLaguerre_one, genLaguerre_zero, derivative_sub, derivative_C, derivative_X]
      simp only [Nat.cast_zero, zero_add, map_one, one_mul, mul_one, zero_sub]; ring
    · have hrec := genLaguerre_mul_add_two α 0
      have hdiff := congr(X * $(congrArg derivative hrec))
      simp only [Nat.cast_zero, zero_add, genLaguerre_one, genLaguerre_zero, derivative_mul,
        derivative_C, zero_mul, derivative_sub, derivative_X, derivative_one, mul_zero,
        sub_zero] at hrec hdiff
      have hcomb : C (2 : ℝ) * (X * derivative (genLaguerre α 2)) =
          C (2 : ℝ) * (C (2 : ℝ) * genLaguerre α 2 - C (1 + α + 1) * (C (α + 1) - X)) := by
        linear_combination (norm := (simp only [map_add, map_ofNat, map_one]; ring_nf))
          hdiff - C (2 : ℝ) * hrec
      have hgoal := mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) hcomb
      rw [genLaguerre_one]
      linear_combination
        (norm := (simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, map_zero, map_add,
          map_ofNat, map_one]; ring)) hgoal
    · have hrec1 := genLaguerre_mul_add_two α (m + 1)
      have hrec0 := genLaguerre_mul_add_two α m
      have hdiff := congr(X * $(congrArg derivative hrec1))
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
        derivative_X] at hdiff
      have ih1 := ih (m + 1) (Nat.lt_succ_self (m + 1))
      have ih0 := ih m (Nat.lt_succ_of_lt (Nat.lt_succ_self m))
      change C (((m + 1 : ℕ) : ℝ) + 2) * genLaguerre α (m + 3) =
        (C (2 * ((m + 1 : ℕ) : ℝ) + 3 + α) - X) * genLaguerre α (m + 2) -
          C (((m + 1 : ℕ) : ℝ) + α + 1) * genLaguerre α (m + 1) at hrec1
      change X * (C (((m + 1 : ℕ) : ℝ) + 2) * derivative (genLaguerre α (m + 3))) =
        X * ((0 - 1) * genLaguerre α (m + 2) +
          (C (2 * ((m + 1 : ℕ) : ℝ) + 3 + α) - X) * derivative (genLaguerre α (m + 2)) -
          C (((m + 1 : ℕ) : ℝ) + α + 1) * derivative (genLaguerre α (m + 1))) at hdiff
      change X * derivative (genLaguerre α (m + 2)) =
        C (((m + 1 : ℕ) : ℝ) + 1) * genLaguerre α (m + 2) -
          C (((m + 1 : ℕ) : ℝ) + α + 1) * genLaguerre α (m + 1) at ih1
      change X * derivative (genLaguerre α (m + 3)) =
        C (((m + 2 : ℕ) : ℝ) + 1) * genLaguerre α (m + 3) -
          C (((m + 2 : ℕ) : ℝ) + α + 1) * genLaguerre α (m + 2)
      push_cast at hrec1 hrec0 hdiff ih1 ih0 ⊢
      have hne3 : (m : ℝ) + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcomb : C ((m : ℝ) + 3) * (X * derivative (genLaguerre α (m + 3))) =
          C ((m : ℝ) + 3) *
            (C ((m : ℝ) + 3) * genLaguerre α (m + 3) -
              C ((m : ℝ) + α + 3) * genLaguerre α (m + 2)) := by
        linear_combination (norm := (simp only [map_add, map_mul, map_ofNat, map_one]; ring))
          hdiff + (C (2 * ((m : ℝ) + 1) + 3 + α) - X) * ih1 - C ((m : ℝ) + 1 + α + 1) * ih0 +
            C ((m : ℝ) + 1 + α + 1) * hrec0 - C ((m : ℝ) + 3) * hrec1
      have hgoal := mul_left_cancel₀ (C_ne_zero.mpr hne3) hcomb
      linear_combination (norm := (simp only [map_add, map_ofNat, map_one]; ring)) hgoal

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ ∑ i ∈ s, f i x) (Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_rpow_mul_exp_mul_eval (P : ℝ[X]) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * exp (-x - t / x) * P.eval x) (Ioi (0 : ℝ)) := by
  have hsum : IntegrableOn (fun x : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (exp (-t / x - x) * x ^ ((α + (j : ℝ)) - 1))) (Ioi (0 : ℝ)) :=
    integrableOn_finset_sum_Ioi (Finset.range (P.natDegree + 1)) fun j _ ↦
      (integrableOn_macdonaldKernel_integrand_of_pos (α + (j : ℝ)) ht).const_mul (P.coeff j)
  refine hsum.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [P.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : x ^ (α - 1) * x ^ j = x ^ ((α + (j : ℝ)) - 1) := by
    rw [← rpow_natCast x j, ← rpow_add hx]; congr 1; ring
  rw [show -x - t / x = -t / x - x by ring]
  calc P.coeff j * (exp (-t / x - x) * x ^ ((α + (j : ℝ)) - 1))
      = P.coeff j * exp (-t / x - x) * (x ^ (α - 1) * x ^ j) := by rw [hpow]; ring
    _ = x ^ (α - 1) * exp (-t / x - x) * (P.coeff j * x ^ j) := by ring

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_rpow_mul_exp_nhdsGT_zero (β : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ x ^ β * exp (-x - t / x)) (𝓝[>] 0) (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ ↦ x⁻¹ ^ (-β) * exp (-t * x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-β) t ht).comp tendsto_inv_nhdsGT_zero
  refine squeeze_zero_norm' ?_ htop
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos hx _) (exp_pos _)),
    inv_rpow hx.le, ← rpow_neg hx.le, neg_neg]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg hx.le _)
  rw [div_eq_mul_inv]; linarith

private lemma tendsto_rpow_mul_exp_atTop (β : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ x ^ β * exp (-x - t / x)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β 1 zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos hx _) (exp_pos _))]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg hx.le _)
  linarith [div_nonneg ht.le hx.le]

private lemma hasDerivAt_rpow_mul_exp (μ : ℝ) (n : ℕ) {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ s ^ (μ + (n : ℝ) + 1) * exp (-s - t / s))
      (((μ + (n : ℝ) + 1) * x ^ (μ + (n : ℝ)) - x ^ (μ + (n : ℝ) + 1) +
        t * x ^ (μ + (n : ℝ) - 1)) * exp (-x - t / x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (μ + (n : ℝ) + 1))
      ((μ + (n : ℝ) + 1) * x ^ (μ + (n : ℝ) + 1 - 1)) x := hasDerivAt_rpow_const (Or.inl hx.ne')
  have hinv : HasDerivAt (fun s : ℝ ↦ t / s) (-t / x ^ 2) x :=
    (((hasDerivAt_inv hx.ne').const_mul t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (div_eq_mul_inv t s).symm)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s - t / s)) (exp (-x - t / x) * (-1 - (-t / x ^ 2))) x :=
    (Real.hasDerivAt_exp _).comp x ((hasDerivAt_id' x).neg.sub hinv)
  refine (h1.mul h2).congr_deriv ?_
  have hp1 : x ^ (μ + (n : ℝ) + 1 - 1) = x ^ (μ + (n : ℝ)) := by congr 1; ring
  have hp2 : x ^ (μ + (n : ℝ) + 1) = x ^ (μ + (n : ℝ)) * x := by rw [rpow_add hx, rpow_one]
  have hp3 : x ^ (μ + (n : ℝ) - 1) = x ^ (μ + (n : ℝ)) * x⁻¹ := by
    rw [sub_eq_add_neg, rpow_add hx, rpow_neg hx.le, rpow_one]
  rw [hp1, hp2, hp3]; field_simp [hx.ne']; ring

private lemma genLaguerre_ibp_identity (μ : ℝ) (n : ℕ) {t x : ℝ} (hx : 0 < x) :
    (((μ + (n : ℝ) + 1) * x ^ (μ + (n : ℝ)) - x ^ (μ + (n : ℝ) + 1) +
        t * x ^ (μ + (n : ℝ) - 1)) * exp (-x - t / x)) * (genLaguerre μ n).eval x +
      (x ^ (μ + (n : ℝ) + 1) * exp (-x - t / x)) * (derivative (genLaguerre μ n)).eval x =
    ((n : ℝ) + 1) *
        (x ^ (μ + ((n + 1 : ℕ) : ℝ) - 1) * exp (-x - t / x) * (genLaguerre μ (n + 1)).eval x) +
      t * (x ^ (μ + (n : ℝ) - 1) * exp (-x - t / x) * (genLaguerre μ n).eval x) := by
  have hp_succ : x ^ (μ + ((n + 1 : ℕ) : ℝ) - 1) = x ^ (μ + (n : ℝ)) := by congr 1; push_cast; ring
  have hp_top : x ^ (μ + (n : ℝ) + 1) = x ^ (μ + (n : ℝ)) * x := by rw [rpow_add hx, rpow_one]
  rw [hp_succ, hp_top]
  cases n with
  | zero =>
    rw [genLaguerre_zero, derivative_one, genLaguerre_one]
    simp only [Nat.cast_zero, add_zero, eval_one, eval_zero, mul_one, mul_zero, eval_sub, eval_C,
      eval_X]; ring
  | succ m =>
    have hd := congrArg (fun p : ℝ[X] ↦ p.eval x) (X_mul_derivative_genLaguerre_succ μ m)
    have hr := congrArg (fun p : ℝ[X] ↦ p.eval x) (genLaguerre_mul_add_two μ m)
    simp only [eval_mul, eval_X, eval_sub, eval_C] at hd hr; push_cast at hd hr ⊢
    rw [show μ + ((m : ℝ) + 1) = μ + (m : ℝ) + 1 by ring]
    linear_combination x ^ (μ + (m : ℝ) + 1) * exp (-x - t / x) * (hd - hr)

/-- Generalized Laguerre integral representation of `macdonaldKernel` for `0 < t` and `n : ℕ`. -/
theorem macdonaldKernel_eq_integral_genLaguerre (μ : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (-1 : ℝ) ^ n * t ^ n / (n.factorial : ℝ) * macdonaldKernel μ t =
      ∫ x in Ioi (0 : ℝ), x ^ (μ + (n : ℝ) - 1) * exp (-x - t / x) * (genLaguerre μ n).eval x := by
  induction n with
  | zero =>
    rw [macdonaldKernel_eq_integral_of_pos μ ht]
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
      add_zero, genLaguerre_zero, eval_one, mul_one]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring_nf
  | succ n ih =>
    let u : ℝ → ℝ := fun x ↦ x ^ (μ + (n : ℝ) + 1) * exp (-x - t / x)
    let u' : ℝ → ℝ := fun x ↦ ((μ + (n : ℝ) + 1) * x ^ (μ + (n : ℝ)) -
      x ^ (μ + (n : ℝ) + 1) + t * x ^ (μ + (n : ℝ) - 1)) * exp (-x - t / x)
    let v : ℝ → ℝ := fun x ↦ (genLaguerre μ n).eval x
    let v' : ℝ → ℝ := fun x ↦ (derivative (genLaguerre μ n)).eval x
    let f1 : ℝ → ℝ := fun x ↦
      x ^ (μ + ((n + 1 : ℕ) : ℝ) - 1) * exp (-x - t / x) * (genLaguerre μ (n + 1)).eval x
    let f0 : ℝ → ℝ := fun x ↦ x ^ (μ + (n : ℝ) - 1) * exp (-x - t / x) * (genLaguerre μ n).eval x
    have hf1_int : IntegrableOn f1 (Ioi (0 : ℝ)) :=
      integrableOn_rpow_mul_exp_mul_eval (genLaguerre μ (n + 1)) (μ + ((n + 1 : ℕ) : ℝ)) ht
    have hf0_int : IntegrableOn f0 (Ioi (0 : ℝ)) :=
      integrableOn_rpow_mul_exp_mul_eval (genLaguerre μ n) (μ + (n : ℝ)) ht
    have hsum_int : IntegrableOn (fun x ↦ ((n : ℝ) + 1) * f1 x + t * f0 x) (Ioi (0 : ℝ)) :=
      (hf1_int.const_mul ((n : ℝ) + 1)).add (hf0_int.const_mul t)
    have huv_int : IntegrableOn (u' * v + u * v') (Ioi (0 : ℝ)) :=
      hsum_int.congr_fun (fun x (hx : 0 < x) ↦ (genLaguerre_ibp_identity μ n hx).symm)
        measurableSet_Ioi
    have hev_pos : ∀ x : ℝ, 0 < x →
        (u * v) x = ∑ j ∈ Finset.range ((genLaguerre μ n).natDegree + 1),
          (genLaguerre μ n).coeff j * (x ^ (μ + (n : ℝ) + 1 + (j : ℝ)) * exp (-x - t / x)) := by
      intro x hx; dsimp only [Pi.mul_apply, u, v]
      rw [(genLaguerre μ n).eval_eq_sum_range' (Nat.lt_succ_self _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : x ^ (μ + (n : ℝ) + 1) * x ^ j = x ^ (μ + (n : ℝ) + 1 + (j : ℝ)) := by
        rw [← rpow_natCast x j, ← rpow_add hx]
      linear_combination (genLaguerre μ n).coeff j * exp (-x - t / x) * hpow
    have hlim_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx using (hev_pos x hx).symm) ?_
      refine tendsto_finset_sum_zero (Finset.range ((genLaguerre μ n).natDegree + 1)) fun j _ ↦ ?_
      simpa using (tendsto_rpow_mul_exp_nhdsGT_zero (μ + (n : ℝ) + 1 + (j : ℝ)) ht).const_mul
        ((genLaguerre μ n).coeff j)
    have hlim_top : Tendsto (u * v) atTop (𝓝 0) := by
      refine Tendsto.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (hev_pos x hx).symm) ?_
      refine tendsto_finset_sum_zero (Finset.range ((genLaguerre μ n).natDegree + 1)) fun j _ ↦ ?_
      simpa using (tendsto_rpow_mul_exp_atTop (μ + (n : ℝ) + 1 + (j : ℝ)) ht).const_mul
        ((genLaguerre μ n).coeff j)
    have hibp := integral_Ioi_deriv_mul_eq_sub
      (fun x (hx : 0 < x) ↦ hasDerivAt_rpow_mul_exp μ n hx)
      (fun x _ ↦ (genLaguerre μ n).hasDerivAt x) huv_int hlim_zero hlim_top
    rw [sub_self] at hibp
    have hcongr : ∫ x in Ioi (0 : ℝ), (u' * v + u * v') x =
        ((n : ℝ) + 1) * (∫ x in Ioi (0 : ℝ), f1 x) + t * (∫ x in Ioi (0 : ℝ), f0 x) := by
      dsimp only [Pi.add_apply, Pi.mul_apply, u, u', v, v']
      rw [setIntegral_congr_fun measurableSet_Ioi
          (fun x (hx : 0 < x) ↦ genLaguerre_ibp_identity μ n hx),
        integral_add (hf1_int.const_mul _) (hf0_int.const_mul _),
        integral_const_mul, integral_const_mul]
    dsimp only [Pi.add_apply, Pi.mul_apply, u, u', v, v'] at hcongr
    have hibp' : ((n : ℝ) + 1) * (∫ x in Ioi (0 : ℝ), f1 x) +
        t * (∫ x in Ioi (0 : ℝ), f0 x) = 0 := hcongr.symm.trans hibp
    rw [← ih] at hibp'; dsimp only [f1] at hibp'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hfac_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf1_eq : (∫ x in Ioi (0 : ℝ),
        x ^ (μ + ((n + 1 : ℕ) : ℝ) - 1) * exp (-x - t / x) * (genLaguerre μ (n + 1)).eval x) =
        -(t * ((-1 : ℝ) ^ n * t ^ n / (n.factorial : ℝ) * macdonaldKernel μ t)) /
          ((n : ℝ) + 1) := by
      rw [eq_div_iff hn1, mul_comm]; linear_combination hibp'
    rw [hf1_eq, pow_succ, pow_succ, hfac_succ]; field_simp [hn1, hnf]

/-! ### Right-sided Riemann–Liouville / Weyl fractional integral -/

/-- Right-sided Riemann–Liouville (Weyl) fractional integral of order `α` at `t`. -/
def weylRightIntegral (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Gamma α)⁻¹ * ∫ x in Ioi t, (x - t) ^ (α - 1) * f x

/-- Unfolds `weylRightIntegral`. -/
theorem weylRightIntegral_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    weylRightIntegral α f t = (Gamma α)⁻¹ * ∫ x in Ioi t, (x - t) ^ (α - 1) * f x := rfl

/-- Pointwise integrability predicate for `weylRightIntegral α f t`. -/
def WeylRightIntegrableAt (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ (x - t) ^ (α - 1) * f x) (Ioi t)

/-- Unfolds `WeylRightIntegrableAt`. -/
theorem weylRightIntegrableAt_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    WeylRightIntegrableAt α f t ↔ IntegrableOn (fun x : ℝ ↦ (x - t) ^ (α - 1) * f x) (Ioi t) :=
  Iff.rfl

@[simp, grind =] theorem weylRightIntegrableAt_iff {α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    WeylRightIntegrableAt α f t ↔ IntegrableOn (fun x : ℝ ↦ (x - t) ^ (α - 1) * f x) (Ioi t) :=
  Iff.rfl

private lemma exp_neg_div_gamma_pullback {α y v : ℝ} (hy : 0 < y) (hv : 0 < v) :
    |y| • (exp (-(y * v) / y) * (y * v) ^ (α - 1)) = y ^ α * (exp (-v) * v ^ (α - 1)) := by
  rw [smul_eq_mul, abs_of_pos hy, show -(y * v) / y = -v by field_simp [hy.ne'],
    mul_rpow hy.le hv.le]
  have hy_pow : y ^ α = y * y ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]; rw [rpow_add hy, rpow_one]
  linear_combination -exp (-v) * v ^ (α - 1) * hy_pow

private lemma integrableOn_exp_neg_div_mul_rpow {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ exp (-u / y) * u ^ (α - 1)) (Ioi (0 : ℝ)) :=
  integrableOn_mul_pos_Ioi hy <|
    IntegrableOn.congr_fun ((GammaIntegral_convergent hα).const_mul (y ^ α))
      (fun _ hv ↦ (exp_neg_div_gamma_pullback hy hv).symm) measurableSet_Ioi

private lemma integral_exp_neg_div_mul_rpow {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    ∫ u in Ioi (0 : ℝ), exp (-u / y) * u ^ (α - 1) = y ^ α * Gamma α := by
  rw [integral_mul_pos_Ioi hy]
  have hcongr : ∫ v in Ioi (0 : ℝ), |y| • (exp (-(y * v) / y) * (y * v) ^ (α - 1)) =
      y ^ α * ∫ v in Ioi (0 : ℝ), exp (-v) * v ^ (α - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ exp_neg_div_gamma_pullback hy hv
  rw [hcongr, ← Gamma_eq_integral hα]

private lemma add_left_image_Ioi_zero (t : ℝ) : (fun u : ℝ ↦ t + u) '' Ioi (0 : ℝ) = Ioi t := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨u, hu, hxu⟩ ↦ by linarith, fun hx ↦ ⟨x - t, sub_pos.mpr hx, add_sub_cancel t x⟩⟩

private lemma integrable_weyl_macdonaldKernel_prod (μ : ℝ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ (α - 1) * (exp (-(t + p.1) / p.2 - p.2) * p.2 ^ (μ - 1)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (α - 1) * (exp (-(t + p.1) / p.2 - p.2) * p.2 ^ (μ - 1))
  rw [integrable_prod_iff' (by fun_prop : Measurable H).aestronglyMeasurable]
  have hfac : ∀ u y : ℝ,
      H (u, y) = (exp (-t / y - y) * y ^ (μ - 1)) * (exp (-u / y) * u ^ (α - 1)) := fun u y ↦ by
    dsimp only [H]; rw [show -(t + u) / y - y = (-t / y - y) + (-u / y) by ring, exp_add]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    exact IntegrableOn.congr_fun
      ((integrableOn_exp_neg_div_mul_rpow hα hy).const_mul (exp (-t / y - y) * y ^ (μ - 1)))
      (fun u _ ↦ (hfac u y).symm) measurableSet_Ioi
  · refine IntegrableOn.congr_fun
      ((integrableOn_macdonaldKernel_integrand_of_pos (α + μ) ht).const_mul (Gamma α))
      (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    have hnorm : ∫ u in Ioi (0 : ℝ), ‖H (u, y)‖ =
        (exp (-t / y - y) * y ^ (μ - 1)) * ∫ u in Ioi (0 : ℝ), exp (-u / y) * u ^ (α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [hfac u y, norm_eq_abs, abs_of_pos (mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos hy _))
        (mul_pos (exp_pos _) (rpow_pos_of_pos hu _)))]
    rw [hnorm, integral_exp_neg_div_mul_rpow hα hy]
    have hy_pow : y ^ (μ - 1) * y ^ α = y ^ (α + μ - 1) := by rw [← rpow_add hy]; congr 1; ring
    linear_combination -Gamma α * exp (-t / y - y) * hy_pow

/-- Pointwise integrability of `weylRightIntegral α (macdonaldKernel μ) t` for `0 < α`, `0 < t`. -/
theorem weylRightIntegrableAt_macdonaldKernel (μ : ℝ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    WeylRightIntegrableAt α (macdonaldKernel μ) t := by
  rw [weylRightIntegrableAt_iff, ← add_left_image_Ioi_zero t,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((hasDerivAt_id' u).const_add t).hasDerivWithinAt)
      (add_right_injective t).injOn]
  refine IntegrableOn.congr_fun (integrable_weyl_macdonaldKernel_prod μ hα ht).integral_prod_left
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [integral_const_mul, ← macdonaldKernel_eq_integral_of_pos μ (add_pos ht hu),
    abs_one, one_smul, add_sub_cancel_left]

/-- Exact evaluation `weylRightIntegral α (macdonaldKernel μ) t = macdonaldKernel (α + μ) t` for
`0 < α` and `0 < t`. -/
theorem weylRightIntegral_macdonaldKernel (μ : ℝ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    weylRightIntegral α (macdonaldKernel μ) t = macdonaldKernel (α + μ) t := by
  rw [weylRightIntegral_def, ← add_left_image_Ioi_zero t,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((hasDerivAt_id' u).const_add t).hasDerivWithinAt)
      (add_right_injective t).injOn]
  let ν₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ → ℝ := fun u y ↦ u ^ (α - 1) * (exp (-(t + u) / y - y) * y ^ (μ - 1))
  have hshift :
      ∫ u in Ioi (0 : ℝ), |(1 : ℝ)| • (((t + u) - t) ^ (α - 1) * macdonaldKernel μ (t + u)) =
        ∫ u, (∫ y, f u y ∂ν₀) ∂ν₀ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [f, ν₀]; rw [abs_one, one_smul, add_sub_cancel_left, integral_const_mul,
      ← macdonaldKernel_eq_integral_of_pos μ (add_pos ht hu)]
  have hswap := integral_integral_swap (μ := ν₀) (ν := ν₀) (f := f)
    (integrable_weyl_macdonaldKernel_prod μ hα ht)
  have hrhs : ∫ y, (∫ u, f u y ∂ν₀) ∂ν₀ = Gamma α * macdonaldKernel (α + μ) t := by
    rw [macdonaldKernel_eq_integral_of_pos (α + μ) ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hinner : ∫ u, f u y ∂ν₀ =
        (exp (-t / y - y) * y ^ (μ - 1)) * ∫ u in Ioi (0 : ℝ), exp (-u / y) * u ^ (α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [f]; rw [show -(t + u) / y - y = (-t / y - y) + (-u / y) by ring, exp_add]; ring
    rw [hinner, integral_exp_neg_div_mul_rpow hα hy]
    have hy_pow : y ^ (μ - 1) * y ^ α = y ^ (α + μ - 1) := by rw [← rpow_add hy]; congr 1; ring
    linear_combination Gamma α * exp (-t / y - y) * hy_pow
  rw [hshift, hswap, hrhs, ← mul_assoc, inv_mul_cancel₀ (Gamma_pos_of_pos hα).ne', one_mul]

/-- Representation `macdonaldKernel μ t = weylRightIntegral μ (macdonaldKernel 0) t` for
`0 < μ` and `0 < t`. -/
theorem macdonaldKernel_eq_weylRightIntegral_zero {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    macdonaldKernel μ t = weylRightIntegral μ (macdonaldKernel 0) t := by
  simpa using (weylRightIntegral_macdonaldKernel 0 hμ ht).symm

/-- Index-law symmetry of `weylRightIntegral` on `macdonaldKernel` for `0 < ν`, `0 < μ`, `0 < t`. -/
theorem macdonaldKernel_add_eq_weylRightIntegral {ν μ t : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (ht : 0 < t) :
    macdonaldKernel (ν + μ) t = weylRightIntegral ν (macdonaldKernel μ) t ∧
      macdonaldKernel (ν + μ) t = weylRightIntegral μ (macdonaldKernel ν) t :=
  ⟨(weylRightIntegral_macdonaldKernel μ hν ht).symm,
    by rw [add_comm ν μ]; exact (weylRightIntegral_macdonaldKernel ν hμ ht).symm⟩

/-- Iterated action of `f ↦ lam • weylRightIntegral 1 f` on `macdonaldKernel (ν + 1)` at `0 < t`. -/
theorem iterate_smul_weylRightIntegral_one_macdonaldKernel (ν lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    ((fun f ↦ lam • weylRightIntegral 1 f)^[k] (macdonaldKernel (ν + 1))) t =
      lam ^ k * macdonaldKernel ((k : ℝ) + ν + 1) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']; dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [weylRightIntegral_def]
    have hcongr : ∫ x in Ioi t, (x - t) ^ ((1 : ℝ) - 1) *
        ((fun f ↦ lam • weylRightIntegral 1 f)^[k] (macdonaldKernel (ν + 1))) x =
        lam ^ k * ∫ x in Ioi t, (x - t) ^ ((1 : ℝ) - 1) * macdonaldKernel ((k : ℝ) + ν + 1) x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : t < x) ↦ ?_
      rw [ih (ht.trans hx)]; ring
    rw [hcongr]
    have hstep := weylRightIntegral_macdonaldKernel ((k : ℝ) + ν + 1) zero_lt_one ht
    rw [weylRightIntegral_def] at hstep
    rw [show (1 : ℝ) + ((k : ℝ) + ν + 1) = ((k + 1 : ℕ) : ℝ) + ν + 1 by push_cast; ring] at hstep
    rw [pow_succ]; linear_combination lam * lam ^ k * hstep

/-! ### Derivatives, smoothness, and recurrence relations of $\rho_\mu$ -/

/-- Derivative of `macdonaldKernel μ` on `(0, ∞)`. -/
theorem hasDerivAt_macdonaldKernel (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (macdonaldKernel μ) (-macdonaldKernel (μ - 1) t) t := by
  have hst : 0 < √t := sqrt_pos.mpr ht; have h2st : 0 < 2 * √t := by positivity
  have hev : macdonaldKernel μ =ᶠ[𝓝 t] fun s ↦ 2 * s ^ (μ / 2) * besselK μ (2 * √s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs using macdonaldKernel_of_pos μ hs
  have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ (μ / 2)) (2 * (μ / 2 * t ^ (μ / 2 - 1))) t :=
    (hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul 2
  have hd_arg : HasDerivAt (fun s : ℝ ↦ 2 * √s) (2 * (1 / (2 * √t))) t :=
    (hasDerivAt_sqrt ht.ne').const_mul 2
  have hd2 : HasDerivAt (fun s : ℝ ↦ besselK μ (2 * √s))
      ((-(besselK (μ - 1) (2 * √t) + besselK (μ + 1) (2 * √t)) / 2) * (2 * (1 / (2 * √t)))) t :=
    (hasDerivAt_besselK μ h2st).comp t hd_arg
  refine ((hd1.mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [macdonaldKernel_of_pos (μ - 1) ht]
  have hp1 : t ^ (μ / 2 - 1) = t ^ ((μ - 1) / 2) * (√t)⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_neg ht.le, ← rpow_add ht]; congr 1; ring
  have hp2 : t ^ (μ / 2) = t ^ ((μ - 1) / 2) * √t := by
    rw [sqrt_eq_rpow, ← rpow_add ht]; congr 1; ring
  have hrec := besselK_add_one_sub_besselK_sub_one μ h2st
  have hb : besselK (μ + 1) (2 * √t) =
      besselK (μ - 1) (2 * √t) + μ * (√t)⁻¹ * besselK μ (2 * √t) := by
    rw [show 2 * μ / (2 * √t) = μ * (√t)⁻¹ by field_simp [hst.ne']] at hrec; linarith
  have hd_inv : 2 * (1 / (2 * √t)) = (√t)⁻¹ := by field_simp [hst.ne']
  have hmul_inv : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ hst.ne'
  rw [hp1, hp2, hb, hd_inv]
  linear_combination
    -t ^ ((μ - 1) / 2) * (2 * besselK (μ - 1) (2 * √t) + μ * (√t)⁻¹ * besselK μ (2 * √t)) * hmul_inv

/-- Formula `deriv (macdonaldKernel μ) t = -macdonaldKernel (μ - 1) t` for `0 < t`. -/
theorem deriv_macdonaldKernel (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (macdonaldKernel μ) t = -macdonaldKernel (μ - 1) t :=
  (hasDerivAt_macdonaldKernel μ ht).deriv

private lemma contDiffOn_nat_macdonaldKernel_Ioi (k : ℕ) :
    ∀ μ : ℝ, ContDiffOn ℝ k (macdonaldKernel μ) (Ioi 0) := by
  induction k with
  | zero => intro μ; exact contDiffOn_zero.mpr fun t ht ↦
      (hasDerivAt_macdonaldKernel μ ht).continuousAt.continuousWithinAt
  | succ k ih =>
    intro μ t (ht : 0 < t); refine (contDiffAt_succ_iff_hasFDerivAt.mpr ?_).contDiffWithinAt
    let g : ℝ → ℝ := fun s ↦ -macdonaldKernel (μ - 1) s
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hg : ContDiffAt ℝ k g t := ((ih (μ - 1)).contDiffAt (isOpen_Ioi.mem_nhds ht)).neg
    refine ⟨fun s ↦ L (g s), ⟨Ioi 0, isOpen_Ioi.mem_nhds ht, fun s hs ↦ ?_⟩,
      L.contDiff.contDiffAt.comp t hg⟩
    exact (hasDerivAt_macdonaldKernel μ hs).hasFDerivAt

/-- Smoothness of `macdonaldKernel μ`: $C^\infty$ on `(0, ∞)` for every `μ : ℝ`. -/
@[fun_prop] theorem contDiffOn_macdonaldKernel_Ioi (μ : ℝ) :
    ContDiffOn ℝ ∞ (macdonaldKernel μ) (Ioi 0) :=
  contDiffOn_infty.mpr fun k ↦ contDiffOn_nat_macdonaldKernel_Ioi k μ

/-- Iterated derivative of `macdonaldKernel μ` on `(0, ∞)` for `0 < t` and `n : ℕ`. -/
theorem iteratedDeriv_macdonaldKernel (μ : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (macdonaldKernel μ) t = (-1 : ℝ) ^ n * macdonaldKernel (μ - (n : ℝ)) t := by
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
    have hev : deriv (macdonaldKernel μ) =ᶠ[𝓝 t] -(macdonaldKernel (μ - 1)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs using deriv_macdonaldKernel μ hs
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_neg, ih (μ - 1), pow_succ]
    rw [show μ - 1 - (n : ℝ) = μ - ((n + 1 : ℕ) : ℝ) by push_cast; ring]; ring

/-- Three-term order recurrence for `macdonaldKernel` on `0 < t`. -/
theorem macdonaldKernel_add_one (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    macdonaldKernel (μ + 1) t = μ * macdonaldKernel μ t + t * macdonaldKernel (μ - 1) t := by
  have hst : 0 < √t := sqrt_pos.mpr ht
  rw [macdonaldKernel_of_pos (μ + 1) ht, macdonaldKernel_of_pos μ ht,
    macdonaldKernel_of_pos (μ - 1) ht]
  have hp1 : t ^ ((μ + 1) / 2) = t ^ (μ / 2) * √t := by
    rw [sqrt_eq_rpow, ← rpow_add ht]; congr 1; ring
  have hp2 : t * t ^ ((μ - 1) / 2) = t ^ (μ / 2) * √t := by
    calc t * t ^ ((μ - 1) / 2) = t ^ (1 + (μ - 1) / 2) := by rw [rpow_add ht, rpow_one]
      _ = t ^ ((μ + 1) / 2) := by congr 1; ring
      _ = t ^ (μ / 2) * √t := hp1
  have hrec := besselK_add_one_sub_besselK_sub_one μ (by positivity : 0 < 2 * √t)
  have hb : √t * besselK (μ + 1) (2 * √t) =
      √t * besselK (μ - 1) (2 * √t) + μ * besselK μ (2 * √t) := by
    field_simp [hst.ne'] at hrec; linarith
  rw [hp1]; linear_combination 2 * t ^ (μ / 2) * hb - 2 * besselK (μ - 1) (2 * √t) * hp2

/-- Differential recurrence `macdonaldKernel (μ + 1) t = μ * macdonaldKernel μ t -
t * deriv (macdonaldKernel μ) t` for `0 < t`. -/
theorem macdonaldKernel_add_one_eq_sub_mul_deriv (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    macdonaldKernel (μ + 1) t = μ * macdonaldKernel μ t - t * deriv (macdonaldKernel μ) t := by
  rw [deriv_macdonaldKernel μ ht, macdonaldKernel_add_one μ ht]; ring

end Papers.arxiv_2107_00943

end

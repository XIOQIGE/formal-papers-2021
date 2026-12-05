module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_11449.SpectralKernel
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-!
# Fourier Spectral Multipliers and Hermite Coordinate Bounds

Analytic engine for the stochastic process constructions in Daniel Alpay, Paula Cerejeiras,
and Uwe Kähler, *Generalized Grassmann algebras and applications to stochastic processes*,
`arXiv:2103.11449`.

Building on `Papers.arxiv_2103_11449.SpectralKernel`, this module constructs the signed
interval indicators $\mathbf{1}_{[0,t]}$ and their spectral multiplier images
$f_m(t) = S_m \mathbf{1}_{[0,t]}$ on `Lp ℂ 2 (volume : Measure ℝ)`, proves the Plancherel
covariance identity, establishes the angular-frequency Fourier eigenfunction property of the
orthonormal Hermite basis `TauCeti.hermiteHilbertBasis ℂ`, and derives uniform polynomial-in-$n$
supremum and Hölder bounds for $S_m \xi_n$ under ``. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11449.intervalIndicatorLp` and `Papers.arxiv_2103_11449.fm`:
  the signed interval indicator $\mathbf{1}_{[0,t]}$ and $f_m(t) = S_m \mathbf{1}_{[0,t]}$,
  together with the Plancherel covariance identity `inner_fm_eq_covariance_integral` and
  `inner_fm_eq_inv_two_pi_mul_covarianceKernel`.
- `Papers.arxiv_2103_11449.xiLp`, `Papers.arxiv_2103_11449.angularFourier_hermiteFunction`,
  and `Papers.arxiv_2103_11449.exists_one_add_abs_pow_mul_abs_hermiteFunction_le`:
  the Hermite basis $\xi_n$, its angular Fourier eigenfunction identity, and polynomial-in-$n$
  Schwartz decay bounds.
- `Papers.arxiv_2103_11449.SpectralDensityBound`, `Papers.arxiv_2103_11449.smHermiteFun`,
  and `Papers.arxiv_2103_11449.exists_smHermiteFun_holder_bounds`: the spectral density
  hypothesis ``, the continuous representative of $S_m \xi_n$, uniform supremum and
  Hölder bounds, Hermite coordinate identities `inner_xiLp_fm_eq_intervalIntegral` and
  `inner_fm_xiLp_eq_intervalIntegral`, and domain membership criteria
  `xiLp_inDomSm_of_integrableOn_unit` and `xiLp_inDomSm_of_lt_one`.
- `Papers.arxiv_2103_11449.spectralDensityBound_const_one` and
  `Papers.arxiv_2103_11449.integrable_const_one_div_sq_add_one`: concrete non-vacuity checks
  (Brownian motion spectral density $m \equiv 1$).
-/

public section

namespace Papers.arxiv_2103_11449

open MeasureTheory Complex Real Set Filter
open scoped FourierTransform InnerProductSpace ENNReal Topology ComplexConjugate

/-- Positive constant `2π` used in angular-frequency normalizations. -/
private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- Elementary Hölder bound `‖exp (I * θ) - 1‖ ≤ 2 * |θ| ^ α` for `0 ≤ α ≤ 1`. -/
private theorem norm_exp_I_mul_sub_one_le_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * |θ| ^ α := by
  have hle2 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  rcases le_total |θ| 1 with hθ | hθ
  · have hlin : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
      have h1 := norm_fourierDiffQuot_le_abs (-θ) 1
      rw [fourierDiffQuot_of_ne_zero (-θ) one_ne_zero, abs_neg, Complex.ofReal_one, mul_one,
        norm_div, norm_neg, Complex.norm_I, div_one] at h1
      have heq : -Complex.I * ((-θ : ℝ) : ℂ) = Complex.I * (θ : ℂ) := by push_cast; ring
      rwa [heq] at h1
    have hrpow : |θ| ≤ |θ| ^ α := by
      rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hpos
      · rw [← h0]; exact Real.rpow_nonneg le_rfl α
      · exact (Real.rpow_one |θ|).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_ge hpos hθ hα1)
    linarith [Real.rpow_nonneg (abs_nonneg θ) α]
  · have h1le : (1 : ℝ) ≤ |θ| ^ α := Real.one_le_rpow hθ hα0
    linarith

/-! ## Section 1: Signed Interval Indicator `1_{[0,t]}` and `f_m(t) = S_m 1_{[0,t]}` -/

/-- The signed interval indicator function on `ℝ`: `1_{(0, t]}` for `t ≥ 0` and `-1_{(t, 0]}`
for `t < 0`. Integrating against `intervalIndicatorFun t` reproduces `∫ x in 0..t, ...` for
every `t : ℝ`. -/
noncomputable def intervalIndicatorFun (t x : ℝ) : ℂ :=
  if 0 ≤ t then Set.indicator (Set.Ioc 0 t) (fun _ ↦ (1 : ℂ)) x
  else -Set.indicator (Set.Ioc t 0) (fun _ ↦ (1 : ℂ)) x

/-- Unapplied definitional equation for `intervalIndicatorFun`. -/
theorem intervalIndicatorFun_def :
    intervalIndicatorFun = fun t x : ℝ ↦
      if 0 ≤ t then Set.indicator (Set.Ioc 0 t) (fun _ ↦ (1 : ℂ)) x
      else -Set.indicator (Set.Ioc t 0) (fun _ ↦ (1 : ℂ)) x := by
  ext t x; rfl

/-- Evaluation of `intervalIndicatorFun` for `t ≥ 0`. -/
@[simp]
theorem intervalIndicatorFun_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    intervalIndicatorFun t x = Set.indicator (Set.Ioc 0 t) (fun _ ↦ (1 : ℂ)) x := by
  simp [intervalIndicatorFun, ht]

/-- Evaluation of `intervalIndicatorFun` for `t < 0`. -/
@[simp]
theorem intervalIndicatorFun_of_neg {t : ℝ} (ht : t < 0) (x : ℝ) :
    intervalIndicatorFun t x = -Set.indicator (Set.Ioc t 0) (fun _ ↦ (1 : ℂ)) x := by
  simp [intervalIndicatorFun, not_le.2 ht]

/-- Evaluation of `intervalIndicatorFun` at `t = 0`. -/
theorem intervalIndicatorFun_zero (x : ℝ) : intervalIndicatorFun 0 x = 0 := by
  simp [intervalIndicatorFun]

/-- Pairing any locally integrable function `g : ℝ → ℂ` with `intervalIndicatorFun t` produces
the oriented interval integral `∫ x in 0..t, g x`. -/
theorem integral_intervalIndicatorFun_mul (t : ℝ) (g : ℝ → ℂ) :
    ∫ x : ℝ, intervalIndicatorFun t x * g x = ∫ x in (0 : ℝ)..t, g x := by
  by_cases ht : 0 ≤ t
  · have hfun : (fun x : ℝ ↦ intervalIndicatorFun t x * g x) =
        Set.indicator (Set.Ioc 0 t) g := by
      ext x
      rw [intervalIndicatorFun_of_nonneg ht]
      by_cases hx : x ∈ Set.Ioc 0 t <;> simp [hx]
    rw [hfun, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le ht]
  · push Not at ht
    have hfun : (fun x : ℝ ↦ intervalIndicatorFun t x * g x) =
        fun x ↦ -Set.indicator (Set.Ioc t 0) g x := by
      ext x
      rw [intervalIndicatorFun_of_neg ht]
      by_cases hx : x ∈ Set.Ioc t 0 <;> simp [hx]
    rw [hfun, integral_neg, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_ge ht.le]

/-- `intervalIndicatorFun t` is integrable on `ℝ`. -/
theorem integrable_intervalIndicatorFun (t : ℝ) : Integrable (intervalIndicatorFun t) volume := by
  by_cases ht : 0 ≤ t
  · have hfun : intervalIndicatorFun t = Set.indicator (Set.Ioc 0 t) (fun _ ↦ (1 : ℂ)) :=
      funext (intervalIndicatorFun_of_nonneg ht)
    rw [hfun]
    have hfin : volume (Set.Ioc 0 t) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator measurableSet_Ioc
  · push Not at ht
    have hfun : intervalIndicatorFun t = -Set.indicator (Set.Ioc t 0) (fun _ ↦ (1 : ℂ)) := by
      ext x; exact intervalIndicatorFun_of_neg ht x
    rw [hfun]
    have hfin : volume (Set.Ioc t 0) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact ((integrableOn_const hfin.ne).integrable_indicator measurableSet_Ioc).neg

/-- `intervalIndicatorFun t` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_two_intervalIndicatorFun (t : ℝ) :
    MemLp (intervalIndicatorFun t) 2 volume := by
  have hint := integrable_intervalIndicatorFun t
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  refine hint.norm.mono' (hint.norm.aestronglyMeasurable.pow 2) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hle1 : ‖intervalIndicatorFun t x‖ ≤ 1 := by
    by_cases ht : 0 ≤ t
    · rw [intervalIndicatorFun_of_nonneg ht]
      by_cases hx : x ∈ Set.Ioc 0 t <;> simp [hx]
    · push Not at ht
      rw [intervalIndicatorFun_of_neg ht, norm_neg]
      by_cases hx : x ∈ Set.Ioc t 0 <;> simp [hx]
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left (norm_nonneg _) hle1

/-- The `L²` class of the signed interval indicator `1_{[0,t]}`. -/
noncomputable def intervalIndicatorLp (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_intervalIndicatorFun t).toLp (intervalIndicatorFun t)

/-- Almost-everywhere representative of `intervalIndicatorLp t`. -/
theorem coeFn_intervalIndicatorLp (t : ℝ) :
    (intervalIndicatorLp t : ℝ → ℂ) =ᵐ[volume] intervalIndicatorFun t :=
  (memLp_two_intervalIndicatorFun t).coeFn_toLp

/-- For `t ≥ 0`, `intervalIndicatorLp t` agrees a.e. with `Set.Icc 0 t`'s indicator. -/
theorem coeFn_intervalIndicatorLp_eq_Icc {t : ℝ} (ht : 0 ≤ t) :
    (intervalIndicatorLp t : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Icc 0 t) (fun _ ↦ (1 : ℂ)) := by
  refine (coeFn_intervalIndicatorLp t).trans ?_
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with x hx
  rw [intervalIndicatorFun_of_nonneg ht]
  by_cases h1 : x ∈ Set.Ioc 0 t
  · have h2 : x ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self h1
    simp [h1, h2]
  · have h2 : x ∉ Set.Icc 0 t := fun hmem ↦ h1 ⟨lt_of_le_of_ne hmem.1 hx.symm, hmem.2⟩
    simp [h1, h2]

/-- The angular Fourier transform of `intervalIndicatorLp t` agrees a.e. with
`fourierDiffQuot t`. -/
theorem coeFn_angularFourierLp_intervalIndicatorLp (t : ℝ) :
    (angularFourierLp (intervalIndicatorLp t) : ℝ → ℂ) =ᵐ[volume] fourierDiffQuot t := by
  refine (coeFn_angularFourierLp_toLp (integrable_intervalIndicatorFun t)
    (memLp_two_intervalIndicatorFun t)).trans ?_
  refine Filter.Eventually.of_forall fun u ↦ ?_
  dsimp only
  rw [fourierDiffQuot_eq_intervalIntegral]
  have heq : (fun x : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
      intervalIndicatorFun t x) =
      fun x : ℝ ↦ intervalIndicatorFun t x * Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) := by
    ext x; ring
  rw [heq]
  exact integral_intervalIndicatorFun_mul t _

/-- Under `` for `dσ(u) = m(u) du`, every `intervalIndicatorLp t` lies in
`inDomSm m`. -/
theorem intervalIndicatorLp_inDomSm {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t : ℝ) :
    inDomSm m (intervalIndicatorLp t) := by
  rw [inDomSm_iff]
  have hcongr :
      (fun u : ℝ ↦ m u * ‖(angularFourierLp (intervalIndicatorLp t) : ℝ → ℂ) u‖ ^ 2) =ᵐ[volume]
        fun u : ℝ ↦ m u * ‖fourierDiffQuot t u‖ ^ 2 := by
    filter_upwards [coeFn_angularFourierLp_intervalIndicatorLp t] with u hu
    rw [hu]
  rw [integrable_congr hcongr]
  refine (hm_int.const_mul (2 * t ^ 2 + 8)).mono' ?_ ?_
  · exact hm_meas.aestronglyMeasurable.mul
      ((continuous_fourierDiffQuot t).norm.pow 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hm_nonneg u) (sq_nonneg _))]
    calc m u * ‖fourierDiffQuot t u‖ ^ 2
        ≤ m u * ((2 * t ^ 2 + 8) * (u ^ 2 + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left (norm_fourierDiffQuot_sq_le t u) (hm_nonneg u)
      _ = (2 * t ^ 2 + 8) * (m u / (u ^ 2 + 1)) := by ring

/-- The spectral multiplier image `f_m(t) = S_m 1_{[0, t]} ∈ L²(ℝ, ℂ)`. -/
noncomputable def fm (m : ℝ → ℝ) (hm_meas : Measurable m) (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  spectralMultiplier m hm_meas hm_nonneg (intervalIndicatorLp t)
    (intervalIndicatorLp_inDomSm hm_meas hm_nonneg hm_int t)

/-- Plancherel covariance identity:
`⟪f_m(t), f_m(s)⟫_ℂ = (2π)⁻¹ * ∫ (e^{i u t} - 1)(e^{-i u s} - 1) / u^2 * m(u) du`.
Mathlib's `⟪f, g⟫_ℂ` is conjugate-linear in the first argument, directly producing
`(e^{i u t} - 1)(e^{-i u s} - 1)`. -/
theorem inner_fm_eq_covariance_integral {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t s : ℝ) :
    ⟪fm m hm_meas hm_nonneg hm_int t, fm m hm_meas hm_nonneg hm_int s⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, ((Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) - 1) *
          (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1) / (u : ℂ) ^ 2) * (m u : ℂ) := by
  unfold fm
  rw [inner_spectralMultiplier_spectralMultiplier]
  congr 1
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [coeFn_angularFourierLp_intervalIndicatorLp t,
    coeFn_angularFourierLp_intervalIndicatorLp s, h0] with u ht hs hu
  rw [ht, hs, conj_fourierDiffQuot_mul t s hu, mul_comm]

/-- Compatibility with `covarianceKernel`: `⟪f_m(t), f_m(s)⟫_ℂ` equals `(2π)⁻¹ * K_{m du}(t, s)`. -/
theorem inner_fm_eq_inv_two_pi_mul_covarianceKernel {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (t s : ℝ) :
    ⟪fm m hm_meas hm_nonneg hm_int t, fm m hm_meas hm_nonneg hm_int s⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        covarianceKernel (volume.withDensity fun u ↦ ENNReal.ofReal (m u)) t s := by
  have hmeas_dens : Measurable (fun u : ℝ ↦ ENNReal.ofReal (m u)) :=
    ENNReal.measurable_ofReal.comp hm_meas
  have h0 : (volume.withDensity fun u ↦ ENNReal.ofReal (m u)) {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0)]; simp
  rw [covarianceKernel_eq_integral_div_sq h0,
    integral_withDensity_eq_integral_toReal_smul hmeas_dens
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    inner_fm_eq_covariance_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hm_nonneg u), Complex.real_smul, mul_comm]

/-! ## Section 2: Hermite Basis Eigenfunctions of `angularFourierLp` and `S_m ξ_n` -/

/-- The `n`-th normalized Hermite basis vector `ξ_n ∈ L²(ℝ, ℂ)` from `TauCeti`. -/
noncomputable def xiLp (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.hermiteHilbertBasis ℂ n

/-- Unapplied definitional equation for `xiLp`. -/
theorem xiLp_def : xiLp = fun n : ℕ ↦ TauCeti.hermiteHilbertBasis ℂ n := by
  ext n; rfl

/-- Evaluation of `xiLp n` as `TauCeti.hermiteFunctionLp ℂ n`. -/
@[simp]
theorem xiLp_eq_hermiteFunctionLp (n : ℕ) : xiLp n = TauCeti.hermiteFunctionLp ℂ n := by
  simp [xiLp, TauCeti.coe_hermiteHilbertBasis]

/-- Almost-everywhere representative of `xiLp n`. -/
theorem coeFn_xiLp (n : ℕ) :
    (xiLp n : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ) := by
  rw [xiLp_eq_hermiteFunctionLp]
  simpa using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n

/-- Pointwise angular Fourier eigenfunction identity for `TauCeti.hermiteFunction`:
`∫ x, exp (-I * u * x) * ξ_n(x) dx = √(2π) * (-I)^n * ξ_n(u)`. -/
theorem angularFourier_hermiteFunction (n : ℕ) (u : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * (TauCeti.hermiteFunction n x : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n *
        (TauCeti.hermiteFunction n u : ℂ) := by
  set s : ℝ := Real.sqrt (2 * Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.2 two_pi_pos
  have hs_sq : s * s = 2 * Real.pi := Real.mul_self_sqrt two_pi_pos.le
  set r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.2 hs_pos
  have htwoPi := congr_fun (TauCeti.fourier_twoPiHermiteFunction n) (u / s)
  rw [Real.fourier_real_eq_integral_exp_smul] at htwoPi
  have hlhs :
      (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * (u / s) : ℝ) : ℂ) * Complex.I) •
          (TauCeti.twoPiHermiteFunction n v : ℂ)) =
        ((r / s : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
            (TauCeti.hermiteFunction n x : ℂ) := by
    have hstep :
        (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * v * (u / s) : ℝ) : ℂ) * Complex.I) •
            (TauCeti.twoPiHermiteFunction n v : ℂ)) =
          fun v : ℝ ↦ (r : ℂ) * (Complex.exp (-Complex.I * (u : ℂ) * ((s * v : ℝ) : ℂ)) *
            (TauCeti.hermiteFunction n (s * v) : ℂ)) := by
      ext v
      rw [TauCeti.twoPiHermiteFunction_def, smul_eq_mul]
      have hexp : (((-2 * Real.pi * v * (u / s) : ℝ) : ℂ) * Complex.I) =
          -Complex.I * (u : ℂ) * ((s * v : ℝ) : ℂ) := by
        have hmul : -2 * Real.pi * v * (u / s) = -(u * (s * v)) := by
          calc -2 * Real.pi * v * (u / s)
              = -(2 * Real.pi) * v * (u / s) := by ring
            _ = -(s * s) * v * (u / s) := by rw [← hs_sq]
            _ = -(u * (s * v)) := by field_simp [hs_pos.ne']
        rw [hmul]; push_cast; ring
      rw [hexp]
      have hreal : ((Real.sqrt (Real.sqrt (2 * Real.pi)) *
          TauCeti.hermiteFunction n (Real.sqrt (2 * Real.pi) * v) : ℝ) : ℂ) =
          (r : ℂ) * (TauCeti.hermiteFunction n (s * v) : ℂ) := by
        rw [Complex.ofReal_mul]
      rw [hreal]; ring
    rw [hstep, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
          (TauCeti.hermiteFunction n x : ℂ)) s,
      abs_of_pos (inv_pos.2 hs_pos), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      div_eq_mul_inv]
  have hrhs :
      (-Complex.I) ^ n * (TauCeti.twoPiHermiteFunction n (u / s) : ℂ) =
        (-Complex.I) ^ n * ((r : ℂ) * (TauCeti.hermiteFunction n u : ℂ)) := by
    rw [TauCeti.twoPiHermiteFunction_def, mul_div_cancel₀ _ hs_pos.ne', Complex.ofReal_mul]
  rw [hlhs, hrhs] at htwoPi
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs_pos.ne'
  have hcancel :
      (r : ℂ) / (s : ℂ) *
          (∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
            (TauCeti.hermiteFunction n x : ℂ)) =
        (-Complex.I) ^ n * ((r : ℂ) * (TauCeti.hermiteFunction n u : ℂ)) := by
    simpa [Complex.ofReal_div] using htwoPi
  calc ∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
          (TauCeti.hermiteFunction n x : ℂ)
      = ((s : ℂ) / (r : ℂ)) * ((r : ℂ) / (s : ℂ) *
          (∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
            (TauCeti.hermiteFunction n x : ℂ))) := by field_simp [hr_ne, hs_ne]
    _ = ((s : ℂ) / (r : ℂ)) *
          ((-Complex.I) ^ n * ((r : ℂ) * (TauCeti.hermiteFunction n u : ℂ))) := by rw [hcancel]
    _ = (s : ℂ) * (-Complex.I) ^ n * (TauCeti.hermiteFunction n u : ℂ) := by field_simp [hr_ne]

/-- Almost-everywhere angular Fourier eigenfunction identity on `L²(ℝ, ℂ)`:
`angularFourierLp (xiLp n) u = √(2π) * (-I)^n * ξ_n(u)` a.e. -/
theorem coeFn_angularFourierLp_xiLp (n : ℕ) :
    (angularFourierLp (xiLp n) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n *
        (TauCeti.hermiteFunction n u : ℂ) := by
  have hint : Integrable (fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ)) volume :=
    (TauCeti.integrable_hermiteFunction n).ofReal
  have hmem : MemLp (fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ)) 2 volume :=
    TauCeti.memLp_two_algebraMap_hermiteFunction (𝕜 := ℂ) n
  have hxi : xiLp n = hmem.toLp (fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_xiLp n, hmem.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [hxi]
  refine (coeFn_angularFourierLp_toLp hint hmem).trans ?_
  exact Filter.Eventually.of_forall (angularFourier_hermiteFunction n)

/-- Polynomial-in-`n` uniform decay estimate for `TauCeti.hermiteFunction`:
for every `M : ℕ`, there exist `C > 0` and `k : ℕ` such that for all `n : ℕ` and `u : ℝ`,
`(1 + |u|) ^ M * |ξ_n(u)| ≤ C * (1 + n) ^ k`. -/
theorem exists_one_add_abs_pow_mul_abs_hermiteFunction_le (M : ℕ) :
    ∃ C > 0, ∃ k : ℕ, ∀ (n : ℕ) (u : ℝ),
      (1 + |u|) ^ M * |TauCeti.hermiteFunction n u| ≤ C * (1 + (n : ℝ)) ^ k := by
  obtain ⟨C₀, hC₀, k₀, h0⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le 1 0 0
  obtain ⟨C₁, hC₁, k₁, h1⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le 1 M 0
  refine ⟨2 ^ M * (C₀ + C₁), by positivity, max k₀ k₁, fun n u ↦ ?_⟩
  let α : Fin 1 → ℕ := fun _ ↦ n
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ u)
  have hnorm_x : ‖x‖ = |u| := by
    simp [x, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hval : ‖SchwartzMap.hermitePiSchwartz 1 α x‖ = |TauCeti.hermiteFunction n u| := by
    rw [SchwartzMap.hermitePiSchwartz_apply, Fin.prod_univ_one]
    simp [α, x]
  have hsum : (1 + ∑ i : Fin 1, (α i : ℝ)) = 1 + (n : ℝ) := by simp [α]
  have h1le : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb0 : |TauCeti.hermiteFunction n u| ≤ C₀ * (1 + (n : ℝ)) ^ max k₀ k₁ := by
    have h := (SchwartzMap.hermitePiSchwartz 1 α).le_seminorm ℂ 0 0 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, hval] at h
    calc |TauCeti.hermiteFunction n u|
        ≤ SchwartzMap.seminorm ℂ 0 0 (SchwartzMap.hermitePiSchwartz 1 α) := h
      _ ≤ C₀ * (1 + (n : ℝ)) ^ k₀ := by simpa [hsum] using h0 α
      _ ≤ C₀ * (1 + (n : ℝ)) ^ max k₀ k₁ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1le (le_max_left k₀ k₁)) hC₀.le
  have hbM : |u| ^ M * |TauCeti.hermiteFunction n u| ≤ C₁ * (1 + (n : ℝ)) ^ max k₀ k₁ := by
    have h := (SchwartzMap.hermitePiSchwartz 1 α).le_seminorm ℂ M 0 x
    simp only [norm_iteratedFDeriv_zero, hnorm_x, hval] at h
    calc |u| ^ M * |TauCeti.hermiteFunction n u|
        ≤ SchwartzMap.seminorm ℂ M 0 (SchwartzMap.hermitePiSchwartz 1 α) := h
      _ ≤ C₁ * (1 + (n : ℝ)) ^ k₁ := by simpa [hsum] using h1 α
      _ ≤ C₁ * (1 + (n : ℝ)) ^ max k₀ k₁ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1le (le_max_right k₀ k₁)) hC₁.le
  have hpow : (1 + |u|) ^ M ≤ 2 ^ M * (1 + |u| ^ M) := by
    have hmax : 1 + |u| ≤ 2 * max 1 |u| := by
      rcases le_total 1 |u| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc (1 + |u|) ^ M ≤ (2 * max 1 |u|) ^ M := pow_le_pow_left₀ (by positivity) hmax M
      _ = 2 ^ M * (max 1 |u|) ^ M := mul_pow _ _ _
      _ ≤ 2 ^ M * (1 + |u| ^ M) := by
          gcongr
          rcases le_total 1 |u| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg u) M]
  calc (1 + |u|) ^ M * |TauCeti.hermiteFunction n u|
      ≤ 2 ^ M * (1 + |u| ^ M) * |TauCeti.hermiteFunction n u| := by gcongr
    _ = 2 ^ M * (|TauCeti.hermiteFunction n u| + |u| ^ M * |TauCeti.hermiteFunction n u|) := by
        ring
    _ ≤ 2 ^ M * (C₀ * (1 + (n : ℝ)) ^ max k₀ k₁ + C₁ * (1 + (n : ℝ)) ^ max k₀ k₁) := by gcongr
    _ = 2 ^ M * (C₀ + C₁) * (1 + (n : ℝ)) ^ max k₀ k₁ := by ring

/-- Spectral density growth and singularity hypothesis (``):
`m : ℝ → ℝ` is measurable, nonnegative, satisfies `m(u) ≤ K |u|^{-b}` for `0 < |u| ≤ 1`
(with `b < 2`) and `m(u) ≤ K |u|^{2N}` for `|u| > 1` (with `N : ℕ`, `K > 0`).
Guarding `0 < |u|` prevents Mathlib's totalized `0 ^ (-b) = 0` from constraining `m 0`. -/
structure SpectralDensityBound (m : ℝ → ℝ) : Prop where
  measurable : Measurable m
  nonneg : ∀ u, 0 ≤ m u
  exists_params : ∃ (b K : ℝ) (N : ℕ), b < 2 ∧ 0 < K ∧
    (∀ u : ℝ, 0 < |u| → |u| ≤ 1 → m u ≤ K * |u| ^ (-b)) ∧
    (∀ u : ℝ, 1 < |u| → m u ≤ K * |u| ^ (2 * N))

/-- Integrability of `u ↦ 1_{[-1, 1]}(u) |u| ^ r` on `ℝ` for `r > -1`. -/
private theorem integrable_abs_rpow_indicator_unit {r : ℝ} (hr : -1 < r) :
    Integrable (fun u : ℝ ↦ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun v ↦ |v| ^ r) u) volume := by
  have h1 : IntervalIntegrable (fun v : ℝ ↦ v ^ r) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hpos : IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Ioc 0 1) volume := by
    have hcongr : Set.EqOn (fun v : ℝ ↦ v ^ r) (fun v : ℝ ↦ |v| ^ r) (Set.Ioc 0 1) :=
      fun v hv ↦ by dsimp only; rw [abs_of_pos hv.1]
    have hIoc : IntegrableOn (fun v : ℝ ↦ v ^ r) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).1 h1
    exact hIoc.congr_fun hcongr measurableSet_Ioc
  have hneg : IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Ico (-1) 0) volume := by
    have hpre : (fun v : ℝ ↦ -v) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ico (-1) 0 := by
      ext v; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hcomp : IntegrableOn ((fun v : ℝ ↦ |v| ^ r) ∘ (fun v : ℝ ↦ -v))
        ((fun v : ℝ ↦ -v) ⁻¹' Set.Ioc (0 : ℝ) 1) volume :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hpos
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun v _ ↦ by simp) measurableSet_Ico
  have hunion : IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Ico (-1) 0 ∪ Set.Ioc 0 1) volume :=
    hneg.union hpos
  have hae : (Set.Icc (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ico (-1) 0 ∪ Set.Ioc 0 1 := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) (by simp : volume ({0} : Set ℝ) = 0)
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exfalso; exact hx.2 (Or.inl ⟨hx.1.1, hlt⟩)
      · exact Set.mem_singleton 0
      · exfalso; exact hx.2 (Or.inr ⟨hgt, hx.1.2⟩)
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))
      exfalso
      rcases hx.1 with h | h
      · exact hx.2 ⟨h.1, by linarith [h.2]⟩
      · exact hx.2 ⟨by linarith [h.1], h.2⟩
  exact (hunion.congr_set_ae hae).integrable_indicator measurableSet_Icc

/-- Integrability of `u ↦ ((1 + |u|) ^ 2)⁻¹` on `ℝ`. -/
private theorem integrable_inv_one_add_abs_sq :
    Integrable (fun u : ℝ ↦ ((1 + |u|) ^ 2)⁻¹) volume := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 + u ^ 2 ≤ 2 * (1 + |u|) ^ 2 := by
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [abs_nonneg u, hsq]
  have hpos1 : 0 < 1 + u ^ 2 := by positivity
  have hpos2 : 0 < (1 + |u|) ^ 2 := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos2]
  calc (1 : ℝ) ≤ (2 * (1 + |u|) ^ 2) / (1 + u ^ 2) := (one_le_div hpos1).2 h1
    _ = 2 * (1 + u ^ 2)⁻¹ * (1 + |u|) ^ 2 := by ring

/-- Elementary power decay bound `|u| ^ p * ((1 + |u|) ^ (p + 2))⁻¹ ≤ ((1 + |u|) ^ 2)⁻¹`. -/
private lemma abs_pow_mul_inv_one_add_abs_pow_le (u : ℝ) (p : ℕ) :
    |u| ^ p * ((1 + |u|) ^ (p + 2))⁻¹ ≤ ((1 + |u|) ^ 2)⁻¹ := by
  rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg u) (by linarith) p) (by positivity)

/-- Under ``, for every `α ≤ 1` with `α - b/2 > -1`, the weighted function
`u ↦ |u| ^ α * √(m u) * |ξ_n(u)|` is integrable with a uniform polynomial bound in `n`. -/
private theorem exists_weighted_sqrt_hermite_integrable_and_bound
    {m : ℝ → ℝ} (hm_meas : Measurable m)
    {b K : ℝ} {N : ℕ} (hK : 0 < K)
    (hm_small : ∀ u : ℝ, 0 < |u| → |u| ≤ 1 → m u ≤ K * |u| ^ (-b))
    (hm_large : ∀ u : ℝ, 1 < |u| → m u ≤ K * |u| ^ (2 * N))
    {α : ℝ} (hα1 : α ≤ 1) (hαb : -1 < α - b / 2) :
    ∃ A > 0, ∃ k : ℕ, ∀ n : ℕ,
      Integrable (fun u : ℝ ↦ |u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|) volume ∧
      (∫ u : ℝ, |u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|) ≤
        A * (1 + (n : ℝ)) ^ k := by
  let M : ℕ := N + 3
  obtain ⟨C_H, hC_H, k, hH⟩ := exists_one_add_abs_pow_mul_abs_hermiteFunction_le M
  let w_in : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun u ↦ |u| ^ (α - b / 2))
  let w_out : ℝ → ℝ := fun u ↦ ((1 + |u|) ^ 2)⁻¹
  have hw_in_nonneg : ∀ u, 0 ≤ w_in u := fun u ↦
    Set.indicator_nonneg (fun v _ ↦ Real.rpow_nonneg (abs_nonneg v) _) u
  have hw_int : Integrable (fun u : ℝ ↦ Real.sqrt K * (w_in u + w_out u)) volume :=
    ((integrable_abs_rpow_indicator_unit hαb).add integrable_inv_one_add_abs_sq).const_mul _
  set I_w : ℝ := ∫ u : ℝ, Real.sqrt K * (w_in u + w_out u)
  have hI_nonneg : 0 ≤ I_w :=
    integral_nonneg fun u ↦
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hw_in_nonneg u) (by positivity))
  refine ⟨C_H * (I_w + 1), by positivity, k, fun n ↦ ?_⟩
  have hdom : ∀ᵐ u : ℝ ∂volume,
      ‖|u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|‖ ≤
        (C_H * (1 + (n : ℝ)) ^ k) * (Real.sqrt K * (w_in u + w_out u)) := by
    have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with u hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hH_u : |TauCeti.hermiteFunction n u| ≤ C_H * (1 + (n : ℝ)) ^ k * ((1 + |u|) ^ M)⁻¹ :=
      (le_mul_inv_iff₀ (by positivity : 0 < (1 + |u|) ^ M)).2 (by rw [mul_comm]; exact hH n u)
    by_cases hle : |u| ≤ 1
    · have hsqrt : Real.sqrt (m u) ≤ Real.sqrt K * |u| ^ (-(b / 2)) := by
        calc Real.sqrt (m u)
            ≤ Real.sqrt (K * |u| ^ (-b)) := Real.sqrt_le_sqrt (hm_small u (abs_pos.2 hu) hle)
          _ = Real.sqrt K * |u| ^ (-(b / 2)) := by
              rw [Real.sqrt_mul hK.le]
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg u)]
              congr 1; ring
      have hcomb : |u| ^ α * |u| ^ (-(b / 2)) = |u| ^ (α - b / 2) := by
        rw [← Real.rpow_add (abs_pos.2 hu), sub_eq_add_neg]
      have hH1 : |TauCeti.hermiteFunction n u| ≤ C_H * (1 + (n : ℝ)) ^ k :=
        hH_u.trans (mul_le_of_le_one_right (by positivity)
          (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg u]))))
      have hwin_eq : w_in u = |u| ^ (α - b / 2) := by simp [w_in, abs_le.1 hle]
      calc |u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|
          ≤ |u| ^ α * (Real.sqrt K * |u| ^ (-(b / 2))) * (C_H * (1 + (n : ℝ)) ^ k) := by gcongr
        _ = (C_H * (1 + (n : ℝ)) ^ k) * (Real.sqrt K * w_in u) := by rw [hwin_eq, ← hcomb]; ring
        _ ≤ (C_H * (1 + (n : ℝ)) ^ k) * (Real.sqrt K * (w_in u + w_out u)) := by
            gcongr; linarith [show 0 ≤ w_out u by positivity]
    · push Not at hle
      have hsqrt : Real.sqrt (m u) ≤ Real.sqrt K * |u| ^ N := by
        calc Real.sqrt (m u)
            ≤ Real.sqrt (K * |u| ^ (2 * N)) := Real.sqrt_le_sqrt (hm_large u hle)
          _ = Real.sqrt K * |u| ^ N := by
              rw [Real.sqrt_mul hK.le, pow_mul', Real.sqrt_sq (by positivity)]
      have hα_le : |u| ^ α ≤ |u| :=
        (Real.rpow_le_rpow_of_exponent_le hle.le hα1).trans_eq (Real.rpow_one _)
      have hpow_le : |u| ^ (N + 1) * ((1 + |u|) ^ M)⁻¹ ≤ w_out u :=
        abs_pow_mul_inv_one_add_abs_pow_le u (N + 1)
      calc |u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|
          ≤ |u| * (Real.sqrt K * |u| ^ N) * (C_H * (1 + (n : ℝ)) ^ k * ((1 + |u|) ^ M)⁻¹) := by
            gcongr
        _ = (C_H * (1 + (n : ℝ)) ^ k) * (Real.sqrt K * (|u| ^ (N + 1) * ((1 + |u|) ^ M)⁻¹)) := by
            rw [pow_succ]; ring
        _ ≤ (C_H * (1 + (n : ℝ)) ^ k) * (Real.sqrt K * w_out u) := by gcongr
        _ ≤ (C_H * (1 + (n : ℝ)) ^ k) * (Real.sqrt K * (w_in u + w_out u)) := by
            gcongr; linarith [hw_in_nonneg u]
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ |u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|) volume :=
    ((continuous_abs.measurable.pow_const α).aestronglyMeasurable.mul
      (Real.continuous_sqrt.measurable.comp hm_meas).aestronglyMeasurable).mul
      (TauCeti.continuous_hermiteFunction n).abs.aestronglyMeasurable
  have hint : Integrable
      (fun u : ℝ ↦ |u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|) volume :=
    (hw_int.const_mul (C_H * (1 + (n : ℝ)) ^ k)).mono' hmeas hdom
  refine ⟨hint, ?_⟩
  have hle_int := integral_mono_ae hint (hw_int.const_mul (C_H * (1 + (n : ℝ)) ^ k))
    (hdom.mono fun u hu ↦ by rwa [Real.norm_of_nonneg (by positivity)] at hu)
  rw [integral_const_mul] at hle_int
  have hpow_nonneg : 0 ≤ (1 + (n : ℝ)) ^ k := by positivity
  nlinarith

/-- Continuous representative of `S_m ξ_n` defined by the inverse angular Fourier integral
`g_n(x) = (√(2π))⁻¹ (-I)^n ∫ exp (I * u * x) * √(m u) * ξ_n(u) du`. Under
`SpectralDensityBound m` (even for `1 ≤ b < 2`, where `√m ∈ L¹([-1,1]) \ L²([-1,1])`), the
integrand is always in `L¹(ℝ)`, so `smHermiteFun m n` is well-defined and continuous. -/
noncomputable def smHermiteFun (m : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (-Complex.I) ^ n *
    ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
      ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ)

/-- Unapplied definitional equation for `smHermiteFun`. -/
theorem smHermiteFun_def :
    smHermiteFun = fun (m : ℝ → ℝ) (n : ℕ) (x : ℝ) ↦
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (-Complex.I) ^ n *
        ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
          ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ) := by
  ext m n x; rfl

/-- Pointwise evaluation of `smHermiteFun`. -/
@[simp]
theorem smHermiteFun_apply (m : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    smHermiteFun m n x =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (-Complex.I) ^ n *
        ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
          ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ) := by
  rfl

/-- Under `SpectralDensityBound m`, `u ↦ √(m u) * ξ_n(u)` is integrable on `ℝ`. -/
theorem integrable_sqrt_mul_hermiteFunction {m : ℝ → ℝ} (hm : SpectralDensityBound m) (n : ℕ) :
    Integrable (fun u : ℝ ↦ ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ))
      volume := by
  obtain ⟨b, K, N, hb, hK, hm_small, hm_large⟩ := hm.exists_params
  obtain ⟨_, _, _, h⟩ := exists_weighted_sqrt_hermite_integrable_and_bound
    hm.measurable hK hm_small hm_large (α := 0) (by norm_num) (by linarith)
  refine (h n).1.mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp hm.measurable)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (TauCeti.continuous_hermiteFunction n)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_zero, one_mul]

/-- Inverse-Fourier expression for `smHermiteFun`:
`smHermiteFun m n x = (2π)⁻¹ ∫ exp (I * u * x) * √(m u) * (√(2π) (-I)^n ξ_n(u)) du`. -/
theorem smHermiteFun_eq_inv_two_pi_integral (m : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    smHermiteFun m n x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
          (((Real.sqrt (m u) : ℝ) : ℂ) *
            (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n *
              (TauCeti.hermiteFunction n u : ℂ))) := by
  have hs_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pi_pos)
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pi_pos.le]
  rw [smHermiteFun_apply]
  have hrew :
      (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
          (((Real.sqrt (m u) : ℝ) : ℂ) *
            (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n *
              (TauCeti.hermiteFunction n u : ℂ)))) =
        fun u : ℝ ↦ (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n) *
          (Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
            ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ)) := by
    ext u; ring
  rw [hrew, integral_const_mul, ← mul_assoc, ← hsq, mul_inv]
  have hcoeff : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (-Complex.I) ^ n =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n) := by
    field_simp [hs_ne]
  rw [hcoeff]

/-- Helper: `‖exp (I * u * x)‖ = 1` for real `u, x`. -/
private lemma norm_exp_I_mul_mul (u x : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
  have heq : Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Helper: `‖exp (-I * u * x)‖ = 1` for real `u, x`. -/
private lemma norm_exp_neg_I_mul_mul (u x : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
  have heq : -Complex.I * (u : ℂ) * (x : ℂ) = ((-(u * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Continuity of `smHermiteFun m n` on `ℝ` under `SpectralDensityBound m`. -/
theorem continuous_smHermiteFun {m : ℝ → ℝ} (hm : SpectralDensityBound m) (n : ℕ) :
    Continuous (smHermiteFun m n) := by
  have hint := integrable_sqrt_mul_hermiteFunction hm n
  have hcont : Continuous (fun x : ℝ ↦
      ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
        ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ)) := by
    refine continuous_of_dominated
      (bound := fun u : ℝ ↦ ‖((Real.sqrt (m u) : ℝ) : ℂ) *
        (TauCeti.hermiteFunction n u : ℂ)‖) ?_ ?_ hint.norm
      (Filter.Eventually.of_forall fun u ↦ by fun_prop)
    · intro x
      exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_sqrt.measurable.comp hm.measurable)).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp (TauCeti.continuous_hermiteFunction n)).aestronglyMeasurable
    · intro x
      exact Filter.Eventually.of_forall fun u ↦ by
        rw [mul_assoc, norm_mul, norm_exp_I_mul_mul, one_mul]
  rw [show smHermiteFun m n = fun x : ℝ ↦
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (-Complex.I) ^ n *
        ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
          ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ) from
    funext (smHermiteFun_apply m n)]
  exact continuous_const.mul hcont

/-- Uniform polynomial-in-`n` supremum and Hölder continuity bounds for `smHermiteFun m n` under
`SpectralDensityBound m` (``). There exist `α ∈ (0, 1)`, `C > 0`, and `k : ℕ`
such that for all `n : ℕ` and all `x, y : ℝ`:
- `‖smHermiteFun m n x‖ ≤ C * (1 + n) ^ k`, and
- `‖smHermiteFun m n x - smHermiteFun m n y‖ ≤ C * (1 + n) ^ k * |x - y| ^ α`. -/
theorem exists_smHermiteFun_holder_bounds {m : ℝ → ℝ} (hm : SpectralDensityBound m) :
    ∃ (α C : ℝ) (k : ℕ), 0 < α ∧ α < 1 ∧ 0 < C ∧
      (∀ (n : ℕ) (x : ℝ), ‖smHermiteFun m n x‖ ≤ C * (1 + (n : ℝ)) ^ k) ∧
      (∀ (n : ℕ) (x y : ℝ),
        ‖smHermiteFun m n x - smHermiteFun m n y‖ ≤ C * (1 + (n : ℝ)) ^ k * |x - y| ^ α) := by
  obtain ⟨b, K, N, hb, hK, hm_small, hm_large⟩ := hm.exists_params
  let α : ℝ := min (1 / 2) ((2 - b) / 4)
  have hα_pos : 0 < α := lt_min (by norm_num) (by linarith)
  have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨A₀, hA₀, k₀, h0⟩ := exists_weighted_sqrt_hermite_integrable_and_bound
    hm.measurable hK hm_small hm_large (α := 0) (by norm_num) (by linarith)
  obtain ⟨A₁, hA₁, k₁, h1⟩ := exists_weighted_sqrt_hermite_integrable_and_bound
    hm.measurable hK hm_small hm_large hα_lt1.le (by linarith)
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.2 (Real.sqrt_pos.2 two_pi_pos)
  let F : ℕ → ℝ → ℝ → ℂ := fun n z u ↦
    Complex.exp (Complex.I * (u : ℂ) * (z : ℂ)) *
      ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ)
  have hint_exp : ∀ (n : ℕ) (z : ℝ), Integrable (F n z) volume := fun n z ↦ by
    refine (integrable_sqrt_mul_hermiteFunction hm n).norm.mono' ?_
      (Filter.Eventually.of_forall fun u ↦ by
        simp only [F]; rw [mul_assoc, norm_mul, norm_exp_I_mul_mul, one_mul])
    exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp hm.measurable)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp (TauCeti.continuous_hermiteFunction n)).aestronglyMeasurable
  refine ⟨α, c₀ * (A₀ + 2 * A₁), max k₀ k₁, hα_pos, hα_lt1, by positivity, ?_, ?_⟩
  · intro n x
    rw [smHermiteFun_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one]
    have hle_int : ‖∫ u : ℝ, F n x u‖ ≤
        ∫ u : ℝ, |u| ^ (0 : ℝ) * Real.sqrt (m u) * |TauCeti.hermiteFunction n u| := by
      refine (norm_integral_le_integral_norm _).trans_eq (congrArg _ (funext fun u ↦ ?_))
      simp only [F]
      rw [mul_assoc, norm_mul, norm_mul, norm_exp_I_mul_mul, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_zero, one_mul]
    have hpow0 : (1 + (n : ℝ)) ^ k₀ ≤ (1 + (n : ℝ)) ^ max k₀ k₁ :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_max_left k₀ k₁)
    calc c₀ * ‖∫ u : ℝ, F n x u‖
        ≤ c₀ * (A₀ * (1 + (n : ℝ)) ^ k₀) :=
          mul_le_mul_of_nonneg_left (hle_int.trans (h0 n).2) hc₀_pos.le
      _ ≤ c₀ * (A₀ * (1 + (n : ℝ)) ^ max k₀ k₁) := by gcongr
      _ ≤ c₀ * (A₀ + 2 * A₁) * (1 + (n : ℝ)) ^ max k₀ k₁ := by
          have : 0 ≤ (1 + (n : ℝ)) ^ max k₀ k₁ := by positivity
          nlinarith [mul_nonneg hc₀_pos.le hA₁.le]
  · intro n x y
    rw [smHermiteFun_apply, smHermiteFun_apply, ← mul_sub,
      ← integral_sub (hint_exp n x) (hint_exp n y), norm_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_pow,
      norm_neg, Complex.norm_I, one_pow, mul_one]
    have hdiff_bound : ∀ u : ℝ, ‖F n x u - F n y u‖ ≤
        (2 * |x - y| ^ α) * (|u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|) := by
      intro u
      have hfac : F n x u - F n y u = Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) *
          (Complex.exp (Complex.I * ((u * (x - y) : ℝ) : ℂ)) - 1) *
          (((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ)) := by
        have hadd : Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) =
            Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) *
              Complex.exp (Complex.I * ((u * (x - y) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        simp only [F, hadd]; ring
      rw [hfac, norm_mul, norm_mul, norm_mul, norm_exp_I_mul_mul, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsub := norm_exp_I_mul_sub_one_le_rpow hα_pos.le hα_lt1.le (u * (x - y))
      rw [abs_mul, Real.mul_rpow (abs_nonneg u) (abs_nonneg (x - y))] at hsub
      calc ‖Complex.exp (Complex.I * ((u * (x - y) : ℝ) : ℂ)) - 1‖ *
              (Real.sqrt (m u) * |TauCeti.hermiteFunction n u|)
          ≤ (2 * (|u| ^ α * |x - y| ^ α)) *
              (Real.sqrt (m u) * |TauCeti.hermiteFunction n u|) := by gcongr
        _ = (2 * |x - y| ^ α) *
              (|u| ^ α * Real.sqrt (m u) * |TauCeti.hermiteFunction n u|) := by ring
    have hle_int : ‖∫ u : ℝ, (F n x u - F n y u)‖ ≤
        (2 * |x - y| ^ α) * (A₁ * (1 + (n : ℝ)) ^ k₁) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono := integral_mono ((hint_exp n x).sub (hint_exp n y)).norm
        ((h1 n).1.const_mul (2 * |x - y| ^ α)) hdiff_bound
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (h1 n).2 (by positivity))
    have hpow1 : (1 + (n : ℝ)) ^ k₁ ≤ (1 + (n : ℝ)) ^ max k₀ k₁ :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_max_right k₀ k₁)
    calc c₀ * ‖∫ u : ℝ, (F n x u - F n y u)‖
        ≤ c₀ * ((2 * |x - y| ^ α) * (A₁ * (1 + (n : ℝ)) ^ k₁)) :=
          mul_le_mul_of_nonneg_left hle_int hc₀_pos.le
      _ ≤ c₀ * ((2 * |x - y| ^ α) * (A₁ * (1 + (n : ℝ)) ^ max k₀ k₁)) := by gcongr
      _ = c₀ * (2 * A₁) * ((1 + (n : ℝ)) ^ max k₀ k₁ * |x - y| ^ α) := by ring
      _ ≤ c₀ * (A₀ + 2 * A₁) * (1 + (n : ℝ)) ^ max k₀ k₁ * |x - y| ^ α := by
          have : 0 ≤ c₀ * A₀ * ((1 + (n : ℝ)) ^ max k₀ k₁ * |x - y| ^ α) := by positivity
          linarith

/-- Under `SpectralDensityBound m` and ``, the `n`-th Hermite coordinate of
`f_m(t) = S_m 1_{[0,t]}` satisfies `⟪xiLp n, fm ... t⟫_ℂ = ∫ x in 0..t, conj (smHermiteFun m n x)`.
This holds for all `b < 2` (including `1 ≤ b < 2`, where `xiLp n` need not lie in `inDomSm m`),
via direct Plancherel and Fubini on `L¹`. -/
theorem inner_xiLp_fm_eq_intervalIntegral {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (n : ℕ) (t : ℝ) :
    ⟪xiLp n, fm m hm.measurable hm.nonneg hm_int t⟫_ℂ =
      ∫ x in (0 : ℝ)..t, conj (smHermiteFun m n x) := by
  let g : ℝ → ℂ := fun u ↦ ((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ)
  have hs_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pi_pos)
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pi_pos.le]
  rw [inner_eq_inv_two_pi_mul_inner_angularFourierLp, L2.inner_def]
  have hstep1 :
      (∫ u : ℝ, ⟪(angularFourierLp (xiLp n) : ℝ → ℂ) u,
          (angularFourierLp (fm m hm.measurable hm.nonneg hm_int t) : ℝ → ℂ) u⟫_ℂ) =
        ∫ u : ℝ, (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ n) *
          (g u * fourierDiffQuot t u) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_angularFourierLp_xiLp n,
      coeFn_angularFourierLp_spectralMultiplier hm.measurable hm.nonneg
        (intervalIndicatorLp_inDomSm hm.measurable hm.nonneg hm_int t),
      coeFn_angularFourierLp_intervalIndicatorLp t] with u hxi hfm hind
    rw [fm, hfm, hxi, hind, RCLike.inner_apply, map_mul, map_mul, map_pow, map_neg,
      Complex.conj_I, neg_neg, Complex.conj_ofReal, Complex.conj_ofReal]
    simp only [g]; ring
  rw [hstep1, integral_const_mul, ← mul_assoc, ← hsq, mul_inv]
  have hcoeff : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ n) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.I ^ n := by field_simp [hs_ne]
  rw [hcoeff]
  have hint_g : Integrable g volume := integrable_sqrt_mul_hermiteFunction hm n
  have hfubini :
      (∫ u : ℝ, g u * fourierDiffQuot t u) =
        ∫ x in (0 : ℝ)..t,
          ∫ u : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * g u := by
    let F : ℝ → ℝ → ℂ := fun u x ↦
      intervalIndicatorFun t x * (Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * g u)
    have hprod_int : Integrable (Function.uncurry F) (volume.prod volume) := by
      refine (hint_g.norm.mul_prod (integrable_intervalIndicatorFun t).norm).mono' ?_
        (Filter.Eventually.of_forall fun ⟨u, x⟩ ↦ ?_)
      · exact (integrable_intervalIndicatorFun t).aestronglyMeasurable.comp_snd.mul
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            hint_g.aestronglyMeasurable.comp_fst)
      · simp only [Function.uncurry_apply_pair, F]
        rw [norm_mul, norm_mul, norm_exp_neg_I_mul_mul, one_mul, mul_comm]
    have hlhs : (∫ u : ℝ, ∫ x : ℝ, F u x) = ∫ u : ℝ, g u * fourierDiffQuot t u := by
      congr 1 with u
      have hrew : (fun x : ℝ ↦ F u x) =
          fun x : ℝ ↦ g u * (intervalIndicatorFun t x *
            Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))) := by ext x; simp only [F]; ring
      rw [hrew, integral_const_mul, integral_intervalIndicatorFun_mul,
        fourierDiffQuot_eq_intervalIntegral]
    have hrhs : (∫ x : ℝ, ∫ u : ℝ, F u x) =
        ∫ x in (0 : ℝ)..t, ∫ u : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * g u := by
      have hrew : (fun x : ℝ ↦ ∫ u : ℝ, F u x) =
          fun x : ℝ ↦ intervalIndicatorFun t x *
            ∫ u : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * g u := by
        ext x; rw [← integral_const_mul]
      rw [hrew, integral_intervalIndicatorFun_mul]
    rw [← hlhs, MeasureTheory.integral_integral_swap hprod_int, hrhs]
  rw [hfubini, ← intervalIntegral.integral_const_mul]
  congr 1 with x
  rw [smHermiteFun_apply, map_mul, map_mul, map_inv₀, Complex.conj_ofReal, map_pow, map_neg,
    Complex.conj_I, neg_neg, ← integral_conj]
  congr 2; congr 1 with u
  rw [mul_assoc, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
  simp [g, mul_assoc]

/-- Companion Hermite coordinate identity:
`⟪fm ... t, xiLp n⟫_ℂ = ∫ x in 0..t, smHermiteFun m n x`. -/
theorem inner_fm_xiLp_eq_intervalIntegral {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_int : Integrable (fun u : ℝ ↦ m u / (u ^ 2 + 1)) volume) (n : ℕ) (t : ℝ) :
    ⟪fm m hm.measurable hm.nonneg hm_int t, xiLp n⟫_ℂ =
      ∫ x in (0 : ℝ)..t, smHermiteFun m n x := by
  have h := congrArg conj (inner_xiLp_fm_eq_intervalIntegral hm hm_int n t)
  rw [inner_conj_symm] at h
  rw [h, ← intervalIntegral.intervalIntegral_conj]
  congr 1 with x
  exact Complex.conj_conj _

/-- When `xiLp n ∈ inDomSm m` (for instance when `b < 1` in `` or `m` is locally
integrable near `0`), `smHermiteFun m n` agrees almost everywhere with
`spectralMultiplier m ... (xiLp n) hdom`. -/
theorem coeFn_spectralMultiplier_xiLp {m : ℝ → ℝ} (hm : SpectralDensityBound m) {n : ℕ}
    (hdom : inDomSm m (xiLp n)) :
    (spectralMultiplier m hm.measurable hm.nonneg (xiLp n) hdom : ℝ → ℂ) =ᵐ[volume]
      smHermiteFun m n := by
  let g : ℝ → ℂ := fun u ↦
    ((Real.sqrt (m u) : ℝ) : ℂ) *
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n *
        (TauCeti.hermiteFunction n u : ℂ))
  have hg_int : Integrable g volume := by
    have hrew : g = fun u ↦ (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) ^ n) *
        (((Real.sqrt (m u) : ℝ) : ℂ) * (TauCeti.hermiteFunction n u : ℂ)) := by
      ext u; simp [g]; ring
    rw [hrew]
    exact (integrable_sqrt_mul_hermiteFunction hm n).const_mul _
  have hg_ae :
      (fun u : ℝ ↦ ((Real.sqrt (m u) : ℝ) : ℂ) * (angularFourierLp (xiLp n) : ℝ → ℂ) u) =ᵐ[volume]
        g := by
    filter_upwards [coeFn_angularFourierLp_xiLp n] with u hu
    rw [hu]
  have hg_memLp : MemLp g 2 volume :=
    (memLp_sqrt_mul_angularFourierLp hm.measurable hm.nonneg hdom).ae_eq hg_ae
  have htoLp : (memLp_sqrt_mul_angularFourierLp hm.measurable hm.nonneg hdom).toLp _ =
      hg_memLp.toLp g := by
    apply Lp.ext
    filter_upwards [(memLp_sqrt_mul_angularFourierLp hm.measurable hm.nonneg hdom).coeFn_toLp,
      hg_ae, hg_memLp.coeFn_toLp] with u h1 h2 h3
    rw [h1, h2, h3]
  rw [spectralMultiplier_eq, htoLp]
  refine (coeFn_angularFourierInvLp_toLp hg_int hg_memLp).trans ?_
  exact Filter.Eventually.of_forall fun x ↦ (smHermiteFun_eq_inv_two_pi_integral m n x).symm

/-- Sufficient condition for `xiLp n ∈ inDomSm m`: if `m` satisfies `SpectralDensityBound m`
and is integrable on `[-1, 1]`, then every `xiLp n` lies in `inDomSm m`. -/
theorem xiLp_inDomSm_of_integrableOn_unit {m : ℝ → ℝ} (hm : SpectralDensityBound m)
    (hm_loc : IntegrableOn m (Set.Icc (-1 : ℝ) 1) volume) (n : ℕ) :
    inDomSm m (xiLp n) := by
  obtain ⟨_, K, N, _, hK, _, hm_large⟩ := hm.exists_params
  rw [inDomSm_iff]
  have hcongr :
      (fun u : ℝ ↦ m u * ‖(angularFourierLp (xiLp n) : ℝ → ℂ) u‖ ^ 2) =ᵐ[volume]
        fun u : ℝ ↦ (2 * Real.pi) * (m u * |TauCeti.hermiteFunction n u| ^ 2) := by
    filter_upwards [coeFn_angularFourierLp_xiLp n] with u hu
    rw [hu, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real, Real.norm_eq_abs, mul_pow, Real.sq_sqrt two_pi_pos.le]
    ring
  rw [integrable_congr hcongr]
  refine Integrable.const_mul ?_ (2 * Real.pi)
  let M : ℕ := N + 1
  obtain ⟨C_H, hC_H, k, hH⟩ := exists_one_add_abs_pow_mul_abs_hermiteFunction_le M
  let B : ℝ := (C_H * (1 + (n : ℝ)) ^ k) ^ 2
  have hB_pos : 0 < B := by positivity
  let w_in : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) m
  let w_out : ℝ → ℝ := fun u ↦ K * ((1 + |u|) ^ 2)⁻¹
  have hw_int : Integrable (fun u : ℝ ↦ B * (w_in u + w_out u)) volume :=
    ((hm_loc.integrable_indicator measurableSet_Icc).add
      (integrable_inv_one_add_abs_sq.const_mul K)).const_mul B
  refine hw_int.mono'
    (hm.measurable.aestronglyMeasurable.mul
      ((TauCeti.continuous_hermiteFunction n).abs.pow 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hm.nonneg u) (sq_nonneg _))]
  have hH_u : |TauCeti.hermiteFunction n u| ≤ C_H * (1 + (n : ℝ)) ^ k * ((1 + |u|) ^ M)⁻¹ :=
    (le_mul_inv_iff₀ (by positivity : 0 < (1 + |u|) ^ M)).2 (by rw [mul_comm]; exact hH n u)
  have hH_sq : |TauCeti.hermiteFunction n u| ^ 2 ≤ B * ((1 + |u|) ^ (2 * M))⁻¹ := by
    calc |TauCeti.hermiteFunction n u| ^ 2
        ≤ (C_H * (1 + (n : ℝ)) ^ k * ((1 + |u|) ^ M)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hH_u 2
      _ = B * ((1 + |u|) ^ (2 * M))⁻¹ := by rw [mul_pow, inv_pow, ← pow_mul, mul_comm M 2]
  by_cases hle : |u| ≤ 1
  · have hmem : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hle
    have hsq1 : |TauCeti.hermiteFunction n u| ^ 2 ≤ B :=
      hH_sq.trans (mul_le_of_le_one_right hB_pos.le
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg u]))))
    have hwin_eq : w_in u = m u := by simp [w_in, hmem]
    calc m u * |TauCeti.hermiteFunction n u| ^ 2
        ≤ m u * B := mul_le_mul_of_nonneg_left hsq1 (hm.nonneg u)
      _ = B * w_in u := by rw [hwin_eq, mul_comm]
      _ ≤ B * (w_in u + w_out u) := by gcongr; linarith [show 0 ≤ w_out u by positivity]
  · push Not at hle
    have hpow_le : |u| ^ (2 * N) * ((1 + |u|) ^ (2 * M))⁻¹ ≤ ((1 + |u|) ^ 2)⁻¹ := by
      simpa [M, mul_add] using abs_pow_mul_inv_one_add_abs_pow_le u (2 * N)
    calc m u * |TauCeti.hermiteFunction n u| ^ 2
        ≤ (K * |u| ^ (2 * N)) * (B * ((1 + |u|) ^ (2 * M))⁻¹) :=
          mul_le_mul (hm_large u hle) hH_sq (sq_nonneg _) (by positivity)
      _ = B * (K * (|u| ^ (2 * N) * ((1 + |u|) ^ (2 * M))⁻¹)) := by ring
      _ ≤ B * w_out u :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hK.le) hB_pos.le
      _ ≤ B * (w_in u + w_out u) := by
          gcongr
          have hwi : 0 ≤ w_in u :=
            Set.indicator_nonneg (s := Set.Icc (-1 : ℝ) 1) (fun v _ ↦ hm.nonneg v) u
          linarith

/-- When `m` satisfies `` with `b < 1`, `m` is locally integrable on `[-1, 1]`,
and hence every `xiLp n` lies in `inDomSm m`. -/
theorem xiLp_inDomSm_of_lt_one {m : ℝ → ℝ} (hm_meas : Measurable m) (hm_nonneg : ∀ u, 0 ≤ m u)
    {b K : ℝ} {N : ℕ} (hb : b < 1) (hK : 0 < K)
    (hm_small : ∀ u : ℝ, 0 < |u| → |u| ≤ 1 → m u ≤ K * |u| ^ (-b))
    (hm_large : ∀ u : ℝ, 1 < |u| → m u ≤ K * |u| ^ (2 * N)) (n : ℕ) :
    inDomSm m (xiLp n) := by
  have hm_spec : SpectralDensityBound m :=
    ⟨hm_meas, hm_nonneg, ⟨b, K, N, by linarith, hK, hm_small, hm_large⟩⟩
  have hloc : IntegrableOn m (Set.Icc (-1 : ℝ) 1) volume := by
    have hint := (integrable_abs_rpow_indicator_unit (r := -b) (by linarith)).const_mul K
    rw [← integrable_indicator_iff measurableSet_Icc]
    refine hint.mono' (hm_meas.indicator measurableSet_Icc).aestronglyMeasurable ?_
    have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with u hu
    by_cases hmem : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        Real.norm_of_nonneg (hm_nonneg u)]
      exact hm_small u (abs_pos.2 hu) (abs_le.2 hmem)
    · simp [hmem]
  exact xiLp_inDomSm_of_integrableOn_unit hm_spec hloc n

/-- Concrete non-vacuity witness: the constant spectral density `m ≡ 1` (Brownian motion)
satisfies `SpectralDensityBound`. -/
theorem spectralDensityBound_const_one : SpectralDensityBound (fun _ : ℝ ↦ (1 : ℝ)) :=
  ⟨measurable_const, fun _ ↦ zero_le_one,
    ⟨0, 1, 0, by norm_num, one_pos, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

/-- Concrete non-vacuity witness for ``: `(u^2 + 1)⁻¹` is integrable. -/
theorem integrable_const_one_div_sq_add_one :
    Integrable (fun u : ℝ ↦ (1 : ℝ) / (u ^ 2 + 1)) volume := by
  simpa [one_div, add_comm] using integrable_inv_one_add_sq

end Papers.arxiv_2103_11449

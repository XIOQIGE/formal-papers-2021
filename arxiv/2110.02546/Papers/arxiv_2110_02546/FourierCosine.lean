module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, Fatma Ylmaz, "Inverse
   Problem For Dirichlet Boundary Value Problems", arXiv:2110.02546,
   https://arxiv.org/abs/2110.02546. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02546.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fourier Cosine Decay, Parseval Identity, and Sine-Series Convolution

Analytical lemmas for `arXiv:2110.02546`: Riemann–Lebesgue on `[0, 1]`, `W^{1,1}`/`W^{2,1}`
cosine decay, cosine Parseval, and eigenfunction sine series (``, ``).

## Main declarations

* Riemann–Lebesgue: `tendsto_integral_mul_cos_pi_cocompact`, `tendsto_integral_mul_cos_pi_atTop`,
  `tendsto_integral_mul_sin_pi_cocompact`, `tendsto_integral_mul_sin_pi_atTop`.
* Sobolev: `absolutelyContinuous_funW11`, `ae_hasDerivAt_funW11`, `hasDerivAt_funW21`,
  `absolutelyContinuous_derivFunW21`, `ae_hasDerivAt_derivFunW21`, `cosCoeff_funW11_eq`,
  `abs_cosCoeff_funW11_le`, `tendsto_mul_cosCoeff_funW11`, `summable_abs_cosCoeff_div_funW11`,
  `cosCoeff_funW21_eq`, `exists_bound_sq_cosCoeff_funW21`, `summable_abs_cosCoeff_funW21`,
  `summable_sq_mul_cosCoeff_funW21`, `tendsto_sq_mul_cosCoeff_even_funW21`.
* Parseval & ``/``: `summable_sq_cosCoeff`, `cosCoeff_parseval`,
  `dirichlet_eigenpair_sin_eq`, `dirichlet_eigenpair_sin_bound`, `dirichlet_eigenpair_hasSum_sin`,
  `summable_abs_dirichlet_eigenpair_sin`, `dirichlet_eigenpair_convolution`.

## Source correspondence

Corresponds to `makale.tex` (`arXiv:2110.02546`): ``,
``, ``, and Sobolev integration by parts.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ENNReal FourierTransform Real Topology

namespace Papers.arxiv_2110_02546

/-! ### 1. Riemann–Lebesgue Lemma on `[0, 1]` -/

private lemma cont_cos (a : ℝ) : Continuous fun x : ℝ ↦ Real.cos (a * Real.pi * x) := by fun_prop
private lemma cont_sin (a : ℝ) : Continuous fun x : ℝ ↦ Real.sin (a * Real.pi * x) := by fun_prop

private lemma norm_mul_sin_le (a b x : ℝ) : ‖a * Real.sin (b * Real.pi * x)‖ ≤ |a| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma ii_of_ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioo 0 1) volume) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf

private lemma abs_integral_mul_le {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1) volume)
    (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) :
    |∫ x in (0 : ℝ)..1, f x * g x| ≤ ∫ x in (0 : ℝ)..1, |f x| := by
  simp_rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <| integral_mono_on
    zero_le_one ((ii_of_ioo hf).mul_continuousOn hg.continuousOn).norm (ii_of_ioo hf).norm
    fun x _ ↦ by simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg (f x)) (hg1 x)

private lemma tendsto_div_two_cocompact :
    Tendsto (fun k : ℤ ↦ (k : ℝ) / 2) (cocompact ℤ) (cocompact ℝ) := by
  rw [cocompact_eq_cofinite]; refine tendsto_iff_forall_eventually_mem.mpr fun s hs ↦ ?_
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs; obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hfin : {k : ℤ | (k : ℝ) / 2 ∈ K}.Finite := (finite_Icc (-⌈2 * R⌉) ⌈2 * R⌉).subset
    fun k hk ↦ by
      have ha : |(k : ℝ)| ≤ 2 * R := by
        linarith [show |(k : ℝ)| / 2 ≤ R by simpa [Real.dist_eq] using hR hk]
      exact ⟨Int.cast_le (R := ℝ).mp (by rw [Int.cast_neg]; linarith [Int.le_ceil (2 * R),
        (abs_le.mp ha).1]), Int.cast_le (R := ℝ).mp (by linarith [Int.le_ceil (2 * R),
        (abs_le.mp ha).2])⟩
  filter_upwards [show {k : ℤ | (k : ℝ) / 2 ∉ K} ∈ cofinite by
    rw [mem_cofinite]; simpa [compl_def] using hfin] with k hk using hKs hk

private lemma intervalIntegrable_exp_mul_ofReal {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 1) volume) (k : ℤ) : IntervalIntegrable (fun x : ℝ ↦
      Complex.exp (↑(-((k : ℝ) * Real.pi * x)) * Complex.I) * (f x : ℂ)) volume 0 1 :=
  ii_of_ioo <| hf.ofReal.integrable.bdd_mul (c := 1) (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (↑(-((k : ℝ) * Real.pi * x)) * Complex.I)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private lemma tendsto_integral_exp_pi_cocompact (f : ℝ → ℝ) :
    Tendsto (fun k : ℤ ↦ ∫ x in (0 : ℝ)..1, Complex.exp (↑(-((k : ℝ) * Real.pi * x)) *
      Complex.I) * (f x : ℂ)) (cocompact ℤ) (𝓝 (0 : ℂ)) := by
  let g : ℝ → ℂ := indicator (Ioo 0 1) (fun x ↦ (f x : ℂ))
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp tendsto_div_two_cocompact).congr
    fun k ↦ ?_
  have hrew : (fun x : ℝ ↦ Real.fourierChar (-(x * ((k : ℝ) / 2))) • g x) = indicator (Ioo 0 1)
      (fun x : ℝ ↦ Complex.exp (↑(-((k : ℝ) * Real.pi * x)) * Complex.I) * (f x : ℂ)) := by
    ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp only [g, indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 3; push_cast; ring
    · simp [g, hx]
  dsimp only [Function.comp_apply]
  rw [hrew, MeasureTheory.integral_indicator measurableSet_Ioo, integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc]

/-- **Riemann–Lebesgue lemma for cosine coefficients on `[0, 1]`**: for `f ∈ L¹(0, 1)`,
`∫₀¹ f(x) cos(k π x) dx → 0` as `|k| → ∞` along `ℤ`. -/
theorem tendsto_integral_mul_cos_pi_cocompact {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 1) MeasureTheory.volume) :
    Filter.Tendsto (fun k : ℤ ↦ ∫ x in (0 : ℝ)..1, f x * Real.cos ((k : ℝ) * Real.pi * x))
      (Filter.cocompact ℤ) (𝓝 0) := by
  have hre := (Complex.reCLM.continuous.tendsto 0).comp (tendsto_integral_exp_pi_cocompact f)
  rw [map_zero] at hre; refine hre.congr fun k ↦ ?_; change Complex.reCLM _ = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_exp_mul_ofReal hf k)]
  exact integral_congr fun x _ ↦ by
    change Complex.re (Complex.exp (↑(-((k : ℝ) * Real.pi * x)) * Complex.I) * (f x : ℂ)) = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

/-- **Riemann–Lebesgue lemma for sine integrals on `[0, 1]`**: for `f ∈ L¹(0, 1)`,
`∫₀¹ f(x) sin(k π x) dx → 0` as `|k| → ∞` along `ℤ`. -/
theorem tendsto_integral_mul_sin_pi_cocompact {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 1) MeasureTheory.volume) :
    Filter.Tendsto (fun k : ℤ ↦ ∫ x in (0 : ℝ)..1, f x * Real.sin ((k : ℝ) * Real.pi * x))
      (Filter.cocompact ℤ) (𝓝 0) := by
  have him :=
    ((Complex.imCLM.continuous.tendsto 0).comp (tendsto_integral_exp_pi_cocompact f)).neg
  rw [map_zero, neg_zero] at him; refine him.congr fun k ↦ ?_; change -(Complex.imCLM _) = _
  rw [← Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_exp_mul_ofReal hf k),
    ← intervalIntegral.integral_neg]
  exact integral_congr fun x _ ↦ by
    change -(Complex.im (Complex.exp (↑(-((k : ℝ) * Real.pi * x)) * Complex.I) * (f x : ℂ))) = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring

private lemma tendsto_natCast_cocompact_int :
    Tendsto (fun k : ℕ ↦ (k : ℤ)) atTop (cocompact ℤ) := by
  rw [cocompact_eq_cofinite]
  exact Nat.cast_injective.tendsto_cofinite.mono_left atTop_le_cofinite

/-- **Riemann–Lebesgue lemma for cosine integrals over `ℕ`**: for `f ∈ L¹(0, 1)`,
`∫₀¹ f(x) cos(k π x) dx → 0` as `k → ∞`. -/
theorem tendsto_integral_mul_cos_pi_atTop {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 1) MeasureTheory.volume) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ x in (0 : ℝ)..1, f x * Real.cos ((k : ℝ) * Real.pi * x))
      Filter.atTop (𝓝 0) :=
  (tendsto_integral_mul_cos_pi_cocompact hf).comp tendsto_natCast_cocompact_int

/-- **Riemann–Lebesgue lemma for sine integrals over `ℕ`**: for `f ∈ L¹(0, 1)`,
`∫₀¹ f(x) sin(k π x) dx → 0` as `k → ∞`. -/
theorem tendsto_integral_mul_sin_pi_atTop {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 1) MeasureTheory.volume) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ x in (0 : ℝ)..1, f x * Real.sin ((k : ℝ) * Real.pi * x))
      Filter.atTop (𝓝 0) :=
  (tendsto_integral_mul_sin_pi_cocompact hf).comp tendsto_natCast_cocompact_int

/-! ### 2. Sobolev Integration-by-Parts and Fourier Cosine Decay -/

private lemma summable_int_of_bound_inv_sq {f : ℤ → ℝ} {C : ℝ}
    (hC : ∀ k : ℤ, k ≠ 0 → |f k| ≤ C / (k : ℝ) ^ 2) : Summable f := by
  refine Summable.of_norm_bounded (((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left
    C).update 0 |f 0|) fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [Function.update_of_ne hk, Real.norm_eq_abs]; exact (hC k hk).trans_eq (by ring)

private lemma funW11_eq_rep (q : W11Unit) : funW11 q = fun t ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one q (projIcc 0 1 zero_le_one t) :=
  funW11_eq_intervalRepresentativeL q

private lemma derivFunW21_eq_rep (q : W21Unit) : derivFunW21 q = fun t ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 1 q)
      (projIcc 0 1 zero_le_one t) :=
  derivFunW21_eq_derivW1pL q

/-- Absolute continuity of the canonical continuous representative `funW11 q` on `[0, 1]`. -/
theorem absolutelyContinuous_funW11 (q : W11Unit) :
    AbsolutelyContinuousOnInterval (funW11 q) 0 1 := by
  rw [funW11_eq_rep]; exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL _ q

/-- Almost-everywhere differentiability of `funW11 q` on `(0, 1]` with weak derivative. -/
theorem ae_hasDerivAt_funW11 (q : W11Unit) :
    ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasDerivAt (funW11 q) ((TauCeti.W1p.gradient q : ℝ → ℝ) t) t := by
  rw [funW11_eq_rep]; exact TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one q

/-- Interior differentiability of `funW21 q` on `(0, 1)` with derivative `derivFunW21 q x`. -/
theorem hasDerivAt_funW21 (q : W21Unit) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (funW21 q) (derivFunW21 q x) x := by
  have h := TauCeti.Wkp.hasDerivAt_intervalRepresentativeL zero_lt_one q hx
  rwa [← funW11_eq_rep (TauCeti.Wkp.lowerOrder 1 q), ← funW21_eq_funW11,
    show TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one q ⟨x, Ioo_subset_Icc_self hx⟩ =
      derivFunW21 q x from by
      rw [derivFunW21_eq_derivIntervalRepresentativeL]
      dsimp only
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]] at h

/-- Absolute continuity of `derivFunW21 q` on `[0, 1]`. -/
theorem absolutelyContinuous_derivFunW21 (q : W21Unit) :
    AbsolutelyContinuousOnInterval (derivFunW21 q) 0 1 := by
  rw [derivFunW21_eq_rep]
  exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL _ _

/-- Almost-everywhere differentiability of `derivFunW21 q` (`iteratedGradient 1`). -/
theorem ae_hasDerivAt_derivFunW21 (q : W21Unit) :
    ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasDerivAt (derivFunW21 q) (TauCeti.Wkp.iteratedGradient 1 q t 1) t := by
  have hd : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (derivFunW21 q)
      ((TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 1 q) : ℝ → ℝ) t) t := by
    rw [derivFunW21_eq_rep]; exact TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL _ _
  have hae := TauCeti.Wkp.gradient_derivW1pL_ae q
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
  filter_upwards [hd, hae, compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t hdt hgt ht1 hm
  have hm' := hm; rw [uIoc_of_le zero_le_one] at hm'
  exact (hdt hm).congr_deriv (hgt ⟨hm'.1, lt_of_le_of_ne hm'.2 ht1⟩)

private lemma hasDerivAt_sin_mul_pi (a x : ℝ) : HasDerivAt
    (fun t : ℝ ↦ Real.sin (a * Real.pi * t)) (a * Real.pi * Real.cos (a * Real.pi * x)) x :=
  ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id' x).const_mul _)).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul_pi (a x : ℝ) : HasDerivAt
    (fun t : ℝ ↦ Real.cos (a * Real.pi * t)) (-(a * Real.pi * Real.sin (a * Real.pi * x))) x :=
  ((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id' x).const_mul _)).congr_deriv (by ring)

private lemma hasDerivAt_sin_div (k : ℤ) (hk : k ≠ 0) (x : ℝ) : HasDerivAt
    (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t) / ((k : ℝ) * Real.pi))
    (Real.cos ((k : ℝ) * Real.pi * x)) x := ((hasDerivAt_sin_mul_pi k x).div_const _).congr_deriv
  (by field_simp [mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero])

private lemma hasDerivAt_neg_cos_div (k : ℤ) (hk : k ≠ 0) (x : ℝ) : HasDerivAt
    (fun t : ℝ ↦ -(Real.cos ((k : ℝ) * Real.pi * t) / ((k : ℝ) * Real.pi)))
    (Real.sin ((k : ℝ) * Real.pi * x)) x := (((hasDerivAt_cos_mul_pi k x).div_const _).neg
  ).congr_deriv (by field_simp [mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero])

private lemma ibp_contDiff {f f' g g' : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : ContDiffOn ℝ 1 g (uIcc 0 1)) (hfd : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt f (f' t) t)
    (hgd : ∀ t, HasDerivAt g (g' t) t) :
    ∫ t in (0 : ℝ)..1, f t * g' t = (f 1 * g 1 - f 0 * g 0) - ∫ t in (0 : ℝ)..1, f' t * g t :=
  hf.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg.absolutelyContinuousOnInterval hfd
    (Eventually.of_forall fun t _ ↦ hgd t)

/-- Integration-by-parts formula for `cosCoeff (funW11 q) k` (`k ≠ 0`). -/
theorem cosCoeff_funW11_eq (q : W11Unit) {k : ℤ} (hk : k ≠ 0) :
    cosCoeff (funW11 q) k = -(((k : ℝ) * Real.pi)⁻¹) *
      ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient q x : ℝ) * Real.sin ((k : ℝ) * Real.pi * x) := by
  have hibp := ibp_contDiff (absolutelyContinuous_funW11 q) (by fun_prop)
    (ae_hasDerivAt_funW11 q) (hasDerivAt_sin_div k hk)
  rw [cosCoeff_def, hibp]; simp_rw [mul_div_assoc', intervalIntegral.integral_div]
  simp [Real.sin_int_mul_pi, div_eq_inv_mul]

private lemma integrableOn_gradient_W11 (q : W11Unit) :
    IntegrableOn (TauCeti.W1p.gradient q : ℝ → ℝ) (Ioo 0 1) volume :=
  memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.gradient q))

/-- Explicit `O(1 / |k|)` bound for `cosCoeff (funW11 q) k` (`k ≠ 0`). -/
theorem abs_cosCoeff_funW11_le (q : W11Unit) {k : ℤ} (hk : k ≠ 0) :
    |cosCoeff (funW11 q) k| ≤ (∫ x in Set.Ioo (0 : ℝ) 1,
      |(TauCeti.W1p.gradient q : ℝ → ℝ) x|) / (|(k : ℝ)| * Real.pi) := by
  rw [cosCoeff_funW11_eq q hk, abs_mul, abs_neg, abs_inv, abs_mul,
    abs_of_nonneg Real.pi_pos.le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((abs_integral_mul_le (integrableOn_gradient_W11 q)
    (cont_sin k) fun _ ↦ Real.abs_sin_le_one _).trans_eq ?_) (inv_nonneg.mpr (by positivity))
  rw [integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]

/-- `o(1 / |k|)` decay of Fourier cosine coefficients for `q ∈ W^{1,1}(0, 1)`. -/
theorem tendsto_mul_cosCoeff_funW11 (q : W11Unit) :
    Filter.Tendsto (fun k : ℤ ↦ (k : ℝ) * cosCoeff (funW11 q) k) (Filter.cocompact ℤ) (𝓝 0) := by
  have hrl := (tendsto_integral_mul_sin_pi_cocompact
    (integrableOn_gradient_W11 q)).const_mul (-(Real.pi⁻¹))
  rw [mul_zero] at hrl; refine hrl.congr' ?_
  filter_upwards [show {k : ℤ | k ≠ 0} ∈ cocompact ℤ by
    rw [cocompact_eq_cofinite, mem_cofinite]; simp] with k hk
  rw [cosCoeff_funW11_eq q hk]; field_simp [Int.cast_ne_zero.mpr hk, Real.pi_ne_zero]

/-- Summability of `|c_k| / |k|` (`k ≠ 0`) for `q ∈ W^{1,1}(0, 1)`. -/
theorem summable_abs_cosCoeff_div_funW11 (q : W11Unit) :
    Summable (fun k : ℤ ↦ if k = 0 then 0 else |cosCoeff (funW11 q) k| / |(k : ℝ)|) := by
  refine summable_int_of_bound_inv_sq (C := (∫ x in Ioo (0 : ℝ) 1,
    |(TauCeti.W1p.gradient q : ℝ → ℝ) x|) / Real.pi) fun k hk ↦ ?_
  simp only [hk, ↓reduceIte, abs_div, abs_abs]
  refine (div_le_div_of_nonneg_right (abs_cosCoeff_funW11_le q hk) (abs_nonneg _)).trans_eq ?_
  rw [div_div, mul_comm |(k : ℝ)| Real.pi, mul_assoc, ← sq, sq_abs]; ring

private lemma integrableOn_iteratedGradient_W21 (q : W21Unit) :
    IntegrableOn (fun x ↦ TauCeti.Wkp.iteratedGradient 1 q x 1) (Ioo 0 1) volume :=
  Integrable.congr (memLp_one_iff_integrable.mp (Lp.memLp
    (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 1 q)))) (TauCeti.Wkp.gradient_derivW1pL_ae q)

/-- Second-order integration-by-parts formula for `cosCoeff (funW21 q) k` (`k ≠ 0`). -/
theorem cosCoeff_funW21_eq (q : W21Unit) {k : ℤ} (hk : k ≠ 0) :
    cosCoeff (funW21 q) k = ((k : ℝ) * Real.pi)⁻¹ ^ 2 *
      ((derivFunW21 q 1 * Real.cos ((k : ℝ) * Real.pi) - derivFunW21 q 0) - ∫ x in (0 : ℝ)..1,
        TauCeti.Wkp.iteratedGradient 1 q x 1 * Real.cos ((k : ℝ) * Real.pi * x)) := by
  have h1 := cosCoeff_funW11_eq (TauCeti.Wkp.lowerOrder 1 q) hk; rw [← funW21_eq_funW11] at h1
  have hint_eq : (∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 q) x : ℝ) *
      Real.sin ((k : ℝ) * Real.pi * x)) =
      ∫ x in (0 : ℝ)..1, derivFunW21 q x * Real.sin ((k : ℝ) * Real.pi * x) := by
    rw [integral_of_le zero_le_one, integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
      zero_lt_one q] with t ht
    rw [ht, derivFunW21_eq_derivIntervalRepresentativeL]
  have hibp := ibp_contDiff (absolutelyContinuous_derivFunW21 q) (by fun_prop)
    (ae_hasDerivAt_derivFunW21 q) (hasDerivAt_neg_cos_div k hk)
  rw [h1, hint_eq, hibp]
  simp_rw [mul_neg, mul_div_assoc', intervalIntegral.integral_neg, intervalIntegral.integral_div,
    mul_zero, Real.cos_zero, mul_one, div_eq_inv_mul]; ring

/-- `O(1 / k²)` bound on the Fourier cosine coefficients of `q ∈ W^{2,1}(0, 1)`. -/
theorem exists_bound_sq_cosCoeff_funW21 (q : W21Unit) :
    ∃ C ≥ 0, ∀ k : ℤ, k ≠ 0 → |cosCoeff (funW21 q) k| ≤ C / (k : ℝ) ^ 2 := by
  let I : ℝ := ∫ x in (0 : ℝ)..1, |TauCeti.Wkp.iteratedGradient 1 q x 1|
  let C : ℝ := (Real.pi ^ 2)⁻¹ * (|derivFunW21 q 1| + |derivFunW21 q 0| + I)
  have hI_nn : 0 ≤ I := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  rw [cosCoeff_funW21_eq q hk, abs_mul, abs_pow, abs_inv, abs_mul, abs_of_nonneg Real.pi_pos.le]
  have h1 : |derivFunW21 q 1 * Real.cos ((k : ℝ) * Real.pi) - derivFunW21 q 0| ≤
      |derivFunW21 q 1| + |derivFunW21 q 0| := (abs_sub _ _).trans <| by
    rw [abs_mul]; exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_cos_le_one _)) le_rfl
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 (abs_integral_mul_le
    (integrableOn_iteratedGradient_W21 q) (cont_cos k) fun _ ↦ Real.abs_cos_le_one _)))
    (by positivity)).trans_eq ?_
  rw [mul_inv, mul_pow, inv_pow, inv_pow, sq_abs]; simp only [C]; ring

/-- Absolute summability of the Fourier cosine series of `q ∈ W^{2,1}(0, 1)`. -/
theorem summable_abs_cosCoeff_funW21 (q : W21Unit) :
    Summable (fun k : ℤ ↦ |cosCoeff (funW21 q) k|) :=
  let ⟨_, _, hb⟩ := exists_bound_sq_cosCoeff_funW21 q
  summable_int_of_bound_inv_sq fun k hk ↦ by simpa only [abs_abs] using hb k hk

/-- Square summability of `(k * c_k)²` for `q ∈ W^{2,1}(0, 1)`. -/
theorem summable_sq_mul_cosCoeff_funW21 (q : W21Unit) :
    Summable (fun k : ℕ ↦ ((k : ℝ) * cosCoeff (funW21 q) k) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_sq_cosCoeff_funW21 q
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (C ^ 2))
  by_cases hk : k = 0
  · simp [hk]
  · have h1 : |(k : ℝ) * cosCoeff (funW21 q) k| ≤ C / (k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact (mul_le_mul_of_nonneg_left (by simpa using hbound k (Int.natCast_ne_zero.mpr hk))
        (Nat.cast_nonneg k)).trans_eq (by field_simp [Nat.cast_ne_zero.mpr hk])
    exact (sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2).trans_eq (by ring)

/-- Under `HasPeriodicJetW21 q` (`q'(0) = q'(1)`), `m² c_{2m} → 0` as `m → ∞`. -/
theorem tendsto_sq_mul_cosCoeff_even_funW21 {q : W21Unit} (hq : HasPeriodicJetW21 q) :
    Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * cosCoeff (funW21 q) (2 * m))
      Filter.atTop (𝓝 0) := by
  have hder : derivFunW21 q 1 = derivFunW21 q 0 := hq.derivFunW21_one_eq
  have hrl := ((tendsto_integral_mul_cos_pi_atTop (integrableOn_iteratedGradient_W21 q)).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)).const_mul (-((2 * Real.pi) ^ 2)⁻¹)
  rw [mul_zero] at hrl; refine hrl.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have heq := cosCoeff_funW21_eq q (by omega : (2 * (m : ℤ)) ≠ 0)
  rw [show Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * Real.pi) = 1 from by
    push_cast; rw [show (2 : ℝ) * m * Real.pi = m * (2 * Real.pi) by ring,
      Real.cos_nat_mul_two_pi], mul_one, hder, sub_self, zero_sub] at heq
  dsimp only [Function.comp_apply]; rw [show (2 * m : ℤ) = 2 * (m : ℤ) from rfl, heq]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Real.pi_ne_zero]

/-! ### 3. Cosine Parseval Identity and Dirichlet Eigenpair Sine Convolution -/

private lemma tsum_int_pair {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' k : ℕ, (f (k + 1 : ℕ) + f (-((k + 1 : ℕ) : ℤ))) := by
  have hs : Summable (f ∘ Equiv.intEquivNatSumNat.symm) := (Equiv.summable_iff _).mpr hf
  have h1 : Summable (fun n : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inl n))) :=
    hs.comp_injective Sum.inl_injective
  have h2 : Summable (fun n : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inr n))) :=
    hs.comp_injective Sum.inr_injective
  have h1' : Summable (fun k : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inl (k + 1)))) :=
    h1.comp_injective fun _ _ (h : _ + 1 = _ + 1) ↦ by omega
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq f, h1.tsum_sum h2, h1.tsum_eq_zero_add,
    add_assoc, ← h1'.tsum_add h2]; rfl

private lemma memLp_evenExtension {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 1))) :
    MemLp (fun x : ℝ ↦ (f |x| : ℂ)) 2 (volume.restrict (Ioc (-1) 1)) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) (volume.restrict (Ioc (-1) 0))
      (volume.restrict (Ico 0 1)) := by
    have h := (volume.measurePreserving_neg).restrict_preimage
      (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
    rwa [show (- · : ℝ → ℝ) ⁻¹' Ico 0 1 = Ioc (-1) 0 by ext x; simp [neg_lt]] at h
  rw [show (fun x : ℝ ↦ (f |x| : ℂ)) = (Iic (0 : ℝ)).piecewise (fun x ↦ (f (-x) : ℂ))
      (fun x ↦ (f x : ℂ)) from funext fun x ↦ by
    by_cases hx : x ≤ 0 <;> simp [hx, abs_of_nonpos, abs_of_pos, lt_of_not_ge]]
  refine MemLp.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Iic, show Iic (0 : ℝ) ∩ Ioc (-1) 1 = Ioc (-1) 0 by
      ext x; exact ⟨fun ⟨a, b⟩ ↦ ⟨b.1, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a, b.trans zero_le_one⟩⟩]
    exact (by rwa [restrict_Ico_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc] :
      MemLp f 2 _).ofReal.comp_measurePreserving hmp
  · rw [Measure.restrict_restrict measurableSet_Iic.compl, show (Iic (0 : ℝ))ᶜ ∩ Ioc (-1) 1 =
      Ioc 0 1 by ext x; exact ⟨fun ⟨a, b⟩ ↦ ⟨not_le.mp a, b.2⟩,
        fun ⟨a, b⟩ ↦ ⟨not_le.mpr a, by linarith, b⟩⟩]
    exact (by rwa [← restrict_Ioo_eq_restrict_Ioc] : MemLp f 2 _).ofReal

private lemma integral_neg_one_one_piecewise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} (h1 : IntervalIntegrable g₁ volume 0 1)
    (h2 : IntervalIntegrable g₂ volume 0 1) :
    ∫ x in (-1 : ℝ)..1, (if x ≤ 0 then g₁ (-x) else g₂ x) = ∫ x in (0 : ℝ)..1, (g₁ x + g₂ x) := by
  let F : ℝ → E := fun x ↦ if x ≤ 0 then g₁ (-x) else g₂ x
  have hL' : EqOn (fun x ↦ g₁ (-x)) F (uIoc (-1) 0) := fun x hx ↦ by
    rw [uIoc_of_le (by norm_num)] at hx; simp [F, hx.2]
  have hR' : EqOn g₂ F (uIoc 0 1) := fun x hx ↦ by
    rw [uIoc_of_le zero_le_one] at hx; simp [F, not_le.mpr hx.1]
  have hiL : IntervalIntegrable F volume (-1) 0 := (by simpa using (h1.comp_sub_left 0).symm :
      IntervalIntegrable (fun x ↦ g₁ (-x)) volume (-1) 0).congr_ae
    (ae_restrict_of_forall_mem measurableSet_uIoc hL')
  rw [← integral_add_adjacent_intervals hiL
      (h2.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc hR')),
    integral_congr_ae (ae_of_all volume fun _ hx ↦ (hL' hx).symm),
    integral_congr_ae (ae_of_all volume fun _ hx ↦ (hR' hx).symm)]
  simpa [integral_comp_neg] using (integral_add h1 h2).symm

private lemma fourierCoeffOn_evenExtension {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 1))) (n : ℤ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x : ℝ ↦ (f |x| : ℂ)) n =
      (cosCoeff f n : ℂ) := by
  have := Real.isFiniteMeasure_restrict_Ioo (0 : ℝ) 1
  have hint : IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ)) volume 0 1 :=
    ii_of_ioo (hf.ofReal.integrable one_le_two)
  let g₁ : ℝ → ℂ := fun x ↦ (f x : ℂ) * Complex.exp (↑((n : ℝ) * Real.pi * x) * Complex.I)
  let g₂ : ℝ → ℂ := fun x ↦ (f x : ℂ) * Complex.exp (↑(-((n : ℝ) * Real.pi * x)) * Complex.I)
  have h1 : IntervalIntegrable g₁ volume 0 1 := hint.mul_continuousOn (by fun_prop)
  have h2 : IntervalIntegrable g₂ volume 0 1 := hint.mul_continuousOn (by fun_prop)
  rw [fourierCoeffOn_eq_integral]; simp only [smul_eq_mul, one_div]
  have hcg : (fun x : ℝ ↦ fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) * (f |x| : ℂ)) =
      fun x : ℝ ↦ if x ≤ 0 then g₁ (-x) else g₂ x := by
    ext x; rw [fourier_coe_apply, show Complex.exp (2 * Real.pi * Complex.I * ↑(-n) * ↑x /
        ↑(1 - (-1 : ℝ))) = Complex.exp (↑(-((n : ℝ) * Real.pi * x)) * Complex.I) by
      congr 1; push_cast; ring]
    split_ifs with hx <;> simp [g₁, g₂, hx, abs_of_nonpos, abs_of_pos, lt_of_not_ge, mul_comm]
  have hsum : (fun x : ℝ ↦ g₁ x + g₂ x) = fun x : ℝ ↦
      (2 : ℂ) * ((f x * Real.cos ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := funext fun x ↦ by
    have hcos : Complex.exp (↑((n : ℝ) * Real.pi * x) * Complex.I) + Complex.exp
        (↑(-((n : ℝ) * Real.pi * x)) * Complex.I) =
        (2 : ℂ) * (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring
    dsimp only [g₁, g₂]; rw [← mul_add, hcos]; simp only [Complex.ofReal_mul]; ring
  rw [hcg, integral_neg_one_one_piecewise h1 h2, hsum, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, cosCoeff_def]; norm_num; ring

private lemma hasSum_sq_cosCoeff_int {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 1))) :
    HasSum (fun n : ℤ ↦ cosCoeff f n ^ 2) (∫ x in (0 : ℝ)..1, f x ^ 2) := by
  have hpar := hasSum_sq_fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (memLp_evenExtension hf)
  have hint_sq : IntervalIntegrable (fun x : ℝ ↦ f x ^ 2) volume 0 1 := ii_of_ioo <|
    (hf.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun _ ↦ by simp)
  have heq : (fun x : ℝ ↦ ‖(f |x| : ℂ)‖ ^ 2) = fun x ↦ if x ≤ 0 then f (-x) ^ 2 else f x ^ 2 :=
    funext fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      split_ifs with hx <;> [rw [abs_of_nonpos hx]; rw [abs_of_pos (lt_of_not_ge hx)]]
  rwa [show (fun n : ℤ ↦ ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
      (fun x : ℝ ↦ (f |x| : ℂ)) n‖ ^ 2) = fun n : ℤ ↦ cosCoeff f n ^ 2 from funext fun n ↦ by
      rw [fourierCoeffOn_evenExtension hf n, Complex.norm_real, Real.norm_eq_abs, sq_abs],
    show (1 - (-1 : ℝ))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖(f |x| : ℂ)‖ ^ 2 = ∫ x in (0 : ℝ)..1, f x ^ 2
      from by rw [heq, integral_neg_one_one_piecewise hint_sq hint_sq, smul_eq_mul,
        show (fun x : ℝ ↦ f x ^ 2 + f x ^ 2) = fun x ↦ 2 * f x ^ 2 from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul]; ring] at hpar

/-- Summability of the squared Fourier cosine coefficients `c_{k+1}²` for `f ∈ L²(0, 1)`. -/
theorem summable_sq_cosCoeff {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))) :
    Summable (fun k : ℕ ↦ cosCoeff f (k + 1) ^ 2) :=
  (hasSum_sq_cosCoeff_int hf).summable.comp_injective fun _ _ (h : _ + 1 = _ + 1) ↦ by omega

/-- **Parseval's identity for the Fourier cosine system on `[0, 1]`**: for `f ∈ L²(0, 1)`,
`c₀² + 2 ∑_{k ≥ 1} c_k² = ∫₀¹ f(x)² dx`. -/
theorem cosCoeff_parseval {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))) :
    cosCoeff f 0 ^ 2 + 2 * ∑' k : ℕ, cosCoeff f (k + 1) ^ 2 = ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  have hsum := hasSum_sq_cosCoeff_int hf
  have hsplit := (tsum_int_pair hsum.summable).symm.trans hsum.tsum_eq
  simpa only [cosCoeff_neg, Nat.cast_add, Nat.cast_one, ← two_mul, tsum_mul_left] using hsplit

private lemma ae_uIoc_of_ae_Icc {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P t) : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → P t := by
  rw [ae_restrict_iff' measurableSet_Icc] at h
  filter_upwards [h] with t ht hm; rw [uIoc_of_le zero_le_one] at hm
  exact ht (Ioc_subset_Icc_self hm)

private lemma integrableOn_mul_cont {q u : ℝ → ℝ} (hq : IntegrableOn q (Ioo 0 1) volume)
    (hu : ContinuousOn u (Icc 0 1)) : IntegrableOn (fun x ↦ q x * u x) (Ioo 0 1) volume :=
  (SturmLiouville.integrableOn_mul_continuousOn_Icc (by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hq) hu).mono_set Ioo_subset_Icc_self

private lemma ii_cont_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf.integrableOn_Icc

/-- **Eigenfunction sine integration-by-parts identity (``)**: for a Dirichlet
eigenpair `(u, u')` at eigenvalue `λ`,
`(λ - (k π)²) ∫₀¹ u(x) sin(k π x) dx = ∫₀¹ q(x) u(x) sin(k π x) dx`. -/
theorem dirichlet_eigenpair_sin_eq {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') (k : ℤ) :
    (lam - ((k : ℝ) * Real.pi) ^ 2) * ∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x) =
      ∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((k : ℝ) * Real.pi * x) := by
  obtain ⟨hode, hu0, hu1, _⟩ := (isDirichletEigenpair_iff q lam u u').mp h
  have h1 : ∫ x in (0 : ℝ)..1, (q x - lam) * u x * Real.sin ((k : ℝ) * Real.pi * x) =
      -((k : ℝ) * Real.pi * ∫ x in (0 : ℝ)..1, u' x * Real.cos ((k : ℝ) * Real.pi * x)) := by
    have hb := ibp_contDiff (SturmLiouville.isSlOdeSolOn_ac_u' zero_le_one hode).1 (by fun_prop)
      (ae_uIoc_of_ae_Icc (SturmLiouville.isSlOdeSolOn_ac_u' zero_le_one hode).2)
      (hasDerivAt_sin_mul_pi k)
    simp only [mul_one, mul_zero, Real.sin_int_mul_pi, Real.sin_zero, sub_zero, zero_sub] at hb
    simp_rw [mul_left_comm _ ((k : ℝ) * Real.pi), intervalIntegral.integral_const_mul] at hb
    linarith
  have h2 : ∫ x in (0 : ℝ)..1, u' x * Real.cos ((k : ℝ) * Real.pi * x) =
      (k : ℝ) * Real.pi * ∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x) := by
    have hb := ibp_contDiff (SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hode).1 (by fun_prop)
      (ae_uIoc_of_ae_Icc (SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hode).2)
      (hasDerivAt_cos_mul_pi k)
    simp only [hu0, hu1, zero_mul, sub_zero, zero_sub] at hb
    simp_rw [mul_neg, mul_left_comm _ ((k : ℝ) * Real.pi), intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hb; linarith
  have hi_qu : IntervalIntegrable (fun x ↦ q x * u x * Real.sin ((k : ℝ) * Real.pi * x))
      volume 0 1 := ii_of_ioo <| (integrableOn_mul_cont hode.2.2.1
    (hode.1.mul (cont_sin k).continuousOn)).congr_fun
    (fun _ _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioo
  have hi_lu : IntervalIntegrable (fun x ↦ lam * (u x * Real.sin ((k : ℝ) * Real.pi * x)))
      volume 0 1 := ii_cont_Icc (continuousOn_const.mul (hode.1.mul (cont_sin k).continuousOn))
  have hsplit : ∫ x in (0 : ℝ)..1, (q x - lam) * u x * Real.sin ((k : ℝ) * Real.pi * x) =
      (∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((k : ℝ) * Real.pi * x)) -
        lam * ∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_qu hi_lu]
    exact integral_congr fun _ _ ↦ by ring
  rw [h1, h2] at hsplit; linarith

/-- `O(1 / k²)` decay of the Fourier sine coefficients of a Dirichlet eigenfunction `u`. -/
theorem dirichlet_eigenpair_sin_bound {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') : ∃ C ≥ 0, ∀ k : ℤ, k ≠ 0 →
      |∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)| ≤ C / (k : ℝ) ^ 2 := by
  obtain ⟨hode, _, _, _⟩ := (isDirichletEigenpair_iff q lam u u').mp h
  let M₀ : ℝ := ∫ x in (0 : ℝ)..1, |u x|; let M₁ : ℝ := ∫ x in (0 : ℝ)..1, |q x * u x|
  have hM₀ : 0 ≤ M₀ := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hM₁ : 0 ≤ M₁ := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |lam| / Real.pi ^ 2 + 1)
  refine ⟨max (2 * M₁ / Real.pi ^ 2) ((N : ℝ) ^ 2 * M₀), by positivity, fun k hk ↦ ?_⟩
  have hk_abs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
  by_cases hbig : N ≤ k.natAbs
  · have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hkN : (N : ℝ) ≤ |(k : ℝ)| := by rw [← hk_abs]; exact Nat.cast_le.mpr hbig
    have hN1 : 1 ≤ (N : ℝ) := by linarith [div_nonneg (by positivity : 0 ≤ 2 * |lam|) hpi2.le]
    have hlam : 2 * |lam| ≤ ((k : ℝ) * Real.pi) ^ 2 := ((div_le_iff₀ hpi2).mp (by
      nlinarith [sq_abs (k : ℝ)] : 2 * |lam| / Real.pi ^ 2 ≤ (k : ℝ) ^ 2)).trans_eq (by ring)
    have hden : ((k : ℝ) * Real.pi) ^ 2 / 2 ≤ |lam - ((k : ℝ) * Real.pi) ^ 2| := by
      rw [abs_sub_comm]; linarith [(sub_le_sub_right (le_abs_self (((k : ℝ) * Real.pi) ^ 2))
        |lam|).trans (abs_sub_abs_le_abs_sub (((k : ℝ) * Real.pi) ^ 2) lam)]
    have hmul_abs := congrArg abs (dirichlet_eigenpair_sin_eq h k); rw [abs_mul] at hmul_abs
    have hle : |∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)| *
        (((k : ℝ) * Real.pi) ^ 2 / 2) ≤ M₁ := by
      refine (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans ?_; rw [mul_comm, hmul_abs]
      exact abs_integral_mul_le (integrableOn_mul_cont hode.2.2.1 hode.1) (cont_sin k)
        fun _ ↦ Real.abs_sin_le_one _
    exact ((le_div_iff₀ (by positivity)).mpr hle).trans <| (by field_simp [Real.pi_ne_zero] :
      M₁ / (((k : ℝ) * Real.pi) ^ 2 / 2) = (2 * M₁ / Real.pi ^ 2) / (k : ℝ) ^ 2).le.trans
      (by gcongr; exact le_max_left _ _)
  · push Not at hbig
    have hk_le : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by rw [← sq_abs (k : ℝ), ← hk_abs]; gcongr
    have h1 : M₀ ≤ ((N : ℝ) ^ 2 * M₀) / (k : ℝ) ^ 2 :=
      (le_div_iff₀ hk_pos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hk_le hM₀])
    exact ((abs_integral_mul_le (hode.1.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (cont_sin k) fun _ ↦ Real.abs_sin_le_one _).trans h1).trans
      (by gcongr; exact le_max_right _ _)

/-- Absolute summability of the Fourier sine coefficients of a Dirichlet eigenfunction `u`. -/
theorem summable_abs_dirichlet_eigenpair_sin {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') :
    Summable (fun k : ℤ ↦ |∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)|) :=
  let ⟨_, _, hb⟩ := dirichlet_eigenpair_sin_bound h
  summable_int_of_bound_inv_sq fun k hk ↦ by simpa only [abs_abs] using hb k hk

private lemma summable_abs_dirichlet_sin_nat {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') : Summable (fun n : ℕ ↦
      |2 * ∫ x in (0 : ℝ)..1, u x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)|) :=
  by simpa [abs_mul] using ((summable_abs_dirichlet_eigenpair_sin h).comp_injective
    (fun (a c : ℕ) (hab : ((a + 1 : ℕ) : ℤ) = ((c + 1 : ℕ) : ℤ)) ↦ by omega)).mul_left 2

private lemma sin_mul_sin_eq (a b x : ℝ) :
    Real.sin (a * Real.pi * x) * Real.sin (b * Real.pi * x) =
      (Real.cos ((a - b) * Real.pi * x) - Real.cos ((a + b) * Real.pi * x)) / 2 := by
  rw [sub_mul, sub_mul, add_mul, add_mul, Real.cos_sub, Real.cos_add]; ring

private lemma integral_cos_int_pi (r : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((r : ℝ) * Real.pi * x) = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte, Int.cast_zero, zero_mul, Real.cos_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_sin_div r hr x)
    ((cont_cos r).intervalIntegrable 0 1)]; simp [Real.sin_int_mul_pi]

private lemma integral_sin_mul_sin_unit (m k : ℕ) (hk : 0 < k) :
    ∫ x in (0 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((k : ℝ) * Real.pi * x) =
      if m = k then 1 / 2 else 0 := by
  rw [show (fun x : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((k : ℝ) * Real.pi * x)) =
      fun x : ℝ ↦ (Real.cos ((((m : ℤ) - k : ℤ) : ℝ) * Real.pi * x) -
        Real.cos ((((m : ℤ) + k : ℤ) : ℝ) * Real.pi * x)) / 2 from
      funext fun x ↦ by push_cast; exact sin_mul_sin_eq m k x,
    intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((cont_cos _).intervalIntegrable 0 1) ((cont_cos _).intervalIntegrable 0 1),
    integral_cos_int_pi ((m : ℤ) - k), integral_cos_int_pi ((m : ℤ) + k)]
  simp only [show (m : ℤ) + (k : ℤ) ≠ 0 by omega, ↓reduceIte, sub_zero]
  by_cases hmk : m = k
  · simp [hmk]
  · simp [hmk, show (m : ℤ) - (k : ℤ) ≠ 0 by omega]

private lemma integral_tsum_sin_series_mul {b : ℕ → ℝ} (hb : Summable fun n ↦ |b n|)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1) volume) :
    ∫ x in (0 : ℝ)..1, (∑' n : ℕ, b n * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) * g x =
      ∑' n : ℕ, b n * ∫ x in (0 : ℝ)..1, Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) * g x := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ b n * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) * g x
  have hg_ioc : Integrable g (volume.restrict (Ioc 0 1)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact hg
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 1)) := fun n ↦ hg_ioc.bdd_mul
    (c := |b n|) ((continuous_const.mul (cont_sin (n + 1 : ℕ))).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ norm_mul_sin_le _ _ _)
  have hF_sum : Summable fun n : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖F n x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (setIntegral_mono_on (hF_int n).norm (hg_ioc.abs.const_mul |b n|)
        measurableSet_Ioc fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
            (Real.abs_sin_le_one _)) (abs_nonneg _)).trans_eq
        (MeasureTheory.integral_const_mul _ _)) (hb.mul_right (∫ x in Ioc (0 : ℝ) 1, |g x|))
  rw [integral_of_le zero_le_one, show (fun x : ℝ ↦ (∑' n : ℕ,
      b n * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) * g x) = fun x : ℝ ↦ ∑' n : ℕ, F n x
      from funext fun x ↦ ((Summable.of_norm_bounded hb
        fun n ↦ norm_mul_sin_le _ _ _).tsum_mul_right (g x)).symm,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr fun n ↦ by rw [← integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul]; exact integral_congr fun _ _ ↦ mul_assoc _ _ _

/-- **Uniform Fourier sine expansion of a Dirichlet eigenfunction**: for every `x ∈ [0, 1]`,
`u(x) = ∑_{n=0}^∞ 2 (∫₀¹ u(t) sin((n+1) π t) dt) sin((n+1) π x)`. -/
theorem dirichlet_eigenpair_hasSum_sin {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ 2 * (∫ t in (0 : ℝ)..1, u t * Real.sin (((n + 1 : ℕ) : ℝ) *
      Real.pi * t)) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) (u x) := by
  obtain ⟨hode, _, _, _⟩ := (isDirichletEigenpair_iff q lam u u').mp h
  let b : ℕ → ℝ := fun n ↦ 2 * ∫ t in (0 : ℝ)..1, u t * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t)
  have hb_sum := summable_abs_dirichlet_sin_nat h
  let S : ℝ → ℝ := fun y ↦ ∑' n : ℕ, b n * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have hS_cont : Continuous S := continuous_tsum (fun n ↦ by fun_prop) hb_sum fun _ _ ↦
    norm_mul_sin_le _ _ _
  have hS_intOn : IntegrableOn (fun y ↦ S y - u y) (Ioc 0 1) volume :=
    (hS_cont.continuousOn.sub hode.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hS_orth : ∀ k : ℕ, 0 < k →
      ∫ y in (0 : ℝ)..1, (S y - u y) * Real.sin ((k : ℝ) * Real.pi * (y - 0) / (1 - 0)) = 0 := by
    intro k hk; simp only [sub_zero, div_one]
    have hS_int : ∫ y in (0 : ℝ)..1, S y * Real.sin ((k : ℝ) * Real.pi * y) =
        ∫ y in (0 : ℝ)..1, u y * Real.sin ((k : ℝ) * Real.pi * y) := by
      rw [show S = fun y ↦ ∑' n : ℕ, b n * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y) from rfl,
        integral_tsum_sin_series_mul hb_sum
          ((cont_sin k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
        tsum_eq_single (k - 1) fun n hn ↦ by
          rw [integral_sin_mul_sin_unit (n + 1) k hk]; simp [show n + 1 ≠ k by omega],
        integral_sin_mul_sin_unit (k - 1 + 1) k hk, ite_eq_left_iff.mpr fun h ↦ by omega,
        Nat.sub_add_cancel hk]; ring
    have hi_S : IntervalIntegrable (fun y ↦ S y * Real.sin ((k : ℝ) * Real.pi * y)) volume 0 1 :=
      (hS_cont.mul (cont_sin k)).intervalIntegrable 0 1
    have hi_u : IntervalIntegrable (fun y ↦ u y * Real.sin ((k : ℝ) * Real.pi * y)) volume 0 1 :=
      ii_cont_Icc (hode.1.mul (cont_sin k).continuousOn)
    simp_rw [sub_mul, intervalIntegral.integral_sub hi_S hi_u, hS_int, sub_self]
  have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hS_intOn hS_orth
  rw [← restrict_Ioo_eq_restrict_Ioc] at hae
  have hEq_Ioo : EqOn S u (Ioo 0 1) := fun y hy ↦ sub_eq_zero.mp <| (Measure.eqOn_open_of_ae_eq
    (by filter_upwards [hae] with z hz; simpa using hz) isOpen_Ioo
    ((hS_cont.continuousOn.sub hode.1).mono Ioo_subset_Icc_self) continuousOn_const) hy
  have hne : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact hx
  have hSx : S x = u x := tendsto_nhds_unique_of_eventuallyEq hS_cont.continuousWithinAt
    ((hode.1 x hx).mono Ioo_subset_Icc_self)
    (mem_of_superset self_mem_nhdsWithin fun _ h ↦ hEq_Ioo h)
  rw [← hSx]; exact (Summable.of_norm_bounded hb_sum fun n ↦ norm_mul_sin_le _ _ _).hasSum

/-- **Fourier cosine–sine convolution relation (``)**: for a Dirichlet eigenpair
`(u, u')` at eigenvalue `λ`, the convolution series converges and
`(λ - (k π)²) ∫₀¹ u(x) sin(k π x) dx = ∑_{m₁ ∈ ℤ} c_{m₁} ∫₀¹ u(x) sin((k + m₁) π x) dx`. -/
theorem dirichlet_eigenpair_convolution {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') (k : ℤ) : Summable (fun m₁ : ℤ ↦
      cosCoeff q m₁ * ∫ x in (0 : ℝ)..1, u x * Real.sin (((k + m₁ : ℤ) : ℝ) * Real.pi * x)) ∧
    (lam - ((k : ℝ) * Real.pi) ^ 2) * ∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x) =
      ∑' m₁ : ℤ,
        cosCoeff q m₁ * ∫ x in (0 : ℝ)..1, u x * Real.sin (((k + m₁ : ℤ) : ℝ) * Real.pi * x) := by
  obtain ⟨hode, _, _, _⟩ := (isDirichletEigenpair_iff q lam u u').mp h
  let s : ℤ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x)
  have hconv_sum : Summable (fun m₁ : ℤ ↦ cosCoeff q m₁ * s (k + m₁)) :=
    Summable.of_norm_bounded (((summable_abs_dirichlet_eigenpair_sin h).comp_injective
      (add_right_injective k)).mul_left (∫ x in (0 : ℝ)..1, |q x|)) fun m₁ ↦ by
      rw [Real.norm_eq_abs, abs_mul, cosCoeff_def]
      exact mul_le_mul_of_nonneg_right (abs_integral_mul_le hode.2.2.1 (cont_cos m₁)
        fun _ ↦ Real.abs_cos_le_one _) (abs_nonneg _)
  refine ⟨hconv_sum, ?_⟩
  have hqu_eq' : ∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((k : ℝ) * Real.pi * x) =
      ∫ x in (0 : ℝ)..1, (∑' n : ℕ, (2 * s (n + 1 : ℕ)) * Real.sin (((n + 1 : ℕ) : ℝ) *
        Real.pi * x)) * (q x * Real.sin ((k : ℝ) * Real.pi * x)) := by
    refine integral_congr_ae (ae_of_all volume fun x hx ↦ ?_); rw [uIoc_of_le zero_le_one] at hx
    have hu : u x = ∑' n : ℕ, (2 * s (n + 1 : ℕ)) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) :=
      (dirichlet_eigenpair_hasSum_sin h x (Ioc_subset_Icc_self hx)).tsum_eq.symm.trans
        (tsum_congr fun n ↦ by simp [s])
    rw [hu]; ring
  have hlhs_eq : (lam - ((k : ℝ) * Real.pi) ^ 2) * s k = ∑' n : ℕ, (cosCoeff q (((n + 1 : ℕ) : ℤ)
      - k) * s (n + 1 : ℕ) - cosCoeff q (((n + 1 : ℕ) : ℤ) + k) * s (n + 1 : ℕ)) := by
    rw [dirichlet_eigenpair_sin_eq h k, hqu_eq', integral_tsum_sin_series_mul
      (by simpa only [s, Int.cast_natCast] using summable_abs_dirichlet_sin_nat h)
      (integrableOn_mul_cont hode.2.2.1 (cont_sin k).continuousOn)]
    refine tsum_congr fun n ↦ ?_
    rw [show (fun x : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
        (q x * Real.sin ((k : ℝ) * Real.pi * x))) = fun x : ℝ ↦ (1 / 2 : ℝ) *
          (q x * Real.cos ((((n + 1 : ℕ) : ℤ) - k : ℤ) * Real.pi * x) -
            q x * Real.cos ((((n + 1 : ℕ) : ℤ) + k : ℤ) * Real.pi * x)) from funext fun x ↦ by
        push_cast; rw [mul_left_comm _ (q x), sin_mul_sin_eq ((n : ℝ) + 1) k x]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((ii_of_ioo hode.2.2.1).mul_continuousOn (cont_cos _).continuousOn)
        ((ii_of_ioo hode.2.2.1).mul_continuousOn (cont_cos _).continuousOn),
      ← cosCoeff_def, ← cosCoeff_def]; ring
  have hrhs_shift : (∑' m₁ : ℤ, cosCoeff q m₁ * s (k + m₁)) =
      ∑' r : ℤ, cosCoeff q (r - k) * s r :=
    ((Equiv.addLeft k).symm.tsum_eq (fun m₁ : ℤ ↦ cosCoeff q m₁ * s (k + m₁))).symm.trans
      (tsum_congr fun r ↦ by simp [Equiv.addLeft, neg_add_eq_sub])
  have hrhs_summable : Summable (fun r : ℤ ↦ cosCoeff q (r - k) * s r) :=
    ((Equiv.summable_iff (Equiv.addLeft k).symm).mpr hconv_sum).congr
      fun r ↦ by simp [Equiv.addLeft, neg_add_eq_sub]
  have hneg_term : ∀ n : ℕ, cosCoeff q (-((n + 1 : ℕ) : ℤ) - k) * s (-((n + 1 : ℕ) : ℤ)) =
      -(cosCoeff q (((n + 1 : ℕ) : ℤ) + k) * s (n + 1 : ℕ)) := fun n ↦ by
    rw [show s (-((n + 1 : ℕ) : ℤ)) = -s (n + 1 : ℕ) by simp only [s, Int.cast_neg,
        Int.cast_natCast, neg_mul, Real.sin_neg, mul_neg, intervalIntegral.integral_neg],
      ← cosCoeff_neg q (((n + 1 : ℕ) : ℤ) + k),
      show -(((n + 1 : ℕ) : ℤ) + k) = -((n + 1 : ℕ) : ℤ) - k by ring]; ring
  rw [hlhs_eq, hrhs_shift, tsum_int_pair hrhs_summable, show s 0 = 0 by simp [s]]
  simp only [mul_zero, zero_add]; exact tsum_congr fun n ↦ by rw [hneg_term n, ← sub_eq_add_neg]

end Papers.arxiv_2110_02546

end

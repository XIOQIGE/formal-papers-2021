module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Lanconelli, Ramiro Scorolli, "A
   small time approximation for the solution to the Zakai Equation", arXiv:2105.12416,
   https://arxiv.org/abs/2105.12416, DOI: https://doi.org/10.1007/s11118-021-09950-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12416.Operators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Independence.CondExp

/-!
# Exponential Wiener Integral Stability and Explicit Double-Integral Estimate

Formalizes the probabilistic exponential stability, orthogonal Gaussian conditional expectation
identities, exact double-integral evaluation, and small-time constant assembly of Lanconelli and
Scorolli (`arXiv:2105.12416`).

## Main declarations

* `Papers.arxiv_2105_12416.wienerIntegral_sub_exp_memLp`,
  `Papers.arxiv_2105_12416.wienerIntegral_sub_exp_rpow_integrable`,
  `Papers.arxiv_2105_12416.wienerIntegral_sub_exp_eLpNorm_le`,
  `Papers.arxiv_2105_12416.wienerIntegral_sub_exp_rpow_integral_le`.
* `Papers.arxiv_2105_12416.wienerIntegral_const_avg_eq`,
  `Papers.arxiv_2105_12416.norm_sq_const_avg_eq`,
  `Papers.arxiv_2105_12416.condExp_exp_wienerIntegral_orthogonal`,
  `Papers.arxiv_2105_12416.condExp_exp_wienerIntegral_given_unit`.
* `Papers.arxiv_2105_12416.double_integral_abs_sub_eq`,
  `Papers.arxiv_2105_12416.explicit_smallTime_constant_assembly`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.12416v1`):
* Remark 1.4, display at `main.tex:223`: `condExp_exp_wienerIntegral_orthogonal`,
  `condExp_exp_wienerIntegral_given_unit`.
* Lemma 2.1 (`main.tex:305-352`): `wienerIntegral_sub_exp_memLp`,
  `wienerIntegral_sub_exp_rpow_integrable`, `wienerIntegral_sub_exp_eLpNorm_le`,
  `wienerIntegral_sub_exp_rpow_integral_le`.
* Displays at `main.tex:356` and `main.tex:360`: `wienerIntegral_const_avg_eq`,
  `norm_sq_const_avg_eq`.
* Display at `main.tex:388`: `double_integral_abs_sub_eq`.
* Displays at `main.tex:382-395`: `explicit_smallTime_constant_assembly`.

## Formalization notes

* `main.tex:384` invokes Mao (2008), Ch. 2, Theorem 4.3 with growth constant `M`, keeping `M` in
  `exp(2(√M + M/2)T)` while omitting `M` before `2 L² (1 + |x|²)(1 + T)` and `√M` in
  Eq. (1.9) (`main.tex:186`); `explicit_smallTime_constant_assembly` incorporates the
  factor `M` in the kernel bound, producing `approxConstant * T`.
-/

public section

namespace Papers.arxiv_2105_12416

open MeasureTheory Set Real ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

section WienerExponentialEstimate

variable {Ω : Type*} [MeasurableSpace Ω] {P₁ : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}

/-- Membership in `L^q(P₁)` for the difference of Doléans–Dade exponentials of deterministic
`L²(timeMeasure T)` Wiener integrals under a standard real pre-Brownian motion. -/
theorem wienerIntegral_sub_exp_memLp (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) (q : ℝ) :
    MemLp (fun ω ↦ Real.exp (hY.wienerIntegralL2 T f ω - ‖f‖ ^ 2 / 2) -
        Real.exp (hY.wienerIntegralL2 T g ω - ‖g‖ ^ 2 / 2))
      (ENNReal.ofReal q) P₁ := by
  have hf := hY.memLp_exp_wienerIntegralL2_sub_half_norm_sq
    (q := ENNReal.ofReal q) T 1 f ENNReal.ofReal_ne_top
  have hg := hY.memLp_exp_wienerIntegralL2_sub_half_norm_sq
    (q := ENNReal.ofReal q) T 1 g ENNReal.ofReal_ne_top
  simpa only [one_mul, one_pow, Pi.sub_def] using hf.sub hg

/-- Bochner integrability of the `q`-th absolute power (`0 < q`) of the difference of
Doléans–Dade exponentials of deterministic `L²(timeMeasure T)` Wiener integrals. -/
theorem wienerIntegral_sub_exp_rpow_integrable (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ |Real.exp (hY.wienerIntegralL2 T f ω - ‖f‖ ^ 2 / 2) -
        Real.exp (hY.wienerIntegralL2 T g ω - ‖g‖ ^ 2 / 2)| ^ q) P₁ := by
  have hmem := wienerIntegral_sub_exp_memLp hY T f g q
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
    hmem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top

/-- `L^q(P₁)` distance bound between Doléans–Dade exponentials of bounded measurable deterministic
integrands `f, g ∈ L²(timeMeasure T)` with `|f(s)| ≤ Mf` and `|g(s)| ≤ Mg` a.e. under Hölder
exponents `q, q₁, q₂ ≥ 1` satisfying `1 / q₁ + 1 / q₂ = 1 / q`. -/
theorem wienerIntegral_sub_exp_eLpNorm_le
    (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0) (f g : Lp ℝ 2 (timeMeasure T))
    {Mf Mg : ℝ} (hfM : ∀ᵐ s ∂timeMeasure T, |f s| ≤ Mf)
    (hgM : ∀ᵐ s ∂timeMeasure T, |g s| ≤ Mg)
    {q q₁ q₂ : ℝ} (hq : 1 ≤ q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hholder : 1 / q₁ + 1 / q₂ = 1 / q) :
    (eLpNorm (fun ω ↦ Real.exp (hY.wienerIntegralL2 T f ω - ‖f‖ ^ 2 / 2) -
        Real.exp (hY.wienerIntegralL2 T g ω - ‖g‖ ^ 2 / 2))
        (ENNReal.ofReal q) P₁).toReal ≤
      (Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mf ^ 2) +
        Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mg ^ 2)) *
        (gaussianLpMomentConst q₂ + √(T : ℝ) / 2 * (Mf + Mg)) * ‖f - g‖ := by
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le zero_lt_one hq₁
  have hq₂_pos : 0 < q₂ := lt_of_lt_of_le zero_lt_one hq₂
  have hbase := hY.eLpNorm_exp_wienerIntegralL2_sub_exp_le T 1 f g hq hq₁_pos hq₂_pos hholder
  simp only [one_mul, mul_one, one_pow, abs_one] at hbase
  have hf_le : ‖f‖ ≤ √(T : ℝ) * Mf := norm_lp_le_sqrt_time_mul_of_ae_le T f hfM
  have hg_le : ‖g‖ ≤ √(T : ℝ) * Mg := norm_lp_le_sqrt_time_mul_of_ae_le T g hgM
  have hf_sq : ‖f‖ ^ 2 ≤ (T : ℝ) * Mf ^ 2 := by
    calc ‖f‖ ^ 2 ≤ (√(T : ℝ) * Mf) ^ 2 := pow_le_pow_left₀ (norm_nonneg f) hf_le 2
      _ = (T : ℝ) * Mf ^ 2 := by rw [mul_pow, Real.sq_sqrt T.coe_nonneg]
  have hg_sq : ‖g‖ ^ 2 ≤ (T : ℝ) * Mg ^ 2 := by
    calc ‖g‖ ^ 2 ≤ (√(T : ℝ) * Mg) ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_le 2
      _ = (T : ℝ) * Mg ^ 2 := by rw [mul_pow, Real.sq_sqrt T.coe_nonneg]
  have hcoeff_nn : 0 ≤ (q₁ - 1) / 2 := by linarith
  have hexp_f : Real.exp ((q₁ - 1) * ‖f‖ ^ 2 / 2) ≤
      Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mf ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc (q₁ - 1) * ‖f‖ ^ 2 / 2 = ((q₁ - 1) / 2) * ‖f‖ ^ 2 := by ring
      _ ≤ ((q₁ - 1) / 2) * ((T : ℝ) * Mf ^ 2) := mul_le_mul_of_nonneg_left hf_sq hcoeff_nn
      _ = (q₁ - 1) / 2 * (T : ℝ) * Mf ^ 2 := by ring
  have hexp_g : Real.exp ((q₁ - 1) * ‖g‖ ^ 2 / 2) ≤
      Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mg ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc (q₁ - 1) * ‖g‖ ^ 2 / 2 = ((q₁ - 1) / 2) * ‖g‖ ^ 2 := by ring
      _ ≤ ((q₁ - 1) / 2) * ((T : ℝ) * Mg ^ 2) := mul_le_mul_of_nonneg_left hg_sq hcoeff_nn
      _ = (q₁ - 1) / 2 * (T : ℝ) * Mg ^ 2 := by ring
  have hlin : stdGaussianLpConst q₂ + 1 / 2 * (‖f‖ + ‖g‖) ≤
      gaussianLpMomentConst q₂ + √(T : ℝ) / 2 * (Mf + Mg) := by
    rw [gaussianLpMomentConst_def]
    have hsum : ‖f‖ + ‖g‖ ≤ √(T : ℝ) * (Mf + Mg) := by linarith
    calc stdGaussianLpConst q₂ + 1 / 2 * (‖f‖ + ‖g‖)
      _ ≤ stdGaussianLpConst q₂ + 1 / 2 * (√(T : ℝ) * (Mf + Mg)) := by gcongr
      _ = stdGaussianLpConst q₂ + √(T : ℝ) / 2 * (Mf + Mg) := by ring
  refine hbase.trans ?_
  have hprod :
      (Real.exp ((q₁ - 1) * ‖f‖ ^ 2 / 2) + Real.exp ((q₁ - 1) * ‖g‖ ^ 2 / 2)) *
        (stdGaussianLpConst q₂ + 1 / 2 * (‖f‖ + ‖g‖)) ≤
      (Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mf ^ 2) +
        Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mg ^ 2)) *
        (gaussianLpMomentConst q₂ + √(T : ℝ) / 2 * (Mf + Mg)) := by
    refine mul_le_mul (add_le_add hexp_f hexp_g) hlin ?_ (by positivity)
    have hκ := stdGaussianLpConst_nonneg q₂
    have hfg_nn : 0 ≤ ‖f‖ + ‖g‖ := add_nonneg (norm_nonneg f) (norm_nonneg g)
    positivity
  exact mul_le_mul_of_nonneg_right hprod (norm_nonneg (f - g))

/-- Bochner `L^q(P₁)` moment stability bound `(∫ |E_f - E_g|^q dP₁)^{1/q}` for Doléans–Dade
exponentials of bounded measurable deterministic integrands `f, g ∈ L²(timeMeasure T)`. -/
theorem wienerIntegral_sub_exp_rpow_integral_le
    (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0) (f g : Lp ℝ 2 (timeMeasure T))
    {Mf Mg : ℝ} (hfM : ∀ᵐ s ∂timeMeasure T, |f s| ≤ Mf)
    (hgM : ∀ᵐ s ∂timeMeasure T, |g s| ≤ Mg)
    {q q₁ q₂ : ℝ} (hq : 1 ≤ q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hholder : 1 / q₁ + 1 / q₂ = 1 / q) :
    (∫ ω, |Real.exp (hY.wienerIntegralL2 T f ω - ‖f‖ ^ 2 / 2) -
        Real.exp (hY.wienerIntegralL2 T g ω - ‖g‖ ^ 2 / 2)| ^ q ∂P₁) ^ (1 / q) ≤
      (Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mf ^ 2) +
        Real.exp ((q₁ - 1) / 2 * (T : ℝ) * Mg ^ 2)) *
        (gaussianLpMomentConst q₂ + √(T : ℝ) / 2 * (Mf + Mg)) * ‖f - g‖ := by
  let D : Ω → ℝ := fun ω ↦ Real.exp (hY.wienerIntegralL2 T f ω - ‖f‖ ^ 2 / 2) -
    Real.exp (hY.wienerIntegralL2 T g ω - ‖g‖ ^ 2 / 2)
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq_pos
  have hmem : MemLp D (ENNReal.ofReal q) P₁ := wienerIntegral_sub_exp_memLp hY T f g q
  have hint : Integrable (fun ω ↦ |D ω| ^ q) P₁ :=
    wienerIntegral_sub_exp_rpow_integrable hY T f g hq_pos
  have hint_nn : 0 ≤ ∫ ω, |D ω| ^ q ∂P₁ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hlint := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
  have hcongr : (∫⁻ ω, ‖D ω‖ₑ ^ q ∂P₁) = ENNReal.ofReal (∫ ω, |D ω| ^ q ∂P₁) := by
    rw [hlint]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
  have heq : (∫ ω, |D ω| ^ q ∂P₁) ^ (1 / q) = (eLpNorm D (ENNReal.ofReal q) P₁).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le, hcongr,
      ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
  rw [show (∫ ω, |Real.exp (hY.wienerIntegralL2 T f ω - ‖f‖ ^ 2 / 2) -
      Real.exp (hY.wienerIntegralL2 T g ω - ‖g‖ ^ 2 / 2)| ^ q ∂P₁) ^ (1 / q) =
      (∫ ω, |D ω| ^ q ∂P₁) ^ (1 / q) from rfl, heq]
  exact wienerIntegral_sub_exp_eLpNorm_le hY T f g hfM hgM hq hq₁ hq₂ hholder

/-- Constant-integrand Wiener integral identity:
`∫₀ᵀ (c / T) dY_s = (c / T) • hY.toL2 T`. -/
theorem wienerIntegral_const_avg_eq (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0) (c : ℝ) :
    hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) (c / (T : ℝ))) =
      (c / (T : ℝ)) • hY.toL2 T :=
  hY.wienerIntegralL2_lpConst T (c / (T : ℝ))

/-- `L²(timeMeasure T)` squared norm of a constant function `c / T`:
`‖(c / T) · 1_{[0,T]}‖₂² = c² / T` for `0 < T`. -/
theorem norm_sq_const_avg_eq {T : ℝ≥0} (hT : 0 < (T : ℝ)) (c : ℝ) :
    ‖Lp.const 2 (timeMeasure T) (c / (T : ℝ))‖ ^ 2 = c ^ 2 / (T : ℝ) := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [Lp.norm_const' (p := 2) (μ := timeMeasure T) (c := c / (T : ℝ)) hp0 hptop,
    Measure.real, timeMeasure_univ T, ENNReal.toReal_ofNat,
    ENNReal.coe_toReal, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt T.coe_nonneg]
  field_simp [hT.ne']

/-- Orthogonal Wiener chaos projection given `σ(∫₀ᵀ a dY_s)` when `⟪a · 1_{[0,T]}, g⟫ = 0`. -/
theorem condExp_exp_wienerIntegral_orthogonal
    (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0) (a : ℝ) (g : Lp ℝ 2 (timeMeasure T))
    (hag : inner ℝ (Lp.const 2 (timeMeasure T) a) g = 0) :
    MeasureTheory.condExp
        (MeasurableSpace.comap (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) a))
          inferInstance) P₁
        (fun ω ↦ Real.exp (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) a + g) ω -
          ‖Lp.const 2 (timeMeasure T) a + g‖ ^ 2 / 2)) =ᵐ[P₁]
      fun ω ↦ Real.exp (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) a) ω -
        ‖Lp.const 2 (timeMeasure T) a‖ ^ 2 / 2) := by
  simpa using hY.condExp_exp_wienerIntegralL2_sub_half_norm_sq T 1
    (Lp.const 2 (timeMeasure T) a) g hag

/-- Orthogonal Wiener chaos conditional expectation given `σ(∫₀ᵀ 1 dY_s)`: for every `a : ℝ`
(including `a = 0`) and every `g ∈ L²(timeMeasure T)` orthogonal to `1_{[0, T]}`, conditioning the
Doléans–Dade exponential of `a · 1_{[0, T]} + g` on the `σ`-algebra generated by
`hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1)` recovers the Doléans–Dade exponential of
`a · 1_{[0, T]}` almost surely. -/
theorem condExp_exp_wienerIntegral_given_unit
    (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0) (a : ℝ) (g : Lp ℝ 2 (timeMeasure T))
    (hg : inner ℝ (Lp.const 2 (timeMeasure T) 1) g = 0) :
    P₁[fun ω ↦ Real.exp (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) a + g) ω -
        ‖Lp.const 2 (timeMeasure T) a + g‖ ^ 2 / 2) |
      MeasurableSpace.comap (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1))
        inferInstance] =ᵐ[P₁]
      fun ω ↦ Real.exp (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) a) ω -
        ‖Lp.const 2 (timeMeasure T) a‖ ^ 2 / 2) := by
  have := hY.isGaussianProcess.isProbabilityMeasure
  let u1 : Lp ℝ 2 (timeMeasure T) := Lp.const 2 (timeMeasure T) 1
  let ua : Lp ℝ 2 (timeMeasure T) := Lp.const 2 (timeMeasure T) a
  have hua : ua = a • u1 := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_const 2 (timeMeasure T) a, Lp.coeFn_smul a u1,
      Lp.coeFn_const 2 (timeMeasure T) (1 : ℝ)] with s hsa hsmul hs1
    dsimp only [ua, u1] at hsa hsmul hs1 ⊢
    rw [hsa, hsmul, Pi.smul_apply, hs1]; simp
  have hag : inner ℝ ua g = 0 := by rw [hua, real_inner_smul_left, hg, mul_zero]
  have hnorm_sq : ‖ua + g‖ ^ 2 = ‖ua‖ ^ 2 + ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, hag, mul_zero, add_zero]
  let I1 : Lp ℝ 2 P₁ := hY.wienerIntegralL2 T u1
  let Ia : Lp ℝ 2 P₁ := hY.wienerIntegralL2 T ua
  let Ig : Lp ℝ 2 P₁ := hY.wienerIntegralL2 T g
  have hIa : Ia = a • I1 := by simp [Ia, I1, hua]
  have hm : MeasurableSpace.comap (⇑I1) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (Lp.stronglyMeasurable I1).measurable.comap_le
  have hI1_meas : Measurable[MeasurableSpace.comap (⇑I1) inferInstance] (⇑I1) :=
    comap_measurable (⇑I1)
  have hIg_meas : Measurable (⇑Ig) := (Lp.stronglyMeasurable Ig).measurable
  have hindep : Indep (MeasurableSpace.comap (⇑Ig) inferInstance)
      (MeasurableSpace.comap (⇑I1) inferInstance) P₁ :=
    (IndepFun_iff_Indep _ _ _).mp ((hY.indepFun_wienerIntegralL2_iff T u1 g).mpr hg).symm
  let F : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (a * p.1 - ‖ua‖ ^ 2 / 2) * Real.exp (p.2 - ‖g‖ ^ 2 / 2)
  have hF_meas : StronglyMeasurable F := Continuous.stronglyMeasurable (by fun_prop)
  have hae_lhs : (fun ω ↦ Real.exp (hY.wienerIntegralL2 T (ua + g) ω -
      ‖ua + g‖ ^ 2 / 2)) =ᵐ[P₁] fun ω ↦ F (I1 ω, Ig ω) := by
    have hadd_lp : hY.wienerIntegralL2 T (ua + g) = a • I1 + Ig := by rw [map_add, ← hIa]
    filter_upwards [Lp.coeFn_add (a • I1) Ig, Lp.coeFn_smul a I1] with ω hadd hsmul
    dsimp only [F]
    rw [hadd_lp, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hnorm_sq, ← Real.exp_add]
    congr 1; ring
  have hint_fg : Integrable
      (fun ω ↦ Real.exp (hY.wienerIntegralL2 T (ua + g) ω - ‖ua + g‖ ^ 2 / 2)) P₁ := by
    simpa only [one_mul, one_pow] using
      (hY.memLp_exp_wienerIntegralL2_sub_half_norm_sq T 1 (ua + g) ENNReal.one_ne_top).integrable
        le_rfl
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hI1_meas hIg_meas hindep hF_meas (hint_fg.congr hae_lhs)
  have hint_g : ∫ y, Real.exp (y - ‖g‖ ^ 2 / 2) ∂(P₁.map (⇑Ig)) = 1 := by
    have hcont_g : Continuous fun x : ℝ ↦ Real.exp (x - ‖g‖ ^ 2 / 2) := by fun_prop
    rw [integral_map hIg_meas.aemeasurable hcont_g.aestronglyMeasurable]
    simpa only [one_mul, one_pow] using hY.integral_exp_wienerIntegralL2_sub_half_norm_sq T 1 g
  have hae_rhs : (fun ω ↦ ∫ y, F (I1 ω, y) ∂(P₁.map (⇑Ig))) =ᵐ[P₁]
      fun ω ↦ Real.exp (Ia ω - ‖ua‖ ^ 2 / 2) := by
    filter_upwards [Lp.coeFn_smul a I1] with ω hsmul
    dsimp only [F]
    rw [integral_const_mul, hint_g, mul_one, hIa, hsmul, Pi.smul_apply, smul_eq_mul]
  exact (condExp_congr_ae hae_lhs).trans (hcond.trans hae_rhs)

end WienerExponentialEstimate

section DoubleIntegralAndAssembly

private lemma inner_integral_abs_sub_eq {T u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    (∫ r in (0 : ℝ)..T, |u - r|) = (u ^ 2 + (T - u) ^ 2) / 2 := by
  have hsplit : (∫ r in (0 : ℝ)..T, |u - r|) =
      (∫ r in (0 : ℝ)..u, |u - r|) + (∫ r in u..T, |u - r|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) 0 u)
      (Continuous.intervalIntegrable (by fun_prop) u T)).symm
  have hleft : (∫ r in (0 : ℝ)..u, |u - r|) = u ^ 2 / 2 := by
    have hcongr : EqOn (fun r ↦ |u - r|) (fun r ↦ u - r) (uIcc 0 u) := fun r hr ↦ by
      rw [uIcc_of_le hu0] at hr; exact abs_of_nonneg (sub_nonneg.mpr hr.2)
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) u, HasDerivAt (fun r ↦ u * r - r ^ 2 / 2) (u - x) x := by
      intro x _
      have hd1 : HasDerivAt (fun r : ℝ ↦ u * r) u x := by
        simpa using (hasDerivAt_id x).const_mul u
      have hd2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      exact hd1.sub hd2
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 u)]; ring
  have hright : (∫ r in u..T, |u - r|) = (T - u) ^ 2 / 2 := by
    have hcongr : EqOn (fun r ↦ |u - r|) (fun r ↦ r - u) (uIcc u T) := fun r hr ↦ by
      rw [uIcc_of_le huT] at hr; dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hr.1)]; ring
    rw [intervalIntegral.integral_congr hcongr]; simp [sq]; ring
  rw [hsplit, hleft, hright]; ring

/-- Exact double-integral evaluation `√(∫₀ᵀ (1 / T) ∫₀ᵀ |T - s - r| dr ds) = T / √3` (`T > 0`). -/
theorem double_integral_abs_sub_eq {T : ℝ} (hT : 0 < T) :
    √(∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|) = T / √3 := by
  have h_inner : EqOn (fun s ↦ (1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|)
      (fun s ↦ (1 / T) * (((T - s) ^ 2 + s ^ 2) / 2)) (uIcc 0 T) := fun s hs ↦ by
    rw [uIcc_of_le hT.le] at hs
    have heq := inner_integral_abs_sub_eq (sub_nonneg.mpr hs.2) (sub_le_self T hs.1)
    rw [show T - (T - s) = s by ring] at heq
    dsimp only; rw [heq]
  have h_outer : (∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|) = T ^ 2 / 3 := by
    rw [intervalIntegral.integral_congr h_inner, intervalIntegral.integral_const_mul]
    have hpoly : (∫ s in (0 : ℝ)..T, ((T - s) ^ 2 + s ^ 2) / 2) = T ^ 3 / 3 := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun x ↦ (x ^ 3 - (T - x) ^ 3) / 6) (((T - s) ^ 2 + s ^ 2) / 2) s := by
        intro s _
        have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s := by
          simpa using hasDerivAt_pow 3 s
        have hd2 : HasDerivAt (fun x : ℝ ↦ (T - x) ^ 3) (3 * (T - s) ^ 2 * (-1)) s :=
          ((hasDerivAt_id s).const_sub T).pow 3
        convert (hd1.sub hd2).div_const 6 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 T)]; ring
    rw [hpoly]; field_simp [hT.ne']
  rw [h_outer, Real.sqrt_div (sq_nonneg T), Real.sqrt_sq hT.le]

/-- Explicit small-time constant assembly: combining a mean-square kernel bound
`K_err s r ≤ 2 M L² (1 + ‖x‖²)(1 + T) exp(2(√M + M/2)T) |T - s - r|` with the exact `T / √3`
double integral and prefactors yields `approxConstant u₀Sup cSup hSup M L K T q₁ q₂ * T`
uniformly for `‖x‖ ≤ K`. -/
theorem explicit_smallTime_constant_assembly {d : ℕ}
    {u₀Sup cSup hSup M L T q₁ q₂ K : ℝ}
    (hu₀ : 0 ≤ u₀Sup) (hh : 0 ≤ hSup) (hM : 0 ≤ M) (hL : 0 ≤ L) (hT : 0 < T)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ K)
    {K_err : ℝ → ℝ → ℝ}
    (hK_int : IntervalIntegrable (fun s ↦ (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r) volume 0 T)
    (hK_inner_int : ∀ s ∈ Icc 0 T, IntervalIntegrable (K_err s) volume 0 T)
    (hK_le : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      K_err s r ≤ 2 * M * L ^ 2 * (1 + ‖x‖ ^ 2) * (1 + T) *
        Real.exp (2 * (√M + M / 2) * T) * |T - s - r|) :
    2 * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) *
        (gaussianLpMomentConst q₂ + √T * hSup) *
        √(∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r) ≤
      approxConstant u₀Sup cSup hSup M L K T q₁ q₂ * T := by
  let C_ker : ℝ := 2 * M * L ^ 2 * (1 + ‖x‖ ^ 2) * (1 + T) * Real.exp (2 * (√M + M / 2) * T)
  have hC_ker_nn : 0 ≤ C_ker := by dsimp [C_ker]; positivity
  have h_outer_le :
      (∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r) ≤
        C_ker * (∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|) := by
    have hrhs_int : IntervalIntegrable
        (fun s ↦ C_ker * ((1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|)) volume 0 T := by
      refine IntervalIntegrable.const_mul (IntervalIntegrable.const_mul ?_ (1 / T)) C_ker
      have hcongr : EqOn (fun s ↦ ((T - s) ^ 2 + s ^ 2) / 2)
          (fun s ↦ ∫ r in (0 : ℝ)..T, |T - s - r|) (uIoc 0 T) := fun s hs ↦ by
        rw [uIoc_of_le hT.le] at hs
        have heq := inner_integral_abs_sub_eq (sub_nonneg.mpr hs.2) (sub_le_self T hs.1.le)
        rw [show T - (T - s) = s by ring] at heq; exact heq.symm
      exact (Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ ↦
        ((T - s) ^ 2 + s ^ 2) / 2) 0 T).congr hcongr
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT.le hK_int hrhs_int fun s hs ↦ ?_
    have h_inner_mono :
        (∫ r in (0 : ℝ)..T, K_err s r) ≤ C_ker * ∫ r in (0 : ℝ)..T, |T - s - r| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hT.le (hK_inner_int s hs)
        (Continuous.intervalIntegrable (by fun_prop) 0 T) fun r hr ↦ hK_le s hs r hr
    calc (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r
      _ ≤ (1 / T) * (C_ker * ∫ r in (0 : ℝ)..T, |T - s - r|) :=
          mul_le_mul_of_nonneg_left h_inner_mono (by positivity)
      _ = C_ker * ((1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|) := by ring
  have h_sqrt_le : √(∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r) ≤
      √C_ker * (T / √3) := by
    calc √(∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r)
      _ ≤ √(C_ker * (∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|)) :=
          Real.sqrt_le_sqrt h_outer_le
      _ = √C_ker * √(∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, |T - s - r|) :=
          Real.sqrt_mul hC_ker_nn _
      _ = √C_ker * (T / √3) := by rw [double_integral_abs_sub_eq hT]
  have h_sqrt_cker :
      √C_ker = L * √(2 * M * (1 + ‖x‖ ^ 2) * (1 + T)) * Real.exp ((√M + M / 2) * T) := by
    have hrearr : C_ker = (L ^ 2 * (2 * M * (1 + ‖x‖ ^ 2) * (1 + T))) *
        (Real.exp ((√M + M / 2) * T)) ^ 2 := by
      dsimp [C_ker]; rw [← Real.exp_nat_mul]; ring_nf
    rw [hrearr, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg L),
      Real.sqrt_sq hL, Real.sqrt_sq (Real.exp_pos _).le]
  have hκ := stdGaussianLpConst_nonneg q₂
  have hpref_nn : 0 ≤ 2 * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) *
      (gaussianLpMomentConst q₂ + √T * hSup) := by rw [gaussianLpMomentConst_def]; positivity
  have hexp_split : Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2 + √M + M / 2)) =
      Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) * Real.exp ((√M + M / 2) * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have h_at_x :
      2 * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) *
        (gaussianLpMomentConst q₂ + √T * hSup) *
        √(∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r) ≤
      approxConstant u₀Sup cSup hSup M L ‖x‖ T q₁ q₂ * T := by
    calc 2 * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) *
          (gaussianLpMomentConst q₂ + √T * hSup) *
          √(∫ s in (0 : ℝ)..T, (1 / T) * ∫ r in (0 : ℝ)..T, K_err s r)
      _ ≤ 2 * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) *
            (gaussianLpMomentConst q₂ + √T * hSup) * (√C_ker * (T / √3)) :=
          mul_le_mul_of_nonneg_left h_sqrt_le hpref_nn
      _ = approxConstant u₀Sup cSup hSup M L ‖x‖ T q₁ q₂ * T := by
          rw [h_sqrt_cker, approxConstant_def, hexp_split]; ring
  exact h_at_x.trans (mul_le_mul_of_nonneg_right
    (approxConstant_le_of_norm_le hu₀ hh hM hL hT.le hx) hT.le)

end DoubleIntegralAndAssembly

end Papers.arxiv_2105_12416

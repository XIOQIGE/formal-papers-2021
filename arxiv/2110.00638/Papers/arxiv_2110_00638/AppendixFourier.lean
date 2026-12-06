module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638,
   https://arxiv.org/abs/2110.00638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00638.FourierTransform

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 1): Fourier Transform of $\mathrm{PV}\frac{1}{x}$ and Frullani Integral

This module establishes the first half of Appendix A of Cyril Belardinelli, *A short study of
generalized Dirichlet Integrals via tempered distributions*, `arXiv:2110.00638`:

1. **`paperFourierDist_pvInvDist`**: uniform sine-integral bound and Fubini–dominated
   convergence evaluation
   $$\mathscr{F}\left[\mathrm{PV}\frac{1}{x}\right](\varphi) =
     \int_{-\infty}^\infty (-i\pi\mathrm{sign}(k))\,\varphi(k)\,\mathrm{d}k.$$
2. **`eulerMascheroniConstant_eq_integral_Ioc_sub_Ioi`**: the Euler–Mascheroni integral
   representation
   $$\gamma = \int_0^1 \frac{1 - e^{-x}}{x}\,\mathrm{d}x -
     \int_1^\infty \frac{e^{-x}}{x}\,\mathrm{d}x.$$
3. **`integral_Ioi_exp_sub_exp_div_x`**: the complex Frullani / Laplace parameter integral
   $$\int_0^\infty \frac{e^{-zx} - e^{-wx}}{x}\,\mathrm{d}x = \ln w - \ln z$$
   for $\mathrm{Re}(z) > 0$ and $\mathrm{Re}(w) > 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Complex Filter MeasureTheory Set
open scoped BigOperators Finset SchwartzMap Topology

/-! ### 1. Uniform Sine-Integral Bound and $\mathscr{F}[\mathrm{PV}(1/x)]$ -/

private lemma abs_sin_div_le_one (t : ℝ) : |Real.sin t / t| ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [abs_div, div_le_one (abs_pos.mpr ht)]
    exact Real.abs_sin_le_abs

private lemma intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin t / t) volume a b := by
  refine (Real.continuous_sinc.intervalIntegrable a b).congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc a b)), t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht
  exact Real.sinc_of_ne_zero ht

private lemma abs_integral_sin_div_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    |∫ t in (0 : ℝ)..u, Real.sin t / t| ≤ 4 := by
  by_cases hu1 : u ≤ 1
  · have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) u, ‖Real.sin t / t‖ ≤ (1 : ℝ) := fun t _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_sin_div_le_one t
    calc
      |∫ t in (0 : ℝ)..u, Real.sin t / t|
        = ‖∫ t in (0 : ℝ)..u, Real.sin t / t‖ := (Real.norm_eq_abs _).symm
      _ ≤ 1 * |u - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun t : ℝ ↦ Real.sin t / t) hbound
      _ ≤ 4 := by
            rw [sub_zero, abs_of_nonneg hu]
            linarith
  · push Not at hu1
    have h01 : |∫ t in (0 : ℝ)..(1 : ℝ), Real.sin t / t| ≤ 1 := by
      have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖Real.sin t / t‖ ≤ (1 : ℝ) := fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact abs_sin_div_le_one t
      calc
        |∫ t in (0 : ℝ)..(1 : ℝ), Real.sin t / t|
          = ‖∫ t in (0 : ℝ)..(1 : ℝ), Real.sin t / t‖ := (Real.norm_eq_abs _).symm
        _ ≤ 1 * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun t : ℝ ↦ Real.sin t / t) hbound
        _ = 1 := by norm_num
    have hint_ibp :
        ∫ t in (1 : ℝ)..u, Real.sin t / t =
          u⁻¹ * (-Real.cos u) - (1 : ℝ)⁻¹ * (-Real.cos 1) -
            ∫ t in (1 : ℝ)..u, (-t⁻¹ ^ 2) * (-Real.cos t) := by
      have hu_deriv : ∀ t ∈ Set.uIcc (1 : ℝ) u, HasDerivAt (fun s : ℝ ↦ s⁻¹) (-t⁻¹ ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le hu1.le] at ht
        have hinv := hasDerivAt_inv (show t ≠ 0 by linarith [ht.1])
        have hpow : -(t ^ 2)⁻¹ = -t⁻¹ ^ 2 := by ring
        rwa [hpow] at hinv
      have hv_deriv :
          ∀ t ∈ Set.uIcc (1 : ℝ) u, HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin t) t := by
        intro t _
        convert (Real.hasDerivAt_cos t).neg using 1
        simp
      have hu'_int : IntervalIntegrable (fun t : ℝ ↦ -t⁻¹ ^ 2) volume 1 u := by
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        rw [Set.uIcc_of_le hu1.le] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact (((continuousAt_id (x := t)).inv₀ ht0).pow 2).neg.continuousWithinAt
      have hv'_int : IntervalIntegrable Real.sin volume 1 u :=
        Real.continuous_sin.intervalIntegrable 1 u
      have hibp :=
        intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
      convert hibp using 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    have hrem : |∫ t in (1 : ℝ)..u, (-t⁻¹ ^ 2) * (-Real.cos t)| ≤ 1 := by
      have hdom :
          ∀ t ∈ Set.Ioc (1 : ℝ) u, ‖(-t⁻¹ ^ 2) * (-Real.cos t)‖ ≤ t⁻¹ ^ 2 := by
        intro t _
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_neg, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one t)
      have hint_sq : ∫ t in (1 : ℝ)..u, t⁻¹ ^ 2 = (1 : ℝ)⁻¹ - u⁻¹ := by
        have hd : ∀ t ∈ Set.uIcc (1 : ℝ) u, HasDerivAt (fun s : ℝ ↦ -s⁻¹) (t⁻¹ ^ 2) t := by
          intro t ht
          rw [Set.uIcc_of_le hu1.le] at ht
          have hinv := (hasDerivAt_inv (show t ≠ 0 by linarith [ht.1])).neg
          have hpow : -(-(t ^ 2)⁻¹) = t⁻¹ ^ 2 := by ring
          rwa [hpow] at hinv
        have hint_c : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ ^ 2) volume 1 u := by
          refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
          rw [Set.uIcc_of_le hu1.le] at ht
          exact (((continuousAt_id (x := t)).inv₀ (show t ≠ 0 by linarith [ht.1])).pow
            2).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_c]
        ring
      calc
        |∫ t in (1 : ℝ)..u, (-t⁻¹ ^ 2) * (-Real.cos t)|
          = ‖∫ t in (1 : ℝ)..u, (-t⁻¹ ^ 2) * (-Real.cos t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in (1 : ℝ)..u, t⁻¹ ^ 2 :=
              intervalIntegral.norm_integral_le_of_norm_le hu1.le
                (Filter.Eventually.of_forall hdom)
                (by
                  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
                  rw [Set.uIcc_of_le hu1.le] at ht
                  exact (((continuousAt_id (x := t)).inv₀ (show t ≠ 0 by linarith [ht.1])).pow
                    2).continuousWithinAt)
        _ = (1 : ℝ)⁻¹ - u⁻¹ := hint_sq
        _ ≤ 1 := by
              have hu_pos : 0 < u⁻¹ := inv_pos.mpr (by linarith)
              linarith
    have h1u : |∫ t in (1 : ℝ)..u, Real.sin t / t| ≤ 3 := by
      rw [hint_ibp]
      have h1 : |u⁻¹ * (-Real.cos u)| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by linarith))]
        have hu_inv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1.le
        nlinarith [Real.abs_cos_le_one u, abs_nonneg (Real.cos u)]
      have h2 : |(1 : ℝ)⁻¹ * (-Real.cos 1)| ≤ 1 := by
        simpa using Real.abs_cos_le_one 1
      calc
        |u⁻¹ * (-Real.cos u) - (1 : ℝ)⁻¹ * (-Real.cos 1) -
            ∫ t in (1 : ℝ)..u, (-t⁻¹ ^ 2) * (-Real.cos t)|
          ≤ |u⁻¹ * (-Real.cos u)| + |(1 : ℝ)⁻¹ * (-Real.cos 1)| +
              |∫ t in (1 : ℝ)..u, (-t⁻¹ ^ 2) * (-Real.cos t)| := by
            linarith [abs_sub (u⁻¹ * (-Real.cos u) - (1 : ℝ)⁻¹ * (-Real.cos 1))
              (∫ t in (1 : ℝ)..u, (-t⁻¹ ^ 2) * (-Real.cos t)),
              abs_sub (u⁻¹ * (-Real.cos u)) ((1 : ℝ)⁻¹ * (-Real.cos 1))]
        _ ≤ 1 + 1 + 1 := by linarith
        _ = 3 := by norm_num
    have hsplit :
        ∫ t in (0 : ℝ)..u, Real.sin t / t =
          (∫ t in (0 : ℝ)..(1 : ℝ), Real.sin t / t) +
            (∫ t in (1 : ℝ)..u, Real.sin t / t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sin_div 0 1) (intervalIntegrable_sin_div 1 u)).symm
    rw [hsplit]
    linarith [abs_add_le (∫ t in (0 : ℝ)..(1 : ℝ), Real.sin t / t)
      (∫ t in (1 : ℝ)..u, Real.sin t / t)]

private lemma abs_integral_sin_div_le (u : ℝ) :
    |∫ t in (0 : ℝ)..u, Real.sin t / t| ≤ 4 := by
  rcases le_total 0 u with hu | hu
  · exact abs_integral_sin_div_le_of_nonneg hu
  · have hneg :
        ∫ t in (0 : ℝ)..u, Real.sin t / t = -(∫ t in (0 : ℝ)..(-u), Real.sin t / t) := by
      have hcomp :=
        intervalIntegral.integral_comp_neg (fun t : ℝ ↦ Real.sin t / t) (a := 0) (b := -u)
      simp only [neg_zero, neg_neg] at hcomp
      have heven :
          ∫ x in (0 : ℝ)..(-u), Real.sin (-x) / (-x) = ∫ t in (0 : ℝ)..(-u), Real.sin t / t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Real.sin_neg, neg_div_neg_eq]
      rw [intervalIntegral.integral_symm, ← hcomp, heven]
    rw [hneg, abs_neg]
    exact abs_integral_sin_div_le_of_nonneg (neg_nonneg.mpr hu)

private lemma abs_integral_sin_mul_div_le (k R : ℝ) :
    |∫ x in (0 : ℝ)..R, Real.sin (k * x) / x| ≤ 4 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hcomp := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.sin t / t) hk
      (a := 0) (b := R)
    simp only [mul_zero] at hcomp
    have heq :
        ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x = ∫ t in (0 : ℝ)..(k * R), Real.sin t / t := by
      calc
        ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x
          = (k : ℝ) • ∫ x in (0 : ℝ)..R, Real.sin (k * x) / (k * x) := by
              rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun x _ ↦ ?_
              field_simp [hk]
        _ = ∫ t in (0 : ℝ)..(k * R), Real.sin t / t := by
              rw [hcomp]
              simp only [smul_eq_mul]
              rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    rw [heq]
    exact abs_integral_sin_div_le (k * R)

private lemma integrableOn_schwartz_sub_neg_div_Ioc (ψ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ (ψ x - ψ (-x)) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume := by
  have hd1 : ContinuousOn (dslope (ψ : ℝ → ℂ) 0) univ :=
    (continuousOn_dslope (univ_mem)).mpr ⟨ψ.continuous.continuousOn, ψ.differentiable 0⟩
  have hd2 : ContinuousOn (fun x : ℝ ↦ dslope (ψ : ℝ → ℂ) 0 (-x)) univ :=
    hd1.comp continuous_neg.continuousOn (mapsTo_univ _ _)
  refine Integrable.congr
    (((hd1.add hd2).mono (Set.subset_univ _)).intervalIntegrable (a := 0) (b := 1)).1 ?_
  have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  simp [dslope_of_ne _ hx, dslope_of_ne _ hnx, slope_def_module, Complex.real_smul]
  ring

private lemma integrableOn_schwartz_sub_neg_div_Ioi (ψ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ (ψ x - ψ (-x)) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
  have hint_pos : IntegrableOn (fun x : ℝ ↦ ψ x / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
    let C : ℝ := SchwartzMap.seminorm ℂ 2 0 ψ
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C)
      ((ContinuousOn.div ψ.continuous.continuousOn Complex.continuous_ofReal.continuousOn
        (fun x hx ↦ Complex.ofReal_ne_zero.mpr
          (by linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hsem := ψ.le_seminorm' ℂ 2 0 x
    simp only [iteratedDeriv_zero, abs_of_pos hx0] at hsem
    have hinv1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1.le
    have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    calc
      ‖ψ x‖ / x = (x ^ 2 * ‖ψ x‖) * (x ^ 2)⁻¹ * x⁻¹ := by field_simp [hx0.ne']
      _ ≤ C * (x ^ 2)⁻¹ * 1 := by
            have hC : 0 ≤ C := apply_nonneg _ _
            gcongr
      _ = C * x ^ (-2 : ℝ) := by rw [hrpow, mul_one]
  let ψneg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv ψ
  have hint_neg : IntegrableOn (fun x : ℝ ↦ ψ (-x) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
    let C : ℝ := SchwartzMap.seminorm ℂ 2 0 ψneg
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C)
      ((ContinuousOn.div (ψ.continuous.comp continuous_neg).continuousOn
        Complex.continuous_ofReal.continuousOn
        (fun x hx ↦ Complex.ofReal_ne_zero.mpr
          (by linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hsem := ψneg.le_seminorm' ℂ 2 0 x
    simp only [iteratedDeriv_zero, abs_of_pos hx0] at hsem
    have hneg_eq : ψneg x = ψ (-x) := rfl
    rw [hneg_eq] at hsem
    have hinv1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1.le
    have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    calc
      ‖ψ (-x)‖ / x = (x ^ 2 * ‖ψ (-x)‖) * (x ^ 2)⁻¹ * x⁻¹ := by field_simp [hx0.ne']
      _ ≤ C * (x ^ 2)⁻¹ * 1 := by
            have hC : 0 ≤ C := apply_nonneg _ _
            gcongr
      _ = C * x ^ (-2 : ℝ) := by rw [hrpow, mul_one]
  refine (hint_pos.sub hint_neg).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply]
  ring

/-- Fourier transform of the Cauchy principal value distribution $\mathrm{PV}\frac{1}{x}$
(`arXiv:2110.00638`, Appendix A):
$$\mathscr{F}\left[\mathrm{PV}\frac{1}{x}\right](\varphi) =
  \int_{-\infty}^\infty (-i\pi\mathrm{sign}(k))\,\varphi(k)\,\mathrm{d}k.$$ -/
theorem paperFourierDist_pvInvDist (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist pvInvDist φ =
      ∫ k : ℝ, (-Complex.I * (Real.pi : ℂ) * (Real.sign k : ℂ)) * φ k := by
  rw [paperFourierDist_apply, pvInvDist_apply]
  have hlim_ioi :
      Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R,
          (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ))
        atTop (𝓝 (∫ x in Set.Ioi (1 : ℝ),
          (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
      (integrableOn_schwartz_sub_neg_div_Ioi (paperFourierSchwartz φ)) tendsto_id
  have hlim_lhs :
      Tendsto (fun R : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) R,
          (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ))
        atTop (𝓝 ((∫ x in Set.Ioc (0 : ℝ) 1,
          (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ)) +
          ∫ x in Set.Ioi (1 : ℝ),
            (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ))) := by
    have hconst := tendsto_const_nhds (f := atTop) (α := ℝ)
      (x := ∫ x in Set.Ioc (0 : ℝ) 1,
        (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ))
    refine (hconst.add hlim_ioi).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le hR.le,
      ← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc.mpr (by norm_num)) measurableSet_Ioc
        (integrableOn_schwartz_sub_neg_div_Ioc (paperFourierSchwartz φ))
        ((integrableOn_schwartz_sub_neg_div_Ioi (paperFourierSchwartz φ)).mono_set
          Set.Ioc_subset_Ioi_self),
      Set.Ioc_union_Ioc_eq_Ioc zero_le_one hR.le]
  have hlim_rhs :
      Tendsto (fun R : ℝ ↦ ∫ k : ℝ,
          (-2 * Complex.I * ((∫ x in (0 : ℝ)..R, Real.sin (k * x) / x : ℝ) : ℂ)) * φ k)
        atTop (𝓝 (∫ k : ℝ, (-Complex.I * (Real.pi : ℂ) * (Real.sign k : ℂ)) * φ k)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k : ℝ ↦ 8 * ‖φ k‖)
      (?_)
      (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun k ↦ ?_)
      (by
        refine ((φ.integrable_pow_mul volume 0).const_mul 8).mono' ?_
          (Filter.Eventually.of_forall fun k ↦ by simp)
        exact (continuous_const.mul φ.continuous.norm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hmeas_sin : Measurable fun k : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x := by
        have hm : Measurable (Function.uncurry fun k x : ℝ ↦ Real.sin (k * x) / x) :=
          (Real.measurable_sin.comp (measurable_fst.mul measurable_snd)).div measurable_snd
        have heq_set :
            (fun k : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x) =
              fun k : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) R, Real.sin (k * x) / x := by
          ext k
          exact intervalIntegral.integral_of_le hR.le
        rw [heq_set]
        exact hm.stronglyMeasurable.integral_prod_right'.measurable
      exact ((measurable_const.mul (Complex.measurable_ofReal.comp hmeas_sin)).mul
        φ.continuous.measurable).aemeasurable.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs]
      have h4 := abs_integral_sin_mul_div_le k R
      nlinarith [norm_nonneg (φ k)]
    · have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_integral_sin_mul_div_x k)).const_mul (-2 * Complex.I) |>.mul_const (φ k)
      convert ht using 1
      · ext R
        simp only [Function.comp_apply]
      · push_cast
        ring
  have hev_eq :
      ∀ᶠ R : ℝ in atTop,
        (∫ x in Set.Ioc (0 : ℝ) R,
          (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ)) =
        ∫ k : ℝ,
          (-2 * Complex.I * ((∫ x in (0 : ℝ)..R, Real.sin (k * x) / x : ℝ) : ℂ)) * φ k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hint1 (x : ℝ) :
        Integrable (fun k : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * φ k) volume := by
      refine (φ.integrable_pow_mul volume 0).mono'
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          φ.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun k ↦ ?_)
      have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))‖ = 1 := by
        have harg : -Complex.I * (x : ℂ) * (k : ℂ) = ((-(x * k) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, one_mul]
      simp
    have h_inner :
        ∀ x : ℝ, 0 < x →
          (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ) =
            ∫ k : ℝ, (-2 * Complex.I * ((Real.sin (k * x) / x : ℝ) : ℂ)) * φ k := by
      intro x _
      rw [paperFourierSchwartz_apply, paperFourierSchwartz_apply,
        ← MeasureTheory.integral_sub (hint1 x) (hint1 (-x)), ← MeasureTheory.integral_div]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      have hsin :
          Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) -
              Complex.exp (-Complex.I * ((-x : ℝ) : ℂ) * (k : ℂ)) =
            -2 * Complex.I * (Real.sin (k * x) : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        push_cast
        have he1 :
            Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) =
              Complex.exp (-Complex.I * -(x : ℂ) * (k : ℂ)) := by
          congr 1; ring
        have he2 :
            Complex.exp (-((k : ℂ) * (x : ℂ)) * Complex.I) =
              Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) := by
          congr 1; ring
        rw [he1, he2]
        field_simp [hI]
        rw [Complex.I_sq]
        ring
      calc
        (Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * φ k -
            Complex.exp (-Complex.I * ((-x : ℝ) : ℂ) * (k : ℂ)) * φ k) / (x : ℂ)
          = ((Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) -
              Complex.exp (-Complex.I * ((-x : ℝ) : ℂ) * (k : ℂ))) * φ k) / (x : ℂ) := by ring
        _ = (-2 * Complex.I * (Real.sin (k * x) : ℂ) * φ k) / (x : ℂ) := by rw [hsin]
        _ = (-2 * Complex.I * ((Real.sin (k * x) / x : ℝ) : ℂ)) * φ k := by
              push_cast
              ring
    have hset :
        ∫ x in Set.Ioc (0 : ℝ) R,
            (paperFourierSchwartz φ x - paperFourierSchwartz φ (-x)) / (x : ℂ) =
          ∫ x in Set.Ioc (0 : ℝ) R,
            ∫ k : ℝ, (-2 * Complex.I * ((Real.sin (k * x) / x : ℝ) : ℂ)) * φ k := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ h_inner x hx.1
    rw [hset]
    have hfub :
        Integrable (Function.uncurry fun (x : ℝ) (k : ℝ) ↦
          (-2 * Complex.I * ((Real.sin (k * x) / x : ℝ) : ℂ)) * φ k)
          ((volume.restrict (Set.Ioc (0 : ℝ) R)).prod volume) := by
      have hprod :
          Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (2 * |p.2| * ‖φ p.2‖))
            ((volume.restrict (Set.Ioc (0 : ℝ) R)).prod volume) := by
        refine Integrable.mul_prod (f := fun _ : ℝ ↦ (1 : ℝ))
          (g := fun k : ℝ ↦ 2 * |k| * ‖φ k‖)
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_
        have h1 := (φ.integrable_pow_mul volume 1).const_mul 2
        simpa [Real.norm_eq_abs, mul_assoc] using h1
      refine hprod.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
      · exact ((measurable_const.mul (Complex.measurable_ofReal.comp
          ((Real.measurable_sin.comp (measurable_snd.mul measurable_fst)).div
            measurable_fst))).mul
          (φ.continuous.measurable.comp measurable_snd)).aemeasurable.aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, one_mul]
        have hsin_le : |Real.sin (p.2 * p.1) / p.1| ≤ |p.2| := by
          rcases eq_or_ne p.1 0 with hp1 | hp1
          · simp [hp1]
          · rcases eq_or_ne p.2 0 with hp2 | hp2
            · simp [hp2]
            · have h1 := abs_sin_div_le_one (p.2 * p.1)
              rw [abs_div, abs_mul,
                div_le_one (mul_pos (abs_pos.mpr hp2) (abs_pos.mpr hp1))] at h1
              rw [abs_div, div_le_iff₀ (abs_pos.mpr hp1)]
              exact h1
        nlinarith [norm_nonneg (φ p.2)]
    rw [MeasureTheory.integral_integral_swap hfub]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    calc
      ∫ x in Set.Ioc (0 : ℝ) R, (-2 * Complex.I * ((Real.sin (k * x) / x : ℝ) : ℂ)) * φ k
        = ∫ x in (0 : ℝ)..R, (-2 * Complex.I * ((Real.sin (k * x) / x : ℝ) : ℂ)) * φ k :=
            (intervalIntegral.integral_of_le hR.le).symm
      _ = (∫ x in (0 : ℝ)..R, (-2 * Complex.I * ((Real.sin (k * x) / x : ℝ) : ℂ))) * φ k :=
            intervalIntegral.integral_mul_const _ _
      _ = (-2 * Complex.I * ((∫ x in (0 : ℝ)..R, Real.sin (k * x) / x : ℝ) : ℂ)) * φ k := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs

/-! ### 2. Euler–Mascheroni Constant and Frullani Parameter Integral -/

private lemma intervalIntegrable_one_sub_exp_div (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) volume a b := by
  let f : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x)
  have hf_cont : Continuous f :=
    continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hf_diff : Differentiable ℝ f := fun x ↦
    (differentiable_const (1 : ℝ) x).sub
      ((Real.differentiable_exp.comp differentiable_id.neg).differentiableAt)
  have hd : ContinuousOn (dslope f 0) univ :=
    (continuousOn_dslope (univ_mem)).mpr ⟨hf_cont.continuousOn, hf_diff 0⟩
  refine ((hd.mono (Set.subset_univ _)).intervalIntegrable).congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Set.uIoc a b)), x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx
  simp [f, dslope_of_ne _ hx, slope_def_field]

private lemma intervalIntegrable_log_mul_exp_neg (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log x * Real.exp (-x)) volume a b := by
  let C : ℝ := Real.exp (max (-a) (-b))
  refine ((intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).norm.const_mul C).mono_fun'
    ((Real.measurable_log.mul
      (Real.continuous_exp.comp continuous_neg).measurable).aemeasurable.aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  rcases le_total a b with hab | hab
  · rw [Set.uIoc_of_le hab] at hx
    exact le_trans (by linarith [hx.1]) (le_max_left (-a) (-b))
  · rw [Set.uIoc_of_ge hab] at hx
    exact le_trans (by linarith [hx.1]) (le_max_right (-a) (-b))

/-- Integral representation of the Euler–Mascheroni constant (`arXiv:2110.00638`, Appendix A):
$$\gamma = \int_0^1 \frac{1 - e^{-x}}{x}\,\mathrm{d}x
  - \int_1^\infty \frac{e^{-x}}{x}\,\mathrm{d}x.$$ -/
theorem eulerMascheroniConstant_eq_integral_Ioc_sub_Ioi :
    (Real.eulerMascheroniConstant : ℂ) =
      (∫ x in Set.Ioc (0 : ℝ) 1, (((1 - Real.exp (-x)) / x : ℝ) : ℂ)) -
        ∫ x in Set.Ioi (1 : ℝ), ((Real.exp (-x) / x : ℝ) : ℂ) := by
  suffices hreal :
      Real.eulerMascheroniConstant =
        (∫ x in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-x)) / x) -
          ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) / x by
    have hint_ioc : IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_one_sub_exp_div 0 1)
    have hint_ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) / x) (Set.Ioi (1 : ℝ)) volume := by
      refine (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 1).mono'
        (((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id fun x hx ↦
          by have hx1 : 1 < x := hx; dsimp only [id_eq]; linarith).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith),
        neg_one_mul]
      exact div_le_self (Real.exp_pos _).le hx1.le
    have hc1 := Complex.ofRealCLM.integral_comp_comm hint_ioc
    have hc2 := Complex.ofRealCLM.integral_comp_comm hint_ioi
    simp only [Complex.ofRealCLM_apply] at hc1 hc2
    symm
    rw [hc1, hc2, ← Complex.ofReal_sub, hreal]
  have hint_log_exp_ioc :
      IntegrableOn (fun x : ℝ ↦ Real.log x * Real.exp (-x)) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_log_mul_exp_neg 0 1)
  have hint_log_exp_ioi :
      IntegrableOn (fun x : ℝ ↦ Real.log x * Real.exp (-x)) (Set.Ioi (1 : ℝ)) volume := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 2).mono'
      ((Real.measurable_log.mul
        (Real.continuous_exp.comp continuous_neg).measurable).aemeasurable.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.log_pos hx1), abs_of_pos (Real.exp_pos _)]
    have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hexp_half : x / 2 ≤ Real.exp (x / 2) :=
      (by linarith : x / 2 ≤ x / 2 + 1).trans (Real.add_one_le_exp (x / 2))
    have hexp_split : Real.exp (-x) = Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.log x * Real.exp (-x) ≤ x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) * ((x / 2) * Real.exp (-(x / 2))) := by
            rw [hexp_split]
            ring
      _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x) * 1 := by
            have h1 : (x / 2) * Real.exp (-(x / 2)) ≤ 1 := by
              rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
              exact hexp_half
            gcongr
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := mul_one _
  have hlim_ioc :
      Tendsto (fun δ : ℝ ↦ ∫ x in δ..(1 : ℝ), (1 - Real.exp (-x)) / x)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-x)) / x)) := by
    have hcont := intervalIntegral.continuous_primitive intervalIntegrable_one_sub_exp_div 1
    have heq_symm :
        (fun δ : ℝ ↦ ∫ x in δ..(1 : ℝ), (1 - Real.exp (-x)) / x) =
          fun δ : ℝ ↦ -(∫ x in (1 : ℝ)..δ, (1 - Real.exp (-x)) / x) := by
      ext δ
      exact intervalIntegral.integral_symm 1 δ
    have h0 :
        -(∫ x in (1 : ℝ)..(0 : ℝ), (1 - Real.exp (-x)) / x) =
          ∫ x in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-x)) / x := by
      rw [intervalIntegral.integral_symm, neg_neg, intervalIntegral.integral_of_le zero_le_one]
    rw [heq_symm, ← h0]
    exact hcont.neg.continuousWithinAt
  have hlim_ioc_ibp :
      Tendsto (fun δ : ℝ ↦ ∫ x in δ..(1 : ℝ), (1 - Real.exp (-x)) / x)
        (𝓝[>] (0 : ℝ)) (𝓝 (-∫ x in Set.Ioc (0 : ℝ) 1, Real.log x * Real.exp (-x))) := by
    have heq :
        ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
          (∫ x in δ..(1 : ℝ), (1 - Real.exp (-x)) / x) =
            -(1 - Real.exp (-δ)) * Real.log δ -
              ∫ x in δ..(1 : ℝ), Real.log x * Real.exp (-x) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hu_deriv :
          ∀ x ∈ Set.uIcc δ (1 : ℝ),
            HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-x)) x := by
        intro x _
        convert ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1 using 1
        · rfl
        · ring
      have hv_deriv : ∀ x ∈ Set.uIcc δ (1 : ℝ), HasDerivAt Real.log x⁻¹ x := by
        intro x hx
        rw [Set.uIcc_of_le hδ.2.le] at hx
        exact Real.hasDerivAt_log (show x ≠ 0 by linarith [hx.1, hδ.1])
      have hu'_int : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-x)) volume δ 1 :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable δ 1
      have hv'_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume δ 1 := by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        rw [Set.uIcc_of_le hδ.2.le] at hx
        exact ((continuousAt_id (x := x)).inv₀
          (show x ≠ 0 by linarith [hx.1, hδ.1])).continuousWithinAt
      have hibp :=
        intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
      rw [Real.log_one, mul_zero, zero_sub] at hibp
      calc
        ∫ x in δ..(1 : ℝ), (1 - Real.exp (-x)) / x
          = ∫ x in δ..(1 : ℝ), (1 - Real.exp (-x)) * x⁻¹ := by
              refine intervalIntegral.integral_congr fun x _ ↦ by ring
        _ = -((1 - Real.exp (-δ)) * Real.log δ) -
              ∫ x in δ..(1 : ℝ), Real.exp (-x) * Real.log x := hibp
        _ = -(1 - Real.exp (-δ)) * Real.log δ -
              ∫ x in δ..(1 : ℝ), Real.log x * Real.exp (-x) := by
              congr 1
              · ring
              · refine intervalIntegral.integral_congr fun x _ ↦ by ring
    have hterm1 :
        Tendsto (fun δ : ℝ ↦ -(1 - Real.exp (-δ)) * Real.log δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) 1 0 := by
        convert
          ((Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).const_sub 1
          using 1
        · rfl
        · simp
      have hslope : Tendsto (fun δ : ℝ ↦ (1 - Real.exp (-δ)) / δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h := hd0.tendsto_slope_zero
        have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
        convert h.mono_left (nhdsWithin_mono 0 hsub) using 1
        ext δ
        simp [div_eq_inv_mul]
      have hmul_log : Tendsto (fun δ : ℝ ↦ δ * Real.log δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := Real.continuous_mul_log.continuousAt.tendsto (x := 0)
        simp only [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hprod :
          Tendsto (fun δ : ℝ ↦ -(1 - Real.exp (-δ)) * Real.log δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := hslope.neg.mul hmul_log
        rw [neg_one_mul, neg_zero] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        rw [neg_mul, ← mul_assoc, div_mul_cancel₀ _ hδ.ne', neg_mul]
      exact hprod
    have hterm2 :
        Tendsto (fun δ : ℝ ↦ ∫ x in δ..(1 : ℝ), Real.log x * Real.exp (-x))
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Set.Ioc (0 : ℝ) 1, Real.log x * Real.exp (-x))) := by
      have hcont := intervalIntegral.continuous_primitive intervalIntegrable_log_mul_exp_neg 1
      have heq_symm :
          (fun δ : ℝ ↦ ∫ x in δ..(1 : ℝ), Real.log x * Real.exp (-x)) =
            fun δ : ℝ ↦ -(∫ x in (1 : ℝ)..δ, Real.log x * Real.exp (-x)) := by
        ext δ
        exact intervalIntegral.integral_symm 1 δ
      have h0 :
          -(∫ x in (1 : ℝ)..(0 : ℝ), Real.log x * Real.exp (-x)) =
            ∫ x in Set.Ioc (0 : ℝ) 1, Real.log x * Real.exp (-x) := by
        rw [intervalIntegral.integral_symm, neg_neg, intervalIntegral.integral_of_le zero_le_one]
      rw [heq_symm, ← h0]
      exact hcont.neg.continuousWithinAt
    refine ((hterm1.sub hterm2).congr' (heq.mono fun _ h ↦ h.symm)).trans ?_
    rw [zero_sub]
  have heq_ioc :
      (∫ x in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-x)) / x) =
        -∫ x in Set.Ioc (0 : ℝ) 1, Real.log x * Real.exp (-x) :=
    tendsto_nhds_unique hlim_ioc hlim_ioc_ibp
  have hint_ioi_fun : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) / x) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.div
        measurable_id).aemeasurable.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hx0,
      show (-x : ℝ) = -1 * x by ring]
    exact div_le_self (Real.exp_pos _).le hx1.le
  have hlim_ioi :
      Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R, Real.exp (-x) / x)
        atTop (𝓝 (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) / x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint_ioi_fun tendsto_id
  have hlim_ioi_ibp :
      Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R, Real.exp (-x) / x)
        atTop (𝓝 (∫ x in Set.Ioi (1 : ℝ), Real.log x * Real.exp (-x))) := by
    have heq :
        ∀ᶠ R : ℝ in atTop,
          (∫ x in (1 : ℝ)..R, Real.exp (-x) / x) =
            Real.exp (-R) * Real.log R +
              ∫ x in (1 : ℝ)..R, Real.log x * Real.exp (-x) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      have hu_deriv :
          ∀ x ∈ Set.uIcc (1 : ℝ) R,
            HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x := by
        intro x _
        convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) using 1
        · rfl
        · ring
      have hv_deriv : ∀ x ∈ Set.uIcc (1 : ℝ) R, HasDerivAt Real.log x⁻¹ x := by
        intro x hx
        rw [Set.uIcc_of_le hR.le] at hx
        exact Real.hasDerivAt_log (show x ≠ 0 by linarith [hx.1])
      have hu'_int : IntervalIntegrable (fun x : ℝ ↦ -Real.exp (-x)) volume 1 R :=
        (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 1 R
      have hv'_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 1 R := by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        rw [Set.uIcc_of_le hR.le] at hx
        exact ((continuousAt_id (x := x)).inv₀ (show x ≠ 0 by linarith [hx.1])).continuousWithinAt
      have hibp :=
        intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
      rw [Real.log_one, mul_zero, sub_zero] at hibp
      calc
        ∫ x in (1 : ℝ)..R, Real.exp (-x) / x
          = ∫ x in (1 : ℝ)..R, Real.exp (-x) * x⁻¹ := by
              refine intervalIntegral.integral_congr fun x _ ↦ by ring
        _ = Real.exp (-R) * Real.log R - ∫ x in (1 : ℝ)..R, (-Real.exp (-x)) * Real.log x := hibp
        _ = Real.exp (-R) * Real.log R + ∫ x in (1 : ℝ)..R, Real.log x * Real.exp (-x) := by
              have hneg_int :
                  ∫ x in (1 : ℝ)..R, (-Real.exp (-x)) * Real.log x =
                    -∫ x in (1 : ℝ)..R, Real.log x * Real.exp (-x) := by
                rw [← intervalIntegral.integral_neg]
                refine intervalIntegral.integral_congr fun x _ ↦ by ring
              rw [hneg_int, sub_neg_eq_add]
    have hterm1 : Tendsto (fun R : ℝ ↦ Real.exp (-R) * Real.log R) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hR)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        have hx0 : 0 < R := by linarith
        have hlog_le : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        rw [pow_one, mul_comm]
        exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
    have hterm2 :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint_log_exp_ioi tendsto_id
    simpa using (hterm1.add hterm2).congr' (heq.mono fun _ h ↦ h.symm)
  have heq_ioi :
      (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) / x) =
        ∫ x in Set.Ioi (1 : ℝ), Real.log x * Real.exp (-x) :=
    tendsto_nhds_unique hlim_ioi hlim_ioi_ibp
  rw [heq_ioc, heq_ioi, Real.eulerMascheroniConstant_eq_neg_integral_log,
    ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_log_exp_ioc hint_log_exp_ioi]
  ring

private lemma integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-a * (x : ℂ)) = 1 / a := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (-a * (x : ℂ))) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Complex.norm_exp]
    have hre : (-a * (x : ℂ)).re = -a.re * x := by simp
    rw [hre]
  have hderiv :
      ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Complex.exp (-a * (t : ℂ)) / a)
          (Complex.exp (-a * (x : ℂ))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ -a * (t : ℂ)) (-a) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul (-a)
    have hexp := (Complex.hasDerivAt_exp (-a * (x : ℂ))).comp x hlin
    convert (hexp.neg.div_const a) using 1
    · ext t
      simp
    · field_simp [ha0]
  have hlim : Tendsto (fun x : ℝ ↦ -Complex.exp (-a * (x : ℂ)) / a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm :
        (fun x : ℝ ↦ ‖-Complex.exp (-a * (x : ℂ)) / a‖) =
          fun x : ℝ ↦ Real.exp (-a.re * x) / ‖a‖ := by
      ext x
      rw [norm_div, norm_neg, Complex.norm_exp]
      have hre : (-a * (x : ℂ)).re = -a.re * x := by simp
      rw [hre]
    rw [hnorm]
    have ht := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).div_const ‖a‖
    simpa using ht
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp [neg_div]

private lemma integrableOn_exp_sub_exp_div_Ioi {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    IntegrableOn (fun x : ℝ ↦ (Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))) / (x : ℂ))
      (Set.Ioi (0 : ℝ)) volume := by
  let σ : ℝ := min z.re w.re
  have hσ : 0 < σ := lt_min hz hw
  have hioc :
      IntegrableOn
        (fun x : ℝ ↦ (Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))) / (x : ℂ))
        (Set.Ioc (0 : ℝ) 1) volume := by
    let f : ℝ → ℂ := fun x ↦ Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))
    have hf_cont : Continuous f :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hf_diff : Differentiable ℝ f := fun x ↦
      ((Complex.differentiable_exp.comp
        ((Complex.ofRealCLM.differentiable.comp differentiable_id).const_mul (-z))).sub
        (Complex.differentiable_exp.comp
          ((Complex.ofRealCLM.differentiable.comp differentiable_id).const_mul
            (-w)))).differentiableAt
    have hd : ContinuousOn (dslope f 0) univ :=
      (continuousOn_dslope (univ_mem)).mpr ⟨hf_cont.continuousOn, hf_diff 0⟩
    refine Integrable.congr
      (((hd.mono (Set.subset_univ _)).intervalIntegrable (a := 0) (b := 1)).1) ?_
    have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    simp [f, dslope_of_ne _ hx, slope_def_module, Complex.real_smul]
    ring
  have hioi :
      IntegrableOn
        (fun x : ℝ ↦ (Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))) / (x : ℂ))
        (Set.Ioi (1 : ℝ)) volume := by
    have hcont_num :
        Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 1).const_mul 2).mono'
      ((ContinuousOn.div hcont_num.continuousOn Complex.continuous_ofReal.continuousOn
        (fun x hx ↦ Complex.ofReal_ne_zero.mpr (by linarith [mem_Ioi.mp hx]))).aestronglyMeasurable
        measurableSet_Ioi)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hz_le : ‖Complex.exp (-z * (x : ℂ))‖ ≤ Real.exp (-σ * x) := by
      rw [Complex.norm_exp]
      have hre : (-z * (x : ℂ)).re = -z.re * x := by simp
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_left z.re w.re])
    have hw_le : ‖Complex.exp (-w * (x : ℂ))‖ ≤ Real.exp (-σ * x) := by
      rw [Complex.norm_exp]
      have hre : (-w * (x : ℂ)).re = -w.re * x := by simp
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_right z.re w.re])
    calc
      ‖Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))‖ / x
        ≤ ‖Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))‖ :=
            div_le_self (norm_nonneg _) hx1.le
      _ ≤ ‖Complex.exp (-z * (x : ℂ))‖ + ‖Complex.exp (-w * (x : ℂ))‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (-σ * x) := by linarith
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hioc.union hioi

/-- **Frullani / Laplace parameter integral** (`arXiv:2110.00638`, Section 2 & Appendix A):
$$\int_0^\infty \frac{e^{-zx} - e^{-wx}}{x}\,\mathrm{d}x = \ln w - \ln z$$
for all $z, w \in \mathbb{C}$ with $\mathrm{Re}(z) > 0$ and $\mathrm{Re}(w) > 0$. -/
theorem integral_Ioi_exp_sub_exp_div_x {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    ∫ x in Set.Ioi (0 : ℝ),
      (Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))) / (x : ℂ) =
        Complex.log w - Complex.log z := by
  let σ : ℝ := min z.re w.re
  have hσ : 0 < σ := lt_min hz hw
  let δ : ℝ := σ / (2 * (|z.re - w.re| + 1))
  have hδ : 0 < δ := by positivity
  let a : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * z
  have ha_re : ∀ t ∈ Set.Ioo (-δ) (1 + δ), σ / 2 ≤ (a t).re := by
    intro t ht
    dsimp only [a]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    by_cases ht0 : t < 0
    · have ht_abs : -t < δ := by linarith [ht.1]
      have hdiff : -t * |z.re - w.re| ≤ σ / 2 := by
        have h1 : δ * (|z.re - w.re| + 1) = σ / 2 := by
          dsimp only [δ]
          have hden : 2 * (|z.re - w.re| + 1) ≠ 0 := by positivity
          field_simp [hden]
        nlinarith [abs_nonneg (z.re - w.re)]
      have hw_ge : σ ≤ w.re := min_le_right z.re w.re
      nlinarith [neg_abs_le (z.re - w.re), le_abs_self (z.re - w.re)]
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · have hz_ge : σ ≤ z.re := min_le_left z.re w.re
        have hw_ge : σ ≤ w.re := min_le_right z.re w.re
        nlinarith
      · push Not at ht1
        have ht_abs : t - 1 < δ := by linarith [ht.2]
        have hdiff : (t - 1) * |z.re - w.re| ≤ σ / 2 := by
          have h1 : δ * (|z.re - w.re| + 1) = σ / 2 := by
            dsimp only [δ]
            have hden : 2 * (|z.re - w.re| + 1) ≠ 0 := by positivity
            field_simp [hden]
          nlinarith [abs_nonneg (z.re - w.re)]
        have hz_ge : σ ≤ z.re := min_le_left z.re w.re
        nlinarith [neg_abs_le (z.re - w.re), le_abs_self (z.re - w.re)]
  let G : ℝ → ℂ := fun t ↦
    ∫ x in Set.Ioi (0 : ℝ),
      (Complex.exp (-a t * (x : ℂ)) - Complex.exp (-w * (x : ℂ))) / (x : ℂ)
  have ha_deriv_all : ∀ s : ℝ, HasDerivAt a (z - w) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) * w) (-w) s := by
      convert (((hasDerivAt_id s).const_sub 1).ofReal_comp.mul_const w) using 1
      · ext u
        simp
      · push_cast
        ring
    have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const z
    convert h1.add h2 using 1
    ring
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (-(z - w) / a t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_mem : t ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let F : ℝ → ℝ → ℂ := fun s x ↦
      (Complex.exp (-a s * (x : ℂ)) - Complex.exp (-w * (x : ℂ))) / (x : ℂ)
    let F' : ℝ → ℝ → ℂ := fun s x ↦ -(z - w) * Complex.exp (-a s * (x : ℂ))
    let bound : ℝ → ℝ := fun x ↦ ‖z - w‖ * Real.exp (-(σ / 2) * x)
    have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(σ / 2) < 0) 0).const_mul ‖z - w‖
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      Filter.Eventually.of_forall fun s ↦ by
        have hnum :
            Continuous fun x : ℝ ↦
              Complex.exp (-a s * (x : ℂ)) - Complex.exp (-w * (x : ℂ)) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        exact (ContinuousOn.div hnum.continuousOn Complex.continuous_ofReal.continuousOn
          (fun x hx ↦ Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne')).aestronglyMeasurable
          measurableSet_Ioi
    have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    have hF_int : IntegrableOn (F t) (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_exp_sub_exp_div_Ioi (by linarith [ha_re t ht_mem]) hw
    have hdom :
        ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ∀ s ∈ Set.Ioo (-δ) (1 + δ), ‖F' s x‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s hs
      dsimp only [F', bound]
      rw [norm_mul, norm_neg, Complex.norm_exp]
      have hre : (-a s * (x : ℂ)).re = -(a s).re * x := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ha_re s hs])) (norm_nonneg _)
    have hdiff :
        ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ∀ s ∈ Set.Ioo (-δ) (1 + δ), HasDerivAt (fun u ↦ F u x) (F' s x) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s _
      dsimp only [F, F']
      have hexp :
          HasDerivAt (fun u : ℝ ↦ Complex.exp (-a u * (x : ℂ)))
            (Complex.exp (-a s * (x : ℂ)) * (-(z - w) * (x : ℂ))) s := by
        have hmul : HasDerivAt (fun u : ℝ ↦ -a u * (x : ℂ)) (-(z - w) * (x : ℂ)) s := by
          simpa using (ha_deriv_all s).neg.mul_const (x : ℂ)
        exact (Complex.hasDerivAt_exp (-a s * (x : ℂ))).comp s hmul
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      convert (hexp.sub_const (Complex.exp (-w * (x : ℂ)))).div_const (x : ℂ) using 1
      field_simp [hx0]
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds ht_mem.1 ht_mem.2) hF_meas hF_int hF'_meas hdom hbound_int hdiff
    convert hd.2 using 1
    dsimp only [F']
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_cexp_neg_mul (by linarith [ha_re t ht_mem])]
    ring
  have hlog_deriv :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ -Complex.log (a s)) (-(z - w) / a t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_mem : t ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hslit : a t ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [ha_re t ht_mem]))
    have hlog := (Complex.hasDerivAt_log hslit).comp t (ha_deriv_all t)
    convert hlog.neg using 1
    · ext s
      simp
    · ring
  have hint_cont : IntervalIntegrable (fun t : ℝ ↦ -(z - w) / a t) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_mem : t ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ha0 : a t ≠ 0 := fun h ↦ by
      have hre := ha_re t ht_mem
      simp [h] at hre
      linarith
    have ha_cont : Continuous a :=
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    exact (continuousAt_const.div ha_cont.continuousAt ha0).continuousWithinAt
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_cont
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_cont
  have ha0_eq : a 0 = w := by simp [a]
  have ha1_eq : a 1 = z := by simp [a]
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    rw [ha0_eq]
    simp
  have hG1 :
      G 1 =
        ∫ x in Set.Ioi (0 : ℝ),
          (Complex.exp (-z * (x : ℂ)) - Complex.exp (-w * (x : ℂ))) / (x : ℂ) := by
    dsimp only [G]
    rw [ha1_eq]
  rw [← hG1]
  rw [ha0_eq, ha1_eq] at hftc2
  linear_combination -hftc1 + hftc2 + hG0

end Papers.arxiv_2110_00638

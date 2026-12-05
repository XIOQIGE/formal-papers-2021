module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2104_05041.SteinConcentration

import PaperLib.Probability.SteinMethod.NormalEquation.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Smoothed Ramp Approximation for Stein's Berry–Esseen Proof

Provides the continuous piecewise-linear ramp function `steinRamp`, its Lipschitz regularity,
its Gaussian smoothing gap `integral_steinRamp_gaussianReal_sub_cdf_le`, and the upper-tail Stein
equation bound `steinRamp_upper_bound` used by `Papers.arxiv_2104_05041.SteinBerryEsseen` to
prove Chen, Goldstein, and Shao (2011, Theorem 3.6, p. 54) with explicit constant `47 / 5 = 9.4`.

## Main declarations

* `Papers.arxiv_2104_05041.steinRamp`, `Papers.arxiv_2104_05041.lipschitzWith_steinRamp`:
  continuous piecewise-linear ramp approximation to `1_{(-∞, a]}`.
* `Papers.arxiv_2104_05041.integral_steinRamp_gaussianReal_sub_cdf_le`:
  Gaussian smoothing error bound `𝔼[h_{a, δ}(Z)] - Φ(a) ≤ δ / √(2π)`.
* `Papers.arxiv_2104_05041.steinRamp_upper_bound`:
  Stein equation upper bound for `𝔼[h_{a, 3γ}(∑ Z_j)] - 𝔼[h_{a, 3γ}(Z)]`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

/-- Continuous piecewise-linear Stein ramp approximation
`h_{a, δ}(x) = max(0, min(1, 1 - (x - a) / δ))` to the step indicator `1_{(-∞, a]}(x)` on
a transition interval `[a, a + δ]`. -/
def steinRamp (a δ x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (x - a) / δ))

lemma steinRamp_nonneg (a δ x : ℝ) : 0 ≤ steinRamp a δ x :=
  le_max_left 0 _

lemma steinRamp_le_one (a δ x : ℝ) : steinRamp a δ x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma steinRamp_anti (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (hxy : x ≤ y) :
    steinRamp a δ y ≤ steinRamp a δ x := by
  unfold steinRamp
  refine max_le_max_left 0 (min_le_min_left 1 ?_)
  exact sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hδ.le) 1

lemma steinRamp_eq_one_of_le {a δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a) :
    steinRamp a δ x = 1 := by
  have h1 : 1 ≤ 1 - (x - a) / δ := by
    have : (x - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
    linarith
  simp [steinRamp, min_eq_left h1]

private lemma steinRamp_eq_zero_of_ge {a δ x : ℝ} (hδ : 0 < δ) (hx : a + δ ≤ x) :
    steinRamp a δ x = 0 := by
  have h1 : 1 - (x - a) / δ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hδ]
    linarith
  have hmin : min 1 (1 - (x - a) / δ) ≤ 0 := (min_le_right 1 _).trans h1
  simp [steinRamp, max_eq_left hmin]

lemma lipschitzWith_steinRamp (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith ⟨1 / δ, by positivity⟩ (steinRamp a δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hclamp : ∀ u v : ℝ, |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |u - v| := by
    intro u v
    have h1 : |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |min 1 u - min 1 v| := by
      rcases le_total 0 (min 1 u) with hu | hu <;> rcases le_total 0 (min 1 v) with hv | hv
      · simp [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_sub_comm,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
          abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left hu, max_eq_left hv]
    have h2 : |min 1 u - min 1 v| ≤ |u - v| := by
      rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
      · simp [min_eq_left hu, min_eq_left hv]
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [min_eq_right hu, min_eq_right hv]
    exact h1.trans h2
  calc |steinRamp a δ x - steinRamp a δ y|
      ≤ |(1 - (x - a) / δ) - (1 - (y - a) / δ)| := hclamp _ _
    _ = |-(x - y) / δ| := by congr 1; ring
    _ = (1 / δ) * |x - y| := by
        rw [abs_div, abs_neg, abs_of_pos hδ, one_div, div_eq_inv_mul]

lemma integral_steinRamp_gaussianReal_sub_cdf_le (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, steinRamp a δ x ∂gaussianReal 0 1) - cdf (gaussianReal 0 1) a ≤
      δ / Real.sqrt (2 * Real.pi) := by
  have hlip := lipschitzWith_steinRamp a hδ
  have hint_ramp : Integrable (steinRamp a δ) (gaussianReal 0 1) :=
    integrable_gaussianReal_of_lipschitzWith hlip 0 1
  have hint_ind : Integrable ((Set.Iic a).indicator (fun _ : ℝ ↦ (1 : ℝ))) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hint_ioc : Integrable ((Set.Ioc a (a + δ)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
      (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hcdf_eq : cdf (gaussianReal 0 1) a =
      ∫ x, (Set.Iic a).indicator (fun _ : ℝ ↦ (1 : ℝ)) x ∂gaussianReal 0 1 := by
    simp [cdf_eq_real]
  have hpt : ∀ x : ℝ,
      steinRamp a δ x - (Set.Iic a).indicator (fun _ : ℝ ↦ (1 : ℝ)) x ≤
        (Set.Ioc a (a + δ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hxa : x ≤ a
    · rw [steinRamp_eq_one_of_le hδ hxa, Set.indicator_of_mem (Set.mem_Iic.mpr hxa), sub_self]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · push Not at hxa
      rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr hxa), sub_zero]
      by_cases hxad : x ≤ a + δ
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hxa, hxad⟩)]
        exact steinRamp_le_one a δ x
      · push Not at hxad
        rw [steinRamp_eq_zero_of_ge hδ hxad.le,
          Set.indicator_of_notMem (fun (hm : x ∈ Set.Ioc a (a + δ)) ↦ not_le_of_gt hxad hm.2)]
  have hdiff_le : (∫ x, steinRamp a δ x ∂gaussianReal 0 1) - cdf (gaussianReal 0 1) a ≤
      (gaussianReal 0 1).real (Set.Ioc a (a + δ)) := by
    simp only [hcdf_eq, ← integral_sub hint_ramp hint_ind,
      ← integral_indicator_one measurableSet_Ioc]
    exact integral_mono (hint_ramp.sub hint_ind) hint_ioc hpt
  have hmeas_ioc : (gaussianReal 0 1).real (Set.Ioc a (a + δ)) =
      ∫ x in Set.Ioc a (a + δ), gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Ioc]
    have hpdf_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioc a (a + δ)) volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    simp_rw [gaussianPDF_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hpdf_int
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
  have hpdf_bound : ∫ x in Set.Ioc a (a + δ), gaussianPDFReal 0 1 x ≤
      δ / Real.sqrt (2 * Real.pi) := by
    have hconst : ∫ _ in Set.Ioc a (a + δ), (Real.sqrt (2 * Real.pi))⁻¹ =
        δ / Real.sqrt (2 * Real.pi) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.toReal_ofReal hδ.le, div_eq_mul_inv]
    rw [← hconst]
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc fun x _ ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact mul_le_of_le_one_right (by positivity) hexp
  linarith

private lemma nonneg_normalSteinSol_of_anti {h : ℝ → ℝ} (hcont : Continuous h)
    (hanti : ∀ x y, x ≤ y → h y ≤ h x) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (x : ℝ) :
    0 ≤ normalSteinSol h x := by
  have hint : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact h1 z)
  rcases le_or_gt 0 (h x - ∫ z, h z ∂gaussianReal 0 1) with hge | hlt
  · rw [normalSteinSol_apply]
    refine mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Iic fun u hu ↦ ?_)
    exact mul_nonneg (by linarith [hanti u x hu]) (Real.exp_pos _).le
  · rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hint]
    have hnonpos : ∫ u in Set.Ioi x, (h u - ∫ z, h z ∂gaussianReal 0 1) *
        Real.exp (-(u ^ 2 / 2)) ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioi fun u hu ↦ ?_
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hanti x u (le_of_lt hu)])
        (Real.exp_pos _).le
    nlinarith [Real.exp_pos (x ^ 2 / 2)]

private lemma abs_deriv_normalSteinSol_le_one_of_anti {h : ℝ → ℝ} (hcont : Continuous h)
    (hanti : ∀ x y, x ≤ y → h y ≤ h x) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (x : ℝ) :
    |deriv (normalSteinSol h) x| ≤ 1 := by
  have hint : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact h1 z)
  have hmean_ge0 : 0 ≤ ∫ z, h z ∂gaussianReal 0 1 := by
    simpa using integral_mono (integrable_const (0 : ℝ)) hint h0
  have hmean_le1 : ∫ z, h z ∂gaussianReal 0 1 ≤ 1 := by
    simpa using integral_mono hint (integrable_const (1 : ℝ)) h1
  have hM : ∀ u, |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ 1 := fun u ↦
    abs_le.mpr ⟨by linarith [h0 u], by linarith [h1 u]⟩
  have hxf_abs : |x * normalSteinSol h x| ≤ 1 :=
    abs_mul_normalSteinSol_le_of_abs_sub_integral_le hcont hM x
  have hode : deriv (normalSteinSol h) x =
      x * normalSteinSol h x + (h x - ∫ z, h z ∂gaussianReal 0 1) := by
    have := normalSteinOp_normalSteinSol hcont hint x
    rw [normalSteinOp_apply] at this
    linarith
  rw [hode]
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) volume := by
    simpa [neg_div, div_eq_inv_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hprod_int :
      Integrable
        (fun u : ℝ ↦ (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))) volume :=
    hexp_int.mono'
      (((hcont.sub continuous_const).mul
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (hM u) (Real.exp_pos _).le).trans_eq (one_mul _))
  set μh : ℝ := ∫ z, h z ∂gaussianReal 0 1
  set d : ℝ := h x - μh
  have hd_le : d ≤ 1 - μh := by dsimp only [d]; linarith [h1 x]
  have hd_ge : -μh ≤ d := by dsimp only [d]; linarith [h0 x]
  rcases le_or_gt x 0 with hx | hx
  · set m : ℝ := (-x) * Real.exp (x ^ 2 / 2) * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2))
    have hm_nn : 0 ≤ m :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hx) (Real.exp_pos _).le)
        (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le)
    have hm_le1 : m ≤ 1 := neg_mul_exp_setIntegral_Iic_exp_neg_half_sq_le_one x
    have htail_ge : d * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2)) ≤
        ∫ u in Set.Iic x, (h u - μh) * Real.exp (-(u ^ 2 / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hexp_int.const_mul _).integrableOn hprod_int.integrableOn
        measurableSet_Iic fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hanti u x hu) _) (Real.exp_pos _).le
    have htail_le : ∫ u in Set.Iic x, (h u - μh) * Real.exp (-(u ^ 2 / 2)) ≤
        (1 - μh) * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hprod_int.integrableOn (hexp_int.const_mul _).integrableOn
        measurableSet_Iic fun u _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (by linarith [h1 u]) (Real.exp_pos _).le
    have hxf_ub : x * normalSteinSol h x ≤ -m * d := by
      rw [normalSteinSol_apply]
      have hmul := mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left htail_ge (Real.exp_pos (x ^ 2 / 2)).le) hx
      linarith [show x * (Real.exp (x ^ 2 / 2) *
          (d * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2)))) = -m * d by dsimp only [m]; ring]
    have hxf_lb : -m * (1 - μh) ≤ x * normalSteinSol h x := by
      rw [normalSteinSol_apply]
      have hmul := mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left htail_le (Real.exp_pos (x ^ 2 / 2)).le) hx
      linarith [show x * (Real.exp (x ^ 2 / 2) *
          ((1 - μh) * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2)))) = -m * (1 - μh) by
        dsimp only [m]; ring]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  · set m : ℝ := x * Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2))
    have hm_nn : 0 ≤ m :=
      mul_nonneg (mul_nonneg hx.le (Real.exp_pos _).le)
        (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
    have hm_le1 : m ≤ 1 := mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one x
    have htail_le : ∫ u in Set.Ioi x, (h u - μh) * Real.exp (-(u ^ 2 / 2)) ≤
        d * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hprod_int.integrableOn (hexp_int.const_mul _).integrableOn
        measurableSet_Ioi fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hanti x u (le_of_lt hu)) _)
        (Real.exp_pos _).le
    have htail_ge : (-μh) * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2)) ≤
        ∫ u in Set.Ioi x, (h u - μh) * Real.exp (-(u ^ 2 / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hexp_int.const_mul _).integrableOn hprod_int.integrableOn
        measurableSet_Ioi fun u _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (by linarith [h0 u]) (Real.exp_pos _).le
    have hxf_lb : -m * d ≤ x * normalSteinSol h x := by
      rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hint]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail_le (Real.exp_pos (x ^ 2 / 2)).le) hx.le
      linarith [show x * -(Real.exp (x ^ 2 / 2) *
          (d * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2)))) = -m * d by dsimp only [m]; ring]
    have hxf_ub : x * normalSteinSol h x ≤ m * μh := by
      rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hint]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail_ge (Real.exp_pos (x ^ 2 / 2)).le) hx.le
      linarith [show x * -(Real.exp (x ^ 2 / 2) *
          ((-μh) * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2)))) = m * μh by dsimp only [m]; ring]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith

private lemma steinRamp_summand_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Unit → Ω → ℝ) (W' W : Ω → ℝ)
    (hW_split : ∀ ω, W ω - Z () ω = W' ω)
    (hindep_j : IndepFun (Z ()) W' P)
    (hmeas : ∀ j : Unit, Measurable (Z j)) (hW'_meas : Measurable W')
    (hmean : ∀ j : Unit, ∫ ω, Z j ω ∂P = 0)
    (h3 : ∀ j : Unit, Integrable (fun ω ↦ |Z j ω| ^ 3) P)
    (hW'_int2 : Integrable (fun ω ↦ W' ω ^ 2) P)
    (hW'_abs_le : ∫ ω, |W' ω| ∂P ≤ 1)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_small : (47 / 5 : ℝ) * γ < 1)
    (hconc : ∀ c d₀ : ℝ, c ≤ d₀ → P.real {ω | c ≤ W' ω ∧ W' ω ≤ d₀} ≤
      (111 / 100 : ℝ) * (d₀ - c) + (354 / 100 : ℝ) * γ)
    (a : ℝ) :
    (∫ ω, ((∫ ω', Z () ω' ^ 2 ∂P) * deriv (normalSteinSol (steinRamp a (3 * γ))) (W ω) -
      Z () ω * normalSteinSol (steinRamp a (3 * γ)) (W ω)) ∂P) ≤
      (393 / 50 : ℝ) * (∫ ω, |Z () ω| ^ 3 ∂P) := by
  let j : Unit := ()
  set δ : ℝ := 3 * γ
  have hδ_pos : 0 < δ := by positivity
  let h : ℝ → ℝ := steinRamp a δ
  have hlip : LipschitzWith ⟨1 / δ, by positivity⟩ h := lipschitzWith_steinRamp a hδ_pos
  have hh_lip : ∀ x y : ℝ, |h x - h y| ≤ (1 / δ) * |x - y| := fun x y ↦ by
    have hdist := hlip.dist_le_mul x y
    exact hdist
  let f := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hlip
  have hf_diff : Differentiable ℝ f := hf_c1.differentiable_one
  have hf_ode : ∀ x : ℝ, deriv f x - x * f x = h x - ∫ u, h u ∂gaussianReal 0 1 :=
    normalSteinOp_normalSteinSol_of_lipschitzWith hlip
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x :=
    nonneg_normalSteinSol_of_anti hlip.continuous
      (fun u v huv ↦ steinRamp_anti a hδ_pos huv)
      (steinRamp_nonneg a δ) (steinRamp_le_one a δ)
  have hf_le_ub : ∀ x : ℝ, f x ≤ 126 / 100 := by
    intro x
    have hb := abs_normalSteinSol_le_of_mem_Icc hlip.continuous
      (fun u ↦ ⟨steinRamp_nonneg a δ u, steinRamp_le_one a δ u⟩) x
    have hsqrt_le : Real.sqrt (Real.pi / 2) ≤ 126 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    linarith [(abs_le.mp hb).2]
  have hf_mid_abs : ∀ x : ℝ, |f x - 63 / 100| ≤ 63 / 100 := fun x ↦
    abs_le.mpr ⟨by linarith [hf_nonneg x], by linarith [hf_le_ub x]⟩
  have hf'_bound : ∀ x : ℝ, |deriv f x| ≤ 1 :=
    abs_deriv_normalSteinSol_le_one_of_anti hlip.continuous
      (fun u v huv ↦ steinRamp_anti a hδ_pos huv)
      (steinRamp_nonneg a δ) (steinRamp_le_one a δ)
  have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ |x - y| := by
    have hL1 : LipschitzWith 1 f := lipschitzWith_of_nnNorm_deriv_le hf_diff fun w ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      exact hf'_bound w
    intro x y
    simpa [Real.dist_eq] using hL1.dist_le_mul x y
  have hW_meas : Measurable W := by
    have hW_eq : W = fun ω ↦ W' ω + Z () ω := funext fun ω ↦ by linarith [hW_split ω]
    rw [hW_eq]
    exact hW'_meas.add (hmeas ())
  have h2 : ∀ j : Unit, Integrable (fun ω ↦ Z j ω ^ 2) P := fun j ↦ by
    simpa [sq_abs] using integrable_abs_pow_of_le (by omega : 2 ≤ 3) (hmeas j).aemeasurable (h3 j)
  have hZ1 : ∀ j : Unit, Integrable (Z j) P := fun j ↦ by
    have habs : Integrable (fun ω ↦ |Z j ω|) P := by
      simpa [pow_one] using
        integrable_abs_pow_of_le (by omega : 1 ≤ 3) (hmeas j).aemeasurable (h3 j)
    exact habs.mono' (hmeas j).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  have hf'W_int : Integrable (fun ω ↦ deriv f (W ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((lipschitzWith_deriv_normalSteinSol hlip).continuous.measurable.comp
        hW_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf'_bound (W ω))
  have hZfW_int : ∀ j : Unit, Integrable (fun ω ↦ Z j ω * f (W ω)) P := fun j ↦ by
    refine ((hZ1 j).norm.const_mul (126 / 100 : ℝ)).mono'
      ((hmeas j).mul (hf_c1.continuous.measurable.comp hW_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (126 / 100 : ℝ), abs_of_nonneg (hf_nonneg (W ω))]
    exact mul_le_mul_of_nonneg_left (hf_le_ub (W ω)) (abs_nonneg _)
  have hrampW_int : Integrable (fun ω ↦ h (W ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hlip.continuous.measurable.comp hW_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (steinRamp_nonneg a δ _)]
        exact steinRamp_le_one a δ _)
  set sj : ℝ := ∫ ω', Z j ω' ^ 2 ∂P
  have hsj_nn : 0 ≤ sj := integral_nonneg fun _ ↦ sq_nonneg _
  have hW'_abs_int : Integrable (fun ω ↦ |W' ω|) P := by
    simpa [pow_one] using integrable_abs_pow_of_le (by omega : 1 ≤ 2) hW'_meas.aemeasurable
      (by simpa [sq_abs] using hW'_int2)
  have hfW'_int : Integrable (fun ω ↦ f (W' ω)) P :=
    (integrable_const (126 / 100 : ℝ)).mono'
      (hf_c1.continuous.measurable.comp hW'_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]; exact hf_le_ub _)
  have hf'W'_int : Integrable (fun ω ↦ deriv f (W' ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((lipschitzWith_deriv_normalSteinSol hlip).continuous.measurable.comp
        hW'_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf'_bound _)
  have hZfW'_zero : ∫ ω, Z j ω * f (W' ω) ∂P = 0 := by
    have hind_f : IndepFun (Z j) (fun ω ↦ f (W' ω)) P :=
      hindep_j.comp measurable_id hf_c1.continuous.measurable
    rw [hind_f.integral_fun_mul_eq_mul_integral (hZ1 j).aestronglyMeasurable
      hfW'_int.aestronglyMeasurable, hmean j, zero_mul]
  have hZ2f'W'_eq : ∫ ω, Z j ω ^ 2 * deriv f (W' ω) ∂P = sj * ∫ ω, deriv f (W' ω) ∂P := by
    have hind_f' : IndepFun (fun ω ↦ Z j ω ^ 2) (fun ω ↦ deriv f (W' ω)) P :=
      hindep_j.comp (measurable_id.pow_const 2)
        (lipschitzWith_deriv_normalSteinSol hlip).continuous.measurable
    exact hind_f'.integral_fun_mul_eq_mul_integral (h2 j).aestronglyMeasurable
      hf'W'_int.aestronglyMeasurable
  have hZ2f'W'_int : Integrable (fun ω ↦ Z j ω ^ 2 * deriv f (W' ω)) P :=
    ((h2 j).const_mul 1).mono'
      (((hmeas j).pow_const 2).mul
        ((lipschitzWith_deriv_normalSteinSol hlip).continuous.measurable.comp
          hW'_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm 1]
        exact mul_le_mul_of_nonneg_left (hf'_bound _) (sq_nonneg _))
  have hZfW'_int : Integrable (fun ω ↦ Z j ω * f (W' ω)) P :=
    ((hZ1 j).norm.const_mul (126 / 100 : ℝ)).mono'
      ((hmeas j).mul (hf_c1.continuous.measurable.comp hW'_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (126 / 100 : ℝ), abs_of_nonneg (hf_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hf_le_ub _) (abs_nonneg _))
  have hftc_pt : ∀ ω,
      Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω) =
      Z j ω ^ 2 * ∫ t in (0 : ℝ)..1,
        (((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)) +
          (h (W' ω + t * Z j ω) - h (W' ω))) := by
    intro ω
    have hW_eq : W ω = W' ω + Z j ω := by linarith [hW_split ω]
    rw [hW_eq]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (W' ω + s * Z j ω))
          (deriv f (W' ω + t * Z j ω) * Z j ω) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ W' ω + s * Z j ω) (Z j ω) t := by
        simpa using ((hasDerivAt_id t).mul_const (Z j ω)).const_add (W' ω)
      exact (hf_diff.differentiableAt.hasDerivAt).comp t h1
    have hcont_d : Continuous (fun s : ℝ ↦ deriv f (W' ω + s * Z j ω) * Z j ω) := by
      have hf'_cont : Continuous (deriv f) := (lipschitzWith_deriv_normalSteinSol hlip).continuous
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_d.intervalIntegrable 0 1)
    rw [one_mul, zero_mul, add_zero, intervalIntegral.integral_mul_const] at hftc
    have hderiv_eq : (∫ t in (0 : ℝ)..1, deriv f (W' ω + t * Z j ω)) - deriv f (W' ω) =
        ∫ t in (0 : ℝ)..1, (((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)) +
          (h (W' ω + t * Z j ω) - h (W' ω))) := by
      have hint_ode : IntervalIntegrable (fun t : ℝ ↦
          ((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)) +
            (h (W' ω + t * Z j ω) - h (W' ω))) volume 0 1 :=
        Continuous.intervalIntegrable
          (by have := hf_c1.continuous; have := hlip.continuous; fun_prop) 0 1
      have hconst_int : deriv f (W' ω) = ∫ _ in (0 : ℝ)..1, deriv f (W' ω) := by simp
      rw [hconst_int, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable
          (by have := (lipschitzWith_deriv_normalSteinSol hlip).continuous; fun_prop) 0 1)
        intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have ho1 := hf_ode (W' ω + t * Z j ω)
      have ho2 := hf_ode (W' ω)
      linarith
    calc Z j ω * (f (W' ω + Z j ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω)
        = Z j ω ^ 2 * ((∫ t in (0 : ℝ)..1, deriv f (W' ω + t * Z j ω)) - deriv f (W' ω)) := by
          rw [← hftc]; ring
      _ = Z j ω ^ 2 * ∫ t in (0 : ℝ)..1,
            (((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)) +
              (h (W' ω + t * Z j ω) - h (W' ω))) := by rw [hderiv_eq]
  have hsplit_main :
      (∫ ω, (sj * deriv f (W ω) - Z j ω * f (W ω)) ∂P) =
      (∫ ω, sj * (deriv f (W ω) - deriv f (W' ω)) ∂P) +
        ∫ ω, -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω)) ∂P := by
    have hsub1 := integral_sub ((hf'W_int.const_mul sj).sub (hZfW_int j))
      ((hf'W'_int.const_mul sj).sub (hZfW'_int.add hZ2f'W'_int))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub1
    have hvanish : (∫ ω, (sj * deriv f (W' ω) -
        (Z j ω * f (W' ω) + Z j ω ^ 2 * deriv f (W' ω))) ∂P) = 0 := by
      rw [integral_sub (hf'W'_int.const_mul sj) (by exact hZfW'_int.add hZ2f'W'_int),
        integral_const_mul, integral_add hZfW'_int hZ2f'W'_int, hZfW'_zero, hZ2f'W'_eq]
      ring
    have hterm1_int : Integrable (fun ω ↦ sj * (deriv f (W ω) - deriv f (W' ω))) P :=
      (hf'W_int.sub hf'W'_int).const_mul _
    have hterm2_int : Integrable
        (fun ω ↦ -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω))) P :=
      (((hZfW_int j).sub hZfW'_int).sub hZ2f'W'_int).neg.congr
        (ae_of_all _ fun ω ↦ by dsimp only [Pi.neg_apply, Pi.sub_apply]; ring)
    have hadd := integral_add hterm1_int hterm2_int
    have hcongr : (fun ω ↦ sj * (deriv f (W ω) - deriv f (W' ω)) +
        -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω))) =
        fun ω ↦ (sj * deriv f (W ω) - Z j ω * f (W ω)) -
          (sj * deriv f (W' ω) - (Z j ω * f (W' ω) + Z j ω ^ 2 * deriv f (W' ω))) := by
      ext ω; ring
    rw [← hadd, hcongr, hsub1, hvanish, sub_zero]
  -- Fubini helper for conditional leave-one-out interval probabilities
  have hfubini_box : ∀ (wfn lo hi : ℝ → ℝ),
      Measurable wfn → (∀ u, 0 ≤ wfn u) → Integrable (fun ω ↦ wfn (Z j ω)) P →
      Measurable lo → Measurable hi → (∀ u, lo u ≤ hi u) →
      Integrable (fun ω ↦ wfn (Z j ω) * (hi (Z j ω) - lo (Z j ω))) P →
      (∫ ω, wfn (Z j ω) * {ω' | lo (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi (Z j ω)}.indicator 1 ω ∂P) ≤
        (111 / 100 : ℝ) * (∫ ω, wfn (Z j ω) * (hi (Z j ω) - lo (Z j ω)) ∂P) +
          (354 / 100 : ℝ) * γ * (∫ ω, wfn (Z j ω) ∂P) := by
    intro wfn lo hi hw_meas hw_nn hw_int hlo_meas hhi_meas hlohi hwd_int
    let μZ : Measure ℝ := P.map (Z j)
    let μW' : Measure ℝ := P.map W'
    have _ : IsProbabilityMeasure μZ := ⟨by
      rw [Measure.map_apply_of_aemeasurable (hmeas j).aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have _ : IsProbabilityMeasure μW' := ⟨by
      rw [Measure.map_apply_of_aemeasurable hW'_meas.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hprod_map : P.map (fun ω ↦ (Z j ω, W' ω)) = μZ.prod μW' :=
      (indepFun_iff_map_prod_eq_prod_map_map
        (hmeas j).aemeasurable hW'_meas.aemeasurable).mp (by simpa [j] using hindep_j)
    let Sbox : Set (ℝ × ℝ) := {p | lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}
    have hSbox_meas : MeasurableSet Sbox :=
      (measurableSet_le (hlo_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hhi_meas.comp measurable_fst))
    let F : ℝ × ℝ → ℝ := fun p ↦ wfn p.1 * Sbox.indicator (fun _ ↦ (1 : ℝ)) p
    have hF_meas : Measurable F :=
      (hw_meas.comp measurable_fst).mul (measurable_const.indicator hSbox_meas)
    have hF_int_prod : Integrable F (μZ.prod μW') := by
      rw [← hprod_map, integrable_map_measure hF_meas.aestronglyMeasurable
        ((hmeas j).prodMk hW'_meas).aemeasurable]
      refine hw_int.mono' (hF_meas.comp ((hmeas j).prodMk hW'_meas)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      dsimp only [F, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn _)]
      by_cases hm : (Z j ω, W' ω) ∈ Sbox <;> simp [hm, hw_nn]
    have hlhs_prod : (∫ ω, wfn (Z j ω) *
        {ω' | lo (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi (Z j ω)}.indicator 1 ω ∂P) =
        ∫ u, wfn u * μW'.real {w | lo u ≤ w ∧ w ≤ hi u} ∂μZ := by
      have hmap_int := integral_map (μ := P) ((hmeas j).prodMk hW'_meas).aemeasurable
        hF_meas.aestronglyMeasurable
      rw [hprod_map] at hmap_int
      have heq_f : (fun ω ↦ F (Z j ω, W' ω)) = fun ω ↦ wfn (Z j ω) *
          {ω' | lo (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi (Z j ω)}.indicator 1 ω := by
        ext ω; dsimp only [F, Sbox]
        by_cases hm : lo (Z j ω) ≤ W' ω ∧ W' ω ≤ hi (Z j ω) <;> simp [hm]
      rw [← heq_f, ← hmap_int, integral_prod F hF_int_prod]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [F]
      rw [integral_const_mul]
      congr 1
      have hslice : (fun w ↦ Sbox.indicator (fun _ ↦ (1 : ℝ)) (u, w)) =
          {w | lo u ≤ w ∧ w ≤ hi u}.indicator (1 : ℝ → ℝ) := by
        ext w; dsimp only [Sbox]; by_cases hm : lo u ≤ w ∧ w ≤ hi u <;> simp [hm]
      rw [hslice, integral_indicator_one]
      exact (measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)
    have hslice_le : ∀ u : ℝ,
        wfn u * μW'.real {w | lo u ≤ w ∧ w ≤ hi u} ≤
          (111 / 100 : ℝ) * (wfn u * (hi u - lo u)) + (354 / 100 : ℝ) * γ * wfn u := by
      intro u
      have hpre : μW'.real {w | lo u ≤ w ∧ w ≤ hi u} =
          P.real {ω | lo u ≤ W' ω ∧ W' ω ≤ hi u} := by
        dsimp only [μW', Measure.real]
        rw [Measure.map_apply hW'_meas]
        · rfl
        · exact (measurableSet_le measurable_const measurable_id).inter
            (measurableSet_le measurable_id measurable_const)
      rw [hpre]
      have hconc_u := hconc (lo u) (hi u) (hlohi u)
      have hmul := mul_le_mul_of_nonneg_left hconc_u (hw_nn u)
      linarith [show wfn u * ((111 / 100 : ℝ) * (hi u - lo u) + (354 / 100 : ℝ) * γ) =
        (111 / 100 : ℝ) * (wfn u * (hi u - lo u)) + (354 / 100 : ℝ) * γ * wfn u by ring]
    have hw_int_μZ : Integrable wfn μZ :=
      (integrable_map_measure hw_meas.aestronglyMeasurable (hmeas j).aemeasurable).mpr hw_int
    have hwd_int_μZ : Integrable (fun u ↦ wfn u * (hi u - lo u)) μZ :=
      (integrable_map_measure (hw_meas.mul (hhi_meas.sub hlo_meas)).aestronglyMeasurable
        (hmeas j).aemeasurable).mpr hwd_int
    have hslice_meas : Measurable (fun u : ℝ ↦ wfn u * μW'.real {w | lo u ≤ w ∧ w ≤ hi u}) := by
      have h1 : Measurable (fun x : ℝ ↦ ∫ y : ℝ, F (x, y) ∂μW') :=
        hF_meas.stronglyMeasurable.integral_prod_right' (ν := μW').measurable
      have heq : (fun u : ℝ ↦ wfn u * μW'.real {w | lo u ≤ w ∧ w ≤ hi u}) =
          fun x : ℝ ↦ ∫ y : ℝ, F (x, y) ∂μW' := by
        ext u
        dsimp only [F]
        rw [integral_const_mul]
        congr 1
        have hslice : (fun w ↦ Sbox.indicator (fun _ ↦ (1 : ℝ)) (u, w)) =
            {w | lo u ≤ w ∧ w ≤ hi u}.indicator (1 : ℝ → ℝ) := by
          ext w; dsimp only [Sbox]; by_cases hm : lo u ≤ w ∧ w ≤ hi u <;> simp [hm]
        rw [hslice, integral_indicator_one]
        exact (measurableSet_le measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const)
      rw [heq]
      exact h1
    have hslice_int : Integrable (fun u : ℝ ↦ wfn u * μW'.real {w | lo u ≤ w ∧ w ≤ hi u}) μZ := by
      refine ((hwd_int_μZ.const_mul (111 / 100 : ℝ)).add
        (hw_int_μZ.const_mul ((354 / 100 : ℝ) * γ))).mono' hslice_meas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn u) measureReal_nonneg)]
      exact hslice_le u
    have hrhs_prod :
        (111 / 100 : ℝ) * (∫ ω, wfn (Z j ω) * (hi (Z j ω) - lo (Z j ω)) ∂P) +
          (354 / 100 : ℝ) * γ * (∫ ω, wfn (Z j ω) ∂P) =
        ∫ u, ((111 / 100 : ℝ) * (wfn u * (hi u - lo u)) + (354 / 100 : ℝ) * γ * wfn u) ∂μZ := by
      have hm1 : AEStronglyMeasurable (fun u : ℝ ↦ wfn u * (hi u - lo u)) (Measure.map (Z j) P) :=
        (hw_meas.mul (hhi_meas.sub hlo_meas)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable wfn (Measure.map (Z j) P) := hw_meas.aestronglyMeasurable
      rw [integral_add (hwd_int_μZ.const_mul _) (hw_int_μZ.const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [μZ]
      rw [integral_map (hmeas j).aemeasurable hm1, integral_map (hmeas j).aemeasurable hm2]
    rw [hlhs_prod, hrhs_prod]
    exact integral_mono hslice_int
      ((hwd_int_μZ.const_mul _).add (hw_int_μZ.const_mul _)) hslice_le
  -- Bound on first term: `∫ ω, sj * (deriv f (W ω) - deriv f (W' ω)) ∂P`
  have hterm1_bound :
      (∫ ω, sj * (deriv f (W ω) - deriv f (W' ω)) ∂P) ≤
        (503 / 100 : ℝ) * (∫ ω, |Z j ω| ^ 3 ∂P) := by
    have hwf_part :
        ∫ ω, (W ω * f (W ω) - W' ω * f (W' ω)) ∂P ≤
          (163 / 100 : ℝ) * ∫ ω, |Z j ω| ∂P := by
      have hind_abs : Integrable (fun ω ↦ |Z j ω| * |W' ω|) P :=
        (hindep_j.comp continuous_abs.measurable continuous_abs.measurable).integrable_mul
          (hZ1 j).norm hW'_abs_int
      have hrem_dom : Integrable (fun ω ↦ (63 / 100 : ℝ) * |Z j ω| + |Z j ω| * |W' ω|) P :=
        ((by simpa [Real.norm_eq_abs] using (hZ1 j).norm : Integrable (fun ω ↦ |Z j ω|) P).const_mul
          _).add hind_abs
      have hrem_int : Integrable
          (fun ω ↦ Z j ω * (f (W ω) - 63 / 100) + W' ω * (f (W ω) - f (W' ω))) P := by
        refine hrem_dom.mono'
          (((hmeas j).mul ((hf_c1.continuous.measurable.comp hW_meas).sub measurable_const)).add
            (hW'_meas.mul ((hf_c1.continuous.measurable.comp hW_meas).sub
              (hf_c1.continuous.measurable.comp hW'_meas)))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        have h1 : |Z j ω * (f (W ω) - 63 / 100)| ≤ (63 / 100 : ℝ) * |Z j ω| := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf_mid_abs _) (abs_nonneg _)
        have h2' : |W' ω * (f (W ω) - f (W' ω))| ≤ |Z j ω| * |W' ω| := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hf_lip (W ω) (W' ω)).trans_eq (by congr 1; dsimp [j]; linarith [hW_split ω]))
            (abs_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add h1 h2')
      have hdecomp_int :
          ∫ ω, (W ω * f (W ω) - W' ω * f (W' ω)) ∂P =
          (∫ ω, Z j ω * (63 / 100 : ℝ) ∂P) +
            ∫ ω, (Z j ω * (f (W ω) - 63 / 100) + W' ω * (f (W ω) - f (W' ω))) ∂P := by
        have hpt : (fun ω ↦ W ω * f (W ω) - W' ω * f (W' ω)) =
            fun ω ↦ Z j ω * (63 / 100 : ℝ) +
              (Z j ω * (f (W ω) - 63 / 100) + W' ω * (f (W ω) - f (W' ω))) := by
          ext ω
          have hW_eq : W ω = W' ω + Z j ω := by linarith [hW_split ω]
          rw [hW_eq]; ring
        rw [hpt, integral_add ((hZ1 j).mul_const _) hrem_int]
      have hmono := integral_mono hrem_int hrem_dom fun ω ↦ by
        have h1 : Z j ω * (f (W ω) - 63 / 100) ≤ (63 / 100 : ℝ) * |Z j ω| :=
          (le_abs_self _).trans (by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hf_mid_abs _) (abs_nonneg _))
        have h2' : W' ω * (f (W ω) - f (W' ω)) ≤ |Z j ω| * |W' ω| :=
          (le_abs_self _).trans (by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((hf_lip (W ω) (W' ω)).trans_eq (by congr 1; dsimp [j]; linarith [hW_split ω]))
              (abs_nonneg _))
        exact add_le_add h1 h2'
      have hind_prod : ∫ ω, |Z j ω| * |W' ω| ∂P = (∫ ω, |Z j ω| ∂P) * ∫ ω, |W' ω| ∂P :=
        (hindep_j.comp continuous_abs.measurable
          continuous_abs.measurable).integral_fun_mul_eq_mul_integral
          (hZ1 j).norm.aestronglyMeasurable hW'_abs_int.aestronglyMeasurable
      have habs_int : Integrable (fun ω ↦ |Z j ω|) P := by
        simpa [Real.norm_eq_abs] using (hZ1 j).norm
      have hmono' :
          ∫ (x : Ω), Z j x * (f (W x) - 63 / 100) + W' x * (f (W x) - f (W' x)) ∂P ≤
            (63 / 100 : ℝ) * (∫ ω, |Z j ω| ∂P) + (∫ ω, |Z j ω| ∂P) * ∫ ω, |W' ω| ∂P :=
        hmono.trans_eq (by
          rw [integral_add (habs_int.const_mul _) hind_abs, integral_const_mul, hind_prod])
      have habs_nn : 0 ≤ ∫ ω, |Z j ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
      have hprod_le : (∫ ω, |Z j ω| ∂P) * ∫ ω, |W' ω| ∂P ≤ ∫ ω, |Z j ω| ∂P := by
        simpa using mul_le_mul_of_nonneg_left hW'_abs_le habs_nn
      calc ∫ ω, (W ω * f (W ω) - W' ω * f (W' ω)) ∂P
          = ∫ ω, (Z j ω * (f (W ω) - 63 / 100) + W' ω * (f (W ω) - f (W' ω))) ∂P := by
            rw [hdecomp_int, integral_mul_const, hmean j, zero_mul, zero_add]
        _ ≤ (63 / 100 : ℝ) * (∫ ω, |Z j ω| ∂P) + (∫ ω, |Z j ω| ∂P) * ∫ ω, |W' ω| ∂P := hmono'
        _ ≤ (63 / 100 : ℝ) * (∫ ω, |Z j ω| ∂P) + ∫ ω, |Z j ω| ∂P := add_le_add_right hprod_le _
        _ = (163 / 100 : ℝ) * ∫ ω, |Z j ω| ∂P := by ring
    have hh_part :
        ∫ ω, (h (W ω) - h (W' ω)) ∂P ≤ (340 / 100 : ℝ) * ∫ ω, |Z j ω| ∂P := by
      let wfn₁ : ℝ → ℝ := fun u ↦ if u < 0 then min 1 (-u / δ) else 0
      let lo₁ : ℝ → ℝ := fun _ ↦ a
      let hi₁ : ℝ → ℝ := fun u ↦ a + δ + max 0 (-u)
      have hw1_meas : Measurable wfn₁ :=
        Measurable.ite (measurableSet_Iio)
          (measurable_const.min (measurable_id.neg.div_const δ)) measurable_const
      have hw1_nn : ∀ u, 0 ≤ wfn₁ u := fun u ↦ by
        dsimp only [wfn₁]; split_ifs with hu
        · exact le_min zero_le_one (div_nonneg (by linarith) hδ_pos.le)
        · exact le_rfl
      have hw1_le_div : ∀ u, wfn₁ u ≤ |u| / δ := fun u ↦ by
        dsimp only [wfn₁]; split_ifs with hu
        · rw [abs_of_neg hu]; exact min_le_right _ _
        · exact div_nonneg (abs_nonneg _) hδ_pos.le
      have hw1_width : ∀ u, wfn₁ u * (hi₁ u - lo₁ u) ≤ 2 * |u| := fun u ↦ by
        dsimp only [wfn₁, lo₁, hi₁]
        split_ifs with hu
        · rw [abs_of_neg hu, max_eq_right (by linarith : 0 ≤ -u)]
          have hsub : a + δ + -u - a = δ + -u := by ring
          rw [hsub]
          rcases le_total (-u) δ with hle | hge
          · have hmin : min 1 (-u / δ) = -u / δ := min_eq_right ((div_le_one hδ_pos).mpr hle)
            rw [hmin]
            calc (-u / δ) * (δ + -u) ≤ (-u / δ) * (2 * δ) :=
                  mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hδ_pos.le)
              _ = 2 * -u := by field_simp [hδ_pos.ne']
          · have hmin : min 1 (-u / δ) = 1 := min_eq_left ((one_le_div hδ_pos).mpr hge)
            rw [hmin]; linarith
        · simp [abs_nonneg]
      have hw1_int : Integrable (fun ω ↦ wfn₁ (Z j ω)) P :=
        ((hZ1 j).norm.div_const δ).mono' (hw1_meas.comp (hmeas j)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hw1_nn _)]; exact hw1_le_div _)
      have hwd1_int : Integrable (fun ω ↦ wfn₁ (Z j ω) * (hi₁ (Z j ω) - lo₁ (Z j ω))) P :=
        ((hZ1 j).norm.const_mul 2).mono'
          ((hw1_meas.comp (hmeas j)).mul
            ((measurable_const.add (measurable_const.max (hmeas j).neg)).sub
              measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw1_nn _)
              (by dsimp [lo₁, hi₁]; linarith [le_max_left (0 : ℝ) (-Z j ω)]))]
            exact hw1_width _)
      have hrampW'_int : Integrable (fun ω ↦ h (W' ω)) P :=
        (integrable_const (1 : ℝ)).mono'
          (hlip.continuous.measurable.comp hW'_meas).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (steinRamp_nonneg a δ _)]
            exact steinRamp_le_one a δ _)
      have hbox1_int : Integrable (fun ω ↦
          wfn₁ (Z j ω) * {ω' | lo₁ (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi₁ (Z j ω)}.indicator 1 ω) P := by
        refine hw1_int.mono'
          ((hw1_meas.comp (hmeas j)).mul ((measurable_const (a := (1 : ℝ))).indicator
            ((measurableSet_le measurable_const hW'_meas).inter
              (measurableSet_le hW'_meas
                (measurable_const.add (measurable_const.max (hmeas j).neg)))))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw1_nn _)]
        by_cases hm : lo₁ (Z j ω) ≤ W' ω ∧ W' ω ≤ hi₁ (Z j ω) <;> simp [hm, hw1_nn]
      have hpt_h : ∀ ω, h (W ω) - h (W' ω) ≤
          wfn₁ (Z j ω) * {ω' | lo₁ (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi₁ (Z j ω)}.indicator 1 ω := by
        intro ω
        have hW_eq : W ω = W' ω + Z j ω := by linarith [hW_split ω]
        rw [hW_eq]
        by_cases hZneg : Z j ω < 0
        · have hlip_diff : h (W' ω + Z j ω) - h (W' ω) ≤ min 1 (-Z j ω / δ) := by
            refine le_min
              (by linarith [steinRamp_le_one a δ (W' ω + Z j ω), steinRamp_nonneg a δ (W' ω)]) ?_
            have habs := hh_lip (W' ω + Z j ω) (W' ω)
            have hdiff_eq : |(W' ω + Z j ω) - W' ω| = -Z j ω := by
              rw [add_sub_cancel_left, abs_of_neg hZneg]
            rw [hdiff_eq] at habs
            exact (le_abs_self _).trans (habs.trans_eq (by ring))
          by_cases hW_lo : W' ω < a
          · have h1 : h (W' ω + Z j ω) = 1 := steinRamp_eq_one_of_le hδ_pos (by linarith)
            have h2' : h (W' ω) = 1 := steinRamp_eq_one_of_le hδ_pos hW_lo.le
            rw [h1, h2', sub_self]
            exact mul_nonneg (hw1_nn _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          · push Not at hW_lo
            by_cases hW_hi : a + δ - Z j ω < W' ω
            · have h1 : h (W' ω + Z j ω) = 0 := steinRamp_eq_zero_of_ge hδ_pos (by linarith)
              have h2' : h (W' ω) = 0 := steinRamp_eq_zero_of_ge hδ_pos (by linarith)
              rw [h1, h2', sub_self]
              exact mul_nonneg (hw1_nn _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            · push Not at hW_hi
              have hmem : ω ∈ {ω' | lo₁ (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi₁ (Z j ω)} := by
                dsimp only [Set.mem_ofPred_eq, lo₁, hi₁]
                rw [max_eq_right (by linarith : 0 ≤ -Z j ω)]
                exact ⟨hW_lo, by linarith⟩
              rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
              dsimp only [wfn₁]
              simp only [hZneg, ↓reduceIte]
              exact hlip_diff
        · push Not at hZneg
          have hanti_le : h (W' ω + Z j ω) - h (W' ω) ≤ 0 :=
            sub_nonpos.mpr (steinRamp_anti a hδ_pos (by linarith))
          exact hanti_le.trans
            (mul_nonneg (hw1_nn _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      have hbox1 := hfubini_box wfn₁ lo₁ hi₁ hw1_meas hw1_nn hw1_int
        measurable_const (measurable_const.add (measurable_const.max measurable_id.neg))
        (fun u ↦ by dsimp [lo₁, hi₁]; linarith [le_max_left (0 : ℝ) (-u)]) hwd1_int
      have hw1_int_le : ∫ ω, wfn₁ (Z j ω) ∂P ≤ (∫ ω, |Z j ω| ∂P) / δ := by
        rw [← integral_div]
        exact integral_mono hw1_int ((hZ1 j).norm.div_const δ) fun ω ↦ hw1_le_div _
      have hwd1_int_le : ∫ ω, wfn₁ (Z j ω) * (hi₁ (Z j ω) - lo₁ (Z j ω)) ∂P ≤
          2 * ∫ ω, |Z j ω| ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hwd1_int ((hZ1 j).norm.const_mul 2) fun ω ↦ hw1_width _
      have hcancel_γ : (354 / 100 : ℝ) * γ * ((∫ ω, |Z j ω| ∂P) / δ) =
          (118 / 100 : ℝ) * ∫ ω, |Z j ω| ∂P := by
        dsimp only [δ]; field_simp [hγ_pos.ne']; ring
      calc ∫ ω, (h (W ω) - h (W' ω)) ∂P
          ≤ ∫ ω, wfn₁ (Z j ω) * {ω' | lo₁ (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi₁ (Z j ω)}.indicator 1 ω ∂P :=
            integral_mono (hrampW_int.sub hrampW'_int) hbox1_int hpt_h
        _ ≤ (111 / 100 : ℝ) * (∫ ω, wfn₁ (Z j ω) * (hi₁ (Z j ω) - lo₁ (Z j ω)) ∂P) +
              (354 / 100 : ℝ) * γ * (∫ ω, wfn₁ (Z j ω) ∂P) := hbox1
        _ ≤ (111 / 100 : ℝ) * (2 * ∫ ω, |Z j ω| ∂P) +
              (354 / 100 : ℝ) * γ * ((∫ ω, |Z j ω| ∂P) / δ) := by
            gcongr
        _ = (340 / 100 : ℝ) * ∫ ω, |Z j ω| ∂P := by linarith
    have hderiv_diff_int :
        ∫ ω, (deriv f (W ω) - deriv f (W' ω)) ∂P =
        (∫ ω, (W ω * f (W ω) - W' ω * f (W' ω)) ∂P) + ∫ ω, (h (W ω) - h (W' ω)) ∂P := by
      have hpt_d : (fun ω ↦ deriv f (W ω) - deriv f (W' ω)) =
          fun ω ↦ (W ω * f (W ω) - W' ω * f (W' ω)) + (h (W ω) - h (W' ω)) := by
        ext ω; have := hf_ode (W ω); have := hf_ode (W' ω); linarith
      have hrampW'_int : Integrable (fun ω ↦ h (W' ω)) P :=
        (integrable_const (1 : ℝ)).mono'
          (hlip.continuous.measurable.comp hW'_meas).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (steinRamp_nonneg a δ (W' ω))]
            exact steinRamp_le_one a δ (W' ω))
      have hwf_int : Integrable (fun ω ↦ W ω * f (W ω) - W' ω * f (W' ω)) P := by
        have hpt_w : (fun ω ↦ W ω * f (W ω) - W' ω * f (W' ω)) =
            fun ω ↦ (deriv f (W ω) - deriv f (W' ω)) - (h (W ω) - h (W' ω)) := by
          ext ω; have hpt_w_eq := congrFun hpt_d ω; linear_combination -hpt_w_eq
        rw [hpt_w]; exact (hf'W_int.sub hf'W'_int).sub (hrampW_int.sub hrampW'_int)
      rw [hpt_d]
      exact integral_add hwf_int (hrampW_int.sub hrampW'_int)
    rw [integral_const_mul, hderiv_diff_int]
    have hlyap := integral_abs_mul_integral_sq_le_integral_abs_cube (hmeas j).aemeasurable (h3 j)
    change (∫ ω, |Z j ω| ∂P) * sj ≤ ∫ ω, |Z j ω| ^ 3 ∂P at hlyap
    nlinarith
  -- Bound on second term: `∫ ω, -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω)) ∂P`
  have hterm2_bound :
      (∫ ω, -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω)) ∂P) ≤
        (566 / 200 : ℝ) * (∫ ω, |Z j ω| ^ 3 ∂P) := by
    have hpt_neg : ∀ ω,
        -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω)) =
        Z j ω ^ 2 * ∫ t in (0 : ℝ)..1,
          (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)) +
            (h (W' ω) - h (W' ω + t * Z j ω))) := by
      intro ω
      rw [hftc_pt ω, ← mul_neg, ← intervalIntegral.integral_neg]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hpart_a : ∀ ω,
        Z j ω ^ 2 * ∫ t in (0 : ℝ)..1,
          (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω))) ≤
        (1 / 2 : ℝ) * (|Z j ω| ^ 3 * ((126 / 100 : ℝ) + |W' ω|)) := by
      intro ω
      have hint1 : IntervalIntegrable (fun t : ℝ ↦
          -((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω))) volume 0 1 :=
        Continuous.intervalIntegrable (by have := hf_c1.continuous; fun_prop) 0 1
      have hint2 : IntervalIntegrable (fun t : ℝ ↦
          t * (|Z j ω| * ((126 / 100 : ℝ) + |W' ω|))) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hmono_t := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ by
        have hdecomp : -((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)) =
            -(t * Z j ω) * f (W' ω + t * Z j ω) -
              W' ω * (f (W' ω + t * Z j ω) - f (W' ω)) := by ring
        rw [hdecomp]
        have h1 : -(t * Z j ω) * f (W' ω + t * Z j ω) ≤ t * |Z j ω| * (126 / 100 : ℝ) := by
          calc -(t * Z j ω) * f (W' ω + t * Z j ω)
              ≤ |-(t * Z j ω) * f (W' ω + t * Z j ω)| := le_abs_self _
            _ = t * |Z j ω| * |f (W' ω + t * Z j ω)| := by
                rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg ht.1]
            _ ≤ t * |Z j ω| * (126 / 100 : ℝ) := by
                rw [abs_of_nonneg (hf_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hf_le_ub _) (mul_nonneg ht.1 (abs_nonneg _))
        have h2' : -W' ω * (f (W' ω + t * Z j ω) - f (W' ω)) ≤ t * |Z j ω| * |W' ω| := by
          calc -W' ω * (f (W' ω + t * Z j ω) - f (W' ω))
              ≤ |-W' ω * (f (W' ω + t * Z j ω) - f (W' ω))| := le_abs_self _
            _ = |W' ω| * |f (W' ω + t * Z j ω) - f (W' ω)| := by rw [abs_mul, abs_neg]
            _ ≤ |W' ω| * |(W' ω + t * Z j ω) - W' ω| :=
                mul_le_mul_of_nonneg_left (hf_lip _ _) (abs_nonneg _)
            _ = t * |Z j ω| * |W' ω| := by
                rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]; ring
        linarith
      rw [intervalIntegral.integral_mul_const, integral_id] at hmono_t
      have hhalf : ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hmono_t
      have hcube : Z j ω ^ 2 * |Z j ω| = |Z j ω| ^ 3 := by
        rw [← sq_abs (Z j ω)]; ring
      calc Z j ω ^ 2 * ∫ t in (0 : ℝ)..1,
            (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)))
          ≤ Z j ω ^ 2 * ((1 / 2 : ℝ) * (|Z j ω| * ((126 / 100 : ℝ) + |W' ω|))) :=
            mul_le_mul_of_nonneg_left hmono_t (sq_nonneg _)
        _ = (1 / 2 : ℝ) * (|Z j ω| ^ 3 * ((126 / 100 : ℝ) + |W' ω|)) := by
            rw [← hcube]; ring
    have hpart_b_pt : ∀ ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Z j ω ^ 2 * (h (W' ω) - h (W' ω + t * Z j ω)) ≤
        (if 0 < Z j ω then Z j ω ^ 2 * min 1 (t * Z j ω / δ) else 0) *
          {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ}.indicator 1 ω := by
      intro ω t ht
      by_cases hZpos : 0 < Z j ω
      · simp only [hZpos, ↓reduceIte]
        have hlip_diff : h (W' ω) - h (W' ω + t * Z j ω) ≤ min 1 (t * Z j ω / δ) := by
          refine le_min
            (by linarith [steinRamp_le_one a δ (W' ω), steinRamp_nonneg a δ (W' ω + t * Z j ω)]) ?_
          have habs := hh_lip (W' ω) (W' ω + t * Z j ω)
          have hdiff_eq : |W' ω - (W' ω + t * Z j ω)| = t * Z j ω := by
            have : W' ω - (W' ω + t * Z j ω) = -(t * Z j ω) := by ring
            rw [this, abs_neg, abs_of_nonneg (mul_nonneg ht.1 hZpos.le)]
          rw [hdiff_eq] at habs
          exact (le_abs_self _).trans (habs.trans_eq (by ring))
        by_cases hW_lo : W' ω < a - t * Z j ω
        · have h1 : h (W' ω) = 1 := steinRamp_eq_one_of_le hδ_pos (by nlinarith [ht.1, hZpos])
          have h2' : h (W' ω + t * Z j ω) = 1 := steinRamp_eq_one_of_le hδ_pos (by linarith)
          rw [h1, h2', sub_self, mul_zero]
          exact mul_nonneg (mul_nonneg (sq_nonneg _)
            (le_min zero_le_one (div_nonneg (mul_nonneg ht.1 hZpos.le) hδ_pos.le)))
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        · push Not at hW_lo
          by_cases hW_hi : a + δ < W' ω
          · have h1 : h (W' ω) = 0 := steinRamp_eq_zero_of_ge hδ_pos hW_hi.le
            have h2' : h (W' ω + t * Z j ω) = 0 :=
              steinRamp_eq_zero_of_ge hδ_pos (by nlinarith [ht.1, hZpos])
            rw [h1, h2', sub_self, mul_zero]
            exact mul_nonneg (mul_nonneg (sq_nonneg _)
              (le_min zero_le_one (div_nonneg (mul_nonneg ht.1 hZpos.le) hδ_pos.le)))
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          · push Not at hW_hi
            have hmem : ω ∈ {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ} := by
              dsimp only [Set.mem_ofPred_eq]
              rw [max_eq_right hZpos.le]
              exact ⟨hW_lo, hW_hi⟩
            rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
            exact mul_le_mul_of_nonneg_left hlip_diff (sq_nonneg _)
      · push Not at hZpos
        simp only [not_lt.mpr hZpos, ↓reduceIte, zero_mul]
        have hanti_le : h (W' ω) - h (W' ω + t * Z j ω) ≤ 0 :=
          sub_nonpos.mpr (steinRamp_anti a hδ_pos (by nlinarith [ht.1]))
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hanti_le
    -- Integrate over `t ∈ [0, 1]` first for each `ω`
    have hpart_b_ω : ∀ ω,
        Z j ω ^ 2 * ∫ t in (0 : ℝ)..1, (h (W' ω) - h (W' ω + t * Z j ω)) ≤
        ∫ t in (0 : ℝ)..1, (if 0 < Z j ω then Z j ω ^ 2 * min 1 (t * Z j ω / δ) else 0) *
          {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ}.indicator 1 ω := by
      intro ω
      rw [← intervalIntegral.integral_const_mul]
      have hint_lhs : IntervalIntegrable (fun t : ℝ ↦
          Z j ω ^ 2 * (h (W' ω) - h (W' ω + t * Z j ω))) volume 0 1 :=
        Continuous.intervalIntegrable (by have := hlip.continuous; fun_prop) 0 1
      have hint_rhs : IntervalIntegrable (fun t : ℝ ↦
          (if 0 < Z j ω then Z j ω ^ 2 * min 1 (t * Z j ω / δ) else 0) *
            {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ}.indicator 1 ω) volume 0 1 := by
        by_cases hZpos : 0 < Z j ω
        · simp only [hZpos, ↓reduceIte]
          by_cases hW_hi : a + δ < W' ω
          · have hzero : (fun t : ℝ ↦ Z j ω ^ 2 * min 1 (t * Z j ω / δ) *
                {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ}.indicator 1 ω) =
                fun _ ↦ 0 := by
              ext t; simp [not_le_of_gt hW_hi]
            rw [hzero]; exact intervalIntegrable_const
          · push Not at hW_hi
            have hstep : (fun t : ℝ ↦ Z j ω ^ 2 * min 1 (t * Z j ω / δ) *
                {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ}.indicator 1 ω) =
                (Set.Ici ((a - W' ω) / Z j ω)).indicator
                  (fun t : ℝ ↦ Z j ω ^ 2 * min 1 (t * Z j ω / δ)) := by
              ext t
              have hiff : (a - t * max 0 (Z j ω) ≤ W' ω ∧ W' ω ≤ a + δ) ↔
                  (a - W' ω) / Z j ω ≤ t := by
                rw [max_eq_right hZpos.le, div_le_iff₀ hZpos]
                exact ⟨fun h' ↦ by linarith [h'.1], fun h' ↦ ⟨by linarith, hW_hi⟩⟩
              by_cases ht_ge : (a - W' ω) / Z j ω ≤ t
              · have hmem : ω ∈ {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ} :=
                  hiff.mpr ht_ge
                rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
                  Set.indicator_of_mem (show t ∈ Set.Ici ((a - W' ω) / Z j ω) from ht_ge)]
              · have hnot : ω ∉ {ω' | a - t * max 0 (Z j ω) ≤ W' ω' ∧ W' ω' ≤ a + δ} :=
                  fun h' ↦ ht_ge (hiff.mp h')
                rw [Set.indicator_of_notMem hnot, mul_zero,
                  Set.indicator_of_notMem (show t ∉ Set.Ici ((a - W' ω) / Z j ω) from ht_ge)]
            rw [hstep]
            have hcont_t : Continuous (fun t : ℝ ↦ Z j ω ^ 2 * min 1 (t * Z j ω / δ)) := by fun_prop
            exact ⟨hcont_t.integrableOn_Ioc.indicator measurableSet_Ici,
              hcont_t.integrableOn_Ioc.indicator measurableSet_Ici⟩
        · simp only [hZpos, ↓reduceIte, zero_mul]; exact intervalIntegrable_const
      exact intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs (hpart_b_pt ω)
    -- Fubini over `(ω, t) ∈ P × volume.restrict (Ioc 0 1)` for the `t`-dependent indicator integral
    let μT : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have _ : IsProbabilityMeasure μT := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
    have hae_T : ∀ᵐ q : Ω × ℝ ∂(P.prod μT), q.2 ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [ae_iff]
      refine measure_mono_null (fun q (hq : q.2 ∉ Set.Ioc (0 : ℝ) 1) ↦
        Set.mk_mem_prod (Set.mem_univ q.1) (Set.mem_compl hq)) ?_
      rw [Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioc,
        Set.compl_inter_self, measure_empty, mul_zero]
    let G : Ω × ℝ → ℝ := fun q ↦
      (if 0 < Z j q.1 then Z j q.1 ^ 2 * min 1 (q.2 * Z j q.1 / δ) else 0) *
        {ω' | a - q.2 * max 0 (Z j q.1) ≤ W' ω' ∧ W' ω' ≤ a + δ}.indicator 1 q.1
    have hG_meas : Measurable G := by
      have hS_meas : MeasurableSet
          {q : Ω × ℝ | a - q.2 * max 0 (Z j q.1) ≤ W' q.1 ∧ W' q.1 ≤ a + δ} :=
        (measurableSet_le (measurable_const.sub (measurable_snd.mul
          (measurable_const.max ((hmeas j).comp measurable_fst))))
          (hW'_meas.comp measurable_fst)).inter
          (measurableSet_le (hW'_meas.comp measurable_fst) measurable_const)
      have hind_eq : (fun q : Ω × ℝ ↦
          {ω' | a - q.2 * max 0 (Z j q.1) ≤ W' ω' ∧ W' ω' ≤ a + δ}.indicator (1 : Ω → ℝ) q.1) =
          {q : Ω × ℝ | a - q.2 * max 0 (Z j q.1) ≤ W' q.1 ∧ W' q.1 ≤ a + δ}.indicator 1 := by
        ext q
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      have hG_eq : G = fun q : Ω × ℝ ↦
          (if 0 < Z j q.1 then Z j q.1 ^ 2 * min 1 (q.2 * Z j q.1 / δ) else 0) *
            {q : Ω × ℝ | a - q.2 * max 0 (Z j q.1) ≤ W' q.1 ∧ W' q.1 ≤ a + δ}.indicator 1 q := by
        ext q; dsimp only [G]; exact congrArg _ (congrFun hind_eq q)
      rw [hG_eq]
      exact (Measurable.ite (measurableSet_lt measurable_const ((hmeas j).comp measurable_fst))
        (((hmeas j).comp measurable_fst).pow_const 2 |>.mul
          (measurable_const.min ((measurable_snd.mul ((hmeas j).comp measurable_fst)).div_const δ)))
        measurable_const).mul (measurable_const.indicator hS_meas)
    have hG_int : Integrable G (P.prod μT) := by
      have hdom_prod : Integrable (fun q : Ω × ℝ ↦ Z j q.1 ^ 2) (P.prod μT) :=
        (h2 j).comp_fst μT
      refine hdom_prod.mono' hG_meas.aestronglyMeasurable ?_
      filter_upwards [hae_T] with q hqT
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul]
      have h1_nn : 0 ≤ (if 0 < Z j q.1 then Z j q.1 ^ 2 * min 1 (q.2 * Z j q.1 / δ) else 0) := by
        split_ifs with hz
        · exact mul_nonneg (sq_nonneg _)
            (le_min zero_le_one (div_nonneg (mul_nonneg hqT.1.le hz.le) hδ_pos.le))
        · exact le_rfl
      have h1_le : (if 0 < Z j q.1 then Z j q.1 ^ 2 * min 1 (q.2 * Z j q.1 / δ) else 0) ≤
          Z j q.1 ^ 2 := by
        split_ifs with hz
        · exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)
        · exact sq_nonneg _
      rw [abs_of_nonneg h1_nn]
      by_cases hm : a ≤ W' q.1 + q.2 * max 0 (Z j q.1) ∧ W' q.1 ≤ a + δ
      · have hmem : q.1 ∈ {ω' | a - q.2 * max 0 (Z j q.1) ≤ W' ω' ∧ W' ω' ≤ a + δ} :=
          ⟨sub_le_iff_le_add.mpr hm.1, hm.2⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply, abs_one, mul_one]
        exact h1_le
      · have hnot : q.1 ∉ {ω' | a - q.2 * max 0 (Z j q.1) ≤ W' ω' ∧ W' ω' ≤ a + δ} :=
          fun h' ↦ hm ⟨sub_le_iff_le_add.mp h'.1, h'.2⟩
        rw [Set.indicator_of_notMem hnot, abs_zero, mul_zero]
        exact sq_nonneg _
    have hG_fubini :
        (∫ ω, (∫ t in (0 : ℝ)..1, G (ω, t)) ∂P) =
        ∫ t in (0 : ℝ)..1, (∫ ω, G (ω, t) ∂P) := by
      have hprod_eq := integral_prod_symm G hG_int
      have h1 : (∫ ω, (∫ t, G (ω, t) ∂μT) ∂P) = ∫ ω, (∫ t in (0 : ℝ)..1, G (ω, t)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; rw [intervalIntegral.integral_of_le zero_le_one]
      have h2' : (∫ t, (∫ ω, G (ω, t) ∂P) ∂μT) = ∫ t in (0 : ℝ)..1, (∫ ω, G (ω, t) ∂P) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
      rw [← h1, ← h2', ← integral_prod G hG_int, hprod_eq]
    have hinner_t : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (∫ ω, G (ω, t) ∂P) ≤ t * (340 / 100 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P := by
      intro t ht
      let wfn₂ : ℝ → ℝ := fun u ↦ if 0 < u then u ^ 2 * min 1 (t * u / δ) else 0
      let lo₂ : ℝ → ℝ := fun u ↦ a - t * max 0 u
      let hi₂ : ℝ → ℝ := fun _ ↦ a + δ
      have hw2_meas : Measurable wfn₂ :=
        Measurable.ite (measurableSet_Ioi)
          ((measurable_id.pow_const 2).mul
            (measurable_const.min ((measurable_const.mul measurable_id).div_const δ)))
          measurable_const
      have hw2_nn : ∀ u, 0 ≤ wfn₂ u := fun u ↦ by
        dsimp only [wfn₂]; split_ifs with hu
        · exact mul_nonneg (sq_nonneg _)
            (le_min zero_le_one (div_nonneg (mul_nonneg ht.1.le hu.le) hδ_pos.le))
        · exact le_rfl
      have hw2_le_cube : ∀ u, wfn₂ u ≤ (t / δ) * |u| ^ 3 := fun u ↦ by
        dsimp only [wfn₂]; split_ifs with hu
        · rw [abs_of_pos hu]
          calc u ^ 2 * min 1 (t * u / δ)
              ≤ u ^ 2 * (t * u / δ) := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
            _ = (t / δ) * u ^ 3 := by ring
        · exact mul_nonneg (div_nonneg ht.1.le hδ_pos.le) (pow_nonneg (abs_nonneg _) 3)
      have hw2_width : ∀ u, wfn₂ u * (hi₂ u - lo₂ u) ≤ 2 * t * |u| ^ 3 := fun u ↦ by
        dsimp only [wfn₂, lo₂, hi₂]
        split_ifs with hu
        · rw [abs_of_pos hu, max_eq_right hu.le]
          have hsub : a + δ - (a - t * u) = δ + t * u := by ring
          rw [hsub]
          rcases le_total (t * u) δ with hle | hge
          · have hmin : min 1 (t * u / δ) = t * u / δ := min_eq_right ((div_le_one hδ_pos).mpr hle)
            rw [hmin]
            calc u ^ 2 * (t * u / δ) * (δ + t * u)
                ≤ u ^ 2 * (t * u / δ) * (2 * δ) :=
                  mul_le_mul_of_nonneg_left (by linarith)
                    (mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg ht.1.le hu.le) hδ_pos.le))
              _ = 2 * t * u ^ 3 := by field_simp [hδ_pos.ne']
          · have hmin : min 1 (t * u / δ) = 1 := min_eq_left ((one_le_div hδ_pos).mpr hge)
            rw [hmin]; nlinarith [sq_nonneg u]
        · rw [zero_mul]
          have ht_nn : 0 ≤ t := ht.1.le
          positivity
      have hw2_int : Integrable (fun ω ↦ wfn₂ (Z j ω)) P :=
        ((h3 j).const_mul (t / δ)).mono' (hw2_meas.comp (hmeas j)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hw2_nn _)]; exact hw2_le_cube _)
      have hwd2_int : Integrable (fun ω ↦ wfn₂ (Z j ω) * (hi₂ (Z j ω) - lo₂ (Z j ω))) P :=
        ((h3 j).const_mul (2 * t)).mono'
          ((hw2_meas.comp (hmeas j)).mul (measurable_const.sub
            (measurable_const.sub (measurable_const.mul
              (measurable_const.max (hmeas j)))))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw2_nn _)
              (by dsimp [lo₂, hi₂]; linarith [mul_nonneg ht.1.le (le_max_left (0 : ℝ) (Z j ω))]))]
            exact hw2_width _)
      have hbox2 := hfubini_box wfn₂ lo₂ hi₂ hw2_meas hw2_nn hw2_int
        (measurable_const.sub (measurable_const.mul (measurable_const.max measurable_id)))
        measurable_const
        (fun u ↦ by dsimp [lo₂, hi₂]; linarith [mul_nonneg ht.1.le (le_max_left (0 : ℝ) u)])
        hwd2_int
      have hw2_int_le : ∫ ω, wfn₂ (Z j ω) ∂P ≤ (t / δ) * ∫ ω, |Z j ω| ^ 3 ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hw2_int ((h3 j).const_mul (t / δ)) fun ω ↦ hw2_le_cube _
      have hwd2_int_le : ∫ ω, wfn₂ (Z j ω) * (hi₂ (Z j ω) - lo₂ (Z j ω)) ∂P ≤
          2 * t * ∫ ω, |Z j ω| ^ 3 ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hwd2_int ((h3 j).const_mul (2 * t)) fun ω ↦ hw2_width _
      have hcancel_γ : (354 / 100 : ℝ) * γ * ((t / δ) * ∫ ω, |Z j ω| ^ 3 ∂P) =
          t * (118 / 100 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P := by
        dsimp only [δ]; field_simp [hγ_pos.ne']; ring
      change ∫ ω, wfn₂ (Z j ω) *
        {ω' | lo₂ (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi₂ (Z j ω)}.indicator 1 ω ∂P ≤ _
      calc ∫ ω, wfn₂ (Z j ω) * {ω' | lo₂ (Z j ω) ≤ W' ω' ∧ W' ω' ≤ hi₂ (Z j ω)}.indicator 1 ω ∂P
          ≤ (111 / 100 : ℝ) * (∫ ω, wfn₂ (Z j ω) * (hi₂ (Z j ω) - lo₂ (Z j ω)) ∂P) +
              (354 / 100 : ℝ) * γ * (∫ ω, wfn₂ (Z j ω) ∂P) := hbox2
        _ ≤ (111 / 100 : ℝ) * (2 * t * ∫ ω, |Z j ω| ^ 3 ∂P) +
              (354 / 100 : ℝ) * γ * ((t / δ) * ∫ ω, |Z j ω| ^ 3 ∂P) := by
            gcongr
        _ = t * (340 / 100 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P := by linarith
    have hint_b : Integrable (fun ω ↦
        Z j ω ^ 2 * ∫ t in (0 : ℝ)..1, (h (W' ω) - h (W' ω + t * Z j ω))) P := by
      refine ((h2 j).const_mul 2).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · have hF0 : Measurable (fun q : Ω × ℝ ↦
            Z j q.1 ^ 2 * (h (W' q.1) - h (W' q.1 + q.2 * Z j q.1))) :=
          ((hmeas j).comp measurable_fst).pow_const 2 |>.mul
            ((hlip.continuous.measurable.comp (hW'_meas.comp measurable_fst)).sub
              (hlip.continuous.measurable.comp ((hW'_meas.comp measurable_fst).add
                (measurable_snd.mul ((hmeas j).comp measurable_fst)))))
        have hF0_int : Integrable (fun q : Ω × ℝ ↦
            Z j q.1 ^ 2 * (h (W' q.1) - h (W' q.1 + q.2 * Z j q.1))) (P.prod μT) := by
          refine ((h2 j).comp_fst μT |>.const_mul 2).mono' hF0.aestronglyMeasurable
            (ae_of_all _ fun q ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm 2]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          dsimp only [h]
          have h1 := steinRamp_nonneg a δ (W' q.1)
          have h2' := steinRamp_le_one a δ (W' q.1)
          have h3' := steinRamp_nonneg a δ (W' q.1 + q.2 * Z j q.1)
          have h4' := steinRamp_le_one a δ (W' q.1 + q.2 * Z j q.1)
          rw [abs_le]; constructor <;> linarith
        refine hF0_int.aestronglyMeasurable.integral_prod_right'.congr
          (ae_of_all _ fun ω ↦ ?_)
        dsimp only; rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm 2]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hint_t : IntervalIntegrable (fun t : ℝ ↦
            h (W' ω) - h (W' ω + t * Z j ω)) volume 0 1 :=
          Continuous.intervalIntegrable (by have := hlip.continuous; fun_prop) 0 1
        calc |∫ t in (0 : ℝ)..1, (h (W' ω) - h (W' ω + t * Z j ω))|
            ≤ ∫ t in (0 : ℝ)..1, |h (W' ω) - h (W' ω + t * Z j ω)| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
              refine intervalIntegral.integral_mono_on zero_le_one hint_t.abs
                intervalIntegrable_const fun t _ ↦ ?_
              dsimp only [h]
              have h1 := steinRamp_nonneg a δ (W' ω)
              have h2' := steinRamp_le_one a δ (W' ω)
              have h3' := steinRamp_nonneg a δ (W' ω + t * Z j ω)
              have h4' := steinRamp_le_one a δ (W' ω + t * Z j ω)
              rw [abs_le]; constructor <;> linarith
          _ = 2 := by simp
    have hb_total :
        (∫ ω, Z j ω ^ 2 * (∫ t in (0 : ℝ)..1, (h (W' ω) - h (W' ω + t * Z j ω))) ∂P) ≤
        (340 / 200 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P := by
      have hint_rhs_ω : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..1, G (ω, t)) P := by
        have hm_congr : AEStronglyMeasurable (fun ω ↦ ∫ t in (0 : ℝ)..1, G (ω, t)) P :=
          hG_int.aestronglyMeasurable.integral_prod_right'.congr
            (ae_of_all _ fun ω ↦ by dsimp only; rw [intervalIntegral.integral_of_le zero_le_one])
        refine (h2 j).mono' hm_congr (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg
          (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ by
            dsimp only [G]
            refine mul_nonneg ?_ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            split_ifs with hz
            · exact mul_nonneg (sq_nonneg _)
                (le_min zero_le_one (div_nonneg (mul_nonneg ht.1 hz.le) hδ_pos.le))
            · exact le_rfl)]
        have hG_pt_le : ∀ t : ℝ, 0 ≤ t → G (ω, t) ≤ Z j ω ^ 2 := fun t _ ↦ by
          dsimp only [G]
          have h1_le :
              (if 0 < Z j ω then Z j ω ^ 2 * min 1 (t * Z j ω / δ) else 0) ≤ Z j ω ^ 2 := by
            split_ifs with hz
            · exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)
            · exact sq_nonneg _
          by_cases hm : a ≤ W' ω + t * max 0 (Z j ω) ∧ W' ω ≤ a + δ
          · simp [hm, h1_le]
          · simp [hm, sq_nonneg]
        have hG_pt_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ G (ω, t) := fun t ht ↦ by
          dsimp only [G]
          refine mul_nonneg ?_ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          split_ifs with hz
          · exact mul_nonneg (sq_nonneg _)
              (le_min zero_le_one (div_nonneg (mul_nonneg ht hz.le) hδ_pos.le))
          · exact le_rfl
        have hG_int_t : IntervalIntegrable (fun t : ℝ ↦ G (ω, t)) volume 0 1 := by
          have haesm : AEStronglyMeasurable (fun t : ℝ ↦ G (ω, t)) volume :=
            (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          refine ⟨?_, ?_⟩
          · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Z j ω ^ 2)).mono'
              haesm.restrict ?_
            change ∀ᵐ t ∂volume.restrict (Set.Ioc 0 1), _
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine ae_of_all _ fun t ht ↦ ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (hG_pt_nn t ht.1.le)]
            exact hG_pt_le t ht.1.le
          · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Z j ω ^ 2)).mono'
              haesm.restrict ?_
            change ∀ᵐ t ∂volume.restrict (Set.Ioc 1 0), _
            rw [ae_restrict_iff' measurableSet_Ioc]
            exact ae_of_all _ fun t ht ↦ absurd (lt_of_lt_of_le ht.1 ht.2) (not_lt.mpr zero_le_one)
        calc ∫ t in (0 : ℝ)..1, G (ω, t)
            ≤ ∫ _ in (0 : ℝ)..1, Z j ω ^ 2 :=
              intervalIntegral.integral_mono_on zero_le_one hG_int_t
                intervalIntegrable_const fun t ht ↦ hG_pt_le t ht.1
          _ = Z j ω ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      have hstep_a :
          (∫ ω, (∫ t in (0 : ℝ)..1, G (ω, t)) ∂P) ≤
          (340 / 200 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P := by
        rw [hG_fubini, intervalIntegral.integral_of_le zero_le_one]
        have hint_t_lhs : Integrable (fun t : ℝ ↦ ∫ ω, G (ω, t) ∂P) μT :=
          hG_int.integral_prod_right
        have hint_t_rhs : Integrable (fun t : ℝ ↦
            t * (340 / 100 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P) μT := by
          have hid : Integrable id μT := continuous_id.integrableOn_Ioc
          exact (hid.mul_const _).mul_const _
        have hmono_μT : (∫ t, ∫ ω, G (ω, t) ∂P ∂μT) ≤
            ∫ t, (t * (340 / 100 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P) ∂μT := by
          refine integral_mono_ae hint_t_lhs hint_t_rhs ?_
          change ∀ᵐ t ∂volume.restrict (Set.Ioc 0 1), _
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ hinner_t
        have heval_μT : (∫ t, (t * (340 / 100 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P) ∂μT) =
            (340 / 200 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P := by
          rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_mul_const, integral_id]
          norm_num
        linarith
      exact (integral_mono hint_b hint_rhs_ω hpart_b_ω).trans hstep_a
    have hint_a : Integrable (fun ω ↦ Z j ω ^ 2 * ∫ t in (0 : ℝ)..1,
        (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)))) P := by
      have hsub_pt : (fun ω ↦ Z j ω ^ 2 * ∫ t in (0 : ℝ)..1,
          (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)))) =
          fun ω ↦ -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω)) -
            Z j ω ^ 2 * ∫ t in (0 : ℝ)..1, (h (W' ω) - h (W' ω + t * Z j ω)) := by
        ext ω
        rw [hpt_neg ω, ← mul_sub]
        congr 1
        have hi1 : IntervalIntegrable (fun t : ℝ ↦
            -((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)) +
              (h (W' ω) - h (W' ω + t * Z j ω))) volume 0 1 :=
          Continuous.intervalIntegrable
            (by have := hf_c1.continuous; have := hlip.continuous; fun_prop) 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ ↦
            h (W' ω) - h (W' ω + t * Z j ω)) volume 0 1 :=
          Continuous.intervalIntegrable (by have := hlip.continuous; fun_prop) 0 1
        rw [← intervalIntegral.integral_sub hi1 hi2]
        congr 1; ext t; ring
      refine ((((hZfW_int j).sub hZfW'_int).sub hZ2f'W'_int).neg.sub hint_b).congr
        (ae_of_all _ fun ω ↦ ?_)
      have hpt_ω := congrFun hsub_pt ω
      dsimp only [Pi.sub_apply, Pi.neg_apply] at hpt_ω ⊢
      linear_combination -hpt_ω
    have ha_total :
        (∫ ω, Z j ω ^ 2 * (∫ t in (0 : ℝ)..1,
          (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)))) ∂P) ≤
        (113 / 100 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P := by
      have hind3 : Integrable (fun ω ↦ |Z j ω| ^ 3 * |W' ω|) P :=
        (hindep_j.comp (continuous_abs.measurable.pow_const 3)
          continuous_abs.measurable).integrable_mul (h3 j) hW'_abs_int
      have hdom_a : Integrable (fun ω ↦
          (1 / 2 : ℝ) * (|Z j ω| ^ 3 * ((126 / 100 : ℝ) + |W' ω|))) P := by
        have hsum : Integrable (fun ω ↦ |Z j ω| ^ 3 * (126 / 100 : ℝ) + |Z j ω| ^ 3 * |W' ω|) P :=
          ((h3 j).mul_const (126 / 100 : ℝ)).add hind3
        refine (hsum.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun ω ↦ ?_)
        dsimp only; ring
      have hmono_a := integral_mono hint_a hdom_a hpart_a
      have hind3_eval : ∫ ω, |Z j ω| ^ 3 * |W' ω| ∂P =
          (∫ ω, |Z j ω| ^ 3 ∂P) * ∫ ω, |W' ω| ∂P :=
        (hindep_j.comp (continuous_abs.measurable.pow_const 3)
          continuous_abs.measurable).integral_fun_mul_eq_mul_integral
          (h3 j).aestronglyMeasurable hW'_abs_int.aestronglyMeasurable
      have hdom_eval :
          (∫ ω, (1 / 2 : ℝ) * (|Z j ω| ^ 3 * ((126 / 100 : ℝ) + |W' ω|)) ∂P) =
          (1 / 2 : ℝ) * ((126 / 100 : ℝ) * (∫ ω, |Z j ω| ^ 3 ∂P) +
            (∫ ω, |Z j ω| ^ 3 ∂P) * ∫ ω, |W' ω| ∂P) := by
        have hpt_d : (fun ω ↦ (1 / 2 : ℝ) * (|Z j ω| ^ 3 * ((126 / 100 : ℝ) + |W' ω|))) =
            fun ω ↦ (1 / 2 : ℝ) * (|Z j ω| ^ 3 * (126 / 100 : ℝ) + |Z j ω| ^ 3 * |W' ω|) := by
          ext ω; ring
        rw [hpt_d, integral_const_mul, integral_add ((h3 j).mul_const (126 / 100 : ℝ)) hind3,
          integral_mul_const, hind3_eval]
        ring
      have hm3_nn : 0 ≤ ∫ ω, |Z j ω| ^ 3 ∂P := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
      have hprod_le : (∫ ω, |Z j ω| ^ 3 ∂P) * (∫ ω, |W' ω| ∂P) ≤ ∫ ω, |Z j ω| ^ 3 ∂P := by
        simpa using mul_le_mul_of_nonneg_left hW'_abs_le hm3_nn
      linarith
    have hsplit_ab :
        (∫ ω, -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω)) ∂P) =
        (∫ ω, Z j ω ^ 2 * (∫ t in (0 : ℝ)..1,
          (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)))) ∂P) +
        ∫ ω, Z j ω ^ 2 * (∫ t in (0 : ℝ)..1, (h (W' ω) - h (W' ω + t * Z j ω))) ∂P := by
      have hpt_sum : (fun ω ↦ -(Z j ω * (f (W ω) - f (W' ω)) - Z j ω ^ 2 * deriv f (W' ω))) =
          fun ω ↦ Z j ω ^ 2 * (∫ t in (0 : ℝ)..1,
            (-((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω)))) +
          Z j ω ^ 2 * (∫ t in (0 : ℝ)..1, (h (W' ω) - h (W' ω + t * Z j ω))) := by
        ext ω; rw [hpt_neg ω, ← mul_add]; congr 1
        have hi1 : IntervalIntegrable (fun t : ℝ ↦
            -((W' ω + t * Z j ω) * f (W' ω + t * Z j ω) - W' ω * f (W' ω))) volume 0 1 :=
          Continuous.intervalIntegrable (by have := hf_c1.continuous; fun_prop) 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ ↦
            h (W' ω) - h (W' ω + t * Z j ω)) volume 0 1 :=
          Continuous.intervalIntegrable (by have := hlip.continuous; fun_prop) 0 1
        rw [← intervalIntegral.integral_add hi1 hi2]
      rw [hpt_sum, integral_add hint_a hint_b]
    linarith
  have hcoeff : (503 / 100 : ℝ) * (∫ ω, |Z j ω| ^ 3 ∂P) +
      (566 / 200 : ℝ) * (∫ ω, |Z j ω| ^ 3 ∂P) =
      (393 / 50 : ℝ) * (∫ ω, |Z j ω| ^ 3 ∂P) := by ring
  linarith

lemma steinRamp_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Fin d → Ω → ℝ}
    (hindep : iIndepFun Z P) (hmeas : ∀ j, Measurable (Z j))
    (hmean : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (h3 : ∀ j, Integrable (fun ω ↦ |Z j ω| ^ 3) P)
    (hvar : ∑ j : Fin d, ∫ ω, Z j ω ^ 2 ∂P = 1)
    {γ : ℝ} (hγ_def : γ = ∑ j : Fin d, ∫ ω, |Z j ω| ^ 3 ∂P)
    (hγ_pos : 0 < γ) (hγ_small : (47 / 5 : ℝ) * γ < 1)
    (a : ℝ) :
    (∫ ω, steinRamp a (3 * γ) (∑ j : Fin d, Z j ω) ∂P) -
      ∫ u, steinRamp a (3 * γ) u ∂gaussianReal 0 1 ≤
      (393 / 50 : ℝ) * γ := by
  set δ : ℝ := 3 * γ
  have hδ_pos : 0 < δ := by positivity
  let h : ℝ → ℝ := steinRamp a δ
  have hlip : LipschitzWith ⟨1 / δ, by positivity⟩ h := lipschitzWith_steinRamp a hδ_pos
  let f := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hlip
  have hf_ode : ∀ x : ℝ, deriv f x - x * f x = h x - ∫ u, h u ∂gaussianReal 0 1 :=
    normalSteinOp_normalSteinSol_of_lipschitzWith hlip
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x :=
    nonneg_normalSteinSol_of_anti hlip.continuous
      (fun u v huv ↦ steinRamp_anti a hδ_pos huv)
      (steinRamp_nonneg a δ) (steinRamp_le_one a δ)
  have hf_le_ub : ∀ x : ℝ, f x ≤ 126 / 100 := by
    intro x
    have hb := abs_normalSteinSol_le_of_mem_Icc hlip.continuous
      (fun u ↦ ⟨steinRamp_nonneg a δ u, steinRamp_le_one a δ u⟩) x
    have hsqrt_le : Real.sqrt (Real.pi / 2) ≤ 126 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    linarith [(abs_le.mp hb).2]
  have hf'_bound : ∀ x : ℝ, |deriv f x| ≤ 1 :=
    abs_deriv_normalSteinSol_le_one_of_anti hlip.continuous
      (fun u v huv ↦ steinRamp_anti a hδ_pos huv)
      (steinRamp_nonneg a δ) (steinRamp_le_one a δ)
  let W : Ω → ℝ := fun ω ↦ ∑ j : Fin d, Z j ω
  have hW_meas : Measurable W := Finset.measurable_sum _ fun j _ ↦ hmeas j
  have h2 : ∀ j, Integrable (fun ω ↦ Z j ω ^ 2) P := fun j ↦ by
    simpa [sq_abs] using integrable_abs_pow_of_le (by omega : 2 ≤ 3) (hmeas j).aemeasurable (h3 j)
  have hZ1 : ∀ j, Integrable (Z j) P := fun j ↦ by
    have habs : Integrable (fun ω ↦ |Z j ω|) P := by
      simpa [pow_one] using
        integrable_abs_pow_of_le (by omega : 1 ≤ 3) (hmeas j).aemeasurable (h3 j)
    exact habs.mono' (hmeas j).aestronglyMeasurable (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  have hf'W_int : Integrable (fun ω ↦ deriv f (W ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((lipschitzWith_deriv_normalSteinSol hlip).continuous.measurable.comp
        hW_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf'_bound (W ω))
  have hZfW_int : ∀ j, Integrable (fun ω ↦ Z j ω * f (W ω)) P := fun j ↦ by
    refine ((hZ1 j).norm.const_mul (126 / 100 : ℝ)).mono'
      ((hmeas j).mul (hf_c1.continuous.measurable.comp hW_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (126 / 100 : ℝ), abs_of_nonneg (hf_nonneg (W ω))]
    exact mul_le_mul_of_nonneg_left (hf_le_ub (W ω)) (abs_nonneg _)
  have hrampW_int : Integrable (fun ω ↦ h (W ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hlip.continuous.measurable.comp hW_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (steinRamp_nonneg a δ _)]
        exact steinRamp_le_one a δ _)
  have hode_int : (∫ ω, h (W ω) ∂P) - ∫ u, h u ∂gaussianReal 0 1 =
      ∫ ω, (deriv f (W ω) - ∑ j : Fin d, Z j ω * f (W ω)) ∂P := by
    have hsub_int : (∫ ω, h (W ω) ∂P) - ∫ u, h u ∂gaussianReal 0 1 =
        ∫ ω, (h (W ω) - ∫ u, h u ∂gaussianReal 0 1) ∂P := by
      rw [integral_sub hrampW_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsub_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← hf_ode (W ω)]
    dsimp only [W]
    rw [Finset.sum_mul]
  have hsum_int : (∫ ω, (deriv f (W ω) - ∑ j : Fin d, Z j ω * f (W ω)) ∂P) =
      ∑ j : Fin d, ∫ ω, ((∫ ω', Z j ω' ^ 2 ∂P) * deriv f (W ω) - Z j ω * f (W ω)) ∂P := by
    have hpt_eq : (fun ω ↦ deriv f (W ω) - ∑ j : Fin d, Z j ω * f (W ω)) =
        fun ω ↦ ∑ j : Fin d, ((∫ ω', Z j ω' ^ 2 ∂P) * deriv f (W ω) - Z j ω * f (W ω)) := by
      ext ω; symm; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hvar, one_mul]
    rw [hpt_eq]
    exact integral_finset_sum' Finset.univ fun j _ ↦
      (hf'W_int.const_mul _).sub (hZfW_int j)
  have hterm_le : ∀ j : Fin d,
      (∫ ω, ((∫ ω', Z j ω' ^ 2 ∂P) * deriv f (W ω) - Z j ω * f (W ω)) ∂P) ≤
      (393 / 50 : ℝ) * (∫ ω, |Z j ω| ^ 3 ∂P) := by
    intro j
    let W' : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.univ.erase j, Z k ω
    have hW_split : ∀ ω, W ω - Z j ω = W' ω := fun ω ↦ by
      dsimp only [W, W']
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ Z k ω) (Finset.mem_univ j),
        add_sub_cancel_left]
    have hW'_meas : Measurable W' := Finset.measurable_sum _ fun k _ ↦ hmeas k
    have hindep_j : IndepFun (Z j) W' P := by
      convert (hindep.indepFun_finsetSum_of_notMem hmeas
        (Finset.notMem_erase j Finset.univ)).symm using 1
      ext ω; simp [W']
    have hW'_int2 : Integrable (fun ω ↦ W' ω ^ 2) P := by
      have hmem : ∀ k ∈ Finset.univ.erase j, MemLp (Z k) 2 P := fun k _ ↦
        (memLp_two_iff_integrable_sq_norm (hmeas k).aestronglyMeasurable).mpr
          (by simpa [Real.norm_eq_abs, sq_abs] using h2 k)
      have hsum_mem := memLp_finsetSum' (Finset.univ.erase j) hmem
      have hW'_mem : MemLp W' 2 P := by
        convert hsum_mem using 1; ext ω; simp [W']
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hW'_meas.aestronglyMeasurable).mp hW'_mem
    have hW'_abs_le : ∫ ω, |W' ω| ∂P ≤ 1 := by
      have hsq_le : ∫ ω, W' ω ^ 2 ∂P ≤ 1 := by
        have hvar_S : ∑ k ∈ Finset.univ.erase j, ∫ ω, Z k ω ^ 2 ∂P = 1 - ∫ ω', Z j ω' ^ 2 ∂P := by
          have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin d ↦ ∫ ω, Z k ω ^ 2 ∂P)
            (Finset.mem_univ j)
          linarith
        have hpt : (fun ω ↦ W' ω ^ 2) = fun ω ↦
            (∑ k ∈ Finset.univ.erase j, Z k ω ^ 2) +
              ∑ k ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase k, Z k ω * Z m ω := by
          ext ω; dsimp only [W']; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.add_sum_erase _ (fun m ↦ Z k ω * Z m ω) hk, sq]
        have hint_diag := integrable_finset_sum' (Finset.univ.erase j) fun k _ ↦ h2 k
        have hint_off : ∀ k ∈ Finset.univ.erase j, ∀ m ∈ (Finset.univ.erase j).erase k,
            Integrable (fun ω ↦ Z k ω * Z m ω) P := fun k _ m hm ↦
          (hindep.indepFun (Finset.mem_erase.mp hm).1.symm).integrable_mul (hZ1 k) (hZ1 m)
        rw [hpt, integral_add hint_diag
          (integrable_finset_sum' _ fun k hk ↦
            integrable_finset_sum' _ fun m hm ↦ hint_off k hk m hm),
          integral_finset_sum' _ fun k _ ↦ h2 k]
        have hoff_zero : ∫ ω, (∑ k ∈ Finset.univ.erase j,
            ∑ m ∈ (Finset.univ.erase j).erase k, Z k ω * Z m ω) ∂P = 0 := by
          rw [integral_finset_sum' _ fun k hk ↦
            integrable_finset_sum' _ fun m hm ↦ hint_off k hk m hm]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [integral_finset_sum' _ fun m hm ↦ hint_off k hk m hm]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hne := (Finset.mem_erase.mp hm).1.symm
          rw [(hindep.indepFun hne).integral_fun_mul_eq_mul_integral
            (hZ1 k).aestronglyMeasurable (hZ1 m).aestronglyMeasurable, hmean k, zero_mul]
        have hsj_nn : 0 ≤ ∫ ω', Z j ω' ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        rw [hoff_zero, add_zero]
        linarith
      have hW'_abs_int : Integrable (fun ω ↦ |W' ω|) P := by
        simpa [pow_one] using integrable_abs_pow_of_le (by omega : 1 ≤ 2) hW'_meas.aemeasurable
          (by simpa [sq_abs] using hW'_int2)
      have hcs := integral_abs_sq_le_integral_sq hW'_meas.aemeasurable hW'_int2
      have h1_nn : 0 ≤ ∫ ω, |W' ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
      nlinarith
    exact steinRamp_summand_le (fun _ ↦ Z j) W' W hW_split hindep_j (fun _ ↦ hmeas j)
      hW'_meas (fun _ ↦ hmean j) (fun _ ↦ h3 j) hW'_int2 hW'_abs_le hγ_pos hγ_small
      (fun c d₀ hcd ↦ leave_one_out_interval_prob_le hindep hmeas hmean h3 hvar hγ_def
        hγ_pos hγ_small j hcd) a
  calc (∫ ω, h (W ω) ∂P) - ∫ u, h u ∂gaussianReal 0 1
      = ∑ j : Fin d, ∫ ω, ((∫ ω', Z j ω' ^ 2 ∂P) * deriv f (W ω) - Z j ω * f (W ω)) ∂P := by
        rw [hode_int, hsum_int]
    _ ≤ ∑ j : Fin d, (393 / 50 : ℝ) * ∫ ω, |Z j ω| ^ 3 ∂P :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = (393 / 50 : ℝ) * γ := by rw [← Finset.mul_sum, ← hγ_def]


end Papers.arxiv_2104_05041

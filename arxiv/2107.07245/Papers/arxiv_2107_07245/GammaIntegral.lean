module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, "A simple evaluation of a
   theta value and the Kronecker limit formula", arXiv:2107.07245,
   https://arxiv.org/abs/2107.07245. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Evaluation of the Logarithmic Hyperbolic-Secant Integral via Residues

Formalization of Lemma 3.2 (`\label{integral}`) of Fernando Chamizo, *A simple evaluation of a
theta value and the Kronecker limit formula* (`arXiv:2107.07245`, July 2021), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07245.gammaCoshLogIntegral`: the normalized logarithmic integral
  `I = (1 / π) ∫₀^∞ (log t / cosh t) dt`.
* `Papers.arxiv_2107_07245.gammaCoshLogIntegral_def`: definitional unfolding equation for `I`.
* `Papers.arxiv_2107_07245.integrableOn_log_div_cosh_Ioi`: Lebesgue integrability of
  `t ↦ log t / cosh t` on `(0, ∞)`.
* `Papers.arxiv_2107_07245.exp_gammaCoshLogIntegral`: evaluation
  `exp(I) = (Γ(3/4) / Γ(1/4)) √(2π)` via contour integration of
  `f(z) = i sec(2π z) logGamma(1/2 + z)` on vertical strips `|Re z| < 1/2`.
* `Papers.arxiv_2107_07245.gammaCoshLogIntegral_eq`: logarithmic form
  `I = log((Γ(3/4) / Γ(1/4)) √(2π))`.

## Source correspondence

* `main.tex` (`arXiv:2107.07245`), Section 3:
  * Lemma 3.2 (`\label{integral}`): `gammaCoshLogIntegral`,
    `integrableOn_log_div_cosh_Ioi`, `exp_gammaCoshLogIntegral`, `gammaCoshLogIntegral_eq`.
-/

public section

namespace Papers.arxiv_2107_07245

open Complex Real Filter MeasureTheory Set Topology

/-! ### Real Hyperbolic-Secant Integrals -/

private theorem two_mul_cosh_ge_exp (t : ℝ) : Real.exp t ≤ 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

private theorem two_mul_cosh_ge_exp_neg (t : ℝ) : Real.exp (-t) ≤ 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos t]

private theorem one_le_cosh (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

private theorem integrableOn_one_div_cosh_Ioi :
    IntegrableOn (fun t : ℝ ↦ 1 / Real.cosh t) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul 2
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (Real.cosh_pos t).le),
    div_le_iff₀ (Real.cosh_pos t)]
  have h := two_mul_cosh_ge_exp t
  calc
    (1 : ℝ) = Real.exp (-t) * Real.exp t := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (-t) * (2 * Real.cosh t) := by gcongr
    _ = 2 * Real.exp (-t) * Real.cosh t := by ring

private theorem hasDerivAt_two_mul_arctan_exp (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * Real.arctan (Real.exp u)) (1 / Real.cosh t) t := by
  have h := ((Real.hasDerivAt_arctan (Real.exp t)).comp t (Real.hasDerivAt_exp t)).const_mul 2
  refine h.congr_deriv ?_
  rw [Real.cosh_eq, Real.exp_neg]
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  field_simp [he]
  ring

private theorem integral_one_div_cosh_Ioi :
    ∫ t in Ioi (0 : ℝ), 1 / Real.cosh t = Real.pi / 2 := by
  have htend : Tendsto (fun t : ℝ ↦ 2 * Real.arctan (Real.exp t)) atTop (𝓝 Real.pi) := by
    have h := ((Real.tendsto_arctan_atTop.comp Real.tendsto_exp_atTop).mono_right
      nhdsWithin_le_nhds).const_mul 2
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_two_mul_arctan_exp t) integrableOn_one_div_cosh_Ioi htend]
  simp only [Real.exp_zero, Real.arctan_one]
  ring

/-- The normalized logarithmic integral `(1 / π) ∫₀^∞ (log t / cosh t) dt` appearing in
Lemma 3.2 (`\label{integral}`) of Chamizo (`arXiv:2107.07245`). -/
@[expose] noncomputable def gammaCoshLogIntegral : ℝ :=
  (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), Real.log t / Real.cosh t

/-- Definitional unfolding of `gammaCoshLogIntegral`. -/
theorem gammaCoshLogIntegral_def :
    gammaCoshLogIntegral = (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), Real.log t / Real.cosh t :=
  rfl

/-- The integrand `t ↦ log t / cosh t` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_log_div_cosh_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t / Real.cosh t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hlog : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    refine hlog.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos t)]
    exact div_le_self (abs_nonneg _) (one_le_cosh t)
  · have hdom : IntegrableOn (fun t : ℝ ↦ 4 * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 1) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul 4
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg ht.le) (Real.cosh_pos t).le),
      div_le_iff₀ (Real.cosh_pos t)]
    have hlogt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    have hhalf : t ≤ 2 * Real.exp (t / 2) := by
      have h1 := Real.add_one_le_exp (t / 2)
      linarith
    have hcosh : Real.exp (t / 2) * Real.exp (t / 2) ≤ 2 * Real.cosh t := by
      rw [← Real.exp_add, add_halves]
      exact two_mul_cosh_ge_exp t
    calc
      Real.log t ≤ t := hlogt
      _ ≤ 2 * Real.exp (t / 2) := hhalf
      _ = 2 * (Real.exp (-(1 / 2 : ℝ) * t) * (Real.exp (t / 2) * Real.exp (t / 2))) := by
          have hexp : Real.exp (-(1 / 2 : ℝ) * t) * (Real.exp (t / 2) * Real.exp (t / 2)) =
              Real.exp (t / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [hexp]
      _ = (2 * Real.exp (-(1 / 2 : ℝ) * t)) * (Real.exp (t / 2) * Real.exp (t / 2)) := by ring
      _ ≤ (2 * Real.exp (-(1 / 2 : ℝ) * t)) * (2 * Real.cosh t) := by gcongr
      _ = 4 * Real.exp (-(1 / 2 : ℝ) * t) * Real.cosh t := by ring

private theorem integrableOn_log_div_cosh_two_pi_Ioi :
    IntegrableOn (fun y : ℝ ↦ Real.log y / Real.cosh (2 * Real.pi * y)) (Ioi 0) := by
  have hc : 0 < 2 * Real.pi := by positivity
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.log (2 * Real.pi * y) / Real.cosh (2 * Real.pi * y))
      (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ Real.log t / Real.cosh t) 0 hc).mpr
      (by simpa [mul_zero] using integrableOn_log_div_cosh_Ioi)
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.log (2 * Real.pi) / Real.cosh (2 * Real.pi * y))
      (Ioi 0) := by
    have h2' : IntegrableOn (fun y : ℝ ↦ 1 / Real.cosh (2 * Real.pi * y)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun t : ℝ ↦ 1 / Real.cosh t) 0 hc).mpr
        (by simpa [mul_zero] using integrableOn_one_div_cosh_Ioi)
    exact IntegrableOn.congr_fun (h2'.const_mul (Real.log (2 * Real.pi)))
      (fun y _ ↦ by simp [div_eq_mul_inv]) measurableSet_Ioi
  refine (h1.sub h2).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : (0 : ℝ) < y := hy
  simp only [Pi.sub_apply]
  rw [Real.log_mul hc.ne' hy0.ne', add_div, add_sub_cancel_left]

private theorem integrable_log_abs_div_cosh_two_pi :
    Integrable (fun y : ℝ ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y)) := by
  have hpos : IntegrableOn (fun y : ℝ ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y)) (Ioi 0) :=
    integrableOn_log_div_cosh_two_pi_Ioi.congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y)) (Iio 0) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
      ext x
      simp
    have h := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0)
      (f := fun y : ℝ ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y)) |>.mpr hpos
    rw [hpre] at h
    exact h.congr_fun (fun y _ ↦ by simp [Function.comp_apply, Real.cosh_neg])
      measurableSet_Iio
  have hunion : IntegrableOn (fun y : ℝ ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y))
      (Iio 0 ∪ Ioi 0) := hneg.union hpos
  rw [← integrableOn_univ]
  refine hunion.congr_set_ae ?_
  rw [ae_eq_set]
  have hdiff1 : (univ : Set ℝ) \ (Iio (0 : ℝ) ∪ Ioi 0) = ({0} : Set ℝ) := by
    ext x
    simp
  have hdiff2 : (Iio (0 : ℝ) ∪ Ioi 0) \ (univ : Set ℝ) = ∅ := by simp
  rw [hdiff1, hdiff2]
  exact ⟨measure_singleton 0, measure_empty⟩

private theorem integral_log_abs_div_cosh_two_pi :
    ∫ y : ℝ, Real.log (|y|) / Real.cosh (2 * Real.pi * y) =
      gammaCoshLogIntegral - Real.log (Real.sqrt (2 * Real.pi)) := by
  have hc : 0 < 2 * Real.pi := by positivity
  have hsplit : ∫ y : ℝ, Real.log (|y|) / Real.cosh (2 * Real.pi * y) =
      2 * ∫ y in Ioi (0 : ℝ), Real.log y / Real.cosh (2 * Real.pi * y) := by
    have huniv : ∫ y : ℝ, Real.log (|y|) / Real.cosh (2 * Real.pi * y) =
        ∫ y in Iio (0 : ℝ) ∪ Ioi 0, Real.log (|y|) / Real.cosh (2 * Real.pi * y) := by
      rw [← setIntegral_univ]
      refine setIntegral_congr_set ?_
      rw [ae_eq_set]
      have hdiff1 : (univ : Set ℝ) \ (Iio (0 : ℝ) ∪ Ioi 0) = ({0} : Set ℝ) := by
        ext x
        simp
      have hdiff2 : (Iio (0 : ℝ) ∪ Ioi 0) \ (univ : Set ℝ) = ∅ := by simp
      rw [hdiff1, hdiff2]
      exact ⟨measure_singleton 0, measure_empty⟩
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ lt_asymm hx1 hx2
    rw [huniv, setIntegral_union hdisj measurableSet_Ioi
      integrable_log_abs_div_cosh_two_pi.integrableOn
      integrable_log_abs_div_cosh_two_pi.integrableOn]
    have hneg : ∫ y in Iio (0 : ℝ), Real.log (|y|) / Real.cosh (2 * Real.pi * y) =
        ∫ y in Ioi (0 : ℝ), Real.log y / Real.cosh (2 * Real.pi * y) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
        ext x
        simp
      have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y)) (Ioi 0)
      rw [hpre] at h
      simp only [abs_neg, mul_neg, Real.cosh_neg] at h
      exact h.trans (setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [abs_of_pos hy])
    have hpos : ∫ y in Ioi (0 : ℝ), Real.log (|y|) / Real.cosh (2 * Real.pi * y) =
        ∫ y in Ioi (0 : ℝ), Real.log y / Real.cosh (2 * Real.pi * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [abs_of_pos hy]
    rw [hneg, hpos]
    ring
  have hscale : ∫ t in Ioi (0 : ℝ), Real.log (t / (2 * Real.pi)) / Real.cosh t =
      (2 * Real.pi) * ∫ y in Ioi (0 : ℝ), Real.log y / Real.cosh (2 * Real.pi * y) := by
    let φ : ℝ → ℝ := fun y ↦ (2 * Real.pi) * y
    have himg : φ '' Ioi 0 = Ioi 0 := by
      ext t
      simp only [φ, mem_image, mem_Ioi]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mul_pos hc hy
      · intro ht
        exact ⟨t / (2 * Real.pi), div_pos ht hc, mul_div_cancel₀ t hc.ne'⟩
    have hinj : InjOn φ (Ioi 0) := fun x _ y _ hxy ↦ mul_left_cancel₀ hc.ne' hxy
    have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * Real.pi) (Ioi 0) y := by
      intro y _
      simpa [φ] using ((hasDerivAt_id y).const_mul (2 * Real.pi)).hasDerivWithinAt
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun t : ℝ ↦ Real.log (t / (2 * Real.pi)) / Real.cosh t)
    rw [himg] at hch
    rw [hch]
    have hch' :
        ∫ y in Ioi (0 : ℝ), |2 * Real.pi| • (Real.log (φ y / (2 * Real.pi)) / Real.cosh (φ y)) =
        ∫ y in Ioi (0 : ℝ), (2 * Real.pi) * (Real.log y / Real.cosh (2 * Real.pi * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [φ, smul_eq_mul, abs_of_pos hc]
      rw [mul_div_cancel_left₀ _ hc.ne']
    rw [hch', integral_const_mul]
  have hsub : ∫ t in Ioi (0 : ℝ), Real.log (t / (2 * Real.pi)) / Real.cosh t =
      (∫ t in Ioi (0 : ℝ), Real.log t / Real.cosh t) -
        Real.log (2 * Real.pi) * (∫ t in Ioi (0 : ℝ), 1 / Real.cosh t) := by
    have h2 : IntegrableOn (fun t : ℝ ↦ Real.log (2 * Real.pi) * (1 / Real.cosh t)) (Ioi 0) :=
      integrableOn_one_div_cosh_Ioi.const_mul _
    rw [← integral_const_mul, ← integral_sub integrableOn_log_div_cosh_Ioi h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Real.log_div ht.ne' hc.ne']
    ring
  rw [hsplit, gammaCoshLogIntegral_def, Real.log_sqrt (by positivity)]
  have h1 : (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), Real.log (t / (2 * Real.pi)) / Real.cosh t) =
      2 * ∫ y in Ioi (0 : ℝ), Real.log y / Real.cosh (2 * Real.pi * y) := by
    rw [hscale]
    field_simp [Real.pi_ne_zero]
  rw [hsub, integral_one_div_cosh_Ioi] at h1
  rw [← h1]
  field_simp [Real.pi_ne_zero]

/-! ### Complex Analytic Preliminaries on the Strip `|Re z| < 1/2` -/

private def stripDomain : Set ℂ := {z : ℂ | |z.re| < 1 / 2}

private theorem isOpen_stripDomain : IsOpen stripDomain :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

private theorem convex_stripDomain : Convex ℝ stripDomain := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [stripDomain, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero] at hz₁ hz₂ ⊢
  calc
    |a * z₁.re + b * z₂.re| ≤ |a * z₁.re| + |b * z₂.re| := abs_add_le _ _
    _ = a * |z₁.re| + b * |z₂.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * (1 / 2) + b * (1 / 2) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hz₂
        · linarith [mul_lt_mul_of_pos_left hz₁ ha', mul_le_mul_of_nonneg_left hz₂.le hb]
    _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab

private theorem starConvex_stripDomain : StarConvex ℝ 0 stripDomain :=
  convex_stripDomain.starConvex (by simp [stripDomain])

private theorem half_add_mem_slitPlane {z : ℂ} (hz : z ∈ stripDomain) :
    (1 / 2 : ℂ) + z ∈ slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  simp only [stripDomain, mem_ofPred_eq, abs_lt] at hz
  simp only [add_re, one_div, inv_re, normSq_ofNat, re_ofNat]
  linarith

private noncomputable def stripIntegrand (z : ℂ) : ℂ :=
  Complex.I * TauCeti.logGamma (1 / 2 + z) / Complex.cos (2 * Real.pi * z)

private theorem analyticAt_num {z : ℂ} (hz : z ∈ stripDomain) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.I * TauCeti.logGamma (1 / 2 + w)) z := by
  have h1 : AnalyticAt ℂ TauCeti.logGamma (1 / 2 + z) :=
    TauCeti.analyticOnNhd_logGamma _ (half_add_mem_slitPlane hz)
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) + w) z :=
    analyticAt_const.add analyticAt_id
  exact analyticAt_const.mul (h1.comp h2)

private theorem analyticAt_den (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.cos (2 * Real.pi * w)) z :=
  (Complex.differentiable_cos.comp
    (differentiable_id.const_mul (2 * (Real.pi : ℂ)))).analyticAt z

private theorem cos_two_pi_eq_zero_iff_of_mem_stripDomain {z : ℂ} (hz : z ∈ stripDomain) :
    Complex.cos (2 * Real.pi * z) = 0 ↔ z = 1 / 4 ∨ z = -1 / 4 := by
  rw [Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz_eq : z = ((2 * (k : ℝ) + 1) / 4 : ℝ) := by
      have hk' : z = (2 * (k : ℂ) + 1) / 4 := by
        apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hpi)
        calc
          2 * (Real.pi : ℂ) * z = (2 * (k : ℂ) + 1) * Real.pi / 2 := hk
          _ = 2 * (Real.pi : ℂ) * ((2 * (k : ℂ) + 1) / 4) := by ring
      rw [hk']
      push_cast
      ring
    rw [hz_eq] at hz ⊢
    simp only [stripDomain, mem_ofPred_eq, ofReal_re, abs_lt] at hz
    have hk_bounds : -2 < 2 * (k : ℝ) + 1 ∧ 2 * (k : ℝ) + 1 < 2 := ⟨by linarith, by linarith⟩
    have hk_int : -2 < 2 * k + 1 ∧ 2 * k + 1 < 2 := by exact_mod_cast hk_bounds
    have hk_cases : k = -1 ∨ k = 0 := by omega
    rcases hk_cases with rfl | rfl
    · right
      push_cast
      ring
    · left
      push_cast
      ring
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      push_cast
      ring
    · refine ⟨-1, ?_⟩
      push_cast
      ring

private theorem deriv_cos_two_pi (z : ℂ) :
    deriv (fun w : ℂ ↦ Complex.cos (2 * Real.pi * w)) z =
      -Complex.sin (2 * Real.pi * z) * (2 * Real.pi) := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * (Real.pi : ℂ) * w) (2 * Real.pi) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ))
  have h2 := (Complex.hasDerivAt_cos (2 * Real.pi * z)).comp z h1
  exact h2.deriv

private theorem residue_stripIntegrand_quarter :
    TauCeti.Contour.residue stripIntegrand (1 / 4) =
      Complex.I * TauCeti.logGamma (3 / 4) / (-(2 * Real.pi)) := by
  have hz : (1 / 4 : ℂ) ∈ stripDomain := by
    simp only [stripDomain, mem_ofPred_eq, one_div, inv_re, normSq_ofNat, re_ofNat]
    norm_num
  have h0 : Complex.cos (2 * Real.pi * (1 / 4 : ℂ)) = 0 := by
    rw [show 2 * (Real.pi : ℂ) * (1 / 4 : ℂ) = (Real.pi / 2 : ℝ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
  have hd : deriv (fun w : ℂ ↦ Complex.cos (2 * Real.pi * w)) (1 / 4) = -(2 * Real.pi) := by
    rw [deriv_cos_two_pi,
      show 2 * (Real.pi : ℂ) * (1 / 4 : ℂ) = (Real.pi / 2 : ℝ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, ofReal_one]
    ring
  have hd_ne : deriv (fun w : ℂ ↦ Complex.cos (2 * Real.pi * w)) (1 / 4) ≠ 0 := by
    rw [hd]
    simp [Real.pi_ne_zero]
  rw [show stripIntegrand = fun w ↦ (Complex.I * TauCeti.logGamma (1 / 2 + w)) /
      Complex.cos (2 * Real.pi * w) from rfl,
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
      (analyticAt_num hz) (analyticAt_den _) h0 hd_ne,
    hd, show (1 / 2 : ℂ) + 1 / 4 = 3 / 4 by ring]

private theorem residue_stripIntegrand_neg_quarter :
    TauCeti.Contour.residue stripIntegrand (-1 / 4) =
      Complex.I * TauCeti.logGamma (1 / 4) / (2 * Real.pi) := by
  have hz : (-1 / 4 : ℂ) ∈ stripDomain := by
    simp only [stripDomain, mem_ofPred_eq, neg_div, neg_re, one_div, inv_re, normSq_ofNat, re_ofNat]
    norm_num
  have h0 : Complex.cos (2 * Real.pi * (-1 / 4 : ℂ)) = 0 := by
    rw [show 2 * (Real.pi : ℂ) * (-1 / 4 : ℂ) = -(Real.pi / 2 : ℝ) by push_cast; ring,
      Complex.cos_neg, ← Complex.ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
  have hd : deriv (fun w : ℂ ↦ Complex.cos (2 * Real.pi * w)) (-1 / 4) = 2 * Real.pi := by
    rw [deriv_cos_two_pi,
      show 2 * (Real.pi : ℂ) * (-1 / 4 : ℂ) = -(Real.pi / 2 : ℝ) by push_cast; ring,
      Complex.sin_neg, ← Complex.ofReal_sin, Real.sin_pi_div_two, ofReal_one]
    ring
  have hd_ne : deriv (fun w : ℂ ↦ Complex.cos (2 * Real.pi * w)) (-1 / 4) ≠ 0 := by
    rw [hd]
    simp [Real.pi_ne_zero]
  rw [show stripIntegrand = fun w ↦ (Complex.I * TauCeti.logGamma (1 / 2 + w)) /
      Complex.cos (2 * Real.pi * w) from rfl,
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
      (analyticAt_num hz) (analyticAt_den _) h0 hd_ne,
    hd, show (1 / 2 : ℂ) + -1 / 4 = 1 / 4 by ring]

private theorem two_pi_I_mul_sum_residues :
    2 * (Real.pi : ℂ) * Complex.I *
      (TauCeti.Contour.residue stripIntegrand (1 / 4) +
        TauCeti.Contour.residue stripIntegrand (-1 / 4)) =
      TauCeti.logGamma (3 / 4) - TauCeti.logGamma (1 / 4) := by
  rw [residue_stripIntegrand_quarter, residue_stripIntegrand_neg_quarter]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    (2 * (Real.pi : ℂ) * Complex.I) * (Complex.I * TauCeti.logGamma (3 / 4) / (-(2 * Real.pi)) +
        Complex.I * TauCeti.logGamma (1 / 4) / (2 * Real.pi)) =
      -(Complex.I * Complex.I) * TauCeti.logGamma (3 / 4) +
        (Complex.I * Complex.I) * TauCeti.logGamma (1 / 4) := by
        field_simp [hpi]
    _ = TauCeti.logGamma (3 / 4) - TauCeti.logGamma (1 / 4) := by
        rw [Complex.I_mul_I]
        ring

private theorem rect_integral_stripIntegrand {ε T : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hT : 0 < T) :
    let z₀ : ℂ := ((-1 / 2 + ε : ℝ) : ℂ) - (T : ℂ) * Complex.I
    let w₀ : ℂ := ((1 / 2 - ε : ℝ) : ℂ) + (T : ℂ) * Complex.I
    (∫ x : ℝ in z₀.re..w₀.re, stripIntegrand (x + z₀.im * Complex.I)) -
      (∫ x : ℝ in z₀.re..w₀.re, stripIntegrand (x + w₀.im * Complex.I)) +
      Complex.I * (∫ y : ℝ in z₀.im..w₀.im, stripIntegrand (w₀.re + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in z₀.im..w₀.im, stripIntegrand (z₀.re + y * Complex.I)) =
      TauCeti.logGamma (3 / 4) - TauCeti.logGamma (1 / 4) := by
  intro z₀ w₀
  set S : Finset ℂ := {1 / 4, -1 / 4}
  have hne : (1 / 4 : ℂ) ≠ -1 / 4 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hz₀_re : z₀.re = -1 / 2 + ε := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = 1 / 2 - ε := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  have hrect_sub : Rectangle z₀ w₀ ⊆ stripDomain := by
    intro z hz
    simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
      uIcc_of_le (by linarith : -1 / 2 + ε ≤ 1 / 2 - ε),
      uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hz
    simp only [stripDomain, mem_ofPred_eq, abs_lt]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hdiff : DifferentiableOn ℂ stripIntegrand (stripDomain \ (↑S : Set ℂ)) := by
    intro z hz
    have hcos : Complex.cos (2 * Real.pi * z) ≠ 0 := by
      rw [ne_eq, cos_two_pi_eq_zero_iff_of_mem_stripDomain hz.1]
      intro hmem
      apply hz.2
      simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      exact hmem
    exact ((analyticAt_num hz.1).differentiableAt.div
      ((analyticAt_den z).differentiableAt) hcos).differentiableWithinAt
  have hmero : ∀ s ∈ S, s ∈ stripDomain → MeromorphicAt stripIntegrand s := by
    intro s _ hs
    exact (analyticAt_num hs).meromorphicAt.fun_div (analyticAt_den s).meromorphicAt
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, rectBoundary z₀ w₀ t ∉ (↑S : Set ℂ) := by
    intro t _ ht
    have hfr := Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ht
    have hre_le : z₀.re ≤ w₀.re := by linarith [hz₀_re, hw₀_re]
    have him_le : z₀.im ≤ w₀.im := by linarith [hz₀_im, hw₀_im]
    rcases ht with h1 | h2
    · rw [h1] at hfr
      have hopen : (1 / 4 : ℂ) ∈ interior (Rectangle z₀ w₀) := by
        rw [Complex.interior_rectangle hre_le him_le]
        simp only [mem_reProdIm, mem_Ioo, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
      exact disjoint_left.1 disjoint_interior_frontier hopen hfr
    · rw [h2] at hfr
      have hopen : (-1 / 4 : ℂ) ∈ interior (Rectangle z₀ w₀) := by
        rw [Complex.interior_rectangle hre_le him_le]
        simp only [mem_reProdIm, mem_Ioo, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
      exact disjoint_left.1 disjoint_interior_frontier hopen hfr
  have hcont : ContinuousOn stripIntegrand (frontier (Rectangle z₀ w₀)) := by
    refine hdiff.continuousOn.mono fun z hz ↦ ?_
    refine ⟨hrect_sub (frontier_subset_iff_isClosed.mpr (isClosed_rectangle z₀ w₀) hz), ?_⟩
    intro hzS
    obtain ⟨t, ht04, rfl⟩ := (image_rectBoundary z₀ w₀) ▸ hz
    exact hoff t (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4) ▸ ht04) hzS
  have hres := TauCeti.Contour.classicalResidueTheorem_starConvex
    starConvex_stripDomain isOpen_stripDomain hdiff hmero
    (isPiecewiseC1On_rectBoundary z₀ w₀)
    (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
    ((rectBoundary_zero z₀ w₀).trans (rectBoundary_four z₀ w₀).symm)
    hoff
  have hint := Complex.integral_rectBoundary hcont
  have hw1 : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 (1 / 4) = 1 := by
    refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
    simp only [mem_reProdIm, mem_Ioo, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
  have hw2 : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 (-1 / 4) = 1 := by
    refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
    simp only [mem_reProdIm, mem_Ioo, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
  rw [hint, smul_eq_mul, smul_eq_mul] at hres
  rw [hres, Finset.sum_pair hne, hw1, hw2, one_mul, one_mul, two_pi_I_mul_sum_residues]

/-! ### Functional Equation and Stirling Growth Bounds for `logGamma` -/

private theorem logGamma_add_one_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    TauCeti.logGamma (s + 1) = TauCeti.logGamma s + Complex.log s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_conv : Convex ℝ U := convex_halfSpace_re_gt 0
  let d : ℂ → ℂ := fun w ↦ TauCeti.logGamma (w + 1) - TauCeti.logGamma w - Complex.log w
  have hslit {w : ℂ} (hw : 0 < w.re) : w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  have hd_diff : DifferentiableOn ℂ d U := by
    intro w hw
    simp only [U, mem_ofPred_eq] at hw
    have hw1 : 0 < (w + 1).re := by simp only [add_re, one_re]; linarith
    have h1 := (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds (hslit hw1))).comp w (differentiableAt_id.add_const 1)
    have h2 := TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds (hslit hw))
    have h3 := Complex.differentiableAt_log (hslit hw)
    exact ((h1.sub h2).sub h3).differentiableWithinAt
  have hd_exp : ∀ w ∈ U, Complex.exp (d w) = 1 := by
    intro w hw
    simp only [U, mem_ofPred_eq] at hw
    have hw1 : 0 < (w + 1).re := by simp only [add_re, one_re]; linarith
    have hw0 : w ≠ 0 := slitPlane_ne_zero (hslit hw)
    have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
    simp only [d, Complex.exp_sub, TauCeti.exp_logGamma (hslit hw1),
      TauCeti.exp_logGamma (hslit hw), Complex.exp_log hw0, Complex.Gamma_add_one w hw0]
    field_simp [hG, hw0]
  have hd_eq : d s = d 1 :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
      (hU_conv.isPreconnected.image d hd_diff.continuousOn)
      (by rintro _ ⟨w, hw, rfl⟩; exact hd_exp w hw)
      ⟨s, hs, rfl⟩ ⟨1, by simp [U], rfl⟩
  have hd1 : d 1 = 0 := by
    simp only [d, one_add_one_eq_two, TauCeti.logGamma_two, Complex.log_one, sub_zero, zero_sub,
      neg_eq_zero]
    rw [← Complex.ofReal_one, TauCeti.logGamma_ofReal zero_lt_one, Real.Gamma_one, Real.log_one,
      ofReal_zero]
  linear_combination hd_eq.trans hd1

private theorem norm_logGamma_le_of_re_nonneg {s : ℂ} (hre : 0 ≤ s.re) (hnorm : 1 ≤ ‖s‖) :
    ‖TauCeti.logGamma s‖ ≤
      2 + (‖s‖ + 1) * (Real.log ‖s‖ + Real.pi) + ‖s‖ + |Real.log (2 * Real.pi)| / 2 := by
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have hst := TauCeti.norm_logGamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    Real.pi_div_two_pos (by linarith [Real.pi_pos]) harg hs0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖s‖ ≤ 2 := div_le_self zero_le_two hnorm
  have hlog : ‖Complex.log s‖ ≤ Real.log ‖s‖ + Real.pi := by
    have hlog_eq : Complex.log s = (Real.log ‖s‖ : ℂ) + (s.arg : ℂ) * Complex.I := by
      rw [← Complex.re_add_im (Complex.log s), Complex.log_re, Complex.log_im]
    calc
      ‖Complex.log s‖ ≤ ‖(Real.log ‖s‖ : ℂ)‖ + ‖(s.arg : ℂ) * Complex.I‖ := by
        rw [hlog_eq]
        exact norm_add_le _ _
      _ = |Real.log ‖s‖| + |s.arg| := by
        rw [norm_mul, Complex.norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ Real.log ‖s‖ + Real.pi := by
        rw [abs_of_nonneg (Real.log_nonneg hnorm)]
        linarith [Complex.abs_arg_le_pi s]
  have hs_half : ‖s - 1 / 2‖ ≤ ‖s‖ + 1 := by
    calc
      ‖s - 1 / 2‖ ≤ ‖s‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖s‖ + 1 := by
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        linarith
  have hmain : ‖(s - 1 / 2) * Complex.log s - s + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)‖ ≤
      (‖s‖ + 1) * (Real.log ‖s‖ + Real.pi) + ‖s‖ + |Real.log (2 * Real.pi)| / 2 := by
    calc
      ‖(s - 1 / 2) * Complex.log s - s + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)‖ ≤
          ‖(s - 1 / 2) * Complex.log s - s‖ + ‖((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)‖ :=
        norm_add_le _ _
      _ ≤ ‖s - 1 / 2‖ * ‖Complex.log s‖ + ‖s‖ + |Real.log (2 * Real.pi) / 2| := by
        have hsub_le := norm_sub_le ((s - 1 / 2) * Complex.log s) s
        rw [norm_mul] at hsub_le
        rw [norm_real, Real.norm_eq_abs]
        linarith
      _ ≤ (‖s‖ + 1) * (Real.log ‖s‖ + Real.pi) + ‖s‖ + |Real.log (2 * Real.pi)| / 2 := by
        rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        gcongr
  have hdecomp : TauCeti.logGamma s =
      (TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s +
        ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))) +
      ((s - 1 / 2) * Complex.log s - s + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) := by ring
  rw [hdecomp]
  linarith [norm_add_le
    (TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s +
      ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)))
    ((s - 1 / 2) * Complex.log s - s + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))]

/-! ### Passing to the Strip Boundary `ε → 0⁺` for Fixed `T ≥ 1` -/

private theorem cos_add_mul_I_re (a b : ℝ) :
    (Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)).re = Real.cos a * Real.cosh b := by
  rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
  simp [sub_re, mul_re, mul_im, I_re, I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cosh_ofReal_re, Complex.sinh_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
    Complex.cosh_ofReal_im, Complex.sinh_ofReal_im]

private theorem norm_cos_two_pi_edge_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (y : ℝ) :
    1 / 2 ≤ ‖Complex.cos (2 * Real.pi * (((1 / 2 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ∧
      1 / 2 ≤
        ‖Complex.cos (2 * Real.pi * (((-1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
  have hcos_pos : 1 / 2 ≤ Real.cos (2 * Real.pi * ε) := by
    have hle : 2 * Real.pi * ε ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
    have hge : 0 ≤ 2 * Real.pi * ε := by positivity
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hge (by linarith [Real.pi_pos]) hle
    rw [Real.cos_pi_div_four] at h1
    have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt 2 / 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    linarith
  have hcosh : 1 ≤ Real.cosh (2 * Real.pi * y) := one_le_cosh (2 * Real.pi * y)
  have h1 : 1 / 2 ≤
      -((Complex.cos (2 * Real.pi * (((1 / 2 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))).re) := by
    have heq : 2 * (Real.pi : ℂ) * (((1 / 2 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        (Real.pi : ℂ) - (((2 * Real.pi * ε : ℝ) + ((-2 * Real.pi * y : ℝ) * Complex.I))) := by
      push_cast
      ring
    rw [heq, Complex.cos_pi_sub, neg_re, neg_neg, cos_add_mul_I_re,
      show -2 * Real.pi * y = -(2 * Real.pi * y) by ring, Real.cosh_neg]
    nlinarith
  have h2 : 1 / 2 ≤
      -((Complex.cos (2 * Real.pi * (((-1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))).re) := by
    have heq : 2 * (Real.pi : ℂ) * (((-1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        -((Real.pi : ℂ) - ((2 * Real.pi * ε : ℝ) + (2 * Real.pi * y : ℝ) * Complex.I)) := by
      push_cast
      ring
    rw [heq, Complex.cos_neg, Complex.cos_pi_sub, neg_re, neg_neg, cos_add_mul_I_re]
    nlinarith
  refine ⟨?_, ?_⟩
  · exact h1.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  · exact h2.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

private theorem tendsto_intervalIntegral_shrinking {g : ℝ → ℂ} (hg : Continuous g)
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hε8 : ∀ n, ε n ≤ 1 / 8)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ in (-1 / 2 + ε n)..(1 / 2 - ε n), g x) atTop
      (𝓝 (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x)) := by
  have hrew : ∀ n : ℕ, ∫ x : ℝ in (-1 / 2 + ε n)..(1 / 2 - ε n), g x =
      ∫ x : ℝ, (Ioc (-1 / 2 + ε n) (1 / 2 - ε n)).indicator g x := by
    intro n
    rw [intervalIntegral.integral_of_le (by linarith [hε8 n]), integral_indicator measurableSet_Ioc]
  have hlim_rew : ∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x =
      ∫ x : ℝ, (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator g x := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_indicator measurableSet_Ioc]
  simp_rw [hrew]
  rw [hlim_rew]
  let bound : ℝ → ℝ := (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator (fun x ↦ ‖g x‖)
  have hbound_int : Integrable bound :=
    (hg.norm.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun n ↦ (hg.aestronglyMeasurable.indicator measurableSet_Ioc))
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_) hbound_int ?_
  · dsimp [bound]
    rw [norm_indicator_eq_indicator_norm]
    refine indicator_le_indicator_of_subset (Ioc_subset_Ioc ?_ ?_) (fun _ ↦ norm_nonneg _) x
    · linarith [hε0 n]
    · linarith [hε0 n]
  · have hae : ∀ᵐ x : ℝ, x ≠ -1 / 2 ∧ x ≠ 1 / 2 := by
      have h1 : ∀ᵐ x : ℝ, x ≠ -1 / 2 := ae_iff.mpr (by simp [measure_singleton])
      have h2 : ∀ᵐ x : ℝ, x ≠ 1 / 2 := ae_iff.mpr (by simp [measure_singleton])
      exact h1.and h2
    filter_upwards [hae] with x ⟨hx1, hx2⟩
    rcases lt_trichotomy x (-1 / 2) with hlt1 | rfl | hgt1
    · have h0 : (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator g x = 0 :=
        indicator_of_notMem (fun h ↦ by linarith [h.1]) _
      rw [h0]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      symm
      exact indicator_of_notMem (fun h ↦ by linarith [h.1, hε0 n]) _
    · exact absurd rfl hx1
    · rcases lt_trichotomy x (1 / 2) with hlt2 | rfl | hgt2
      · have h1 : (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator g x = g x :=
          indicator_of_mem (Set.mem_Ioc.mpr ⟨hgt1, hlt2.le⟩) _
        rw [h1]
        have hlim1 : Tendsto (fun n ↦ -1 / 2 + ε n) atTop (𝓝 (-1 / 2)) := by
          simpa using tendsto_const_nhds (x := (-1 / 2 : ℝ)).add hε_lim
        have hlim2 : Tendsto (fun n ↦ 1 / 2 - ε n) atTop (𝓝 (1 / 2)) := by
          simpa using tendsto_const_nhds (x := (1 / 2 : ℝ)).sub hε_lim
        have hev1 : ∀ᶠ n in atTop, -1 / 2 + ε n < x :=
          hlim1.eventually (eventually_lt_nhds hgt1)
        have hev2 : ∀ᶠ n in atTop, x ≤ 1 / 2 - ε n :=
          (hlim2.eventually (eventually_gt_nhds hlt2)).mono fun _ hn ↦ hn.le
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev1, hev2] with n hn1 hn2
        symm
        exact indicator_of_mem (Set.mem_Ioc.mpr ⟨hn1, hn2⟩) _
      · exact absurd rfl hx2
      · have h0 : (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator g x = 0 :=
          indicator_of_notMem (fun h ↦ by linarith [h.2]) _
        rw [h0]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        symm
        exact indicator_of_notMem (fun h ↦ by linarith [h.2, hε0 n]) _

private theorem vertical_limit_as_eps_zero {T : ℝ} (hT : 1 ≤ T) :
    TauCeti.logGamma (3 / 4) - TauCeti.logGamma (1 / 4) =
      (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (-T : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (T : ℝ) * Complex.I)) +
        ∫ y : ℝ in (-T)..T, Complex.log ((y : ℂ) * Complex.I) /
          (Real.cosh (2 * Real.pi * y) : ℂ) := by
  let ε : ℕ → ℝ := fun n ↦ 1 / (8 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_le : ∀ n, ε n ≤ 1 / 8 := fun n ↦ by
    dsimp [ε]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 8))
    simpa [ε] using h
  have hhoriz_cont (s : ℝ) (hs : s ≠ 0) :
      Continuous (fun x : ℝ ↦ stripIntegrand ((x : ℂ) + (s : ℂ) * Complex.I)) := by
    have hden : ∀ x : ℝ, Complex.cos (2 * Real.pi * ((x : ℂ) + (s : ℂ) * Complex.I)) ≠ 0 := by
      intro x h0
      rw [Complex.cos_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have him : s = 0 := by
        simpa using congrArg Complex.im hk
      exact hs him
    have hnum : Continuous (fun x : ℝ ↦
        Complex.I * TauCeti.logGamma (1 / 2 + ((x : ℂ) + (s : ℂ) * Complex.I))) := by
      refine continuous_const.mul (TauCeti.differentiableOn_logGamma.continuousOn.comp_continuous
        (by fun_prop) fun x ↦ ?_)
      refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      simp [hs]
    exact hnum.div ((Complex.differentiable_cos.continuous.comp (by fun_prop))) hden
  have hbot_lim := tendsto_intervalIntegral_shrinking (hhoriz_cont (-T) (by linarith))
    hε_pos hε_le hε_lim
  have htop_lim := tendsto_intervalIntegral_shrinking (hhoriz_cont T (by linarith))
    hε_pos hε_le hε_lim
  let V : ℕ → ℝ → ℂ := fun n y ↦
    Complex.I * stripIntegrand (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
      Complex.I * stripIntegrand (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let V_lim : ℝ → ℂ := fun y ↦
    Complex.log ((y : ℂ) * Complex.I) / (Real.cosh (2 * Real.pi * y) : ℂ)
  have hV_simp : ∀ n y, V n y =
      TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) -
      TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    intro n y
    dsimp [V, stripIntegrand]
    have h1 : (1 / 2 : ℂ) + (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
    have h2 : (1 / 2 : ℂ) + (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]
    have hi1 :
        Complex.I * (Complex.I * TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
        TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      rw [← mul_div_assoc, ← mul_assoc, Complex.I_mul_I]
      ring
    have hi2 : Complex.I * (Complex.I * TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
        TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      rw [← mul_div_assoc, ← mul_assoc, Complex.I_mul_I]
      ring
    rw [hi1, hi2]
  have hcos_lim_r (y : ℝ) :
      Tendsto (fun n ↦ -Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 ((Real.cosh (2 * Real.pi * y) : ℂ))) := by
    have harg : Tendsto (fun n ↦ 2 * (Real.pi : ℂ) *
        (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 ((Real.pi : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I)) := by
      have h := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hε_lim).ofReal.add
        (tendsto_const_nhds (x := (y : ℂ) * Complex.I))).const_mul (2 * (Real.pi : ℂ))
      convert h using 2
      push_cast
      ring
    have hc := (Complex.continuous_cos.tendsto _).comp harg |>.neg
    have hval : -Complex.cos ((Real.pi : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I) =
        (Real.cosh (2 * Real.pi * y) : ℂ) := by
      rw [Complex.cos_add, Complex.cos_pi, Complex.sin_pi]
      simp [Complex.cos_mul_I, Complex.ofReal_cosh]
    rwa [hval] at hc
  have hcos_lim_l (y : ℝ) :
      Tendsto
        (fun n ↦ -Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 ((Real.cosh (2 * Real.pi * y) : ℂ))) := by
    have harg : Tendsto (fun n ↦ 2 * (Real.pi : ℂ) *
        (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 (-(Real.pi : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I)) := by
      have h := (((tendsto_const_nhds (x := (-1 / 2 : ℝ))).add hε_lim).ofReal.add
        (tendsto_const_nhds (x := (y : ℂ) * Complex.I))).const_mul (2 * (Real.pi : ℂ))
      convert h using 2
      push_cast
      ring
    have hc := (Complex.continuous_cos.tendsto _).comp harg |>.neg
    have hval : -Complex.cos (-(Real.pi : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I) =
        (Real.cosh (2 * Real.pi * y) : ℂ) := by
      have heq : -(Real.pi : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I =
          -((Real.pi : ℂ) - (2 * Real.pi * y : ℝ) * Complex.I) := by ring
      rw [heq, Complex.cos_neg, Complex.cos_pi_sub, neg_neg, Complex.cos_mul_I,
        Complex.ofReal_cosh]
    rwa [hval] at hc
  have hV_ptwise : ∀ y : ℝ, y ≠ 0 → Tendsto (fun n ↦ V n y) atTop (𝓝 (V_lim y)) := by
    intro y hy
    have hcosh_ne : (Real.cosh (2 * Real.pi * y) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hslit1 : (1 : ℂ) + (y : ℂ) * Complex.I ∈ slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      simp
    have hslity : (y : ℂ) * Complex.I ∈ slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      simpa using hy
    have hg1_cont : ContinuousAt TauCeti.logGamma ((1 : ℂ) + (y : ℂ) * Complex.I) :=
      TauCeti.differentiableOn_logGamma.continuousOn.continuousAt (isOpen_slitPlane.mem_nhds hslit1)
    have hlim_r : Tendsto (fun n ↦ TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (TauCeti.logGamma ((1 : ℂ) + (y : ℂ) * Complex.I))) := by
      refine hg1_cont.tendsto.comp ?_
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim).ofReal.add
        (tendsto_const_nhds (x := (y : ℂ) * Complex.I)))
      simpa using h
    have hlim_l1 : Tendsto (fun n ↦ TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I + 1))
        atTop (𝓝 (TauCeti.logGamma ((1 : ℂ) + (y : ℂ) * Complex.I))) := by
      refine hg1_cont.tendsto.comp ?_
      have h := ((hε_lim.ofReal.add (tendsto_const_nhds (x := (y : ℂ) * Complex.I))).add
        (tendsto_const_nhds (x := (1 : ℂ))))
      convert h using 2
      simp [add_comm]
    have hlim_l2 : Tendsto (fun n ↦ Complex.log (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.log ((y : ℂ) * Complex.I))) := by
      refine (Complex.differentiableAt_log hslity).continuousAt.tendsto.comp ?_
      have h := hε_lim.ofReal.add (tendsto_const_nhds (x := (y : ℂ) * Complex.I))
      simpa using h
    have hrew : ∀ n, V n y =
        TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
          (-Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) -
        (TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I + 1) -
          Complex.log (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
          (-Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      intro n
      rw [hV_simp]
      have hre_pos : 0 < (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp [hε_pos n]
      rw [logGamma_add_one_of_re_pos hre_pos]
      ring
    simp_rw [hrew]
    have ht1 := hlim_r.div (hcos_lim_r y) hcosh_ne
    have ht2 := (hlim_l1.sub hlim_l2).div (hcos_lim_l y) hcosh_ne
    convert ht1.sub ht2 using 2
    dsimp [V_lim]
    ring
  set M : ℝ := 2 + (3 + T + 1) * (Real.log (3 + T) + Real.pi) + (3 + T) +
    |Real.log (2 * Real.pi)| / 2
  let bound : ℝ → ℝ := fun y ↦ 4 * M + 4 * (|Real.log (7 / 8)| + Real.log (3 + T) + Real.pi) +
    2 * |Real.log (|y|)|
  have hbound_int : IntegrableOn bound (Ioc (-T) T) := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ 4 * M + 4 * (|Real.log (7 / 8)| + Real.log (3 + T) +
        Real.pi)) (Ioc (-T) T) := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h2 : IntegrableOn (fun y : ℝ ↦ 2 * |Real.log (|y|)|) (Ioc (-T) T) := by
      have hlog : IntervalIntegrable (fun y : ℝ ↦ Real.log ‖y‖) volume (-T) T :=
        MeromorphicOn.id.intervalIntegrable_log_norm
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      simpa [Real.norm_eq_abs] using hlog.norm.const_mul 2
    exact h1.add h2
  have hV_meas : ∀ n, AEStronglyMeasurable (V n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    have hcont : Continuous (fun y : ℝ ↦ V n y) := by
      simp_rw [hV_simp n]
      have hc1 : Continuous (fun y : ℝ ↦
          TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        refine TauCeti.differentiableOn_logGamma.continuousOn.comp_continuous
          (by fun_prop) fun y ↦ ?_
        refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        simp
        linarith [hε_le n]
      have hc2 : Continuous (fun y : ℝ ↦
          TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        refine TauCeti.differentiableOn_logGamma.continuousOn.comp_continuous
          (by fun_prop) fun y ↦ ?_
        refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        simp [hε_pos n]
      have hd1 : ∀ y : ℝ,
          -Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
        intro y
        have h := (norm_cos_two_pi_edge_ge (hε_pos n).le (hε_le n) y).1
        intro h0
        rw [neg_eq_zero.mp h0, norm_zero] at h
        linarith
      have hd2 : ∀ y : ℝ,
          -Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
        intro y
        have h := (norm_cos_two_pi_edge_ge (hε_pos n).le (hε_le n) y).2
        intro h0
        rw [neg_eq_zero.mp h0, norm_zero] at h
        linarith
      exact (hc1.div ((Complex.differentiable_cos.continuous.comp (by fun_prop)).neg) hd1).sub
        (hc2.div ((Complex.differentiable_cos.continuous.comp (by fun_prop)).neg) hd2)
    exact hcont.aestronglyMeasurable
  have hV_bound : ∀ n, ∀ᵐ y ∂(volume.restrict (Ioc (-T) T)), ‖V n y‖ ≤ bound y := by
    intro n
    have hy0 : ∀ᵐ y ∂(volume.restrict (Ioc (-T) T)), y ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hy0] with y hy hy_ne
    rw [hV_simp]
    obtain ⟨hden1, hden2⟩ := norm_cos_two_pi_edge_ge (hε_pos n).le (hε_le n) y
    have hy_abs : |y| ≤ T := abs_le.mpr ⟨hy.1.le, hy.2⟩
    have hlog_step {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
        ‖TauCeti.logGamma ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          M + |Real.log ‖(u : ℂ) + (y : ℂ) * Complex.I‖| + Real.pi := by
      let s : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
      have hs_re : 0 < s.re := by simp [s, hu0]
      rw [show TauCeti.logGamma s = TauCeti.logGamma (s + 1) - Complex.log s by
        linear_combination -(logGamma_add_one_of_re_pos hs_re)]
      have hs1_re : 0 ≤ (s + 1).re := by simp [s]; linarith
      have hs1_ge : 1 ≤ ‖s + 1‖ := by
        have hre : 1 ≤ (s + 1).re := by simp [s]; linarith
        exact hre.trans (Complex.re_le_norm _)
      have hs1_le : ‖s + 1‖ ≤ 3 + T := by
        calc
          ‖s + 1‖ ≤ ‖(u : ℂ) + 1‖ + ‖(y : ℂ) * Complex.I‖ := by
            rw [show s + 1 = ((u : ℂ) + 1) + (y : ℂ) * Complex.I by simp [s]; ring]
            exact norm_add_le _ _
          _ = |u + 1| + |y| := by
            rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs, norm_mul,
              Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs]
          _ ≤ 3 + T := by
            rw [abs_of_nonneg (by linarith)]
            linarith
      have hst := norm_logGamma_le_of_re_nonneg hs1_re hs1_ge
      have hst_M : ‖TauCeti.logGamma (s + 1)‖ ≤ M := by
        refine hst.trans ?_
        dsimp [M]
        have hlog_le : Real.log ‖s + 1‖ ≤ Real.log (3 + T) :=
          Real.log_le_log (by linarith) hs1_le
        have hlog_nonneg : 0 ≤ Real.log ‖s + 1‖ + Real.pi := by
          linarith [Real.log_nonneg hs1_ge, Real.pi_pos]
        nlinarith
      have hlog_s : ‖Complex.log s‖ ≤ |Real.log ‖s‖| + Real.pi := by
        rw [← Complex.re_add_im (Complex.log s), Complex.log_re, Complex.log_im]
        calc
          ‖(Real.log ‖s‖ : ℂ) + (s.arg : ℂ) * Complex.I‖ ≤
              ‖(Real.log ‖s‖ : ℂ)‖ + ‖(s.arg : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |Real.log ‖s‖| + |s.arg| := by
            rw [norm_mul, Complex.norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
          _ ≤ |Real.log ‖s‖| + Real.pi := by linarith [Complex.abs_arg_le_pi s]
      linarith [norm_sub_le (TauCeti.logGamma (s + 1)) (Complex.log s)]
    have hb1 : ‖TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M + (|Real.log (7 / 8)| + Real.log (3 + T) + Real.pi) := by
      have h := hlog_step (u := 1 - ε n) (by linarith [hε_le n]) (by linarith [hε_pos n])
      refine h.trans ?_
      have hn_ge : 7 / 8 ≤ ‖((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
        have hre : 7 / 8 ≤ (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by
          simp; linarith [hε_le n]
        exact hre.trans (Complex.re_le_norm _)
      have hn_le : ‖((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ 3 + T := by
        calc
          ‖((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤
              ‖((1 - ε n : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ ≤ 1 + T := by
            rw [norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by linarith [hε_le n])]
            linarith [hε_pos n]
          _ ≤ 3 + T := by linarith
      have habs : |Real.log ‖((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖| ≤
          |Real.log (7 / 8)| + Real.log (3 + T) := by
        rw [abs_le]
        constructor
        · have h1 : Real.log (7 / 8) ≤ Real.log ‖((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ :=
            Real.log_le_log (by norm_num) hn_ge
          have h2 : 0 ≤ Real.log (3 + T) := Real.log_nonneg (by linarith)
          linarith [neg_abs_le (Real.log (7 / 8))]
        · have h1 : Real.log ‖((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ Real.log (3 + T) :=
            Real.log_le_log (by linarith) hn_le
          linarith [abs_nonneg (Real.log (7 / 8))]
      linarith
    have hb2 : ‖TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M + (Real.log (3 + T) + Real.pi) + |Real.log (|y|)| := by
      have h := hlog_step (u := ε n) (hε_pos n) (by linarith [hε_le n])
      refine h.trans ?_
      have hn_ge : |y| ≤ ‖((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
        have him : |y| = |(((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I).im| := by simp
        rw [him]
        exact Complex.abs_im_le_norm _
      have hn_le : ‖((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ 3 + T := by
        calc
          ‖((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤
              ‖((ε n : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ ≤ 1 + T := by
            rw [norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, norm_real,
              Real.norm_eq_abs, abs_of_nonneg (hε_pos n).le]
            linarith [hε_le n]
          _ ≤ 3 + T := by linarith
      have habs : |Real.log ‖((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖| ≤
          |Real.log (|y|)| + Real.log (3 + T) := by
        rw [abs_le]
        constructor
        · have h1 : Real.log (|y|) ≤ Real.log ‖((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ :=
            Real.log_le_log (abs_pos.mpr hy_ne) hn_ge
          have h2 : 0 ≤ Real.log (3 + T) := Real.log_nonneg (by linarith)
          linarith [neg_abs_le (Real.log (|y|))]
        · have h1 : Real.log ‖((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ Real.log (3 + T) :=
            Real.log_le_log (abs_pos.mpr hy_ne |>.trans_le hn_ge) hn_le
          linarith [abs_nonneg (Real.log (|y|))]
      linarith
    have hq1 : ‖TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        2 * (M + (|Real.log (7 / 8)| + Real.log (3 + T) + Real.pi)) := by
      rw [norm_div, norm_neg, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))]
    have hq2 : ‖TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        2 * (M + (Real.log (3 + T) + Real.pi) + |Real.log (|y|)|) := by
      rw [norm_div, norm_neg, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))]
    have htri := norm_sub_le
      (TauCeti.logGamma (((1 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
      (TauCeti.logGamma (((ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (-Complex.cos (2 * Real.pi * (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
    refine htri.trans ?_
    dsimp [bound]
    linarith [abs_nonneg (Real.log (7 / 8))]
  have hvert_lim : Tendsto (fun n : ℕ ↦ ∫ y : ℝ in (-T)..T, V n y) atTop
      (𝓝 (∫ y : ℝ in (-T)..T, V_lim y)) := by
    have hrew : ∀ n : ℕ, ∫ y : ℝ in (-T)..T, V n y = ∫ y in Ioc (-T) T, V n y :=
      fun _ ↦ intervalIntegral.integral_of_le (by linarith)
    have hlim_rew : ∫ y : ℝ in (-T)..T, V_lim y = ∫ y in Ioc (-T) T, V_lim y :=
      intervalIntegral.integral_of_le (by linarith)
    simp_rw [hrew]
    rw [hlim_rew]
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hV_meas) (Eventually.of_forall hV_bound) hbound_int ?_
    have hy0 : ∀ᵐ y ∂(volume.restrict (Ioc (-T) T)), y ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
    filter_upwards [hy0] with y hy
    exact hV_ptwise y hy
  have hconst_lim : Tendsto (fun n : ℕ ↦
      (∫ x : ℝ in (-1 / 2 + ε n)..(1 / 2 - ε n), stripIntegrand (x + (-T : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-1 / 2 + ε n)..(1 / 2 - ε n), stripIntegrand (x + (T : ℝ) * Complex.I)) +
        ∫ y : ℝ in (-T)..T, V n y) atTop
      (𝓝 ((∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (-T : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (T : ℝ) * Complex.I)) +
        ∫ y : ℝ in (-T)..T, V_lim y)) :=
    (hbot_lim.sub htop_lim).add hvert_lim
  have hconst_eq : ∀ n : ℕ,
      (∫ x : ℝ in (-1 / 2 + ε n)..(1 / 2 - ε n), stripIntegrand (x + (-T : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-1 / 2 + ε n)..(1 / 2 - ε n), stripIntegrand (x + (T : ℝ) * Complex.I)) +
        ∫ y : ℝ in (-T)..T, V n y =
      TauCeti.logGamma (3 / 4) - TauCeti.logGamma (1 / 4) := by
    intro n
    have hrect := rect_integral_stripIntegrand (hε_pos n) (by linarith [hε_le n]) (by linarith)
    dsimp only at hrect
    have hz_re : (((-1 / 2 + ε n : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -1 / 2 + ε n := by simp
    have hz_im : (((-1 / 2 + ε n : ℝ) : ℂ) - (T : ℂ) * Complex.I).im = -T := by simp
    have hw_re : (((1 / 2 - ε n : ℝ) : ℂ) + (T : ℂ) * Complex.I).re = 1 / 2 - ε n := by simp
    have hw_im : (((1 / 2 - ε n : ℝ) : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
    rw [hz_re, hz_im, hw_re, hw_im] at hrect
    have hc_r : Continuous (fun y : ℝ ↦
        stripIntegrand (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      dsimp [stripIntegrand]
      refine (continuous_const.mul (TauCeti.differentiableOn_logGamma.continuousOn.comp_continuous
        (by fun_prop) fun y ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ?_))).div
        (Complex.differentiable_cos.continuous.comp (by fun_prop)) fun y ↦ ?_
      · simp; linarith [hε_le n]
      · have h := (norm_cos_two_pi_edge_ge (hε_pos n).le (hε_le n) y).1
        intro h0; rw [h0, norm_zero] at h; linarith
    have hc_l : Continuous (fun y : ℝ ↦
        stripIntegrand (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      dsimp [stripIntegrand]
      refine (continuous_const.mul (TauCeti.differentiableOn_logGamma.continuousOn.comp_continuous
        (by fun_prop) fun y ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ?_))).div
        (Complex.differentiable_cos.continuous.comp (by fun_prop)) fun y ↦ ?_
      · simp; linarith [hε_pos n]
      · have h := (norm_cos_two_pi_edge_ge (hε_pos n).le (hε_le n) y).2
        intro h0; rw [h0, norm_zero] at h; linarith
    have hsub_int : Complex.I * (∫ y : ℝ in (-T)..T,
        stripIntegrand (((1 / 2 - ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T)..T,
          stripIntegrand (((-1 / 2 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-T)..T, V n y := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_smul]
      simp only [smul_eq_mul]
      rw [← intervalIntegral.integral_sub
        ((hc_r.const_mul Complex.I).intervalIntegrable (-T) T)
        ((hc_l.const_mul Complex.I).intervalIntegrable (-T) T)]
    rw [← hrect, ← hsub_int]
    exact (add_sub_assoc _ _ _).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst_eq n).symm) hconst_lim

/-! ### Horizontal Decay as `T → ∞` and Main Evaluation -/

private theorem norm_cos_ge_sinh_im (a b : ℝ) :
    Real.sinh (|b|) ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have hcos_eq : Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I) =
      (Real.cos a * Real.cosh b : ℝ) - (Real.sin a * Real.sinh b : ℝ) * Complex.I := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    ring
  have hnsq : Complex.normSq (Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)) =
      (Real.cos a * Real.cosh b) ^ 2 + (Real.sin a * Real.sinh b) ^ 2 := by
    rw [hcos_eq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, sub_im, mul_im, add_zero, zero_sub]
    ring
  have hge_sq : Real.sinh (|b|) ^ 2 ≤
      Complex.normSq (Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)) := by
    rw [hnsq]
    have habs_sq : Real.sinh (|b|) ^ 2 = Real.sinh b ^ 2 := by
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb, Real.sinh_neg, neg_sq]
    rw [habs_sq]
    have h1 : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := Real.cosh_sq b
    have h2 : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
    nlinarith [sq_nonneg (Real.cos a), sq_nonneg (Real.sinh b)]
  have hsinh_nn : 0 ≤ Real.sinh (|b|) := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-|b|) ≤ Real.exp (|b|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg b])
    linarith
  rw [Complex.norm_def]
  calc
    Real.sinh (|b|) = Real.sqrt (Real.sinh (|b|) ^ 2) := (Real.sqrt_sq hsinh_nn).symm
    _ ≤ Real.sqrt (Complex.normSq (Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I))) :=
      Real.sqrt_le_sqrt hge_sq

private theorem norm_horizontal_integral_le {s : ℝ} (hs : 1 ≤ |s|) :
    ‖∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤
      4 * (2 + (2 * |s| + 1) * (2 * |s| + Real.pi) + 2 * |s| +
        |Real.log (2 * Real.pi)| / 2) * Real.exp (-2 * Real.pi * |s|) := by
  have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 4 * (2 + (2 * |s| + 1) * (2 * |s| + Real.pi) + 2 * |s| +
      |Real.log (2 * Real.pi)| / 2) * Real.exp (-2 * Real.pi * |s|))
    fun x hx ↦ ?_).trans ?_
  · rw [uIoc_of_le (by norm_num)] at hx
    have hx_le : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    let w : ℂ := 1 / 2 + ((x : ℂ) + (s : ℂ) * Complex.I)
    have hw_re : 0 ≤ w.re := by
      simp only [w, add_re, one_div, inv_re, normSq_ofNat, re_ofNat, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      linarith [hx.1]
    have hw_ge : 1 ≤ ‖w‖ := by
      have him : |s| ≤ ‖w‖ := by
        have : |w.im| = |s| := by simp [w]
        rw [← this]
        exact Complex.abs_im_le_norm w
      linarith
    have hw_le : ‖w‖ ≤ 2 * |s| := by
      calc
        ‖w‖ ≤ ‖(1 / 2 : ℂ) + (x : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := by
          rw [show w = ((1 / 2 : ℂ) + (x : ℂ)) + (s : ℂ) * Complex.I by simp [w]; ring]
          exact norm_add_le _ _
        _ ≤ 1 + |s| := by
          rw [norm_mul, Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs]
          have h1 : ‖(1 / 2 : ℂ) + (x : ℂ)‖ ≤ 1 := by
            calc
              ‖(1 / 2 : ℂ) + (x : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
              _ ≤ 1 := by
                have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
                rw [norm_real, Real.norm_eq_abs]
                linarith
          linarith
        _ ≤ 2 * |s| := by linarith
    have hnum : ‖Complex.I * TauCeti.logGamma w‖ ≤
        2 + (2 * |s| + 1) * (2 * |s| + Real.pi) + 2 * |s| +
          |Real.log (2 * Real.pi)| / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_logGamma_le_of_re_nonneg hw_re hw_ge).trans ?_
      have hlog : Real.log ‖w‖ ≤ 2 * |s| :=
        (Real.log_le_self (by linarith)).trans hw_le
      have hnonneg : 0 ≤ Real.log ‖w‖ + Real.pi := by linarith [Real.log_nonneg hw_ge, Real.pi_pos]
      nlinarith
    have hden : (1 / 4 : ℝ) * Real.exp (2 * Real.pi * |s|) ≤
        ‖Complex.cos (2 * Real.pi * ((x : ℂ) + (s : ℂ) * Complex.I))‖ := by
      have heq : 2 * (Real.pi : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I) =
          (2 * Real.pi * x : ℝ) + (2 * Real.pi * s : ℝ) * Complex.I := by
        push_cast
        ring
      have hsinh : Real.sinh (2 * Real.pi * |s|) ≤
          ‖Complex.cos (2 * Real.pi * ((x : ℂ) + (s : ℂ) * Complex.I))‖ := by
        rw [heq]
        have habs : |2 * Real.pi * s| = 2 * Real.pi * |s| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        simpa [habs] using norm_cos_ge_sinh_im (2 * Real.pi * x) (2 * Real.pi * s)
      have hexp_neg :
          Real.exp (-(2 * Real.pi * |s|)) ≤ (1 / 2 : ℝ) * Real.exp (2 * Real.pi * |s|) := by
        have hpos_arg : 0 ≤ 2 * Real.pi * |s| := by positivity
        have h1 : Real.exp (-(2 * Real.pi * |s|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : 2 ≤ Real.exp (2 * Real.pi * |s|) := by
          have := Real.add_one_le_exp (2 * Real.pi * |s|)
          nlinarith [Real.pi_pos, Real.two_le_pi]
        linarith
      have hsinh_ge :
          (1 / 4 : ℝ) * Real.exp (2 * Real.pi * |s|) ≤ Real.sinh (2 * Real.pi * |s|) := by
        rw [Real.sinh_eq]
        linarith
      exact hsinh_ge.trans hsinh
    have hden_pos : 0 < ‖Complex.cos (2 * Real.pi * ((x : ℂ) + (s : ℂ) * Complex.I))‖ :=
      lt_of_lt_of_le (by positivity) hden
    dsimp [stripIntegrand]
    rw [norm_div, div_le_iff₀ hden_pos]
    have hinv : (Real.exp (2 * Real.pi * |s|))⁻¹ = Real.exp (-2 * Real.pi * |s|) := by
      rw [← Real.exp_neg]
      ring_nf
    calc
      ‖Complex.I * TauCeti.logGamma w‖ ≤
          2 + (2 * |s| + 1) * (2 * |s| + Real.pi) + 2 * |s| + |Real.log (2 * Real.pi)| / 2 := hnum
      _ = (4 * (2 + (2 * |s| + 1) * (2 * |s| + Real.pi) + 2 * |s| +
            |Real.log (2 * Real.pi)| / 2) * Real.exp (-2 * Real.pi * |s|)) *
          ((1 / 4 : ℝ) * Real.exp (2 * Real.pi * |s|)) := by
          rw [← hinv]
          field_simp [Real.exp_ne_zero _]
      _ ≤ (4 * (2 + (2 * |s| + 1) * (2 * |s| + Real.pi) + 2 * |s| +
            |Real.log (2 * Real.pi)| / 2) * Real.exp (-2 * Real.pi * |s|)) *
          ‖Complex.cos (2 * Real.pi * ((x : ℂ) + (s : ℂ) * Complex.I))‖ := by
          gcongr
  · rw [hlen, mul_one]

/-- **Lemma 3.2 (`\label{integral}`) of Chamizo (`arXiv:2107.07245`)**:
for `I = (1 / π) ∫₀^∞ (log t / cosh t) dt`,
`exp(I) = (Γ(3/4) / Γ(1/4)) √(2π)`. -/
theorem exp_gammaCoshLogIntegral :
    Real.exp gammaCoshLogIntegral =
      (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) * Real.sqrt (2 * Real.pi) := by
  let T : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  have hT_ge : ∀ m : ℕ, 1 ≤ T m := fun m ↦ by
    dsimp [T]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hT_lim : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hpoly_lim : Tendsto (fun m : ℕ ↦
      4 * (2 + (2 * T m + 1) * (2 * T m + Real.pi) + 2 * T m +
        |Real.log (2 * Real.pi)| / 2) * Real.exp (-2 * Real.pi * T m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ 0 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have harg : Tendsto (fun m : ℕ ↦ 2 * Real.pi * T m) atTop atTop :=
      hT_lim.const_mul_atTop (by positivity)
    have ht0 := h0.comp harg
    have ht1 := h1.comp harg
    have ht2 := h2.comp harg
    set C0 : ℝ := 4 * (2 + Real.pi + |Real.log (2 * Real.pi)| / 2)
    set C1 : ℝ := (4 * (2 * Real.pi + 4)) / (2 * Real.pi)
    set C2 : ℝ := 16 / (2 * Real.pi) ^ 2
    have hcomb : Tendsto (fun m : ℕ ↦
        C0 * ((2 * Real.pi * T m) ^ 0 * Real.exp (-(2 * Real.pi * T m))) +
        C1 * ((2 * Real.pi * T m) ^ 1 * Real.exp (-(2 * Real.pi * T m))) +
        C2 * ((2 * Real.pi * T m) ^ 2 * Real.exp (-(2 * Real.pi * T m)))) atTop (𝓝 0) := by
      simpa using ((ht0.const_mul C0).add (ht1.const_mul C1)).add (ht2.const_mul C2)
    refine hcomb.congr fun m ↦ ?_
    dsimp [Function.comp_apply, C0, C1, C2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show -(2 * Real.pi * T m) = -2 * Real.pi * T m by ring]
    field_simp [hpi]
    ring
  have hbot_zero : Tendsto (fun m : ℕ ↦
      (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (-T m : ℝ) * Complex.I)).re)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) hpoly_lim
    rw [Real.norm_eq_abs]
    have habs : |-T m| = T m := by rw [abs_neg, abs_of_pos (by linarith [hT_ge m])]
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [habs] using norm_horizontal_integral_le (s := -T m) (by linarith [hT_ge m])
  have htop_zero : Tendsto (fun m : ℕ ↦
      (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (T m : ℝ) * Complex.I)).re)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) hpoly_lim
    rw [Real.norm_eq_abs]
    have habs : |T m| = T m := abs_of_pos (by linarith [hT_ge m])
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [habs] using norm_horizontal_integral_le (s := T m) (by linarith [hT_ge m])
  have hvert_re_eq : ∀ m : ℕ,
      (∫ y : ℝ in (-T m)..(T m),
        Complex.log ((y : ℂ) * Complex.I) / (Real.cosh (2 * Real.pi * y) : ℂ)).re =
      ∫ y : ℝ, (Ioc (-T m) (T m)).indicator
        (fun y : ℝ ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y)) y := by
    intro m
    have hint_m : IntervalIntegrable
        (fun y : ℝ ↦ Complex.log ((y : ℂ) * Complex.I) / (Real.cosh (2 * Real.pi * y) : ℂ))
        volume (-T m) (T m) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hT_ge m])]
      have hdom : IntegrableOn (fun y : ℝ ↦ |Real.log (|y|)| + Real.pi) (Ioc (-T m) (T m)) := by
        have h1 : IntegrableOn (fun y : ℝ ↦ |Real.log (|y|)|) (Ioc (-T m) (T m)) := by
          have hlog : IntervalIntegrable (fun y : ℝ ↦ Real.log ‖y‖) volume (-T m) (T m) :=
            MeromorphicOn.id.intervalIntegrable_log_norm
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hT_ge m])]
          simpa [Real.norm_eq_abs] using hlog.norm
        exact h1.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      refine hdom.mono' ?_ ?_
      · have hmeas : Measurable (fun y : ℝ ↦
            Complex.log ((y : ℂ) * Complex.I) / (Real.cosh (2 * Real.pi * y) : ℂ)) :=
          (Complex.measurable_log.comp (by fun_prop)).div (by fun_prop)
        exact hmeas.aestronglyMeasurable
      · have hy0 : ∀ᵐ y ∂(volume.restrict (Ioc (-T m) (T m))), y ≠ 0 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
        filter_upwards [hy0] with y hy
        rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
        have hcosh1 : 1 ≤ Real.cosh (2 * Real.pi * y) := one_le_cosh (2 * Real.pi * y)
        have hle1 : ‖Complex.log ((y : ℂ) * Complex.I)‖ / Real.cosh (2 * Real.pi * y) ≤
            ‖Complex.log ((y : ℂ) * Complex.I)‖ :=
          div_le_self (norm_nonneg _) hcosh1
        have hle2 : ‖Complex.log ((y : ℂ) * Complex.I)‖ ≤ |Real.log (|y|)| + Real.pi := by
          rw [← Complex.re_add_im (Complex.log ((y : ℂ) * Complex.I)), Complex.log_re,
            Complex.log_im]
          calc
            ‖(Real.log ‖(y : ℂ) * Complex.I‖ : ℂ) +
                (((y : ℂ) * Complex.I).arg : ℂ) * Complex.I‖ ≤
                ‖(Real.log ‖(y : ℂ) * Complex.I‖ : ℂ)‖ +
                  ‖(((y : ℂ) * Complex.I).arg : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |Real.log (|y|)| + |((y : ℂ) * Complex.I).arg| := by
              rw [norm_mul, Complex.norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs]
            _ ≤ |Real.log (|y|)| + Real.pi := by
              linarith [Complex.abs_arg_le_pi ((y : ℂ) * Complex.I)]
        exact hle1.trans hle2
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_m,
      intervalIntegral.integral_of_le (by linarith [hT_ge m]),
      integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    simp only [Complex.reCLM_apply, div_ofReal_re, Complex.log_re, norm_mul, Complex.norm_I,
      mul_one, norm_real, Real.norm_eq_abs]
  have hvert_lim : Tendsto (fun m : ℕ ↦
      (∫ y : ℝ in (-T m)..(T m),
        Complex.log ((y : ℂ) * Complex.I) / (Real.cosh (2 * Real.pi * y) : ℂ)).re)
      atTop (𝓝 (gammaCoshLogIntegral - Real.log (Real.sqrt (2 * Real.pi)))) := by
    simp_rw [hvert_re_eq]
    rw [← integral_log_abs_div_cosh_two_pi]
    let g : ℝ → ℝ := fun y ↦ Real.log (|y|) / Real.cosh (2 * Real.pi * y)
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
      (Eventually.of_forall fun m ↦
        (integrable_log_abs_div_cosh_two_pi.aestronglyMeasurable.indicator measurableSet_Ioc))
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun y ↦ ?_)
      integrable_log_abs_div_cosh_two_pi.norm ?_
    · by_cases hy : y ∈ Ioc (-T m) (T m)
      · simp only [hy, indicator_of_mem, g, le_refl]
      · simp only [hy, not_false_eq_true, indicator_of_notMem, norm_zero, norm_nonneg]
    · filter_upwards with y
      have h1 : ∀ᶠ m in atTop, -T m < y := by
        have h := (tendsto_neg_atTop_atBot.comp hT_lim).eventually (eventually_lt_atBot y)
        simpa using h
      have h2 : ∀ᶠ m in atTop, y ≤ T m := by
        have h := hT_lim.eventually (eventually_ge_atTop y)
        simpa using h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1, h2] with m hm1 hm2
      symm
      exact indicator_of_mem (Set.mem_Ioc.mpr ⟨hm1, hm2⟩) _
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      ((∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (-T m : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (T m : ℝ) * Complex.I)) +
        ∫ y : ℝ in (-T m)..(T m),
          Complex.log ((y : ℂ) * Complex.I) / (Real.cosh (2 * Real.pi * y) : ℂ)).re)
      atTop (𝓝 (gammaCoshLogIntegral - Real.log (Real.sqrt (2 * Real.pi)))) := by
    have h := (hbot_zero.sub htop_zero).add hvert_lim
    simpa [add_re, sub_re] using h
  have hconst_re : ∀ m : ℕ,
      ((∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (-T m : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), stripIntegrand (x + (T m : ℝ) * Complex.I)) +
        ∫ y : ℝ in (-T m)..(T m),
          Complex.log ((y : ℂ) * Complex.I) / (Real.cosh (2 * Real.pi * y) : ℂ)).re =
      Real.log (Real.Gamma (3 / 4 : ℝ)) - Real.log (Real.Gamma (1 / 4 : ℝ)) := by
    intro m
    rw [← vertical_limit_as_eps_zero (hT_ge m), sub_re]
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      TauCeti.logGamma_ofReal (by norm_num), TauCeti.logGamma_ofReal (by norm_num),
      ofReal_re, ofReal_re]
  have h_eq : Real.log (Real.Gamma (3 / 4 : ℝ)) - Real.log (Real.Gamma (1 / 4 : ℝ)) =
      gammaCoshLogIntegral - Real.log (Real.sqrt (2 * Real.pi)) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hconst_re m).symm) hlim_rhs
  have hI : gammaCoshLogIntegral =
      (Real.log (Real.Gamma (3 / 4 : ℝ)) - Real.log (Real.Gamma (1 / 4 : ℝ))) +
        Real.log (Real.sqrt (2 * Real.pi)) := by linarith
  have hG34 : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG14 : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [hI, Real.exp_add, Real.exp_sub, Real.exp_log hG34, Real.exp_log hG14, Real.exp_log hsq]

/-- Logarithmic form of Lemma 3.2 (`\label{integral}`) of Chamizo (`arXiv:2107.07245`):
`I = log((Γ(3/4) / Γ(1/4)) √(2π))`. -/
theorem gammaCoshLogIntegral_eq :
    gammaCoshLogIntegral =
      Real.log ((Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) * Real.sqrt (2 * Real.pi)) := by
  rw [← exp_gammaCoshLogIntegral, Real.log_exp]

end Papers.arxiv_2107_07245

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Hamzeh Beyranvand, Mohammad
   Javad Emadi, "UAV-Assisted Underwater Sensor Networks using RF and Optical Wireless Links",
   arXiv:2104.13236 (v1), https://arxiv.org/abs/2104.13236, DOI:
   https://doi.org/10.1109/JLT.2021.3114163. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2104_13236.FsoGeometry

import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density

/-!
# FSO Direct-Transmission (DTS) Channel and SNR Laws

This module formalizes under standard Lean axioms the exact Tonelli mixture channel density,
instantaneous SNR density, atomless probability-measure properties, and global CDF continuity for
the free-space optical (FSO) direct-transmission strategy (DTS), together with exact divergence and
non-integrability counterexamples for the printed Proposition 1, Eq. (18), and Eq. (19) formulas.

## Main declarations

* `Papers.arxiv_2104_13236.FsoLink.dtsChannelPDFExact`,
  `Papers.arxiv_2104_13236.FsoLink.dtsChannelMeasure_eq_withDensity`,
  `Papers.arxiv_2104_13236.FsoLink.hasPDF_dtsChannelMeasure`,
  `Papers.arxiv_2104_13236.FsoLink.integral_dtsChannelPDFExact`: exact Tonelli mixture channel
  density on `(0, ∞)`, atomlessness, Lebesgue PDF presentation, and normalization to `1`.
* `Papers.arxiv_2104_13236.FsoLink.dtsSnrPDFExact`,
  `Papers.arxiv_2104_13236.FsoLink.dtsSnrMeasure_eq_withDensity`,
  `Papers.arxiv_2104_13236.FsoLink.hasPDF_dtsSnrMeasure`,
  `Papers.arxiv_2104_13236.FsoLink.continuous_cdf_dtsSnrMeasure`: exact quadratic pushforward
  SNR density, `NullSingletonClass`, positive `(0, ∞)` mass, and continuous CDF.
* `Papers.arxiv_2104_13236.FsoLink.dtsChannelPDFProp1`,
  `Papers.arxiv_2104_13236.FsoLink.dtsChannelPDFExact_lt_prop1`,
  `Papers.arxiv_2104_13236.FsoLink.lintegral_dtsChannelPDFProp1_eq_top`,
  `Papers.arxiv_2104_13236.FsoLink.not_integrableOn_dtsChannelPDFProp1`,
  `Papers.arxiv_2104_13236.FsoLink.exists_Ioi_one_lt_integral_dtsChannelPDFProp1`,
  `Papers.arxiv_2104_13236.FsoLink.dtsSnrPDFPaper`,
  `Papers.arxiv_2104_13236.FsoLink.not_integrableOn_dtsSnrPDFPaper`,
  `Papers.arxiv_2104_13236.FsoLink.not_integrableOn_dtsLowerGamma_one`,
  `Papers.arxiv_2104_13236.FsoLink.not_integrableOn_dtsLowerGamma_two`: pointwise domination,
  infinite `lintegral`, non-integrability, and lower-incomplete-Gamma divergence witnesses for the
  printed DTS approximations.

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 2-B, Proposition 1, Eqs. (15), (18)–(19), and Appendix A: `FsoLink.dtsChannelPDFExact`,
    `FsoLink.dtsChannelMeasure_eq_withDensity`, `FsoLink.dtsSnrPDFExact`,
    `FsoLink.dtsSnrMeasure_eq_withDensity`, `FsoLink.dtsChannelPDFProp1`,
    `FsoLink.dtsChannelPDFExact_lt_prop1`, `FsoLink.lintegral_dtsChannelPDFProp1_eq_top`,
    `FsoLink.not_integrableOn_dtsChannelPDFProp1`,
    `FsoLink.exists_Ioi_one_lt_integral_dtsChannelPDFProp1`, `FsoLink.dtsSnrPDFPaper`,
    `FsoLink.not_integrableOn_dtsSnrPDFPaper`, `FsoLink.not_integrableOn_dtsLowerGamma_one`,
    `FsoLink.not_integrableOn_dtsLowerGamma_two`.

## Formalization Notes

* **FSO DTS channel PDF (Proposition 1, Eq. (15) & Appendix A, Eq. (`AP:Eq.2`)), SNR PDF
  (Eq. (18)), and SNR CDF (Eq. (19))**:
  - Dropping `1 / u` in `u + 1 / u` inside the Birnbaum–Saunders exponent strictly inflates
    the density at every `x > 0` (`FsoLink.dtsChannelPDFExact_lt_prop1`) and introduces a
    non-integrable `x ^ (-3 / 2)` singularity near `0`
    (`FsoLink.lintegral_dtsChannelPDFProp1_eq_top`, `FsoLink.not_integrableOn_dtsChannelPDFProp1`,
    `FsoLink.exists_Ioi_one_lt_integral_dtsChannelPDFProp1`).
  - Eq. (18) inherits this non-integrable singularity at `0` and omits `1 / \tilde{\gamma}_{j,k}`
    (`FsoLink.not_integrableOn_dtsSnrPDFPaper`).
  - Eq. (19) invokes `\gamma(2 - 3\zeta^2/4, z)` and `\gamma(1 - 3\zeta^2/4, z)` whose
    integrands diverge at `0` when `8 / 3 ≤ \zeta^2` (`FsoLink.not_integrableOn_dtsLowerGamma_one`,
    `FsoLink.not_integrableOn_dtsLowerGamma_two`), including on `table3FsoLink`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2104_13236

namespace FsoLink

/-- `dtsChannelMeasure` is a probability measure. -/
instance isProbabilityMeasure_dtsChannelMeasure (f : FsoLink) (dir : LinkDirection) :
    IsProbabilityMeasure (f.dtsChannelMeasure dir) := by
  rw [dtsChannelMeasure_def]
  infer_instance

/-- Exact Tonelli mixture Lebesgue density of the composite DTS channel `I_j` on `(0, ∞)`, equal
to `0` on `(-∞, 0]`. -/
def dtsChannelPDFExact (f : FsoLink) (dir : LinkDirection) (x : ℝ) : ℝ :=
  if 0 < x then
    (f.pointingRatio ^ 2 * x ^ (f.pointingRatio ^ 2 - 1) /
      (f.pointingFraction * f.pathLoss dir) ^ (f.pointingRatio ^ 2)) *
      ∫ t in Set.Ioi (x / (f.pointingFraction * f.pathLoss dir)),
        t ^ (-(f.pointingRatio ^ 2)) *
          ProbabilityTheory.birnbaumSaundersPDFReal f.alpha f.beta t
  else 0

theorem dtsChannelPDFExact_def (f : FsoLink) (dir : LinkDirection) (x : ℝ) :
    f.dtsChannelPDFExact dir x =
      if 0 < x then
        (f.pointingRatio ^ 2 * x ^ (f.pointingRatio ^ 2 - 1) /
          (f.pointingFraction * f.pathLoss dir) ^ (f.pointingRatio ^ 2)) *
          ∫ t in Set.Ioi (x / (f.pointingFraction * f.pathLoss dir)),
            t ^ (-(f.pointingRatio ^ 2)) *
              ProbabilityTheory.birnbaumSaundersPDFReal f.alpha f.beta t
      else 0 := by rfl

private lemma integrableOn_rpow_neg_mul_bsPDF {α β a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-a) * ProbabilityTheory.birnbaumSaundersPDFReal α β t)
      (Set.Ioi y) := by
  have hbound : IntegrableOn
      (fun t : ℝ ↦ y ^ (-a) * ProbabilityTheory.birnbaumSaundersPDFReal α β t) (Set.Ioi y) :=
    ((ProbabilityTheory.integrable_birnbaumSaundersPDFReal α β).const_mul _).integrableOn
  refine hbound.mono' ?_ ?_
  · exact ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hy.trans ht).ne').aestronglyMeasurable
      measurableSet_Ioi).mul
      (ProbabilityTheory.measurable_birnbaumSaundersPDFReal α β).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : y < t)
    have ht0 : 0 < t := hy.trans ht
    have hnn := ProbabilityTheory.birnbaumSaundersPDFReal_nonneg α β t
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hnn)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hy ht.le (neg_nonpos.mpr ha.le)) hnn

/-- `dtsChannelPDFExact` is everywhere nonnegative. -/
theorem dtsChannelPDFExact_nonneg (f : FsoLink) (dir : LinkDirection) (x : ℝ) :
    0 ≤ f.dtsChannelPDFExact dir x := by
  rw [dtsChannelPDFExact_def]
  split_ifs with hx
  · have hc : 0 < f.pointingFraction * f.pathLoss dir :=
      mul_pos f.pointingFraction_pos (f.pathLoss_pos dir)
    have ha : 0 < f.pointingRatio ^ 2 := sq_pos_of_pos f.pointingRatio_pos
    refine mul_nonneg (div_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hx.le _))
      (Real.rpow_nonneg hc.le _)) (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg ((div_pos hx hc).trans ht).le _)
      (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _)
  · exact le_rfl

private lemma boundedPowerMeasure_map_mul {a u₀ c : ℝ} (ha : 0 < a) (hu : 0 < u₀) (hc : 0 < c) :
    (ProbabilityTheory.boundedPowerMeasure a u₀).map (fun y ↦ c * y) =
      ProbabilityTheory.boundedPowerMeasure a (c * u₀) := by
  rw [ProbabilityTheory.boundedPowerMeasure_eq_map_kumaraswamyMeasure ha hu,
    ProbabilityTheory.boundedPowerMeasure_eq_map_kumaraswamyMeasure ha (mul_pos hc hu),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext t
  simp only [Function.comp_apply]
  ring

private lemma boundedPowerMeasure_preimage_mul {a c t : ℝ} (ht : 0 < t) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ProbabilityTheory.boundedPowerMeasure a c ((t * ·) ⁻¹' s) =
      ∫⁻ x in s, ENNReal.ofReal t⁻¹ * ProbabilityTheory.boundedPowerPDF a c (x / t) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ t ht.ne'
  have hmap : (volume.withDensity (ProbabilityTheory.boundedPowerPDF a c)).map e =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal t⁻¹ * ProbabilityTheory.boundedPowerPDF a c (x / t)) := by
    rw [MeasurableEquiv.map_withDensity, MeasurableEquiv.coe_mulLeft₀,
      Real.map_volume_mul_left ht.ne', withDensity_smul_measure,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    simp [e, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
  have hpre : (t * ·) ⁻¹' s = e ⁻¹' s := rfl
  rw [ProbabilityTheory.boundedPowerMeasure_def, hpre, ← e.map_apply s, hmap,
    withDensity_apply _ hs]

private lemma bs_mul_boundedPower_integrand_eq {α β a c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : 0 < x) (t : ℝ) :
    ProbabilityTheory.birnbaumSaundersPDF α β t *
        (ENNReal.ofReal t⁻¹ * ProbabilityTheory.boundedPowerPDF a c (x / t)) =
      (Set.Ioi (x / c)).indicator
        (fun u ↦ ENNReal.ofReal (a * x ^ (a - 1) / c ^ a) *
          ENNReal.ofReal (u ^ (-a) * ProbabilityTheory.birnbaumSaundersPDFReal α β u)) t := by
  by_cases ht : x / c < t
  · have ht0 : 0 < t := (div_pos hx hc).trans ht
    have hxt_mem : x / t ∈ Set.Ioo 0 c :=
      ⟨div_pos hx ht0, (div_lt_iff₀ ht0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp ht)⟩
    rw [Set.indicator_of_mem ht, ProbabilityTheory.birnbaumSaundersPDF_def,
      ProbabilityTheory.boundedPowerPDF_of_mem_Ioo ha hc hxt_mem,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht0.le),
      ← ENNReal.ofReal_mul (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg α β t),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hx.le ht0.le (a - 1), Real.rpow_sub_one ht0.ne' a, Real.rpow_neg ht0.le]
    field_simp [ht0.ne']
  · rw [Set.indicator_of_notMem ht]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [ProbabilityTheory.birnbaumSaundersPDF_of_nonpos ht0, zero_mul]
    · have hxt_not : x / t ∉ Set.Ioo 0 c := fun h ↦ ht ((div_lt_iff₀ hc).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ ht0).mp h.2))
      rw [ProbabilityTheory.boundedPowerPDF_of_notMem_Ioo hxt_not, mul_zero, mul_zero]

/-- Borel measurability of `FsoLink.dtsChannelPDFExact`. -/
@[fun_prop]
theorem measurable_dtsChannelPDFExact (f : FsoLink) (dir : LinkDirection) :
    Measurable (f.dtsChannelPDFExact dir) := by
  set c := f.pointingFraction * f.pathLoss dir
  set a := f.pointingRatio ^ 2
  have hc : 0 < c := mul_pos f.pointingFraction_pos (f.pathLoss_pos dir)
  have ha : 0 < a := sq_pos_of_pos f.pointingRatio_pos
  let K : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    if q.1 / c < q.2 then
      ENNReal.ofReal (q.2 ^ (-a) * ProbabilityTheory.birnbaumSaundersPDFReal f.alpha f.beta q.2)
    else 0
  have hK : Measurable K := by
    refine Measurable.ite (measurableSet_lt (measurable_fst.div_const c) measurable_snd) ?_
      measurable_const
    exact ((measurable_snd.pow_const (-a)).mul
      ((ProbabilityTheory.measurable_birnbaumSaundersPDFReal f.alpha f.beta).comp
        measurable_snd)).ennreal_ofReal
  have htail_meas : Measurable (fun x : ℝ ↦ (∫⁻ t, K (x, t)).toReal) :=
    hK.lintegral_prod_right'.ennreal_toReal
  have heq : f.dtsChannelPDFExact dir = fun x ↦
      if 0 < x then (a * x ^ (a - 1) / c ^ a) * (∫⁻ t, K (x, t)).toReal else 0 := by
    ext x
    rw [dtsChannelPDFExact_def]
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, ite_eq_left hx]
      congr 1
      have hcongr : (fun t : ℝ ↦ K (x, t)) = (Set.Ioi (x / c)).indicator
          (fun t ↦ ENNReal.ofReal
            (t ^ (-a) * ProbabilityTheory.birnbaumSaundersPDFReal f.alpha f.beta t)) := by
        ext t; simp [K, Set.indicator]
      rw [hcongr, lintegral_indicator measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_neg_mul_bsPDF ha (div_pos hx hc))
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ mul_nonneg
            (Real.rpow_nonneg ((div_pos hx hc).trans ht).le _)
            (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _)),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg
          (Real.rpow_nonneg ((div_pos hx hc).trans ht).le _)
          (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _))]
    · rw [ite_eq_right hx, ite_eq_right hx]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (((measurable_const.mul (measurable_id.pow_const (a - 1))).div_const (c ^ a)).mul htail_meas)
    measurable_const

/-- Tonelli product-measure identification: `f.dtsChannelMeasure dir` has exact Lebesgue density
`f.dtsChannelPDFExact dir`. -/
theorem dtsChannelMeasure_eq_withDensity (f : FsoLink) (dir : LinkDirection) :
    f.dtsChannelMeasure dir =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f.dtsChannelPDFExact dir x)) := by
  set a := f.pointingRatio ^ 2
  set c := f.pointingFraction * f.pathLoss dir
  have ha : 0 < a := sq_pos_of_pos f.pointingRatio_pos
  have hc : 0 < c := mul_pos f.pointingFraction_pos (f.pathLoss_pos dir)
  have hcomp : (f.turbulenceMeasure.prod f.pointingMeasure).map
      (fun p ↦ f.pathLoss dir * p.1 * p.2) =
      (f.turbulenceMeasure.prod (f.pointingMeasure.map (fun y ↦ f.pathLoss dir * y))).map
        (fun p ↦ p.1 * p.2) := by
    conv_rhs => rw [← Measure.map_id (μ := f.turbulenceMeasure)]
    rw [Measure.map_prod_map _ _ measurable_id (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext p; simp [mul_assoc, mul_left_comm]
  rw [dtsChannelMeasure_def, hcomp, pointingMeasure_def,
    boundedPowerMeasure_map_mul ha f.pointingFraction_pos (f.pathLoss_pos dir),
    mul_comm (f.pathLoss dir) f.pointingFraction, turbulenceMeasure_def]
  have hmul : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hmul hs, Measure.prod_apply (hmul hs), withDensity_apply _ hs,
    ProbabilityTheory.birnbaumSaundersMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _
      (ProbabilityTheory.measurable_birnbaumSaundersPDF f.alpha f.beta)
      (measurable_measure_prodMk_left (hmul hs))]
  have houter : ∀ t : ℝ, ProbabilityTheory.birnbaumSaundersPDF f.alpha f.beta t *
      ProbabilityTheory.boundedPowerMeasure a c
        (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) =
      ∫⁻ x in s, ProbabilityTheory.birnbaumSaundersPDF f.alpha f.beta t *
        (ENNReal.ofReal t⁻¹ * ProbabilityTheory.boundedPowerPDF a c (x / t)) := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · simp [ProbabilityTheory.birnbaumSaundersPDF_of_nonpos ht]
    · have hpre : Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) = (t * ·) ⁻¹' s := rfl
      rw [hpre, boundedPowerMeasure_preimage_mul ht hs, ← lintegral_const_mul _ (by fun_prop)]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.birnbaumSaundersPDF f.alpha f.beta p.1 *
        (ENNReal.ofReal p.1⁻¹ * ProbabilityTheory.boundedPowerPDF a c (p.2 / p.1))) :=
    ((ProbabilityTheory.measurable_birnbaumSaundersPDF f.alpha f.beta).comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp measurable_fst.inv).mul
        ((ProbabilityTheory.measurable_boundedPowerPDF a c).comp
          (measurable_snd.div measurable_fst)))
  have houter_int :
      (∫⁻ t, ((ProbabilityTheory.birnbaumSaundersPDF f.alpha f.beta *
          fun a_1 ↦ ProbabilityTheory.boundedPowerMeasure a c
            (Prod.mk a_1 ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s))) t)) =
        ∫⁻ p : ℝ × ℝ, ProbabilityTheory.birnbaumSaundersPDF f.alpha f.beta p.1 *
          (ENNReal.ofReal p.1⁻¹ * ProbabilityTheory.boundedPowerPDF a c (p.2 / p.1))
          ∂(volume.prod (volume.restrict s)) := by
    rw [lintegral_prod _ hmeas_prod.aemeasurable]
    exact lintegral_congr fun t ↦ by simpa [Pi.mul_apply] using houter t
  rw [houter_int, lintegral_prod_symm _ hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rcases le_or_gt x 0 with hx | hx
  · have hzero : ∀ t : ℝ, ProbabilityTheory.birnbaumSaundersPDF f.alpha f.beta t *
        (ENNReal.ofReal t⁻¹ * ProbabilityTheory.boundedPowerPDF a c (x / t)) = 0 := fun t ↦ by
      rcases le_or_gt t 0 with ht | ht
      · rw [ProbabilityTheory.birnbaumSaundersPDF_of_nonpos ht, zero_mul]
      · have hxt : x / t ∉ Set.Ioo 0 c := fun h ↦
          (div_nonpos_of_nonpos_of_nonneg hx ht.le).not_gt h.1
        rw [ProbabilityTheory.boundedPowerPDF_of_notMem_Ioo hxt, mul_zero, mul_zero]
    simp_rw [hzero]
    rw [lintegral_zero, dtsChannelPDFExact_def, ite_eq_right hx.not_gt, ENNReal.ofReal_zero]
  · simp_rw [bs_mul_boundedPower_integrand_eq ha hc hx]
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_neg_mul_bsPDF ha (div_pos hx hc))
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ mul_nonneg
          (Real.rpow_nonneg ((div_pos hx hc).trans hu).le _)
          (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _)),
      ← ENNReal.ofReal_mul (by positivity), dtsChannelPDFExact_def, ite_eq_left hx]

/-- `dtsChannelMeasure` has null singletons (is atomless). -/
instance nullSingletonClass_dtsChannelMeasure (f : FsoLink) (dir : LinkDirection) :
    NullSingletonClass (f.dtsChannelMeasure dir) := by
  rw [f.dtsChannelMeasure_eq_withDensity dir]
  infer_instance

/-- `dtsChannelMeasure` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_dtsChannelMeasure (f : FsoLink) (dir : LinkDirection) :
    ∀ᵐ x ∂f.dtsChannelMeasure dir, 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
  rw [hset, f.dtsChannelMeasure_eq_withDensity dir, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x (hx : x ≤ 0) ↦ by
      rw [dtsChannelPDFExact_def, ite_eq_right hx.not_gt, ENNReal.ofReal_zero],
    lintegral_zero]

/-- The identity random variable on `(ℝ, f.dtsChannelMeasure dir)` admits a Lebesgue PDF. -/
theorem hasPDF_dtsChannelMeasure (f : FsoLink) (dir : LinkDirection) :
    HasPDF (id : ℝ → ℝ) (f.dtsChannelMeasure dir) volume :=
  hasPDF_of_map_eq_withDensity aemeasurable_id _
    (f.measurable_dtsChannelPDFExact dir).ennreal_ofReal.aemeasurable
    (by rw [Measure.map_id, f.dtsChannelMeasure_eq_withDensity dir])

/-- Almost-everywhere Lebesgue PDF of `f.dtsChannelMeasure dir`. -/
theorem pdf_dtsChannelMeasure (f : FsoLink) (dir : LinkDirection) :
    pdf (id : ℝ → ℝ) (f.dtsChannelMeasure dir) volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (f.dtsChannelPDFExact dir x) := by
  let _ : HasPDF (id : ℝ → ℝ) (f.dtsChannelMeasure dir) volume := f.hasPDF_dtsChannelMeasure dir
  exact (pdf.eq_of_map_eq_withDensity' _
    (f.measurable_dtsChannelPDFExact dir).ennreal_ofReal.aemeasurable).mp
    (by rw [Measure.map_id, f.dtsChannelMeasure_eq_withDensity dir])

/-- Normalization of the exact DTS channel density: `∫ x, f.dtsChannelPDFExact dir x = 1`. -/
theorem integral_dtsChannelPDFExact (f : FsoLink) (dir : LinkDirection) :
    ∫ x, f.dtsChannelPDFExact dir x = 1 := by
  have hint : Integrable (f.dtsChannelPDFExact dir) :=
    TauCeti.Probability.integrable_of_eq_withDensity (f.dtsChannelMeasure_eq_withDensity dir)
      (f.measurable_dtsChannelPDFExact dir).aemeasurable
      (ae_of_all _ (f.dtsChannelPDFExact_nonneg dir))
  have h1 : (f.dtsChannelMeasure dir).real Set.univ = 1 := probReal_univ
  rw [f.dtsChannelMeasure_eq_withDensity dir, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (f.dtsChannelPDFExact_nonneg dir)) MeasurableSet.univ hint.aemeasurable.restrict,
    Measure.restrict_univ] at h1
  exact h1

/-- `dtsSnrMeasure` is a probability measure. -/
instance isProbabilityMeasure_dtsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    IsProbabilityMeasure (f.dtsSnrMeasure dir) := by
  rw [dtsSnrMeasure_def]
  infer_instance

/-- Exact Lebesgue density of the instantaneous DTS SNR `γ̂_{j,k} = γ̃_{j,k} * I_j^2`. -/
def dtsSnrPDFExact (f : FsoLink) (dir : LinkDirection) (γ : ℝ) : ℝ :=
  if 0 < γ then
    f.dtsChannelPDFExact dir √(γ / f.dtsAvgSnr dir) *
      (√(γ / f.dtsAvgSnr dir) / (2 * γ))
  else 0

theorem dtsSnrPDFExact_def (f : FsoLink) (dir : LinkDirection) (γ : ℝ) :
    f.dtsSnrPDFExact dir γ =
      if 0 < γ then
        f.dtsChannelPDFExact dir √(γ / f.dtsAvgSnr dir) *
          (√(γ / f.dtsAvgSnr dir) / (2 * γ))
      else 0 := by rfl

/-- Borel measurability of `FsoLink.dtsSnrPDFExact`. -/
@[fun_prop]
theorem measurable_dtsSnrPDFExact (f : FsoLink) (dir : LinkDirection) :
    Measurable (f.dtsSnrPDFExact dir) := by
  rw [funext (f.dtsSnrPDFExact_def dir)]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((f.measurable_dtsChannelPDFExact dir).comp (by fun_prop)).mul (by fun_prop)

/-- Jacobian pushforward presentation of `f.dtsSnrMeasure dir` via `f.dtsSnrPDFExact dir`. -/
theorem dtsSnrMeasure_eq_withDensity (f : FsoLink) (dir : LinkDirection) :
    f.dtsSnrMeasure dir =
      volume.withDensity (fun γ ↦ ENNReal.ofReal (f.dtsSnrPDFExact dir γ)) := by
  set c := f.dtsAvgSnr dir
  have hc : 0 < c := f.dtsAvgSnr_pos dir
  have hg_inv : ∀ x > 0, 0 < c * x ^ 2 ∧ √((c * x ^ 2) / c) = x := fun x hx ↦
    ⟨by positivity, by rw [mul_div_cancel_left₀ _ hc.ne', Real.sqrt_sq hx.le]⟩
  have hh_inv : ∀ γ > 0, 0 < √(γ / c) ∧ c * √(γ / c) ^ 2 = γ := fun γ hγ ↦
    ⟨Real.sqrt_pos.mpr (div_pos hγ hc),
      by rw [Real.sq_sqrt (div_pos hγ hc).le, mul_div_cancel₀ _ hc.ne']⟩
  have hh_deriv : ∀ γ > 0, HasDerivAt (fun t ↦ √(t / c)) (√(γ / c) / (2 * γ)) γ := fun γ hγ ↦ by
    refine (((hasDerivAt_id γ).div_const c).sqrt (div_pos hγ hc).ne').congr_deriv ?_
    have hs_ne : √(γ / c) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hγ hc)).ne'
    change (1 / c) / (2 * √(γ / c)) = √(γ / c) / (2 * γ)
    field_simp [hc.ne', hγ.ne', hs_ne]
    exact (hh_inv γ hγ).2.symm
  have heq : f.dtsSnrMeasure dir =
      volume.withDensity
        (fun γ ↦ ENNReal.ofReal (if 0 < γ then f.dtsChannelPDFExact dir √(γ / c) *
          (√(γ / c) / (2 * γ)) else 0)) := by
    rw [dtsSnrMeasure_def, f.dtsChannelMeasure_eq_withDensity dir]
    exact ProbabilityTheory.map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi
      (f := f.dtsChannelPDFExact dir) (g := fun x ↦ c * x ^ 2) (h := fun γ ↦ √(γ / c))
      (h' := fun γ ↦ √(γ / c) / (2 * γ)) (by fun_prop) hg_inv hh_inv hh_deriv
      (fun γ hγ ↦ by positivity)
      (fun x hx ↦ by rw [dtsChannelPDFExact_def, ite_eq_right hx.le.not_gt])
  exact heq

/-- `dtsSnrMeasure` has null singletons (is atomless). -/
instance nullSingletonClass_dtsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    NullSingletonClass (f.dtsSnrMeasure dir) := by
  rw [f.dtsSnrMeasure_eq_withDensity dir]
  infer_instance

/-- `dtsSnrMeasure` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_dtsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    ∀ᵐ γ ∂f.dtsSnrMeasure dir, 0 < γ := by
  rw [dtsSnrMeasure_def]
  refine (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr ?_
  filter_upwards [f.ae_pos_dtsChannelMeasure dir] with x hx
  exact mul_pos (f.dtsAvgSnr_pos dir) (sq_pos_of_pos hx)

/-- `dtsSnrMeasure` assigns strictly positive (in fact unit) mass to `(0, ∞)`. -/
theorem dtsSnrMeasure_Ioi_zero_pos (f : FsoLink) (dir : LinkDirection) :
    0 < f.dtsSnrMeasure dir (Set.Ioi 0) := by
  have hcompl : f.dtsSnrMeasure dir (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    have hae := f.ae_pos_dtsSnrMeasure dir
    rw [ae_iff] at hae
    convert hae using 2
    ext γ; simp
  have huniv : f.dtsSnrMeasure dir Set.univ = 1 := measure_univ
  rw [← Set.union_compl_self (Set.Ioi (0 : ℝ)),
    measure_union disjoint_compl_right measurableSet_Ioi.compl, hcompl, add_zero] at huniv
  rw [huniv]
  exact zero_lt_one

/-- The identity random variable on `(ℝ, f.dtsSnrMeasure dir)` admits a Lebesgue PDF. -/
theorem hasPDF_dtsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    HasPDF (id : ℝ → ℝ) (f.dtsSnrMeasure dir) volume :=
  hasPDF_of_map_eq_withDensity aemeasurable_id _
    (f.measurable_dtsSnrPDFExact dir).ennreal_ofReal.aemeasurable
    (by rw [Measure.map_id, f.dtsSnrMeasure_eq_withDensity dir])

/-- Almost-everywhere Lebesgue PDF of `f.dtsSnrMeasure dir`. -/
theorem pdf_dtsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    pdf (id : ℝ → ℝ) (f.dtsSnrMeasure dir) volume =ᵐ[volume]
      fun γ ↦ ENNReal.ofReal (f.dtsSnrPDFExact dir γ) := by
  let _ : HasPDF (id : ℝ → ℝ) (f.dtsSnrMeasure dir) volume := f.hasPDF_dtsSnrMeasure dir
  exact (pdf.eq_of_map_eq_withDensity' _
    (f.measurable_dtsSnrPDFExact dir).ennreal_ofReal.aemeasurable).mp
    (by rw [Measure.map_id, f.dtsSnrMeasure_eq_withDensity dir])

/-- Global continuity of the cumulative distribution function of `f.dtsSnrMeasure dir`. -/
theorem continuous_cdf_dtsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    Continuous (cdf (f.dtsSnrMeasure dir)) :=
  Measure.continuous_cdf_of_noAtoms (f.dtsSnrMeasure dir)

/-! ### Printed DTS Approximate Formulas and Divergence Witnesses -/

/-- Printed approximate upper-incomplete-Gamma formula for the DTS channel density, obtained by
omitting `1 / u` in the Birnbaum–Saunders exponent. -/
def dtsChannelPDFProp1 (f : FsoLink) (dir : LinkDirection) (x : ℝ) : ℝ :=
  if 0 < x then
    (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) *
      (f.pointingRatio ^ 2 * x ^ (f.pointingRatio ^ 2 - 1) /
        (f.dtsGamma0 dir) ^ (f.pointingRatio ^ 2)) *
      (Real.upperIncompleteGamma (1 / 2 - f.pointingRatio ^ 2) (x / f.dtsGamma0 dir) +
        (1 / (2 * f.alpha ^ 2)) *
          Real.upperIncompleteGamma (-1 / 2 - f.pointingRatio ^ 2) (x / f.dtsGamma0 dir))
  else 0

theorem dtsChannelPDFProp1_def (f : FsoLink) (dir : LinkDirection) (x : ℝ) :
    f.dtsChannelPDFProp1 dir x =
      if 0 < x then
        (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) *
          (f.pointingRatio ^ 2 * x ^ (f.pointingRatio ^ 2 - 1) /
            (f.dtsGamma0 dir) ^ (f.pointingRatio ^ 2)) *
          (Real.upperIncompleteGamma (1 / 2 - f.pointingRatio ^ 2) (x / f.dtsGamma0 dir) +
            (1 / (2 * f.alpha ^ 2)) *
              Real.upperIncompleteGamma (-1 / 2 - f.pointingRatio ^ 2) (x / f.dtsGamma0 dir))
      else 0 := by rfl

private lemma dtsChannelPDFExact_eq_scaled_integral (f : FsoLink) (dir : LinkDirection)
    {x : ℝ} (hx : 0 < x) :
    f.dtsChannelPDFExact dir x =
      (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) *
        (f.pointingRatio ^ 2 * x ^ (f.pointingRatio ^ 2 - 1) /
          (f.dtsGamma0 dir) ^ (f.pointingRatio ^ 2)) *
        ∫ v in Set.Ioi (x / f.dtsGamma0 dir),
          (v ^ ((1 / 2 - f.pointingRatio ^ 2) - 1) +
            (1 / (2 * f.alpha ^ 2)) * v ^ ((-1 / 2 - f.pointingRatio ^ 2) - 1)) *
            Real.exp (-v) * Real.exp (-(1 / (4 * f.alpha ^ 4 * v))) := by
  set α := f.alpha
  set β := f.beta
  set a := f.pointingRatio ^ 2
  set c := f.pointingFraction * f.pathLoss dir
  have hα : 0 < α := f.alpha_pos
  have hβ : 0 < β := f.beta_pos
  have hc : 0 < c := mul_pos f.pointingFraction_pos (f.pathLoss_pos dir)
  have hm : 0 < 2 * α ^ 2 * β := by positivity
  have hγ₀ : f.dtsGamma0 dir = (2 * α ^ 2 * β) * c := by rw [dtsGamma0_def]; ring
  have hlim : (2 * α ^ 2 * β) * (x / f.dtsGamma0 dir) = x / c := by
    rw [hγ₀]; field_simp [hm.ne', hc.ne']
  rw [dtsChannelPDFExact_def, ite_eq_left hx]
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ t ^ (-a) * ProbabilityTheory.birnbaumSaundersPDFReal α β t)
    (x / f.dtsGamma0 dir) hm
  rw [hlim, smul_eq_mul] at hsub
  have hsub' : ∫ x_1 in Set.Ioi (x / c), x_1 ^ (-a) * birnbaumSaundersPDFReal α β x_1 =
      (2 * α ^ 2 * β) * ∫ x_1 in Set.Ioi (x / f.dtsGamma0 dir),
        ((2 * α ^ 2 * β) * x_1) ^ (-a) * birnbaumSaundersPDFReal α β ((2 * α ^ 2 * β) * x_1) := by
    have hmul := congrArg ((2 * α ^ 2 * β) * ·) hsub
    rwa [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, eq_comm] at hmul
  rw [hsub', ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : x / f.dtsGamma0 dir < v) ↦ ?_
  have hv0 : 0 < v := (div_pos hx (f.dtsGamma0_pos dir)).trans hv
  have hmv : 0 < (2 * α ^ 2 * β) * v := mul_pos hm hv0
  rw [ProbabilityTheory.birnbaumSaundersPDFReal_of_pos hα hβ hmv]
  have hr1 : ((2 * α ^ 2 * β) * v) ^ (-a) = (2 * α ^ 2 * β) ^ (-a) * v ^ (-a) :=
    Real.mul_rpow hm.le hv0.le
  have hγ_pow : (f.dtsGamma0 dir) ^ a = (2 * α ^ 2 * β) ^ a * c ^ a := by
    rw [hγ₀, Real.mul_rpow hm.le hc.le]
  have hm_neg : (2 * α ^ 2 * β) ^ (-a) = ((2 * α ^ 2 * β) ^ a)⁻¹ := Real.rpow_neg hm.le a
  have hbv : β / ((2 * α ^ 2 * β) * v) = (2 * α ^ 2)⁻¹ * v⁻¹ := by
    field_simp [hα.ne', hβ.ne', hv0.ne']
  have h2α_half : ((2 * α ^ 2)⁻¹) ^ ((1 : ℝ) / 2) = (√2 * α)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_mul zero_le_two, Real.sqrt_sq hα.le]
  have h2α_3half : ((2 * α ^ 2)⁻¹) ^ ((3 : ℝ) / 2) = (2 * √2 * α ^ 3)⁻¹ := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, h2α_half]
    field_simp [hα.ne']
  have hv_half : v⁻¹ ^ ((1 : ℝ) / 2) * v ^ (-a) = v ^ ((1 / 2 - a) - 1) := by
    rw [Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le, ← Real.rpow_add hv0]
    congr 1; ring
  have hv_3half : v⁻¹ ^ ((3 : ℝ) / 2) * v ^ (-a) = v ^ ((-1 / 2 - a) - 1) := by
    rw [Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le, ← Real.rpow_add hv0]
    congr 1; ring
  have hexp : Real.exp (-(((2 * α ^ 2 * β) * v) / β + β / ((2 * α ^ 2 * β) * v) - 2) /
      (2 * α ^ 2)) =
      Real.exp (1 / α ^ 2) * Real.exp (-v) * Real.exp (-(1 / (4 * α ^ 4 * v))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hα.ne', hβ.ne', hv0.ne']
    ring
  have hpi2 : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
  rw [hr1, hexp, hbv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hv0.le),
    Real.mul_rpow (by positivity) (inv_nonneg.mpr hv0.le), h2α_half, h2α_3half, hγ_pow,
    hm_neg, hpi2]
  have hlin : ((√2 * α)⁻¹ * v⁻¹ ^ ((1 : ℝ) / 2) + (2 * √2 * α ^ 3)⁻¹ * v⁻¹ ^ ((3 : ℝ) / 2)) *
      v ^ (-a) =
      (√2 * α)⁻¹ * (v⁻¹ ^ ((1 : ℝ) / 2) * v ^ (-a)) +
        (2 * √2 * α ^ 3)⁻¹ * (v⁻¹ ^ ((3 : ℝ) / 2) * v ^ (-a)) := by ring
  change a * x ^ (a - 1) / c ^ a * (2 * α ^ 2 * β) * (((2 * α ^ 2 * β) ^ a)⁻¹ *
      v ^ (-a) * (1 / (2 * (√2 * √π) * α * β) *
        ((√2 * α)⁻¹ * v⁻¹ ^ ((1 : ℝ) / 2) + (2 * √2 * α ^ 3)⁻¹ * v⁻¹ ^ ((3 : ℝ) / 2)) *
        (Real.exp (1 / α ^ 2) * Real.exp (-v) * Real.exp (-(1 / (4 * α ^ 4 * v)))))) = _
  rw [show a * x ^ (a - 1) / c ^ a * (2 * α ^ 2 * β) * (((2 * α ^ 2 * β) ^ a)⁻¹ *
      v ^ (-a) * (1 / (2 * (√2 * √π) * α * β) *
        ((√2 * α)⁻¹ * v⁻¹ ^ ((1 : ℝ) / 2) + (2 * √2 * α ^ 3)⁻¹ * v⁻¹ ^ ((3 : ℝ) / 2)) *
        (Real.exp (1 / α ^ 2) * Real.exp (-v) * Real.exp (-(1 / (4 * α ^ 4 * v)))))) =
      a * x ^ (a - 1) / ((2 * α ^ 2 * β) ^ a * c ^ a) * (2 * α ^ 2 * β) *
        (1 / (2 * (√2 * √π) * α * β)) *
        (((√2 * α)⁻¹ * v⁻¹ ^ ((1 : ℝ) / 2) + (2 * √2 * α ^ 3)⁻¹ * v⁻¹ ^ ((3 : ℝ) / 2)) *
          v ^ (-a)) *
        (Real.exp (1 / α ^ 2) * Real.exp (-v) * Real.exp (-(1 / (4 * α ^ 4 * v)))) by
    field_simp [hc.ne', (Real.rpow_pos_of_pos hc a).ne', (Real.rpow_pos_of_pos hm a).ne'],
    hlin, hv_half, hv_3half]
  have hsq2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqpi : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hα.ne', hβ.ne', hsq2, hsqpi, (Real.rpow_pos_of_pos hm a).ne',
    (Real.rpow_pos_of_pos hc a).ne']
  rw [h2]

/-- Pointwise strict inflation: for every `x > 0`, the exact DTS channel density is strictly
smaller than the approximate upper-incomplete-Gamma formula `dtsChannelPDFProp1`. -/
theorem dtsChannelPDFExact_lt_prop1 (f : FsoLink) (dir : LinkDirection) {x : ℝ} (hx : 0 < x) :
    f.dtsChannelPDFExact dir x < f.dtsChannelPDFProp1 dir x := by
  rw [f.dtsChannelPDFExact_eq_scaled_integral dir hx, dtsChannelPDFProp1_def, ite_eq_left hx]
  set z := x / f.dtsGamma0 dir
  set s₁ := 1 / 2 - f.pointingRatio ^ 2
  set s₂ := -1 / 2 - f.pointingRatio ^ 2
  set c₂ := 1 / (2 * f.alpha ^ 2)
  have hz : 0 < z := div_pos hx (f.dtsGamma0_pos dir)
  have hc₂ : 0 < c₂ := div_pos one_pos (mul_pos two_pos (sq_pos_of_pos f.alpha_pos))
  have hα := f.alpha_pos
  have hpref : 0 < (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) *
      (f.pointingRatio ^ 2 * x ^ (f.pointingRatio ^ 2 - 1) /
        (f.dtsGamma0 dir) ^ (f.pointingRatio ^ 2)) :=
    mul_pos (div_pos (Real.exp_pos _) (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)))
      (div_pos (mul_pos (sq_pos_of_pos f.pointingRatio_pos) (Real.rpow_pos_of_pos hx _))
        (Real.rpow_pos_of_pos (f.dtsGamma0_pos dir) _))
  refine mul_lt_mul_of_pos_left ?_ hpref
  let K : ℝ → ℝ := fun v ↦ (v ^ (s₁ - 1) + c₂ * v ^ (s₂ - 1)) * Real.exp (-v)
  have hK_eq : ∀ v, K v = v ^ (s₁ - 1) * Real.exp (-v) + c₂ * (v ^ (s₂ - 1) * Real.exp (-v)) :=
    fun v ↦ by dsimp [K]; ring
  have hK_int : ∀ {y : ℝ}, 0 < y → IntegrableOn K (Set.Ioi y) := fun hy ↦ by
    have : K = fun v ↦ v ^ (s₁ - 1) * Real.exp (-v) + c₂ * (v ^ (s₂ - 1) * Real.exp (-v)) :=
      funext hK_eq
    rw [this]
    exact (Real.integrableOn_rpow_mul_exp_neg_Ioi hy).add
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi hy).const_mul c₂)
  have hK_nn : ∀ v > 0, 0 ≤ K v := fun v hv ↦ by
    rw [hK_eq]; positivity
  have hrhs : Real.upperIncompleteGamma s₁ z + c₂ * Real.upperIncompleteGamma s₂ z =
      ∫ v in Set.Ioi z, K v := by
    have : K = fun v ↦ v ^ (s₁ - 1) * Real.exp (-v) + c₂ * (v ^ (s₂ - 1) * Real.exp (-v)) :=
      funext hK_eq
    rw [this, integral_add (Real.integrableOn_rpow_mul_exp_neg_Ioi hz)
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi hz).const_mul c₂), integral_const_mul,
      ← Real.upperIncompleteGamma_eq_integral hz.le, ← Real.upperIncompleteGamma_eq_integral hz.le]
  have hK_scaled_int : IntegrableOn
      (fun v ↦ K v * Real.exp (-(1 / (4 * f.alpha ^ 4 * v)))) (Set.Ioi z) := by
    refine (hK_int hz).mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun v : ℝ ↦ K v * Real.exp (-(1 / (4 * f.alpha ^ 4 * v)))) (Set.Ioi z) := by
        intro v hv
        have hv0 : 0 < v := hz.trans hv
        exact ((((continuousAt_rpow_const v _ (Or.inl hv0.ne')).add
          (continuousAt_const.mul (continuousAt_rpow_const v _ (Or.inl hv0.ne')))).mul
          (continuous_exp.comp continuous_neg).continuousAt).mul
          ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
            (mul_pos (by positivity : 0 < 4 * f.alpha ^ 4) hv0).ne').neg.rexp)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : z < v)
      have hv0 : 0 < v := hz.trans hv
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn v hv0) (Real.exp_nonneg _))]
      have hexp_le : Real.exp (-(1 / (4 * f.alpha ^ 4 * v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg zero_le_one
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * f.alpha ^ 4) hv0.le)))
      exact mul_le_of_le_one_right (hK_nn v hv0) hexp_le
  rw [hrhs, ← Set.Ioc_union_Ioi_eq_Ioi (le_add_of_nonneg_right zero_le_one : z ≤ z + 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hK_scaled_int.mono_set Ioc_subset_Ioi_self)
      (hK_scaled_int.mono_set (Ioi_subset_Ioi (by linarith))),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hK_int hz).mono_set Ioc_subset_Ioi_self)
      ((hK_int hz).mono_set (Ioi_subset_Ioi (by linarith)))]
  set q := Real.exp (-(1 / (4 * f.alpha ^ 4 * (z + 1))))
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos one_pos (mul_pos (by positivity : 0 < 4 * f.alpha ^ 4) (by linarith))))
  have h1 : ∫ v in Set.Ioc z (z + 1), K v * Real.exp (-(1 / (4 * f.alpha ^ 4 * v))) ≤
      q * ∫ v in Set.Ioc z (z + 1), K v := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hK_scaled_int.mono_set Ioc_subset_Ioi_self)
      (((hK_int hz).mono_set Ioc_subset_Ioi_self).const_mul q) measurableSet_Ioc fun v hv ↦ ?_
    have hv0 : 0 < v := hz.trans hv.1
    rw [mul_comm q]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (hK_nn v hv0)
    exact div_le_div_of_nonneg_left zero_le_one
      (mul_pos (by positivity : 0 < 4 * f.alpha ^ 4) hv0)
      (mul_le_mul_of_nonneg_left hv.2 (by positivity))
  have h2 : ∫ v in Set.Ioi (z + 1), K v * Real.exp (-(1 / (4 * f.alpha ^ 4 * v))) ≤
      ∫ v in Set.Ioi (z + 1), K v := by
    refine setIntegral_mono_on (hK_scaled_int.mono_set (Ioi_subset_Ioi (by linarith)))
      (hK_int (by linarith)) measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := by linarith [mem_Ioi.mp hv]
    exact mul_le_of_le_one_right (hK_nn v hv0)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hIoc_pos : 0 < ∫ v in Set.Ioc z (z + 1), K v := by
    have htail : ∫ v in Set.Ioi (z + 1), K v =
        Real.upperIncompleteGamma s₁ (z + 1) + c₂ * Real.upperIncompleteGamma s₂ (z + 1) := by
      have : K = fun v ↦ v ^ (s₁ - 1) * Real.exp (-v) + c₂ * (v ^ (s₂ - 1) * Real.exp (-v)) :=
        funext hK_eq
      rw [this, integral_add (Real.integrableOn_rpow_mul_exp_neg_Ioi (by linarith))
        ((Real.integrableOn_rpow_mul_exp_neg_Ioi (by linarith)).const_mul c₂), integral_const_mul,
        ← Real.upperIncompleteGamma_eq_integral (by linarith),
        ← Real.upperIncompleteGamma_eq_integral (by linarith)]
    have hsum_eq : (∫ v in Set.Ioc z (z + 1), K v) + (∫ v in Set.Ioi (z + 1), K v) =
        Real.upperIncompleteGamma s₁ z + c₂ * Real.upperIncompleteGamma s₂ z := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hK_int hz).mono_set Ioc_subset_Ioi_self)
        ((hK_int hz).mono_set (Ioi_subset_Ioi (by linarith))),
        Set.Ioc_union_Ioi_eq_Ioi (by linarith), hrhs]
    have hlt1 := Real.strictAntiOn_upperIncompleteGamma_Ioi s₁ hz (by linarith : 0 < z + 1)
      (lt_add_one z)
    have hlt2 := mul_lt_mul_of_pos_left
      (Real.strictAntiOn_upperIncompleteGamma_Ioi s₂ hz (by linarith : 0 < z + 1) (lt_add_one z))
      hc₂
    linarith
  nlinarith

private lemma dtsChannelPDFProp1_nonneg (f : FsoLink) (dir : LinkDirection) (x : ℝ) :
    0 ≤ f.dtsChannelPDFProp1 dir x := by
  rw [dtsChannelPDFProp1_def]
  split_ifs with hx
  · have h1 := Real.upperIncompleteGamma_nonneg (1 / 2 - f.pointingRatio ^ 2) (x / f.dtsGamma0 dir)
    have h2 := Real.upperIncompleteGamma_nonneg (-1 / 2 - f.pointingRatio ^ 2)
      (x / f.dtsGamma0 dir)
    have hγ₀ := f.dtsGamma0_pos dir
    have hα := f.alpha_pos
    have hζ := f.pointingRatio_pos
    positivity
  · exact le_rfl

private lemma measurable_dtsChannelPDFProp1 (f : FsoLink) (dir : LinkDirection) :
    Measurable (f.dtsChannelPDFProp1 dir) := by
  set γ₀ := f.dtsGamma0 dir
  set ζ2 := f.pointingRatio ^ 2
  have hγ₀ : 0 < γ₀ := f.dtsGamma0_pos dir
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) *
        (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) *
        (Real.upperIncompleteGamma (1 / 2 - ζ2) (x / γ₀) +
          (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - ζ2) (x / γ₀)))
      (Set.Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hxz : 0 < x / γ₀ := div_pos hx0 hγ₀
    have hdiv : ContinuousAt (fun t : ℝ ↦ t / γ₀) x :=
      (continuousAt_id : ContinuousAt (fun t : ℝ ↦ t) x).div_const γ₀
    have hu1 : ContinuousAt (fun t ↦ Real.upperIncompleteGamma (1 / 2 - ζ2) (t / γ₀)) x :=
      ContinuousAt.comp (g := fun t : ℝ ↦ Real.upperIncompleteGamma (1 / 2 - ζ2) t)
        (f := fun t : ℝ ↦ t / γ₀) (Real.hasDerivAt_upperIncompleteGamma _ hxz).continuousAt hdiv
    have hu2 : ContinuousAt (fun t ↦ Real.upperIncompleteGamma (-1 / 2 - ζ2) (t / γ₀)) x :=
      ContinuousAt.comp (g := fun t : ℝ ↦ Real.upperIncompleteGamma (-1 / 2 - ζ2) t)
        (f := fun t : ℝ ↦ t / γ₀) (Real.hasDerivAt_upperIncompleteGamma _ hxz).continuousAt hdiv
    exact ((continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_rpow_const x _ (Or.inl hx0.ne'))).div_const _)).mul
      (hu1.add (continuousAt_const.mul hu2))).continuousWithinAt
  have heq : f.dtsChannelPDFProp1 dir = (Set.Ioi 0).piecewise
      (fun x : ℝ ↦ (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) *
        (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) *
        (Real.upperIncompleteGamma (1 / 2 - ζ2) (x / γ₀) +
          (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - ζ2) (x / γ₀)))
      (fun _ ↦ 0) := by
    ext x
    by_cases hx : x ∈ Set.Ioi 0
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, dtsChannelPDFProp1_def, ite_eq_left (mem_Ioi.mp hx)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, dtsChannelPDFProp1_def,
        ite_eq_right (mem_Ioi.not.mp hx)]
  rw [heq]
  exact hcont.measurable_piecewise continuousOn_const measurableSet_Ioi

private lemma integrableOn_dtsChannelPDFProp1_Ioi (f : FsoLink) (dir : LinkDirection)
    {ε : ℝ} (hε : 0 < ε) : IntegrableOn (f.dtsChannelPDFProp1 dir) (Set.Ioi ε) := by
  set γ₀ := f.dtsGamma0 dir
  set ζ2 := f.pointingRatio ^ 2
  have hγ₀ : 0 < γ₀ := f.dtsGamma0_pos dir
  have hζ2 : 0 < ζ2 := sq_pos_of_pos f.pointingRatio_pos
  have hub : ∀ s : ℝ, s - 1 ≤ 0 → ∀ z > 0,
      Real.upperIncompleteGamma s z ≤ z ^ (s - 1) * Real.exp (-z) := fun s hs z hz ↦ by
    rw [Real.upperIncompleteGamma_eq_integral hz.le, ← Real.upperIncompleteGamma_one_left hz.le,
      Real.upperIncompleteGamma_eq_integral hz.le, ← integral_const_mul]
    refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hz)
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi hz).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
    simp only [sub_self, Real.rpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hz (mem_Ioi.mp ht).le hs)
      (Real.exp_nonneg _)
  set C := (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 / γ₀ ^ ζ2)
  have hC : 0 < C := mul_pos
    (div_pos (Real.exp_pos _) (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)))
    (div_pos hζ2 (Real.rpow_pos_of_pos hγ₀ _))
  have hb1 : IntegrableOn (fun x : ℝ ↦
      (C * γ₀ ^ (1 / 2 + ζ2)) * (x ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-(γ₀⁻¹ * x)))) (Set.Ioi ε) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (inv_pos.mpr hγ₀) hε).const_mul _
  have hb2 : IntegrableOn (fun x : ℝ ↦
      (C * (1 / (2 * f.alpha ^ 2)) * γ₀ ^ (3 / 2 + ζ2)) *
        (x ^ ((-3 / 2 : ℝ) - 1) * Real.exp (-(γ₀⁻¹ * x)))) (Set.Ioi ε) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (inv_pos.mpr hγ₀) hε).const_mul _
  refine (hb1.add hb2).mono' (f.measurable_dtsChannelPDFProp1 dir).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : ε < x)
  have hx0 : 0 < x := hε.trans hx
  have hz : 0 < x / γ₀ := div_pos hx0 hγ₀
  rw [Real.norm_of_nonneg (f.dtsChannelPDFProp1_nonneg dir x), dtsChannelPDFProp1_def,
    ite_eq_left hx0]
  have hu1 := hub (1 / 2 - ζ2) (by linarith) (x / γ₀) hz
  have hu2 := hub (-1 / 2 - ζ2) (by linarith) (x / γ₀) hz
  have hp1 : x ^ (ζ2 - 1) * (x / γ₀) ^ (1 / 2 - ζ2 - 1) =
      γ₀ ^ (1 / 2 + ζ2) * x ^ ((-1 / 2 : ℝ) - 1) := by
    rw [Real.div_rpow hx0.le hγ₀.le, div_eq_mul_inv, ← Real.rpow_neg hγ₀.le,
      ← mul_assoc, ← Real.rpow_add hx0, mul_comm _ (γ₀ ^ _)]
    congr 2 <;> ring
  have hp2 : x ^ (ζ2 - 1) * (x / γ₀) ^ (-1 / 2 - ζ2 - 1) =
      γ₀ ^ (3 / 2 + ζ2) * x ^ ((-3 / 2 : ℝ) - 1) := by
    rw [Real.div_rpow hx0.le hγ₀.le, div_eq_mul_inv, ← Real.rpow_neg hγ₀.le,
      ← mul_assoc, ← Real.rpow_add hx0, mul_comm _ (γ₀ ^ _)]
    congr 2 <;> ring
  have hexp_eq : Real.exp (-(x / γ₀)) = Real.exp (-(γ₀⁻¹ * x)) := by congr 1; ring
  have hpre : Real.exp (1 / f.alpha ^ 2) / (2 * √π) * (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) =
      C * x ^ (ζ2 - 1) := by dsimp [C]; ring
  rw [hpre]
  have hc2_pos : 0 < 1 / (2 * f.alpha ^ 2) :=
    div_pos one_pos (mul_pos two_pos (sq_pos_of_pos f.alpha_pos))
  calc C * x ^ (ζ2 - 1) * (Real.upperIncompleteGamma (1 / 2 - ζ2) (x / γ₀) +
        (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - ζ2) (x / γ₀))
      ≤ C * x ^ (ζ2 - 1) * ((x / γ₀) ^ (1 / 2 - ζ2 - 1) * Real.exp (-(x / γ₀)) +
        (1 / (2 * f.alpha ^ 2)) * ((x / γ₀) ^ (-1 / 2 - ζ2 - 1) * Real.exp (-(x / γ₀)))) := by
        gcongr
    _ = (C * γ₀ ^ (1 / 2 + ζ2)) * (x ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-(γ₀⁻¹ * x))) +
        (C * (1 / (2 * f.alpha ^ 2)) * γ₀ ^ (3 / 2 + ζ2)) *
          (x ^ ((-3 / 2 : ℝ) - 1) * Real.exp (-(γ₀⁻¹ * x))) := by
        rw [hexp_eq]; linear_combination
          C * Real.exp (-(γ₀⁻¹ * x)) * hp1 +
            C * (1 / (2 * f.alpha ^ 2)) * Real.exp (-(γ₀⁻¹ * x)) * hp2

private lemma dtsChannelPDFProp1_lower_bound (f : FsoLink) (dir : LinkDirection) :
    ∃ K₀ > 0, ∃ a > 0, ∀ x ∈ Set.Ioc 0 a,
      K₀ * x ^ (-(3 : ℝ) / 2) ≤ f.dtsChannelPDFProp1 dir x := by
  set γ₀ := f.dtsGamma0 dir
  set ζ2 := f.pointingRatio ^ 2
  have hγ₀ : 0 < γ₀ := f.dtsGamma0_pos dir
  have hζ2 : 0 < ζ2 := sq_pos_of_pos f.pointingRatio_pos
  have hα := f.alpha_pos
  let a := γ₀ / 2
  have ha : 0 < a := half_pos hγ₀
  let K₀ := (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 / γ₀ ^ ζ2) *
    (1 / (2 * f.alpha ^ 2)) * ((2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * γ₀ ^ (1 / 2 + ζ2))
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀, hK₀, a, ha, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  set z := x / γ₀
  have hz : 0 < z := div_pos hx0 hγ₀
  have hz_le : 2 * z ≤ 1 := by
    have hx_le : x ≤ γ₀ / 2 := hx.2
    have hdiv : x / γ₀ ≤ 1 / 2 := by rw [div_le_iff₀ hγ₀]; linarith
    dsimp [z]; linarith
  have hIoc_sub : Set.Ioc z (2 * z) ⊆ Set.Ioi z := fun t ht ↦ ht.1
  have hint_tail : IntegrableOn (fun t : ℝ ↦ t ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-t))
      (Set.Ioi z) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi hz
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-t))
      (Set.Ioc z (2 * z)) :=
    hint_tail.mono_set hIoc_sub
  have hu2_lb : (2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * z ^ (-1 / 2 - ζ2) ≤
      Real.upperIncompleteGamma (-1 / 2 - ζ2) z := by
    rw [Real.upperIncompleteGamma_eq_integral hz.le]
    have hge_Ioc : ∫ t in Set.Ioc z (2 * z), t ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-t) ≤
        ∫ t in Set.Ioi z, t ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-t) := by
      refine setIntegral_mono_set hint_tail ?_ hIoc_sub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (hz.trans ht).le _) (Real.exp_nonneg _)
    have hconst : ∫ _ in Set.Ioc z (2 * z), (2 * z) ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-1) =
        ((2 * z) ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-1)) * z := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith), mul_comm]
      congr 1; ring
    have hmono : ∫ _ in Set.Ioc z (2 * z), (2 * z) ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-1) ≤
        ∫ t in Set.Ioc z (2 * z), t ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-t) := by
      have hint_const : IntegrableOn
          (fun _ : ℝ ↦ (2 * z) ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-1)) (Set.Ioc z (2 * z)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine setIntegral_mono_on hint_const hint_Ioc measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := hz.trans ht.1
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg (ht.2.trans hz_le)))
        (Real.exp_nonneg _) (Real.rpow_nonneg ht0.le _)
      exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
    have h2z_eq : ((2 * z) ^ ((-1 / 2 - ζ2) - 1) * Real.exp (-1)) * z =
        (2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * z ^ (-1 / 2 - ζ2) := by
      rw [Real.mul_rpow zero_le_two hz.le,
        show (-1 / 2 - ζ2) - 1 = (-3 / 2 - ζ2) by ring,
        show (-3 / 2 - ζ2) = (-1 / 2 - ζ2) + (-1 : ℝ) by ring, Real.rpow_add hz,
        Real.rpow_neg_one]
      field_simp [hz.ne']
    linarith [hmono, hconst, hge_Ioc]
  have h1 : 0 ≤ Real.upperIncompleteGamma (1 / 2 - ζ2) z :=
    Real.upperIncompleteGamma_nonneg _ _
  have hpref : 0 < (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) := by
    positivity
  have hxz_pow : x ^ (ζ2 - 1) * z ^ (-1 / 2 - ζ2) = γ₀ ^ (1 / 2 + ζ2) * x ^ (-(3 : ℝ) / 2) := by
    dsimp [z]
    rw [Real.div_rpow hx0.le hγ₀.le, div_eq_mul_inv, ← Real.rpow_neg hγ₀.le,
      ← mul_assoc, ← Real.rpow_add hx0, mul_comm _ (γ₀ ^ _)]
    congr 2 <;> ring
  rw [dtsChannelPDFProp1_def, ite_eq_left hx0]
  have hbound : (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) *
      ((1 / (2 * f.alpha ^ 2)) *
        ((2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * z ^ (-1 / 2 - ζ2))) ≤
      (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) *
        (Real.upperIncompleteGamma (1 / 2 - ζ2) z +
          (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - ζ2) z) := by
    refine mul_le_mul_of_nonneg_left ?_ hpref.le
    calc (1 / (2 * f.alpha ^ 2)) * ((2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * z ^ (-1 / 2 - ζ2))
        ≤ (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - ζ2) z := by gcongr
      _ ≤ Real.upperIncompleteGamma (1 / 2 - ζ2) z +
            (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - ζ2) z :=
          le_add_of_nonneg_left h1
  refine le_trans ?_ hbound
  have hrew : K₀ * x ^ (-(3 : ℝ) / 2) =
      (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) *
        ((1 / (2 * f.alpha ^ 2)) *
          ((2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * z ^ (-1 / 2 - ζ2))) := by
    dsimp [K₀]
    rw [show (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 * x ^ (ζ2 - 1) / γ₀ ^ ζ2) *
        ((1 / (2 * f.alpha ^ 2)) *
          ((2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * z ^ (-1 / 2 - ζ2))) =
        (Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (ζ2 / γ₀ ^ ζ2) * (1 / (2 * f.alpha ^ 2)) *
          ((2 : ℝ) ^ (-3 / 2 - ζ2) * Real.exp (-1) * (x ^ (ζ2 - 1) * z ^ (-1 / 2 - ζ2))) by
        ring, hxz_pow]
    ring
  rw [hrew]

private lemma not_integrableOn_rpow_neg_three_halves {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-(3 : ℝ) / 2)) (Set.Ioc 0 a) := by
  intro hint
  have hIoo : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 : ℝ) / 2)) (Set.Ioo 0 a) :=
    hint.mono_set Ioo_subset_Ioc_self
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff ha] at hIoo
  norm_num at hIoo

/-- Total Lebesgue integral (`lintegral`) of the printed DTS channel density `dtsChannelPDFProp1`
is infinite (`⊤`) for every `FsoLink` and `LinkDirection`. -/
theorem lintegral_dtsChannelPDFProp1_eq_top (f : FsoLink) (dir : LinkDirection) :
    ∫⁻ x, ENNReal.ofReal (f.dtsChannelPDFProp1 dir x) = ⊤ := by
  by_contra hne
  obtain ⟨K₀, hK₀, a, ha, hlb⟩ := f.dtsChannelPDFProp1_lower_bound dir
  have hint_full : Integrable (f.dtsChannelPDFProp1 dir) := by
    refine ⟨(f.measurable_dtsChannelPDFProp1 dir).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (f.dtsChannelPDFProp1_nonneg dir))]
    exact lt_top_iff_ne_top.mpr hne
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ K₀ * x ^ (-(3 : ℝ) / 2)) (Set.Ioc 0 a) := by
    refine hint_full.integrableOn.mono' ?_ ?_
    · exact (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hK₀.le (Real.rpow_nonneg hx.1.le _))]
      exact hlb x hx
  refine not_integrableOn_rpow_neg_three_halves ha ?_
  have hmul : IntegrableOn (fun x : ℝ ↦ K₀⁻¹ * (K₀ * x ^ (-(3 : ℝ) / 2))) (Set.Ioc 0 a) :=
    hint_rpow.const_mul K₀⁻¹
  exact hmul.congr_fun
    (fun x _ ↦ by dsimp only; rw [inv_mul_cancel_left₀ hK₀.ne']) measurableSet_Ioc

/-- The printed DTS channel density `dtsChannelPDFProp1` is not Lebesgue integrable on `(0, ∞)`. -/
theorem not_integrableOn_dtsChannelPDFProp1 (f : FsoLink) (dir : LinkDirection) :
    ¬ IntegrableOn (f.dtsChannelPDFProp1 dir) (Set.Ioi 0) := by
  intro hint
  obtain ⟨K₀, hK₀, a, ha, hlb⟩ := f.dtsChannelPDFProp1_lower_bound dir
  have hint_Ioc : IntegrableOn (f.dtsChannelPDFProp1 dir) (Set.Ioc 0 a) :=
    hint.mono_set (fun _ hx ↦ hx.1)
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ K₀ * x ^ (-(3 : ℝ) / 2)) (Set.Ioc 0 a) := by
    refine hint_Ioc.mono' ?_ ?_
    · exact (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hK₀.le (Real.rpow_nonneg hx.1.le _))]
      exact hlb x hx
  refine not_integrableOn_rpow_neg_three_halves ha ?_
  have hmul : IntegrableOn (fun x : ℝ ↦ K₀⁻¹ * (K₀ * x ^ (-(3 : ℝ) / 2))) (Set.Ioc 0 a) :=
    hint_rpow.const_mul K₀⁻¹
  exact hmul.congr_fun
    (fun x _ ↦ by dsimp only; rw [inv_mul_cancel_left₀ hK₀.ne']) measurableSet_Ioc

/-- For every `FsoLink` and `LinkDirection`, there exists `ε > 0` such that the truncated tail
integral of `dtsChannelPDFProp1` on `(ε, ∞)` already strictly exceeds `1`. -/
theorem exists_Ioi_one_lt_integral_dtsChannelPDFProp1 (f : FsoLink) (dir : LinkDirection) :
    ∃ ε > 0, 1 < ∫ x in Set.Ioi ε, f.dtsChannelPDFProp1 dir x := by
  have hnot : ¬ IntegrableOn (f.dtsChannelPDFProp1 dir) (Set.Ioi 0) :=
    f.not_integrableOn_dtsChannelPDFProp1 dir
  by_contra hle
  push Not at hle
  have hlim_le : ∀ n : ℕ, ∫ x in Set.Ioi ((n + 1 : ℕ) : ℝ)⁻¹, f.dtsChannelPDFProp1 dir x ≤ 1 :=
    fun n ↦ hle _ (inv_pos.mpr (by exact_mod_cast Nat.succ_pos n))
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Set.Ioi ((n + 1 : ℕ) : ℝ)⁻¹).indicator (fun x ↦ ENNReal.ofReal (f.dtsChannelPDFProp1 dir x))
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
    (f.measurable_dtsChannelPDFProp1 dir).ennreal_ofReal.indicator measurableSet_Ioi
  have hg_mono : Monotone g := fun n m hnm x ↦ by
    dsimp [g]
    have hsub : Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹) ⊆ Set.Ioi (((m + 1 : ℕ) : ℝ)⁻¹) :=
      Set.Ioi_subset_Ioi (inv_anti₀ (by exact_mod_cast Nat.succ_pos n)
        (by exact_mod_cast Nat.succ_le_succ hnm))
    exact Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) x
  have hsup_ae : (fun x ↦ ⨆ n : ℕ, g n x) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun x ↦ ENNReal.ofReal (f.dtsChannelPDFProp1 dir x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx
    have hlt : ((N + 1 : ℕ) : ℝ)⁻¹ < x := by simpa [one_div] using hN
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ?_
      exact Set.indicator_le (fun _ _ ↦ le_rfl) x
    · refine le_trans ?_ (le_iSup (fun n ↦ g n x) N)
      have hmem : g N x = ENNReal.ofReal (f.dtsChannelPDFProp1 dir x) := by
        dsimp [g]
        exact Set.indicator_of_mem (Set.mem_Ioi.mpr hlt) _
      rw [hmem]
  have hlint_le : ∀ n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), g n x ≤ 1 := by
    intro n
    have hε : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.succ_pos n)
    have hinter : Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹) ∩ Set.Ioi (0 : ℝ) =
        Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹) :=
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hε.le)
    dsimp [g]
    rw [setLIntegral_indicator measurableSet_Ioi, hinter,
      ← ofReal_integral_eq_lintegral_ofReal (f.integrableOn_dtsChannelPDFProp1_Ioi dir hε)
        (ae_of_all _ (f.dtsChannelPDFProp1_nonneg dir))]
    exact ENNReal.ofReal_le_one.mpr (hlim_le n)
  have hlint_lt : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f.dtsChannelPDFProp1 dir x) < ⊤ := by
    rw [← lintegral_congr_ae hsup_ae, lintegral_iSup hg_meas hg_mono]
    exact (iSup_le hlint_le).trans_lt ENNReal.one_lt_top
  refine hnot ⟨(f.measurable_dtsChannelPDFProp1 dir).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (f.dtsChannelPDFProp1_nonneg dir))]
  exact hlint_lt

/-- Printed approximate DTS SNR density from Eq. (18), which uses the Proposition 1 upper
incomplete Gamma channel approximation and omits the `1 / \tilde{\gamma}_{j,k}` Jacobian
factor. -/
def dtsSnrPDFPaper (f : FsoLink) (dir : LinkDirection) (γ : ℝ) : ℝ :=
  if 0 < γ then
    (Real.exp (1 / f.alpha ^ 2) / (4 * √π)) *
      (f.pointingRatio ^ 2 * (γ / f.dtsAvgSnr dir) ^ (f.pointingRatio ^ 2 / 2 - 1) /
        (f.dtsGamma0 dir) ^ (f.pointingRatio ^ 2)) *
      (Real.upperIncompleteGamma (1 / 2 - f.pointingRatio ^ 2)
          (√γ / (f.dtsGamma0 dir * √(f.dtsAvgSnr dir))) +
        (1 / (2 * f.alpha ^ 2)) *
          Real.upperIncompleteGamma (-1 / 2 - f.pointingRatio ^ 2)
            (√γ / (f.dtsGamma0 dir * √(f.dtsAvgSnr dir))))
  else 0

theorem dtsSnrPDFPaper_def (f : FsoLink) (dir : LinkDirection) (γ : ℝ) :
    f.dtsSnrPDFPaper dir γ =
      if 0 < γ then
        (Real.exp (1 / f.alpha ^ 2) / (4 * √π)) *
          (f.pointingRatio ^ 2 * (γ / f.dtsAvgSnr dir) ^ (f.pointingRatio ^ 2 / 2 - 1) /
            (f.dtsGamma0 dir) ^ (f.pointingRatio ^ 2)) *
          (Real.upperIncompleteGamma (1 / 2 - f.pointingRatio ^ 2)
              (√γ / (f.dtsGamma0 dir * √(f.dtsAvgSnr dir))) +
            (1 / (2 * f.alpha ^ 2)) *
              Real.upperIncompleteGamma (-1 / 2 - f.pointingRatio ^ 2)
                (√γ / (f.dtsGamma0 dir * √(f.dtsAvgSnr dir))))
      else 0 := by rfl

private lemma dtsSnrPDFPaper_eq_scaled (f : FsoLink) (dir : LinkDirection) {γ : ℝ} (hγ : 0 < γ) :
    f.dtsSnrPDFPaper dir γ =
      f.dtsAvgSnr dir *
        (f.dtsChannelPDFProp1 dir √(γ / f.dtsAvgSnr dir) *
          (√(γ / f.dtsAvgSnr dir) / (2 * γ))) := by
  set c := f.dtsAvgSnr dir
  set a := f.pointingRatio ^ 2
  set γ₀ := f.dtsGamma0 dir
  have hc : 0 < c := f.dtsAvgSnr_pos dir
  have ha : 0 < a := sq_pos_of_pos f.pointingRatio_pos
  have hγ₀ : 0 < γ₀ := f.dtsGamma0_pos dir
  have hsq : 0 < √(γ / c) := Real.sqrt_pos.mpr (div_pos hγ hc)
  have harg : √(γ / c) / γ₀ = √γ / (γ₀ * √c) := by
    rw [Real.sqrt_div hγ.le]; field_simp [(Real.sqrt_pos.mpr hc).ne', hγ₀.ne']
  have hpow : √(γ / c) ^ (a - 1) * (√(γ / c) / (2 * γ)) =
      (γ / c) ^ (a / 2 - 1) / (2 * c) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hγ.le hc.le),
      mul_div_assoc', ← Real.rpow_add (div_pos hγ hc)]
    have hexp1 : ((1 : ℝ) / 2) * (a - 1) + 1 / 2 = a / 2 := by ring
    have hexp2 : a / 2 = (a / 2 - 1) + 1 := by ring
    rw [hexp1, hexp2, Real.rpow_add (div_pos hγ hc), Real.rpow_one]
    have hgc : γ / c ≠ 0 := (div_pos hγ hc).ne'
    have hrpos : ((γ / c) ^ (a / 2 - 1)) ≠ 0 := (Real.rpow_pos_of_pos (div_pos hγ hc) _).ne'
    field_simp [hc.ne', hγ.ne', hgc, hrpos]
    congr 1; ring
  rw [dtsSnrPDFPaper_def, ite_eq_left hγ, dtsChannelPDFProp1_def, ite_eq_left hsq, harg]
  calc (Real.exp (1 / f.alpha ^ 2) / (4 * √π)) * (a * (γ / c) ^ (a / 2 - 1) / γ₀ ^ a) *
        (Real.upperIncompleteGamma (1 / 2 - a) (√γ / (γ₀ * √c)) +
          (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - a) (√γ / (γ₀ * √c)))
      = c * ((Real.exp (1 / f.alpha ^ 2) / (2 * √π)) *
          (a * ((γ / c) ^ (a / 2 - 1) / (2 * c)) / γ₀ ^ a) *
          (Real.upperIncompleteGamma (1 / 2 - a) (√γ / (γ₀ * √c)) +
            (1 / (2 * f.alpha ^ 2)) *
              Real.upperIncompleteGamma (-1 / 2 - a) (√γ / (γ₀ * √c)))) := by
        field_simp [hc.ne', hγ₀.ne', (Real.rpow_pos_of_pos hγ₀ a).ne',
          (Real.sqrt_pos.mpr Real.pi_pos).ne']
        ring
    _ = c * ((Real.exp (1 / f.alpha ^ 2) / (2 * √π)) * (a * √(γ / c) ^ (a - 1) / γ₀ ^ a) *
          (Real.upperIncompleteGamma (1 / 2 - a) (√γ / (γ₀ * √c)) +
            (1 / (2 * f.alpha ^ 2)) * Real.upperIncompleteGamma (-1 / 2 - a) (√γ / (γ₀ * √c))) *
          (√(γ / c) / (2 * γ))) := by
        rw [← hpow]; ring

/-- The printed DTS SNR density `dtsSnrPDFPaper` from Eq. (18) is not Lebesgue integrable on
`(0, ∞)`. -/
theorem not_integrableOn_dtsSnrPDFPaper (f : FsoLink) (dir : LinkDirection) :
    ¬ IntegrableOn (f.dtsSnrPDFPaper dir) (Set.Ioi 0) := by
  intro hint
  set c := f.dtsAvgSnr dir
  have hc : 0 < c := f.dtsAvgSnr_pos dir
  have hcongr : IntegrableOn (fun γ : ℝ ↦
      f.dtsChannelPDFProp1 dir √(γ / c) * (√(γ / c) / (2 * γ))) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun γ ↦ c⁻¹ * f.dtsSnrPDFPaper dir γ) (Set.Ioi 0) := hint.const_mul c⁻¹
    refine h1.congr_fun ?_ measurableSet_Ioi
    intro γ hγ
    dsimp only
    rw [f.dtsSnrPDFPaper_eq_scaled dir hγ, inv_mul_cancel_left₀ hc.ne']
  have hcomp : IntegrableOn (f.dtsChannelPDFProp1 dir) (Set.Ioi 0) := by
    have hg_inv : ∀ x > 0, 0 < c * x ^ 2 ∧ √((c * x ^ 2) / c) = x := fun x hx ↦
      ⟨by positivity, by rw [mul_div_cancel_left₀ _ hc.ne', Real.sqrt_sq hx.le]⟩
    have hh_inv : ∀ γ > 0, 0 < √(γ / c) ∧ c * √(γ / c) ^ 2 = γ := fun γ hγ ↦
      ⟨Real.sqrt_pos.mpr (div_pos hγ hc),
        by rw [Real.sq_sqrt (div_pos hγ hc).le, mul_div_cancel₀ _ hc.ne']⟩
    have hh_deriv : ∀ γ > 0, HasDerivAt (fun t ↦ √(t / c)) (√(γ / c) / (2 * γ)) γ :=
      fun γ hγ ↦ by
        refine (((hasDerivAt_id γ).div_const c).sqrt (div_pos hγ hc).ne').congr_deriv ?_
        have hs_ne : √(γ / c) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hγ hc)).ne'
        change (1 / c) / (2 * √(γ / c)) = √(γ / c) / (2 * γ)
        field_simp [hc.ne', hγ.ne', hs_ne]
        exact (hh_inv γ hγ).2.symm
    have hmap := ProbabilityTheory.lintegral_map_withDensity_of_hasDerivAt_nonneg_Ioi
      (f := f.dtsChannelPDFProp1 dir) (g := fun x ↦ c * x ^ 2) (h := fun γ ↦ √(γ / c))
      (h' := fun γ ↦ √(γ / c) / (2 * γ)) (by fun_prop) hg_inv hh_inv hh_deriv
      (fun γ hγ ↦ by positivity) (f.measurable_dtsChannelPDFProp1 dir) (fun _ ↦ 1)
    simp only [mul_one, lintegral_one] at hmap
    have hleft :
        ((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (f.dtsChannelPDFProp1 dir x))).map (fun x ↦ c * x ^ 2) Set.univ =
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f.dtsChannelPDFProp1 dir x) := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [hleft] at hmap
    have hlt : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f.dtsChannelPDFProp1 dir x) < ⊤ := by
      rw [hmap]
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun γ : ℝ ↦
          f.dtsChannelPDFProp1 dir √(γ / c) * (√(γ / c) / (2 * γ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
        exact mul_nonneg (f.dtsChannelPDFProp1_nonneg dir _) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hcongr hnn]
      exact ENNReal.ofReal_lt_top
    refine ⟨(f.measurable_dtsChannelPDFProp1 dir).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (f.dtsChannelPDFProp1_nonneg dir))]
    exact hlt
  exact f.not_integrableOn_dtsChannelPDFProp1 dir hcomp

/-- Divergence of the first lower-incomplete-Gamma exponent `2 - 3 * ζ^2 / 4` in Eq. (19):
whenever `8 / 3 ≤ f.pointingRatio ^ 2`, the defining integral diverges at `0`. -/
theorem not_integrableOn_dtsLowerGamma_one (f : FsoLink)
    (hζ : (8 : ℝ) / 3 ≤ f.pointingRatio ^ 2) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((2 - 3 / 4 * f.pointingRatio ^ 2) - 1) * Real.exp (-t))
      (Set.Ioi 0) := by
  refine Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero ?_
  linarith

/-- Divergence of the second lower-incomplete-Gamma exponent `1 - 3 * ζ^2 / 4` in Eq. (19):
whenever `4 / 3 ≤ f.pointingRatio ^ 2`, the defining integral diverges at `0`. -/
theorem not_integrableOn_dtsLowerGamma_two (f : FsoLink)
    (hζ : (4 : ℝ) / 3 ≤ f.pointingRatio ^ 2) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((1 - 3 / 4 * f.pointingRatio ^ 2) - 1) * Real.exp (-t))
      (Set.Ioi 0) := by
  refine Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero ?_
  linarith

end FsoLink

end Papers.arxiv_2104_13236

end


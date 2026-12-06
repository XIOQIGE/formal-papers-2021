module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Confidence disc and square for Cauchy distributions", arXiv:2104.06124,
   https://arxiv.org/abs/2104.06124, DOI: https://doi.org/10.37863/umzh.v75i3.6797. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2104_06124.CauchyContourExpectations

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Fractional-Power, Logarithmic, and Geometric-Mean Moments for Cauchy Distributions

Tail probabilities, positive-part and absolute fractional moments, logarithmic moments and
variances, and explicit variances and vanishing covariance of the real and imaginary parts of the
sample geometric mean for Cauchy random variables under standard Lean axioms, formalizing the
second half of Section 2 of Yuichi Akaoka, Kazuki Okamura, and Yoshiki Otobe,
*"Confidence disc and square for Cauchy distributions"*, `arXiv:2104.06124`
(`3-confidence_disc-revised.tex`).

## Main declarations

* `measureReal_Iio_zero_cauchy`, `measureReal_Ioi_zero_cauchy`: negative-half-line and
  positive-half-line probabilities `P(X < 0) = arg γ / π` and `P(X > 0) = 1 - arg γ / π`.
* `cauchy_branchPow_pos_expectation`, `cauchy_branchPow_zero_pos_expectation`,
  `cauchy_rpow_pos_expectation`: positive-part fractional moment `E[X ^ p, X > 0]`.
* `cauchy_abs_rpow_expectation_eq_branchPow_zero`, `cauchy_abs_rpow_expectation`: absolute
  fractional moment `E[|X| ^ p]` for all `|p| < 1`.
* `cauchy_log_abs_expectation`, `cauchy_log_abs_sq_expectation`, `cauchy_log_abs_variance`,
  `cauchy_branchLog_variance_eq_two_mul`, `cauchy_branchLog_variance`: moments and variances of
  `log |X|` and `log X`.
* `cauchy_geometricMean_sub_isProper`, `cauchy_geometricMean_re_eq_im_variance`,
  `cauchy_geometricMean_re_variance`, `cauchy_geometricMean_im_variance`,
  `cauchy_geometricMean_re_im_covariance_eq_zero`: properness, explicit variances, and zero
  covariance for the real and imaginary parts of the sample geometric mean (`n ≥ 3`).

## Source correspondence

From `3-confidence_disc-revised.tex` (`arXiv:2104.06124`):
* Section 2 (`lines 306–399`, Proposition 2.4): fractional and logarithmic
  moments and variances for `X ~ C(γ)`.
* Section 2 (`lines 403–437`, Proposition 2.5): variances and covariance of real and imaginary
  parts of the geometric mean for `n ≥ 3`.

## Formalization Notes

See Notes #4–5 in `README.md ## Formalization Notes` and `Papers/arxiv_2104_06124/Errata.lean`
for the `p ≠ 0` guard in Proposition 2.4(1) (`lines 307–309`) and the branch-`k` phase factor
`exp (2k p π i)` in Proposition 2.4(1)–(2) (`lines 309–313`) relative to Remark 2.1 (`line 230`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2104_06124

/-! ### 1. Cauchy Tail Probabilities and Negation Law -/

private lemma scale_nnreal_ne_zero {σ : ℝ} (hσ : 0 < σ) : (⟨σ, hσ.le⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ hσ.ne' (congrArg Subtype.val h)

private lemma memLp_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ} {p : ℝ≥0∞}
    (hZ : MemLp Z p P) : MemLp (fun ω ↦ (Z ω).re) p P :=
  Complex.reCLM.comp_memLp' hZ

private lemma memLp_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ} {p : ℝ≥0∞}
    (hZ : MemLp Z p P) : MemLp (fun ω ↦ (Z ω).im) p P :=
  Complex.imCLM.comp_memLp' hZ

private lemma arg_cauchyComplexParam (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Complex.arg (cauchyComplexParam μ σ) = Real.pi / 2 - Real.arctan (μ / σ) := by
  let γ : ℂ := cauchyComplexParam μ σ
  have him : 0 < γ.im := by simp [γ, hσ]
  have hθ0 : 0 ≤ Real.pi / 2 - Real.arctan (μ / σ) := by
    linarith [Real.arctan_lt_pi_div_two (μ / σ)]
  have hθpi : Real.pi / 2 - Real.arctan (μ / σ) ≤ Real.pi := by
    linarith [Real.neg_pi_div_two_lt_arctan (μ / σ)]
  have hnorm : ‖γ‖ = Real.sqrt (μ ^ 2 + σ ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [γ]
  have hsqrt : Real.sqrt (1 + (μ / σ) ^ 2) = Real.sqrt (μ ^ 2 + σ ^ 2) / σ := by
    rw [show 1 + (μ / σ) ^ 2 = (μ ^ 2 + σ ^ 2) / σ ^ 2 by field_simp [hσ.ne']; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  have hcos : Real.cos (Real.pi / 2 - Real.arctan (μ / σ)) = γ.re / ‖γ‖ := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hsqrt, hnorm, cauchyComplexParam_re]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < μ ^ 2 + σ ^ 2)).ne']
  rw [Complex.arg_of_im_pos him, ← hcos, Real.arccos_cos hθ0 hθpi]

/-- For `X ~ C(μ, σ)` with `0 < σ`, `P(X < 0) = arg (μ + iσ) / π`. -/
theorem measureReal_Iio_zero_cauchy (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    P.real {ω | X ω < 0} = Complex.arg (cauchyComplexParam μ σ) / Real.pi := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure (cauchyMeasure μ σ₀) := inferInstance
  have hmap : P.real {ω | X ω < 0} = (cauchyMeasure μ σ₀).real (Iio 0) :=
    congrArg ENNReal.toReal (hX'.measure_eq measurableSet_Iio)
  have hae : (Iio (0 : ℝ) : Set ℝ) =ᵐ[cauchyMeasure μ σ₀] Iic 0 := by
    filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ HasLaw.id 0] with x hx
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hx⟩
  rw [hmap, measureReal_congr hae, ← cdf_eq_real,
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero μ (scale_nnreal_ne_zero hσ) 0,
    arg_cauchyComplexParam μ hσ, show (σ₀ : ℝ) = σ from rfl, zero_sub, neg_div, Real.arctan_neg]
  field_simp [Real.pi_ne_zero]; ring

/-- For `X ~ C(μ, σ)` with `0 < σ`, `P(0 < X) = 1 - arg (μ + iσ) / π`. -/
theorem measureReal_Ioi_zero_cauchy (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    P.real {ω | 0 < X ω} = 1 - Complex.arg (cauchyComplexParam μ σ) / Real.pi := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure (cauchyMeasure μ σ₀) := inferInstance
  have hmap : P.real {ω | 0 < X ω} = (cauchyMeasure μ σ₀).real (Ioi 0) :=
    congrArg ENNReal.toReal (hX'.measure_eq measurableSet_Ioi)
  have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[cauchyMeasure μ σ₀] (Iio 0)ᶜ := by
    filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ HasLaw.id 0] with x hx
    exact ⟨fun h hlt ↦ lt_asymm h hlt, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hx.symm⟩
  rw [hmap, measureReal_congr hae, probReal_compl_eq_one_sub measurableSet_Iio,
    ← measureReal_Iio_zero_cauchy μ hσ (HasLaw.id (μ := cauchyMeasure μ σ₀))]
  rfl

private lemma cauchyMeasure_map_neg (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (cauchyMeasure μ ⟨σ, hσ.le⟩).map Neg.neg = cauchyMeasure (-μ) ⟨σ, hσ.le⟩ := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hne : σ₀ ≠ 0 := scale_nnreal_ne_zero hσ
  change (cauchyMeasure μ σ₀).map Neg.neg = cauchyMeasure (-μ) σ₀; ext s hs
  rw [Measure.map_apply measurable_neg hs, cauchyMeasure_of_scale_ne_zero μ hne,
    cauchyMeasure_of_scale_ne_zero (-μ) hne, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  nth_rw 2 [(Measure.map_neg_eq_self (volume : Measure ℝ)).symm]
  rw [lintegral_map (measurable_cauchyPDF (-μ) σ₀ |>.indicator hs) measurable_neg]; congr 1; ext x
  have hpdf : cauchyPDF (-μ) σ₀ (-x) = cauchyPDF μ σ₀ x := by
    simp only [cauchyPDF_def, cauchyPDFReal_def]; congr 3; ring
  by_cases hx : -x ∈ s <;> simp [hx, hpdf]

private lemma hasLaw_neg_cauchyMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    HasLaw (fun ω ↦ -X ω) (cauchyMeasure (-μ) ⟨σ, hσ.le⟩) P :=
  ⟨hX.aemeasurable.neg, by
    rw [show (fun ω ↦ -X ω) = Neg.neg ∘ X from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX.aemeasurable,
      hX.map_eq, cauchyMeasure_map_neg μ hσ]⟩

/-! ### 2. Fractional-Power Expectations on `{0 < X}` and `|X| ^ p` -/

private lemma cauchyComplexParam_neg_left (μ σ : ℝ) :
    cauchyComplexParam (-μ) σ = -conj (cauchyComplexParam μ σ) := by
  rw [cauchyComplexParam_def, cauchyComplexParam_def]; apply Complex.ext <;> simp

private lemma cauchyBranchArg_neg_conj_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    cauchyBranchArg (-conj z) = Real.pi - Complex.arg z := by
  linarith [cauchyBranchArg_conj_of_im_pos hz, cauchyBranchArg_conj_eq_neg_conj_add_pi hz,
    cauchyBranchArg_eq_arg_of_im_nonneg hz.le]

private lemma cauchyBranchPow_zero_eq_rpow_mul_exp {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    cauchyBranchPow 0 z p =
      ((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp (((p * cauchyBranchArg z : ℝ) : ℂ) * Complex.I) := by
  rw [cauchyBranchPow_of_ne_zero 0 hz p, cauchyBranchLog_of_ne_zero 0 hz]
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
  rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    mul_comm p (Real.log ‖z‖), ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1; congr 1; push_cast; ring

private lemma exp_mul_I_sub_and_add_eq (a b : ℝ) :
    (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * (Real.sin ((a - b) / 2) : ℂ))) ∧
    (Complex.exp ((a : ℂ) * Complex.I) + Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * (Real.cos ((a - b) / 2) : ℂ))) := by
  let m : ℝ := (a + b) / 2; let d : ℝ := (a - b) / 2; let u : ℂ := Complex.exp ((m : ℂ) * Complex.I)
  have ha : ((a : ℂ) * Complex.I) = (m : ℂ) * Complex.I + (d : ℂ) * Complex.I := by
    dsimp only [m, d]; push_cast; ring
  have hb : ((b : ℂ) * Complex.I) = (m : ℂ) * Complex.I + ((-d : ℝ) : ℂ) * Complex.I := by
    dsimp only [m, d]; push_cast; ring
  refine ⟨?_, ?_⟩ <;> rw [ha, hb, Complex.exp_add, Complex.exp_add]
  · change u * Complex.exp ((d : ℂ) * Complex.I) - u * Complex.exp (((-d : ℝ) : ℂ) * Complex.I) = _
    rw [← mul_sub, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    congr 1; simp only [Complex.ofReal_neg]; ring
  · change u * Complex.exp ((d : ℂ) * Complex.I) + u * Complex.exp (((-d : ℝ) : ℂ) * Complex.I) = _
    rw [← mul_add, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    congr 1; simp only [Complex.ofReal_neg]; ring

private lemma cauchy_split_pos_neg_rpow (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : |p| < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    (∫ ω, |X ω| ^ p ∂P =
      (∫ ω in {ω | 0 < X ω}, (X ω) ^ p ∂P) + ∫ ω in {ω | X ω < 0}, (-X ω) ^ p ∂P) ∧
    (((∫ ω in {ω | 0 < X ω}, (X ω) ^ p ∂P : ℝ) : ℂ) +
      Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) *
        ((∫ ω in {ω | X ω < 0}, (-X ω) ^ p ∂P : ℝ) : ℂ) =
      cauchyBranchPow 0 (cauchyComplexParam μ σ) p) := by
  have hint_abs : Integrable (fun ω ↦ |X ω| ^ p) P :=
    hX.integrable_comp (integrable_abs_rpow_cauchyMeasure μ hσ hp)
  have hnull_pos : NullMeasurableSet {ω : Ω | 0 < X ω} P :=
    hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hnull_neg : NullMeasurableSet {ω : Ω | X ω < 0} P :=
    hX.aemeasurable.nullMeasurable measurableSet_Iio
  let gpos : Ω → ℝ := {ω | 0 < X ω}.indicator fun ω ↦ (X ω) ^ p
  let gneg : Ω → ℝ := {ω | X ω < 0}.indicator fun ω ↦ (-X ω) ^ p
  have hgpos_int : Integrable gpos P :=
    hint_abs.mono' (((measurable_id.pow_const p).indicator measurableSet_Ioi).comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [gpos]; by_cases hω : 0 < X ω
      · rw [indicator_of_mem hω, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hω.le p), abs_of_pos hω]
      · rw [indicator_of_notMem hω, norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) p)
  have hgneg_int : Integrable gneg P :=
    hint_abs.mono' (((measurable_id.neg.pow_const p).indicator measurableSet_Iio).comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [gneg]; by_cases hω : X ω < 0
      · rw [indicator_of_mem hω, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hω).le p), abs_of_neg hω]
      · rw [indicator_of_notMem hω, norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) p)
  refine ⟨?_, ?_⟩
  · have hae : (fun ω ↦ |X ω| ^ p) =ᵐ[P] fun ω ↦ gpos ω + gneg ω := by
      filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · simp [gpos, gneg, hlt, not_lt.mpr hlt.le, abs_of_neg hlt]
      · simp [gpos, gneg, hgt, not_lt.mpr hgt.le, abs_of_pos hgt]
    rw [integral_congr_ae hae, integral_add hgpos_int hgneg_int,
      integral_indicator₀ hnull_pos, integral_indicator₀ hnull_neg]
  · let ζ : ℂ := Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I)
    have hintC_pos : Integrable (fun ω ↦ (gpos ω : ℂ)) P :=
      Complex.ofRealCLM.integrable_comp hgpos_int
    have hintC_neg : Integrable (fun ω ↦ ζ * (gneg ω : ℂ)) P :=
      (Complex.ofRealCLM.integrable_comp hgneg_int).const_mul ζ
    have hae : (fun ω ↦ cauchyBranchPow 0 (X ω : ℂ) p) =ᵐ[P]
        fun ω ↦ (gpos ω : ℂ) + ζ * (gneg ω : ℂ) := by
      filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · simp [gpos, gneg, hlt, not_lt.mpr hlt.le, ζ, cauchyBranchPow_zero_ofReal_neg hlt p]
      · simp [gpos, gneg, hgt, not_lt.mpr hgt.le, cauchyBranchPow_zero_ofReal_pos hgt p]
    rw [← cauchy_branchPow_expectation μ hσ 0 hp hX, integral_congr_ae hae,
      integral_add hintC_pos hintC_neg, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal,
      integral_indicator₀ hnull_pos, integral_indicator₀ hnull_neg]

private lemma cauchy_pos_neg_rpow_system (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : |p| < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    (((∫ ω in {ω | 0 < X ω}, (X ω) ^ p ∂P : ℝ) : ℂ) +
      Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) *
        ((∫ ω in {ω | X ω < 0}, (-X ω) ^ p ∂P : ℝ) : ℂ) =
      cauchyBranchPow 0 (cauchyComplexParam μ σ) p) ∧
    (((∫ ω in {ω | X ω < 0}, (-X ω) ^ p ∂P : ℝ) : ℂ) +
      Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) *
        ((∫ ω in {ω | 0 < X ω}, (X ω) ^ p ∂P : ℝ) : ℂ) =
      cauchyBranchPow 0 (-conj (cauchyComplexParam μ σ)) p) := by
  have h1 := (cauchy_split_pos_neg_rpow μ hσ hp hX).2
  have h2 := (cauchy_split_pos_neg_rpow (-μ) hσ hp (hasLaw_neg_cauchyMeasure μ hσ hX)).2
  have hs1 : {ω : Ω | 0 < -X ω} = {ω : Ω | X ω < 0} := by ext ω; simp
  have hs2 : {ω : Ω | -X ω < 0} = {ω : Ω | 0 < X ω} := by ext ω; simp
  simp only [hs1, hs2, neg_neg, cauchyComplexParam_neg_left] at h2
  exact ⟨h1, h2⟩

private lemma one_sub_exp_two_pi_I_ne_zero {p : ℝ} (hp : |p| < 1) (hp0 : p ≠ 0) :
    1 - Complex.exp (2 * (p : ℂ) * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hexp : Complex.exp (((2 * p * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    convert (sub_eq_zero.mp h).symm using 2; push_cast; ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have him : 2 * p * Real.pi = (m : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hm
  have hpm : p = (m : ℝ) :=
    mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have hm0 : m ≠ 0 := fun hm0 ↦ hp0 (by simp [hpm, hm0])
  have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  linarith [hpm ▸ hp]

private lemma exp_pi_I_add_one_eq (p : ℝ) :
    1 + Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) =
      Complex.exp (((p * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * (Real.cos (p * Real.pi / 2) : ℂ)) := by
  have h := (exp_mul_I_sub_and_add_eq (p * Real.pi) 0).2
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, add_zero, sub_zero, add_comm] at h
  convert h using 2; congr 1; push_cast; ring

/-- Positive-part fractional-moment expectation `E[X ^ p, X > 0]` on an arbitrary branch `k : ℤ`
for `X ~ C(μ, σ)` (`0 < σ`), `|p| < 1`, and `p ≠ 0`. -/
theorem cauchy_branchPow_pos_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {p : ℝ} (hp : |p| < 1) (hp0 : p ≠ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω in {ω | 0 < X ω}, cauchyBranchPow k (X ω : ℂ) p ∂P =
      (cauchyBranchPow k (cauchyComplexParam μ σ) p -
        cauchyBranchPow k (conj (cauchyComplexParam μ σ)) p) /
        (1 - Complex.exp (2 * (p : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
  let γ : ℂ := cauchyComplexParam μ σ; have hγ_im : 0 < γ.im := by simp [γ, hσ]
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hcγ_ne : conj γ ≠ 0 := map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hγ_ne
  let ζ : ℂ := Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I)
  let Ip : ℂ := ((∫ ω in {ω | 0 < X ω}, (X ω) ^ p ∂P : ℝ) : ℂ)
  obtain ⟨h1, h2⟩ := cauchy_pos_neg_rpow_system μ hσ hp hX
  have hζ2 : ζ ^ 2 = Complex.exp (2 * (p : ℂ) * (Real.pi : ℂ) * Complex.I) := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hIp : Ip = (cauchyBranchPow 0 γ p - cauchyBranchPow 0 (conj γ) p) /
      (1 - Complex.exp (2 * (p : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
    refine eq_div_of_mul_eq (one_sub_exp_two_pi_I_ne_zero hp hp0) ?_
    rw [← hζ2, cauchyBranchPow_conj_of_im_pos 0 hγ_im p]; linear_combination h1 - ζ * h2
  let uk : ℂ := Complex.exp (((2 * (k : ℝ) * p * Real.pi : ℝ) : ℂ) * Complex.I)
  have hnull_pos : NullMeasurableSet {ω : Ω | 0 < X ω} P :=
    hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hcongr_pos : ∫ ω in {ω | 0 < X ω}, cauchyBranchPow k (X ω : ℂ) p ∂P = uk * Ip := by
    rw [← integral_indicator₀ hnull_pos]
    have hpt : ({ω : Ω | 0 < X ω}.indicator fun ω ↦ cauchyBranchPow k (X ω : ℂ) p) =
        fun ω ↦ uk * ({ω : Ω | 0 < X ω}.indicator (fun ω' ↦ ((X ω' ^ p : ℝ) : ℂ)) ω) := by
      ext ω; by_cases hω : 0 < X ω
      · rw [indicator_of_mem hω, indicator_of_mem hω,
          cauchyBranchPow_eq_zero_mul k (Complex.ofReal_ne_zero.mpr hω.ne') p,
          cauchyBranchPow_zero_ofReal_pos hω p]
      · simp [hω]
    rw [hpt, integral_const_mul, integral_indicator₀ hnull_pos, integral_complex_ofReal]
  rw [hcongr_pos, hIp, cauchyBranchPow_eq_zero_mul k hγ_ne p,
    cauchyBranchPow_eq_zero_mul k hcγ_ne p]; ring

/-- Primary-branch trigonometric simplification for
`(γ ^ p - (conj γ) ^ p) / (1 - exp (2pπi))` when `0 < σ`, `|p| < 1`, and `p ≠ 0`. -/
theorem cauchy_branchPow_zero_pos_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : |p| < 1) (hp0 : p ≠ 0) :
    (cauchyBranchPow 0 (cauchyComplexParam μ σ) p -
      cauchyBranchPow 0 (conj (cauchyComplexParam μ σ)) p) /
      (1 - Complex.exp (2 * (p : ℂ) * (Real.pi : ℂ) * Complex.I)) =
      ((‖cauchyComplexParam μ σ‖ ^ p *
        Real.sin (p * (Real.pi - Complex.arg (cauchyComplexParam μ σ))) /
          Real.sin (p * Real.pi) : ℝ) : ℂ) := by
  let γ : ℂ := cauchyComplexParam μ σ; have hγ_im : 0 < γ.im := by simp [γ, hσ]
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hcγ_ne : conj γ ≠ 0 := map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hγ_ne
  let u : ℂ := Complex.exp (((p * Real.pi : ℝ) : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hnum : cauchyBranchPow 0 γ p - cauchyBranchPow 0 (conj γ) p =
      ((‖γ‖ ^ p : ℝ) : ℂ) * (u * (-2 * Complex.I * (Real.sin (p * (Real.pi - γ.arg)) : ℂ))) := by
    rw [cauchyBranchPow_zero_eq_rpow_mul_exp hγ_ne p,
      cauchyBranchPow_zero_eq_rpow_mul_exp hcγ_ne p, Complex.norm_conj,
      cauchyBranchArg_conj_of_im_pos hγ_im, cauchyBranchArg_eq_arg_of_im_nonneg hγ_im.le,
      ← mul_sub, (exp_mul_I_sub_and_add_eq _ _).1]
    congr 1
    rw [show (p * γ.arg + p * (2 * Real.pi - γ.arg)) / 2 = p * Real.pi by ring,
      show (p * γ.arg - p * (2 * Real.pi - γ.arg)) / 2 = -(p * (Real.pi - γ.arg)) by ring,
      Real.sin_neg, Complex.ofReal_neg]
    dsimp only [u]; ring
  have hden : 1 - Complex.exp (2 * (p : ℂ) * (Real.pi : ℂ) * Complex.I) =
      u * (-2 * Complex.I * (Real.sin (p * Real.pi) : ℂ)) := by
    rw [show (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) by simp,
      show Complex.exp (2 * (p : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp (((2 * p * Real.pi : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
      (exp_mul_I_sub_and_add_eq _ _).1, show (0 + 2 * p * Real.pi) / 2 = p * Real.pi by ring,
      show (0 - 2 * p * Real.pi) / 2 = -(p * Real.pi) by ring, Real.sin_neg, Complex.ofReal_neg]
    dsimp only [u]; ring
  have hsin_ne : Real.sin (p * Real.pi) ≠ 0 := by
    rcases lt_or_gt_of_ne hp0 with hneg | hpos
    · intro hs
      have := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos] : 0 < -(p * Real.pi))
        (by nlinarith [(abs_lt.mp hp).1, Real.pi_pos])
      rw [Real.sin_neg, hs, neg_zero] at this; exact lt_irrefl 0 this
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpos Real.pi_pos)
        (by nlinarith [(abs_lt.mp hp).2, Real.pi_pos])).ne'
  rw [hnum, hden]
  have hsinC_ne : (Real.sin (p * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  simp only [Complex.ofReal_div, Complex.ofReal_mul]; dsimp only [γ]
  field_simp [hu_ne, Complex.I_ne_zero, hsinC_ne]

/-- Real positive-part fractional moment
`E[X ^ p, X > 0] = ‖γ‖ ^ p * sin (p (π - arg γ)) / sin (pπ)` for `X ~ C(μ, σ)` (`0 < σ`),
`|p| < 1`, and `p ≠ 0`. -/
theorem cauchy_rpow_pos_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : |p| < 1) (hp0 : p ≠ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω in {ω | 0 < X ω}, (X ω) ^ p ∂P =
      ‖cauchyComplexParam μ σ‖ ^ p *
        Real.sin (p * (Real.pi - Complex.arg (cauchyComplexParam μ σ))) /
          Real.sin (p * Real.pi) := by
  have hnull_pos : NullMeasurableSet {ω : Ω | 0 < X ω} P :=
    hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hlhs : ((∫ ω in {ω | 0 < X ω}, (X ω) ^ p ∂P : ℝ) : ℂ) =
      ∫ ω in {ω | 0 < X ω}, cauchyBranchPow 0 (X ω : ℂ) p ∂P := by
    rw [← integral_indicator₀ hnull_pos, ← integral_indicator₀ hnull_pos,
      ← integral_complex_ofReal]
    congr 1; ext ω; by_cases hω : 0 < X ω
    · simp [hω, cauchyBranchPow_zero_ofReal_pos hω p]
    · simp [hω]
  apply Complex.ofReal_injective
  rw [hlhs, cauchy_branchPow_pos_expectation μ hσ 0 hp hp0 hX,
    cauchy_branchPow_zero_pos_expectation μ hσ hp hp0]

/-- Complex primary-branch formula for `E[|X| ^ p]` when `X ~ C(μ, σ)` (`0 < σ`) and `|p| < 1`:
`E[|X| ^ p] = (γ ^ p + (-conj γ) ^ p) / (1 + exp (pπi))`. -/
theorem cauchy_abs_rpow_expectation_eq_branchPow_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : |p| < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ((∫ ω, |X ω| ^ p ∂P : ℝ) : ℂ) =
      (cauchyBranchPow 0 (cauchyComplexParam μ σ) p +
        cauchyBranchPow 0 (-conj (cauchyComplexParam μ σ)) p) /
        (1 + Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
  obtain ⟨h1, h2⟩ := cauchy_pos_neg_rpow_system μ hσ hp hX
  have hcos_pos : 0 < Real.cos (p * Real.pi / 2) := by
    obtain ⟨ha, hb⟩ := abs_lt.mp hp
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hden_ne : 1 + Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    rw [exp_pi_I_add_one_eq p]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hcos_pos.ne'))
  rw [(cauchy_split_pos_neg_rpow μ hσ hp hX).1, Complex.ofReal_add]
  exact eq_div_of_mul_eq hden_ne (by linear_combination h1 + h2)

/-- Absolute fractional moment `E[|X| ^ p] = ‖γ‖ ^ p * cos (p (arg γ - π / 2)) / cos (pπ / 2)`
for `X ~ C(μ, σ)` (`0 < σ`) and all `|p| < 1`. -/
theorem cauchy_abs_rpow_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : |p| < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, |X ω| ^ p ∂P =
      ‖cauchyComplexParam μ σ‖ ^ p *
        Real.cos (p * (Complex.arg (cauchyComplexParam μ σ) - Real.pi / 2)) /
          Real.cos (p * Real.pi / 2) := by
  let γ : ℂ := cauchyComplexParam μ σ; have hγ_im : 0 < γ.im := by simp [γ, hσ]
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hncγ_ne : -conj γ ≠ 0 :=
    neg_ne_zero.mpr (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hγ_ne)
  let v : ℂ := Complex.exp (((p * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  have hv_ne : v ≠ 0 := Complex.exp_ne_zero _
  have hnum : cauchyBranchPow 0 γ p + cauchyBranchPow 0 (-conj γ) p =
      ((‖γ‖ ^ p : ℝ) : ℂ) * (v * (2 * (Real.cos (p * (γ.arg - Real.pi / 2)) : ℂ))) := by
    rw [cauchyBranchPow_zero_eq_rpow_mul_exp hγ_ne p,
      cauchyBranchPow_zero_eq_rpow_mul_exp hncγ_ne p, norm_neg, Complex.norm_conj,
      cauchyBranchArg_eq_arg_of_im_nonneg hγ_im.le, cauchyBranchArg_neg_conj_of_im_pos hγ_im,
      ← mul_add, (exp_mul_I_sub_and_add_eq _ _).2]
    congr 1
    rw [show (p * γ.arg + p * (Real.pi - γ.arg)) / 2 = p * Real.pi / 2 by ring,
      show (p * γ.arg - p * (Real.pi - γ.arg)) / 2 = p * (γ.arg - Real.pi / 2) by ring]
  have hden : 1 + Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) =
      v * (2 * (Real.cos (p * Real.pi / 2) : ℂ)) := exp_pi_I_add_one_eq p
  have hcos_pos : 0 < Real.cos (p * Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hp
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcosC_ne : (Real.cos (p * Real.pi / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  apply Complex.ofReal_injective
  rw [cauchy_abs_rpow_expectation_eq_branchPow_zero μ hσ hp hX, hnum, hden]
  simp only [Complex.ofReal_div, Complex.ofReal_mul]; dsimp only [γ]
  field_simp [hv_ne, hcosC_ne]

/-! ### 3. Logarithmic Moments and Variances (`log |X|` and `log X`) -/

private lemma memLp_log_abs (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    MemLp (fun ω ↦ Real.log |X ω|) q P := by
  refine (memLp_re (memLp_cauchyBranchLog μ hσ 0 hq hX)).ae_eq ?_
  filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
  rw [cauchyBranchLog_re 0 (Complex.ofReal_ne_zero.mpr hω), Complex.norm_real, Real.norm_eq_abs]

/-- First logarithmic moment `E[log |X|] = log ‖μ + iσ‖` for `X ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_log_abs_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, Real.log |X ω| ∂P = Real.log ‖cauchyComplexParam μ σ‖ := by
  have hint : Integrable (fun ω ↦ cauchyBranchLog 0 (X ω : ℂ)) P := by
    simpa using integrable_cauchyBranchLog_pow μ hσ 0 1 hX
  have hint_re : (∫ ω, cauchyBranchLog 0 (X ω : ℂ) ∂P).re =
      ∫ ω, (cauchyBranchLog 0 (X ω : ℂ)).re ∂P := (integral_re hint).symm
  have hre := congrArg Complex.re (cauchy_branchLog_expectation μ hσ 0 hX)
  rw [hint_re, cauchyBranchLog_re 0 (cauchyComplexParam_ne_zero hσ)] at hre; rw [← hre]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
  rw [cauchyBranchLog_re 0 (Complex.ofReal_ne_zero.mpr hω), Complex.norm_real, Real.norm_eq_abs]

/-- Second logarithmic moment `E[(log |X|)²] = (log ‖γ‖)² + arg γ * (π - arg γ)` for
`X ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_log_abs_sq_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, (Real.log |X ω|) ^ 2 ∂P =
      (Real.log ‖cauchyComplexParam μ σ‖) ^ 2 +
        Complex.arg (cauchyComplexParam μ σ) *
          (Real.pi - Complex.arg (cauchyComplexParam μ σ)) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  let γ : ℂ := cauchyComplexParam μ σ; have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hγ_im : 0 < γ.im := by simp [γ, hσ]
  have hint2 := integrable_cauchyBranchLog_pow μ hσ 0 2 hX
  have hint2_re : (∫ ω, cauchyBranchLog 0 (X ω : ℂ) ^ 2 ∂P).re =
      ∫ ω, (cauchyBranchLog 0 (X ω : ℂ) ^ 2).re ∂P := (integral_re hint2).symm
  have hre_eq := congrArg Complex.re (cauchy_branchLog_natPow_expectation μ hσ 0 2 hX)
  rw [hint2_re] at hre_eq
  have hrhs : (cauchyBranchLog 0 γ ^ 2).re = (Real.log ‖γ‖) ^ 2 - (Complex.arg γ) ^ 2 := by
    rw [pow_two, Complex.mul_re, cauchyBranchLog_re 0 hγ_ne, cauchyBranchLog_im 0 hγ_ne,
      cauchyBranchArg_eq_arg_of_im_nonneg hγ_im.le]; simp [pow_two]
  have hnull_neg : NullMeasurableSet {ω : Ω | X ω < 0} P :=
    hX.aemeasurable.nullMeasurable measurableSet_Iio
  have hlog2_int := (memLp_log_abs μ hσ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hX).integrable_sq
  let ind_neg : Ω → ℝ := {ω | X ω < 0}.indicator fun _ ↦ Real.pi ^ 2
  have hae : (fun ω ↦ (cauchyBranchLog 0 (X ω : ℂ) ^ 2).re) =ᵐ[P]
      fun ω ↦ (Real.log |X ω|) ^ 2 - ind_neg ω := by
    filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
    dsimp only [ind_neg]; rw [cauchyBranchLog_zero_ofReal hω, pow_two]
    by_cases hlt : X ω < 0 <;> simp [hlt, pow_two]
  have hlhs : ∫ ω, (cauchyBranchLog 0 (X ω : ℂ) ^ 2).re ∂P =
      (∫ ω, (Real.log |X ω|) ^ 2 ∂P) - Complex.arg γ * Real.pi := by
    rw [integral_congr_ae hae, integral_sub hlog2_int
      ((integrable_const (Real.pi ^ 2)).indicator₀ hnull_neg),
      integral_indicator₀ hnull_neg, setIntegral_const, smul_eq_mul,
      measureReal_Iio_zero_cauchy μ hσ hX]
    change _ - (Complex.arg γ / Real.pi) * Real.pi ^ 2 = _; field_simp [Real.pi_ne_zero]
  dsimp only [γ] at hlhs hrhs; rw [hlhs, hrhs] at hre_eq; linarith

/-- Variance `Var(log |X|) = arg γ * (π - arg γ)` for `X ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_log_abs_variance (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Var[fun ω ↦ Real.log |X ω|; P] =
      Complex.arg (cauchyComplexParam μ σ) *
        (Real.pi - Complex.arg (cauchyComplexParam μ σ)) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  rw [variance_eq_sub (memLp_log_abs μ hσ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hX)]
  simp only [Pi.pow_apply]
  rw [cauchy_log_abs_sq_expectation μ hσ hX, cauchy_log_abs_expectation μ hσ hX]; ring

/-- On every branch `k : ℤ`, `complexVar P (log X) = 2 * Var(log |X|)` for `X ~ C(μ, σ)`
(`0 < σ`). -/
theorem cauchy_branchLog_variance_eq_two_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    complexVar P (fun ω ↦ cauchyBranchLog k (X ω : ℂ)) =
      2 * Var[fun ω ↦ Real.log |X ω|; P] := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  let γ : ℂ := cauchyComplexParam μ σ
  let Z : Ω → ℂ := fun ω ↦ cauchyBranchLog k (X ω : ℂ) - cauchyBranchLog k γ
  have hprop : IsProperComplexRV P Z := cauchy_branchLog_sub_isProper μ hσ k hX
  have hcv_eq : complexVar P (fun ω ↦ cauchyBranchLog k (X ω : ℂ)) = complexVar P Z := by
    rw [complexVar_def, complexVar_def, cauchy_branchLog_expectation μ hσ k hX,
      ((isProperComplexRV_iff P Z).mp hprop).2.1]; simp [Z, γ]
  have hvar_sub : Var[fun ω ↦ (Z ω).re; P] =
      Var[fun ω ↦ (cauchyBranchLog k (X ω : ℂ)).re; P] :=
    variance_sub_const (memLp_re (memLp_cauchyBranchLog μ hσ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hX)).aestronglyMeasurable (cauchyBranchLog k γ).re
  have hvar_ae : Var[fun ω ↦ (cauchyBranchLog k (X ω : ℂ)).re; P] =
      Var[fun ω ↦ Real.log |X ω|; P] := by
    refine variance_congr ?_
    filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
    rw [cauchyBranchLog_re k (Complex.ofReal_ne_zero.mpr hω), Complex.norm_real, Real.norm_eq_abs]
  rw [hcv_eq]; linarith [hprop.variance_re_eq_half, hvar_sub, hvar_ae]

/-- Complex variance `complexVar P (log X) = cauchyLogVar μ σ = 2 * arg γ * (π - arg γ)` on
every branch `k : ℤ` for `X ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_branchLog_variance (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    complexVar P (fun ω ↦ cauchyBranchLog k (X ω : ℂ)) = cauchyLogVar μ σ := by
  rw [cauchy_branchLog_variance_eq_two_mul μ hσ k hX, cauchy_log_abs_variance μ hσ hX,
    cauchyLogVar_def]; ring

/-! ### 4. Properness, Variances, and Zero Covariance of the Sample Geometric Mean -/

private lemma abs_two_div_lt_one {n : ℕ} (hn : 3 ≤ n) : |2 / (n : ℝ)| < 1 := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [abs_of_pos (by positivity), div_lt_one (by positivity)]; linarith

private lemma integrable_finset_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin n ↦ X j) P) (hmeas : ∀ j : Fin n, AEMeasurable (X j) P)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_int : ∀ j : Fin n, Integrable (fun ω ↦ g (X j ω)) P) :
    ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∏ j ∈ s, g (X j ω)) P := by
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    have hind_pair : IndepFun (g ∘ X i) (∏ j ∈ s, (g ∘ X j)) P :=
      ((hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)).indepFun_finsetProd_of_notMem₀
        (fun j ↦ hg_meas.comp_aemeasurable (hmeas j)) hi).symm
    have hprod_eq : (∏ j ∈ s, (g ∘ X j)) = fun ω ↦ ∏ j ∈ s, g (X j ω) := by
      ext ω; simp [Finset.prod_apply]
    refine (hind_pair.integrable_mul (hg_int i) (hprod_eq.symm ▸ ih)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Pi.mul_apply, hprod_eq]

private lemma norm_sq_cauchyGeometricMean_eq {Ω : Type*} (k : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    ‖cauchyGeometricMean k n X ω‖ ^ 2 = ∏ j : Fin n, |X j ω| ^ (2 / (n : ℝ)) := by
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [cauchyGeometricMean_apply, ← Fin.prod_univ_eq_prod_range, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_cauchyBranchPow_ofReal k (X j ω) hinv_pos,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

private lemma sq_cauchyGeometricMean_eq {Ω : Type*} (k : ℤ) (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    cauchyGeometricMean k n X ω ^ 2 =
      ∏ j : Fin n, cauchyBranchPow k (X j ω : ℂ) (2 / (n : ℝ)) := by
  rw [cauchyGeometricMean_apply, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [cauchyBranchPow_pow_nat k (X j ω : ℂ) ((n : ℝ)⁻¹) zero_lt_two]; congr 1

private lemma memLp_two_cauchyGeometricMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin n ↦ X j) P)
    (hlaw : ∀ j < n, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    MemLp (cauchyGeometricMean k n X) 2 P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have haesm : AEStronglyMeasurable (cauchyGeometricMean k n X) P := by
    rw [show cauchyGeometricMean k n X =
        ∏ j : Fin n, fun ω ↦ cauchyBranchPow k (X j ω : ℂ) ((n : ℝ)⁻¹) by
      ext ω; rw [cauchyGeometricMean_apply, ← Fin.prod_univ_eq_prod_range, Finset.prod_apply]]
    exact Finset.aestronglyMeasurable_prod Finset.univ fun j _ ↦
      (((measurable_cauchyBranchPow k ((n : ℝ)⁻¹)).comp
        Complex.continuous_ofReal.measurable).comp_aemeasurable
        (hlaw j j.isLt).aemeasurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm,
    funext (norm_sq_cauchyGeometricMean_eq k (by omega : 1 ≤ n) X)]
  exact integrable_finset_prod_of_iIndepFun hindep (fun j ↦ (hlaw j j.isLt).aemeasurable)
    (continuous_abs.measurable.pow_const (2 / (n : ℝ)))
    (fun j ↦ (hlaw j j.isLt).integrable_comp
      (integrable_abs_rpow_cauchyMeasure μ hσ (abs_two_div_lt_one hn))) Finset.univ

/-- For `n ≥ 3` independent `X_0, …, X_{n - 1} ~ C(μ, σ)` (`0 < σ`), the centered sample
geometric mean `∏_{j < n} X_j ^ (1 / n) - (μ + iσ)` is a proper complex random variable. -/
theorem cauchy_geometricMean_sub_isProper (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin n ↦ X j) P)
    (hlaw : ∀ j < n, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    IsProperComplexRV P (fun ω ↦ cauchyGeometricMean k n X ω - cauchyComplexParam μ σ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let γ : ℂ := cauchyComplexParam μ σ; let G : Ω → ℂ := cauchyGeometricMean k n X
  have hLp : MemLp G 2 P := memLp_two_cauchyGeometricMean μ hσ hn k hindep hlaw
  have hint1 : Integrable G P := hLp.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ G ω ^ 2) P :=
    (hLp.integrable_mul hLp).congr (Filter.Eventually.of_forall fun ω ↦ (pow_two (G ω)).symm)
  have hmean1 : ∫ ω, G ω ∂P = γ := cauchy_geometricMean_expectation μ hσ (by omega) k hindep hlaw
  have hmean2 : ∫ ω, G ω ^ 2 ∂P = γ ^ 2 := by
    simp_rw [G, sq_cauchyGeometricMean_eq k n X]
    change ∫ ω, ∏ j : Fin n,
        ((fun z ↦ cauchyBranchPow k z (2 / (n : ℝ))) ∘ Complex.ofReal) (X j ω) ∂P = _
    rw [hindep.integral_fun_prod_comp (fun j ↦ (hlaw j j.isLt).aemeasurable) fun _ ↦
      ((measurable_cauchyBranchPow k (2 / (n : ℝ))).comp
        Complex.continuous_ofReal.measurable).aestronglyMeasurable]
    simp_rw [Function.comp_apply,
      fun j : Fin n ↦ cauchy_branchPow_expectation μ hσ k (abs_two_div_lt_one hn) (hlaw j j.isLt),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn_pos : 0 < n := by omega
    rw [cauchyBranchPow_pow_nat k γ (2 / (n : ℝ)) hn_pos,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne'),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num,
      ← cauchyBranchPow_pow_nat k γ 1 zero_lt_two, cauchyBranchPow_one]
  rw [isProperComplexRV_iff]; refine ⟨hLp.sub (memLp_const γ), ?_, ?_⟩
  · rw [integral_sub hint1 (integrable_const γ), hmean1]; simp
  · have hi2c : Integrable (fun ω ↦ (2 * γ) * G ω) P := hint1.const_mul (2 * γ)
    have hi12 : Integrable (fun ω ↦ G ω ^ 2 - (2 * γ) * G ω) P := hint2.sub hi2c
    rw [show (fun ω ↦ (G ω - γ) ^ 2) = fun ω ↦ (G ω ^ 2 - (2 * γ) * G ω) + γ ^ 2 by ext ω; ring,
      integral_add hi12 (integrable_const (γ ^ 2)), integral_sub hint2 hi2c,
      integral_const_mul, hmean2, hmean1]
    simp; ring

/-- Infinite-sequence wrapper for `cauchy_geometricMean_sub_isProper`. -/
theorem cauchy_geometricMean_sub_isProper_of_iIndepFun (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    IsProperComplexRV P (fun ω ↦ cauchyGeometricMean k n X ω - cauchyComplexParam μ σ) :=
  cauchy_geometricMean_sub_isProper μ hσ hn k (hindep.precomp Fin.val_injective) fun j _ ↦ hlaw j

/-- For `n ≥ 3` independent `X_0, …, X_{n - 1} ~ C(μ, σ)` (`0 < σ`), the real and imaginary
parts of the sample geometric mean have equal variance. -/
theorem cauchy_geometricMean_re_eq_im_variance (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin n ↦ X j) P)
    (hlaw : ∀ j < n, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Var[fun ω ↦ (cauchyGeometricMean k n X ω).re; P] =
      Var[fun ω ↦ (cauchyGeometricMean k n X ω).im; P] := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hLp := memLp_two_cauchyGeometricMean μ hσ hn k hindep hlaw
  rw [← variance_sub_const (memLp_re hLp).aestronglyMeasurable (cauchyComplexParam μ σ).re,
    ← variance_sub_const (memLp_im hLp).aestronglyMeasurable (cauchyComplexParam μ σ).im]
  exact (cauchy_geometricMean_sub_isProper μ hσ hn k hindep hlaw).variance_re_eq_im

/-- Infinite-sequence wrapper for `cauchy_geometricMean_re_eq_im_variance`. -/
theorem cauchy_geometricMean_re_eq_im_variance_of_iIndepFun (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Var[fun ω ↦ (cauchyGeometricMean k n X ω).re; P] =
      Var[fun ω ↦ (cauchyGeometricMean k n X ω).im; P] :=
  cauchy_geometricMean_re_eq_im_variance μ hσ hn k (hindep.precomp Fin.val_injective)
    fun j _ ↦ hlaw j

/-- Explicit variance of `Re (∏_{j < n} X_j ^ (1 / n))` for `n ≥ 3` independent
`X_0, …, X_{n - 1} ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_geometricMean_re_variance (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin n ↦ X j) P)
    (hlaw : ∀ j < n, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Var[fun ω ↦ (cauchyGeometricMean k n X ω).re; P] =
      (‖cauchyComplexParam μ σ‖ ^ 2 / 2) *
        ((Real.cos ((2 * Complex.arg (cauchyComplexParam μ σ) - Real.pi) / (n : ℝ)) /
          Real.cos (Real.pi / (n : ℝ))) ^ n - 1) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let γ : ℂ := cauchyComplexParam μ σ; let G : Ω → ℂ := cauchyGeometricMean k n X
  let Z : Ω → ℂ := fun ω ↦ G ω - γ
  have hLp : MemLp G 2 P := memLp_two_cauchyGeometricMean μ hσ hn k hindep hlaw
  have hprop : IsProperComplexRV P Z := cauchy_geometricMean_sub_isProper μ hσ hn k hindep hlaw
  have hvar_re : Var[fun ω ↦ (G ω).re; P] = complexVar P G / 2 := by
    have hcv : complexVar P Z = complexVar P G := by
      rw [complexVar_def, complexVar_def, ((isProperComplexRV_iff P Z).mp hprop).2.1,
        cauchy_geometricMean_expectation μ hσ (by omega) k hindep hlaw]; simp [Z, γ]
    rw [← variance_sub_const (memLp_re hLp).aestronglyMeasurable γ.re]
    exact hprop.variance_re_eq_half.trans (hcv ▸ rfl)
  have hnorm2_int : ∫ ω, ‖G ω‖ ^ 2 ∂P =
      ‖γ‖ ^ 2 * (Real.cos ((2 * Complex.arg γ - Real.pi) / (n : ℝ)) /
        Real.cos (Real.pi / (n : ℝ))) ^ n := by
    rw [funext (norm_sq_cauchyGeometricMean_eq k (by omega : 1 ≤ n) X)]
    change ∫ ω, ∏ j : Fin n, ((fun x : ℝ ↦ |x| ^ (2 / (n : ℝ))) (X j ω)) ∂P = _
    rw [hindep.integral_fun_prod_comp (fun j ↦ (hlaw j j.isLt).aemeasurable) fun _ ↦
      (continuous_abs.measurable.pow_const (2 / (n : ℝ))).aestronglyMeasurable]
    simp_rw [fun j : Fin n ↦
        cauchy_abs_rpow_expectation μ hσ (abs_two_div_lt_one hn) (hlaw j j.isLt),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp only [γ]
    rw [show (2 / (n : ℝ)) * (Complex.arg (cauchyComplexParam μ σ) - Real.pi / 2) =
          (2 * Complex.arg (cauchyComplexParam μ σ) - Real.pi) / (n : ℝ) by ring,
      show (2 / (n : ℝ)) * Real.pi / 2 = Real.pi / (n : ℝ) by ring,
      mul_div_assoc, mul_pow, ← Real.rpow_natCast _ n, ← Real.rpow_mul (norm_nonneg _),
      div_mul_cancel₀ _ hn_ne, Real.rpow_two]
  rw [hvar_re, complexVar_eq_sub hLp,
    cauchy_geometricMean_expectation μ hσ (by omega) k hindep hlaw, hnorm2_int]
  dsimp only [γ]; ring

/-- Infinite-sequence wrapper for `cauchy_geometricMean_re_variance`. -/
theorem cauchy_geometricMean_re_variance_of_iIndepFun (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Var[fun ω ↦ (cauchyGeometricMean k n X ω).re; P] =
      (‖cauchyComplexParam μ σ‖ ^ 2 / 2) *
        ((Real.cos ((2 * Complex.arg (cauchyComplexParam μ σ) - Real.pi) / (n : ℝ)) /
          Real.cos (Real.pi / (n : ℝ))) ^ n - 1) :=
  cauchy_geometricMean_re_variance μ hσ hn k (hindep.precomp Fin.val_injective) fun j _ ↦ hlaw j

/-- Explicit variance of `Im (∏_{j < n} X_j ^ (1 / n))` for `n ≥ 3` independent
`X_0, …, X_{n - 1} ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_geometricMean_im_variance (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin n ↦ X j) P)
    (hlaw : ∀ j < n, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Var[fun ω ↦ (cauchyGeometricMean k n X ω).im; P] =
      (‖cauchyComplexParam μ σ‖ ^ 2 / 2) *
        ((Real.cos ((2 * Complex.arg (cauchyComplexParam μ σ) - Real.pi) / (n : ℝ)) /
          Real.cos (Real.pi / (n : ℝ))) ^ n - 1) := by
  rw [← cauchy_geometricMean_re_eq_im_variance μ hσ hn k hindep hlaw]
  exact cauchy_geometricMean_re_variance μ hσ hn k hindep hlaw

/-- Infinite-sequence wrapper for `cauchy_geometricMean_im_variance`. -/
theorem cauchy_geometricMean_im_variance_of_iIndepFun (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Var[fun ω ↦ (cauchyGeometricMean k n X ω).im; P] =
      (‖cauchyComplexParam μ σ‖ ^ 2 / 2) *
        ((Real.cos ((2 * Complex.arg (cauchyComplexParam μ σ) - Real.pi) / (n : ℝ)) /
          Real.cos (Real.pi / (n : ℝ))) ^ n - 1) :=
  cauchy_geometricMean_im_variance μ hσ hn k (hindep.precomp Fin.val_injective) fun j _ ↦ hlaw j

/-- Vanishing covariance `Cov(Re (∏_{j < n} X_j ^ (1 / n)), Im (∏_{j < n} X_j ^ (1 / n))) = 0`
for `n ≥ 3` independent `X_0, …, X_{n - 1} ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_geometricMean_re_im_covariance_eq_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin n ↦ X j) P)
    (hlaw : ∀ j < n, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    cov[fun ω ↦ (cauchyGeometricMean k n X ω).re,
        fun ω ↦ (cauchyGeometricMean k n X ω).im; P] = 0 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let G : Ω → ℂ := cauchyGeometricMean k n X; let γ : ℂ := cauchyComplexParam μ σ
  have hLp : MemLp G 2 P := memLp_two_cauchyGeometricMean μ hσ hn k hindep hlaw
  have h0 : cov[fun ω ↦ (G ω).re - γ.re, fun ω ↦ (G ω).im - γ.im; P] = 0 :=
    (cauchy_geometricMean_sub_isProper μ hσ hn k hindep hlaw).cov_re_im_eq_zero
  rwa [covariance_sub_const_left ((memLp_re hLp).integrable one_le_two) γ.re,
    covariance_sub_const_right ((memLp_im hLp).integrable one_le_two) γ.im] at h0

/-- Infinite-sequence wrapper for `cauchy_geometricMean_re_im_covariance_eq_zero`. -/
theorem cauchy_geometricMean_re_im_covariance_eq_zero_of_iIndepFun (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    cov[fun ω ↦ (cauchyGeometricMean k n X ω).re,
        fun ω ↦ (cauchyGeometricMean k n X ω).im; P] = 0 :=
  cauchy_geometricMean_re_im_covariance_eq_zero μ hσ hn k (hindep.precomp Fin.val_injective)
    fun j _ ↦ hlaw j

end Papers.arxiv_2104_06124

end
